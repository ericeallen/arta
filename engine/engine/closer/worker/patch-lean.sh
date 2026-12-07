#!/usr/bin/env bash
# Builds the confined worker's copy of the pinned libLean.a, with one object rebuilt from
# lean-replayconsts-sync.patch.
#   patch-lean.sh OUT_DIR
# Writes OUT_DIR/libLean.a and OUT_DIR/patch-lean.txt, the record. Only build.sh's worker link uses
# the result; the pinned installation is read, never written, and the trusted side never sees it.
#
# Why: Aesop replays environment changes through Environment.replayConsts, whose kernel-environment
# map runs `Task.map` with the default `sync := false` over a finished task. With the worker's task
# manager that queues to the pool and starts a thread, which the filter kills. With `sync := true`
# the runtime applies the same function to the same finished value at once, on the calling thread
# (object.cpp, lean_task_map_core). The worker is an untrusted producer; its terms are re-checked
# outside it on the unpatched pin.
#
# Fails unless: the toolchain is the pin; the source is the pinned one; rebuilding the unpatched
# source reproduces the pinned archive member byte for byte (so the rebuild changes nothing but the
# patch); only replayConsts's lambda and its boxed entry change, with the same symbols;
# and the new archive equals the pinned one in every other member.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$1
lean_root=/opt/lean-4.36.0-rc1
lib=$lean_root/lib/lean
pin_commit=c9afcddf514a6772bd4d649f7cfc04eff0b9f15e
source_sha=e7b97a029388b84c3f69c58e8df9e30064415e34a863781e1843e8c6c15e0e8f
member=Environment.c.o.export
member_sha=434aacdd194332a368fde05e1a38c0e4183bdf2ceecee633fe3040e417690908
flags=(-O3 -DNDEBUG -DLEAN_EXPORTING) # reproduce the member byte for byte (checked below)
fail() { echo "patch-lean: $*" >&2; exit 1; }
sha() { sha256sum "$1" | cut -d' ' -f1; }

work=$(mktemp -d "${TMPDIR:-/tmp}/patch-lean.XXXXXX")
finished=0
trap 'status=$?
  rm -rf "$work"
  if [ "$finished" -ne 1 ] && [ "$status" -eq 0 ]; then
    echo "patch-lean: stopped before its end" >&2
    exit 2
  fi
  exit "$status"' EXIT
"$lean_root/bin/lean" --version | grep -q "commit $pin_commit" || fail "the toolchain is not the pin"
src=$lean_root/src/lean/Lean/Environment.lean
[[ $(sha "$src") == "$source_sha" ]] || fail "Lean/Environment.lean is not the pinned source"
mkdir -p "$out"
for v in unpatched patched; do
  mkdir -p "$work/$v/Lean"
  cp "$src" "$work/$v/Lean/Environment.lean"
done
(cd "$work/patched" && git apply -p1 "$here/lean-replayconsts-sync.patch") ||
  fail "the patch does not apply to the pinned source"
for v in unpatched patched; do
  # The object's file symbol is the C file's name, so compile it as Environment.c.
  (cd "$work/$v" && LEAN_PATH=$lib "$lean_root/bin/lean" -c Environment.c Lean/Environment.lean &&
     "$lean_root/bin/leanc" -c "${flags[@]}" Environment.c -o Environment.o)
done
"$lean_root/bin/llvm-ar" p "$lib/libLean.a" "$member" > "$work/pinned.o"
[[ $(sha "$work/pinned.o") == "$member_sha" ]] || fail "the archive member is not the pinned one"
cmp -s "$work/pinned.o" "$work/unpatched/Environment.o" ||
  fail "rebuilding the unpatched source does not reproduce the pinned member"
! cmp -s "$work/pinned.o" "$work/patched/Environment.o" || fail "the patch changed nothing"
symbols() { nm "$1" | awk '{print $NF, $(NF-1)}' | sort; }
diff <(symbols "$work/pinned.o") <(symbols "$work/patched/Environment.o") > "$work/symbols.diff" ||
  fail "the patched object defines or references other symbols: $(head -5 "$work/symbols.diff")"
# The functions whose code changed.
functions() { objdump -d --no-show-raw-insn "$1" | awk '/^[0-9a-f]+ <.*>:$/ {f=$2} /^ / {sub(/^ +[0-9a-f]+:/, ""); print f, $0}'; }
# diff exits 1 when the inputs differ, which they must.
changed=$({ diff <(functions "$work/pinned.o") <(functions "$work/patched/Environment.o") || [[ $? == 1 ]]; } |
  awk '/^[<>]/ {print $2}' | LC_ALL=C sort -u | paste -sd ' ' -)
replay_lambda=l_Lean_Environment_replayConsts___lam__2
[[ $changed == "<$replay_lambda>: <${replay_lambda}___boxed>:" ]] ||
  fail "unexpected changed functions: $changed"
cp "$lib/libLean.a" "$work/libLean.a"
cp "$work/patched/Environment.o" "$work/$member"
(cd "$work" && "$lean_root/bin/llvm-ar" r libLean.a "$member")
python3 "$here/ar_members.py" "$lib/libLean.a" "$work/libLean.a" "$member" > "$work/members.txt" ||
  fail "the archives differ in more than $member: $(cat "$work/members.txt")"
cp "$work/libLean.a" "$out/libLean.a"
{
  echo "pin: Lean 4.36.0-rc1, commit $pin_commit ($lean_root)"
  echo "source: Lean/Environment.lean sha256 $source_sha"
  echo "patch: lean-replayconsts-sync.patch sha256 $(sha "$here/lean-replayconsts-sync.patch")"
  echo "compile: lean -c, then leanc -c ${flags[*]}"
  echo "pinned member $member sha256 $member_sha"
  echo "unpatched rebuild sha256 $(sha "$work/unpatched/Environment.o"): byte-identical to the pinned member"
  echo "patched object sha256 $(sha "$work/patched/Environment.o")"
  echo "symbols: defined and referenced symbols identical ($(symbols "$work/pinned.o" | wc -l) entries)"
  echo "functions whose code changed: $changed"
  echo "pinned libLean.a sha256 $(sha "$lib/libLean.a")"
  echo "worker libLean.a sha256 $(sha "$out/libLean.a")"
  cat "$work/members.txt"
} > "$out/patch-lean.txt"
cat "$out/patch-lean.txt"
finished=1
