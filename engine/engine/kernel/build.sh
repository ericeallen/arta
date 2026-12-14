#!/bin/bash
# Build the standalone verdict driver and audit its native link.
set -euo pipefail
# The build fails unless it reaches its end: under `set -e`, a syntax error part way through exits
# with status 0 once an EXIT trap has run (tests/test_shell_scripts.py). The stage is named only
# once this build holds the lock, so that a refused build leaves the running one's stage alone.
finished=0 stage=
trap 'status=$?
  if [ -n "$stage" ]; then rm -rf "$stage"; fi
  if [ "$finished" -ne 1 ] && [ "$status" -eq 0 ]; then
    echo "kernel build: stopped before its end" >&2
    exit 2
  fi
  exit "$status"' EXIT
root=$(cd "$(dirname "$0")/../.." && pwd -P)
"$root/engine/gate.py" --require-slot
src="$root/engine/kernel"
out="$root/.cache/arta-kernel"
# One build of a checkout at a time. The lock belongs to fd 9's open file, so it lasts until this
# script and every child that inherited fd 9 have exited, however they end.
mkdir -p "$out"
exec 9>>"$out/build.lock"
python3 -I -B -c 'import fcntl, sys
try:
    fcntl.flock(9, fcntl.LOCK_EX | fcntl.LOCK_NB)
except BlockingIOError:
    sys.exit(f"another build of this checkout holds {sys.argv[1]}; run this one when it ends")' "$out/build.lock"
agua=${CON_AGUA:-"$out/bin/con-agua"}
if [[ -z ${CON_AGUA:-} && ! -x "$agua" && $(uname -s) = Linux ]]; then agua=/opt/con-agua/checker; fi
if [[ ! -f "$agua" || ! -x "$agua" ]]; then
  echo "Missing executable con-agua checker: $agua" >&2
  echo "Stage the pinned host build at $out/bin/con-agua or set CON_AGUA to its executable." >&2
  exit 1
fi
[[ "$agua" = /* ]] || agua="$PWD/$agua"
sysroot=$(lean --print-prefix)
pin=$(python3 -I -B -c 'import sys; sys.path.insert(0, sys.argv[1]); from engine.runtime.build import GITHASH; print(GITHASH)' "$root")
test "$(lean --githash)" = "$pin"
# What this build installs is staged here and published at the end; holding the lock, any stage
# found now is a dead build's.
stage="$out/stage"
rm -rf "$stage"
mkdir -p "$stage/bin" "$out/bin" "$out/obj"
# The checkers are verified where they are installed from, so that a later change to verified/
# cannot reach the installation.
install -m 755 "$out/verified/con-ron" "$out/verified/con-leche" "$stage/bin"
python3 "$src/build_checkers.py" --verify "$stage/bin"
export LEAN_PATH="$out/obj"
cd "$src"
if grep -En '\b(implemented_by|csimp|extern|unsafe|withPtrEq|sorry|admit|importModules|loadDynlib|evalConst)\b' -- *.lean; then exit 1; fi
# The comparator needs only the arena, the metered source reader and the sealed foundation,
# which Core/Interface defines.
core=()
while IFS= read -r module; do core+=("$module"); done < "$src/comparator-modules.txt"
objects=()
# The driver prints the public verdict's word and exits with its status, from ArtaEngine.Check.Verdict.
for module in Verdict ArtaEngine/Check/Verdict "${core[@]}" Main; do
  base="$src"
  if [[ "$module" == ArtaEngine/* ]]; then
    base="$root"
  fi
  dest="$out/obj/$module"
  objects+=("$dest.o")
  mkdir -p "$(dirname "$dest")"
  deps=$("$sysroot/bin/lean" --deps "$base/$module.lean")
  while IFS= read -r dep; do
    case "$module:$dep" in
      *:"$sysroot/lib/lean/Init.olean"|Main:"$sysroot/lib/lean/Init/System/Platform.olean"|Main:"$out/obj/Verdict.olean"|Main:"$out/obj/ArtaEngine/Check/Verdict.olean"|Main:"$sysroot/lib/lean/Std/Async/Signal.olean"|Main:"$sysroot/lib/lean/Std/Async/System.olean") ;;
      ArtaEngine/GeneratedName:"$sysroot/lib/lean/Lean/Data/NameMap.olean"|ArtaEngine/InputName:"$sysroot/lib/lean/Lean/Data/NameMap.olean") ;;
      ArtaEngine/Core/Types:"$out/obj/ArtaEngine/GeneratedName.olean") ;;
      ArtaEngine/Core/Term:"$out/obj/ArtaEngine/Core/Types.olean"|ArtaEngine/Core/Digest:"$out/obj/ArtaEngine/Core/Types.olean") ;;
      ArtaEngine/Core/Source:"$out/obj/ArtaEngine/Core/Digest.olean") ;;
      ArtaEngine/Core/Arena:"$out/obj/ArtaEngine/InputLimits.olean") ;;
      ArtaEngine/Core/Arena:"$out/obj/ArtaEngine/InputName.olean"|ArtaEngine/Core/Arena:"$out/obj/ArtaEngine/Core/Term.olean") ;;
      ArtaEngine/Core/Arena:"$sysroot/lib/lean/Lean/Data/Json/FromToJson.olean"|ArtaEngine/Core/Arena:"$sysroot/lib/lean/Lean/Data/Json/Parser.olean") ;;
      ArtaEngine/Core/Compare:"$out/obj/ArtaEngine/Core/Arena.olean"|ArtaEngine/Kernel/Comparator:"$out/obj/ArtaEngine/Core/Interface.olean") ;;
      ArtaEngine/Core/Interface:"$out/obj/ArtaEngine/Core/Compare.olean"|ArtaEngine/Core/Interface:"$out/obj/ArtaEngine/Core/Source.olean") ;;
      ArtaEngine/Core/Interface:"$out/obj/ArtaEngine/Core/Arena.olean"|ArtaEngine/Core/Interface:"$out/obj/ArtaEngine/Core/Types.olean") ;;
      Main:"$out/obj/ArtaEngine/Kernel/Comparator.olean"|Main:"$out/obj/ArtaEngine/Core/Source.olean") ;;
      *) echo "Unexpected $module dependency: $dep" >&2; exit 1 ;;
    esac
  done <<< "$deps"
  echo "Building $module"
  "$sysroot/bin/lean" -R "$base" -DwarningAsError=true -o "$dest.olean" -c "$dest.c" "$base/$module.lean"
  "$sysroot/bin/leanc" -O2 -c "$dest.c" -o "$dest.o"
done
if [[ $(uname -s) = Darwin ]]; then map="-Wl,-map,"; else map="-Wl,-Map,"; fi
"$sysroot/bin/leanc" "${objects[@]}" -linitialize_minimal \
  "${map}$out/obj/kernel.map" -o "$out/obj/arta-kernel"
python3 "$src/check_link.py" "$out/obj" "$sysroot"
cross=${ARTA_CROSS_CHECK:-con-ron}
case "$cross" in con-ron|con-leche) ;; *) echo "Unknown cross-check: $cross" >&2; exit 1;; esac
install -m 755 "$agua" "$out/obj/con-agua"
python3 "$src/check_link.py" --agua "$out/obj/con-agua"
foundation=()
while IFS= read -r name; do foundation+=("$name"); done < "$src/foundation.txt"
"$sysroot/bin/leanexport" Init -- "${foundation[@]}" > "$out/obj/foundation.ndjson"
python3 "$src/check_link.py" --foundation "$out/obj/foundation.ndjson"
install -m 444 "$root/engine/registration/registry.json" "$stage/bin/registry.json"
python3 "$src/check_link.py" --registry "$stage/bin/registry.json"
checker=("$out/obj/con-agua")
if [[ $(uname -sm) = 'Linux aarch64' ]]; then checker=(/usr/bin/qemu-x86_64 "${checker[@]}"); fi
"${checker[@]}" "$out/obj/foundation.ndjson" > "$out/obj/foundation-verdict"
printf 'accept\n' | cmp - "$out/obj/foundation-verdict"
ln -s "$sysroot" "$stage/toolchain"
install -m 755 "$out/obj/arta-kernel" "$out/obj/con-agua" "$stage/bin"
install -m 444 "$out/obj/foundation.ndjson" "$stage/bin/foundation.ndjson"
# Process registration and environment setup stay outside the audited driver link.
cc -O2 -std=c11 -Wall -Wextra -Werror -o "$out/obj/arta-exec" "$src/exec.c"
install -m 755 "$out/obj/arta-exec" "$stage/bin"
for obsolete in "$out/bin/arta-compare" "$out/obj/arta-compare"; do
  if [[ -f "$obsolete" ]]; then unlink "$obsolete"; fi
done
printf '%s\n' "$cross" > "$stage/cross-check"
# The public command checks each installed tool against the digest recorded in installed.json
# before it runs one, and runs none without it. So installed.json is removed first and replaced
# last: a build that dies between leaves no installation, never a mixed one, and the next build
# installs whole.
installed=(arta-kernel con-agua con-ron con-leche foundation.ndjson registry.json arta-exec)
python3 -I -B - "$out" "$stage" "${installed[@]}" <<'PY'
import hashlib
import json
import os
from pathlib import Path
import sys

out, stage = Path(sys.argv[1]), Path(sys.argv[2])
names = sys.argv[3:]
digests = {name: hashlib.sha256((stage / "bin" / name).read_bytes()).hexdigest() for name in names}
(stage / "installed.json").write_text(json.dumps(digests, indent=2, sort_keys=True) + "\n")
(out / "installed.json").unlink(missing_ok=True)
for name in names:
    os.replace(stage / "bin" / name, out / "bin" / name)
for name in ("cross-check", "toolchain"):
    os.replace(stage / name, out / name)
os.replace(stage / "installed.json", out / "installed.json")
PY
echo "Built $out/bin/arta-kernel"
if [[ ${1:-} == --stack-control ]]; then
  # Relink the same generated main and objects in the validation directory.
  bash "$root/validation/arta-engine/kernel/check-stack.sh" "$out" "${objects[@]:0:${#objects[@]}-1}"
fi
finished=1
