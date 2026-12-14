#!/usr/bin/env bash
# Builds the confined closer worker in the pinned Linux guest with the pinned toolchain.
#   build.sh SRC OUT [CONTROL_MAIN]
#   build.sh --archive-paths
# SRC is a checkout or archive extract. OUT receives arta-worker and its intermediate files.
# OUT must be absent or an empty directory. --archive-paths prints the
# repository paths a build reads, from which the guest's source archive is made. The link
#   - wraps the stack-size query, SIGPIPE installation, the processor count, the random-byte
#     source and the olean reader's file calls (runtime.c), so the runtime starts without a syscall outside the filter;
#     check_link.py declares the required calls for both the flags and the final link check,
#     and each wrapper must take calls (check_link.py wrapped), so a misspelled one fails the build;
#   - defines the symbols of the runtime's mimalloc and runtime-module members (alloc.c, runtime.c), so
#     neither is linked;
#   - exports Lean's symbols for the interpreter (-rdynamic);
#   - names the image's own loader and libraries, so the sandbox needs nothing from the host;
#   - uses the worker's copy of libLean.a (patch-lean.sh): the pinned archive with Lean.Environment's
#     object rebuilt with `replayConsts`'s kernel map synchronous, so Aesop's environment replay
#     queues no task (README.md). Nothing else is linked from a rebuilt object;
#   - keeps its static relocations (--emit-relocs), from which check_link.py reads every resolved
#     reference and each wrapper's callers. arta-worker is the link with them removed, the same
#     loaded image.
set -euo pipefail
# Only frame metadata, names, choices and the restriction are shared with the reader.
modules=(ArtaEngine/GeneratedName ArtaEngine/InputName ArtaEngine/Closer/Choices
         ArtaEngine/Closer/Restriction ArtaEngine/Closer/FrameLimits ArtaEngine/Closer/Frame ArtaHelper/View
         ArtaWorker/Request ArtaWorker/Auxiliaries ArtaWorker/Rows ArtaWorker/Responder ArtaWorker/Main)
# The modules' sources and engine/closer: the C sources and headers, the frame-limit table and its
# check, patch-lean.sh with its patch, and the link checks.
if [[ $# == 1 && $1 == --archive-paths ]]; then
  printf '%s.lean\n' "${modules[@]}"
  echo engine/closer
  exit 0
fi
src=$(cd "$1" && pwd)
out=$2
# The link includes every object in OUT/o. Check the directory before the build writes anything.
[[ -n $out ]] || { echo "build.sh: OUT path is empty" >&2; exit 1; }
# Trailing slashes and dot components make -L follow the final link.
while [[ $out != / && ( $out == */ || $out == */. ) ]]; do
  out=${out%/}
  out=${out%/.}
  [[ -n $out ]] || out=/
done
# Require the prefix through the last .. to resolve before mkdir -p. Otherwise creating
# a missing component can turn an apparently absent OUT into a populated directory.
if [[ $out =~ ^(.*/)?\.\.(/|$) && ! -d ${BASH_REMATCH[0]} ]]; then
  echo "build.sh: OUT has an unresolved parent: $out" >&2
  exit 1
fi
if [[ -e $out || -L $out ]]; then
  if [[ -L $out || ! -d $out ]] ||
     ! first=$(CDPATH= cd -P -- "$out" && find . -mindepth 1 -print -quit) || [[ -n $first ]]; then
    echo "build.sh: OUT exists and is not empty: $out" >&2
    exit 1
  fi
fi
lean_root=/opt/lean-4.36.0-rc1
export PATH="$lean_root/bin:$PATH"
case $(uname -m) in
  aarch64) loader=ld-linux-aarch64.so.1 ;;
  x86_64) loader=ld-linux-x86-64.so.2 ;;
  *) echo "unsupported architecture" >&2; exit 1 ;;
esac
mkdir -p "$out/lib/ArtaEngine/Closer" "$out/lib/ArtaWorker" "$out/lib/ArtaHelper" "$out/c" "$out/o"
# Lean reads the closer frame limits through their rendering; build none from a stale one.
(cd "$src" && PYTHONDONTWRITEBYTECODE=1 python3 -m engine.closer.limits check)
export LEAN_PATH="$out/lib"
lean --version
flags=(-DwarningAsError=true -DautoImplicit=false)
# Controls replace the entry point and build the identical set of supporting modules.
if [[ $# == 3 ]]; then
  mkdir -p "$out/src/ArtaWorker"
  cp "$3" "$out/src/ArtaWorker/Main.lean"
fi
for module in "${modules[@]}"; do
  stem=${module##*/}
  echo "Building $module"
  root=$src
  if [[ $module == ArtaWorker/Main && $# == 3 ]]; then root=$out/src; fi
  lean -R "$root" "${flags[@]}" -o "$out/lib/$module.olean" -c "$out/c/$stem.c" "$root/$module.lean"
  leanc -c -O2 "$out/c/$stem.c" -o "$out/o/$stem.o"
done
for f in worker/bootstrap worker/runtime worker/alloc sandbox/seal sandbox/filter; do
  # The pinned leanc has headers only for Lean's own C; the worker's C uses the guest's C library
  # headers and links against the same pinned sysroot as everything else.
  clang-19 -c -O2 -std=gnu11 -fPIC -Wall -Wextra -Werror -Wno-unused-parameter -DARTA_PRODUCTION_FILTER -I "$lean_root/include" \
    "$src/engine/closer/$f.c" -o "$out/o/$(basename "$f").o"
done
# The worker's libLean.a, searched before the pinned one; the link trace must show it was used.
bash "$(dirname "$0")/patch-lean.sh" "$out/lean-lib" > "$out/patch-lean.log"
check_link=(env PYTHONDONTWRITEBYTECODE=1 python3 "$(dirname "$0")/check_link.py")
"${check_link[@]}" wraps > "$out/wraps.txt"
mapfile -t wraps < "$out/wraps.txt"
link=("$out"/o/*.o -rdynamic "${wraps[@]}" -L"$out/lean-lib" -lLeanExport "-Wl,--dynamic-linker=/arta/lib/$loader"
      -Wl,-rpath,/arta/lib -Wl,-z,noexecstack -Wl,-z,relro -Wl,-z,now)
leanc -o "$out/arta-worker.audit" "${link[@]}" -Wl,--trace -Wl,--emit-relocs > "$out/link-trace.txt"
grep -qF "$out/lean-lib/libLean.a(Environment.c.o.export)" "$out/link-trace.txt" &&
  ! grep -qF "$lean_root/lib/lean/libLean.a" "$out/link-trace.txt" ||
  { echo "the worker did not link its own libLean.a" >&2; exit 1; }
# The runtime members the worker's C replaces must not be linked: the members the trace loaded,
# against the objects' definitions.
"${check_link[@]}" members "$out/link-trace.txt" "$lean_root/lib/lean/libleanrt.a" "$out"/o/*.o
# Check the required definitions and references in the linked image.
"${check_link[@]}" wrapped "$out/arta-worker.audit"
objcopy --remove-relocations='*' "$out/arta-worker.audit" "$out/arta-worker"
# Nothing may refer to the stock stack-overflow initializer (sigaltstack, sigaction), though its
# object is linked for `stack_guard`, which thread.cpp needs. The link's relocations show every
# resolved reference, once the worker's loaded image is shown to be the link's.
"${check_link[@]}" references "$out/arta-worker" "$out/arta-worker.audit"
rm "$out/arta-worker.audit"
readelf -lW "$out/arta-worker" | awk '$1 == "GNU_STACK" && $7 != "RW" {bad = 1} END {exit bad}' ||
  { echo "the worker stack is executable" >&2; exit 1; }
readelf -lW "$out/arta-worker" | awk '$1 == "LOAD" && $7 ~ /W/ && $7 ~ /E/ {bad = 1} END {exit bad}' ||
  { echo "the worker has a writable executable segment" >&2; exit 1; }
readelf -d "$out/arta-worker" | sed -n 's/.*(NEEDED).*\[\(.*\)\]/\1/p' > "$out/needed.txt"
echo "loader $loader"
cat "$out/needed.txt"
