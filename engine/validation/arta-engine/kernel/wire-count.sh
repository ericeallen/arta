#!/usr/bin/env bash
# Compile the fixture counter natively: the interpreter uses stack for every row on Ch6A.
# Stdout is the count's channel: one line, the number, and nothing else. Every tool the script runs
# writes to stderr, which carries diagnostics only.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
require_slot=("$here/../../../engine/gate.py" --require-slot)
"${require_slot[@]}"
reader="$here/WireCountImports.lean"
source="$here/WireCount.lean"
inputs=("$0" "$source" "$reader")
# The import control copies these checkout files before mutating the counter's sources.
if [[ $# == 2 && $1 == --list && $2 == sources ]]; then
  printf '%s\0' "${inputs[@]}" "${require_slot[0]}"
  exit 0
fi
kernel="$here/../../../.cache/arta-kernel"
# The modular worker runs under Lean 4.35. Use the compiler that built the arena.
export LEAN_PATH="$kernel/obj" LEAN_SYSROOT="$kernel/toolchain"
# The link sees this environment and no other, so a caller's LIBRARY_PATH, CPATH, SDKROOT or LDFLAGS
# cannot change it or add warnings to it. leanc runs no Lean and needs no slot. The two Lean runs keep
# the gated environment they inherit, whose LEAN_NUM_THREADS bounds them to the slot (engine/gate.py).
link_environment=(env -i PATH=/usr/bin:/bin HOME="$HOME" TMPDIR="${TMPDIR:-/tmp}")
out="$kernel/controls"
binary="$out/wire-count"
# The script fails unless it reaches its end: under `set -e`, a syntax error part way through exits
# with status 0 once an EXIT trap has run.
finished=0
work=
trap 'if [ -n "$work" ]; then rm -f "$work/imports" "$work/WireCount.c" "$work/wire-count"; rmdir "$work"; fi
  if [ "$finished" -ne 1 ]; then echo "wire-count.sh: stopped before its end" >&2; exit 2; fi' EXIT
mkdir -p "$out"
work=$(mktemp -d "$out/wire-count.XXXXXX")
"$LEAN_SYSROOT/bin/lean" -DwarningAsError=true --run "$reader" "$source" "$LEAN_PATH" "$work/imports" >&2
[[ -s "$work/imports" ]] || { echo "wire-count.sh: empty or missing import list" >&2; exit 1; }
link_inputs=("$work/WireCount.c")
while IFS= read -r -d '' olean; do
  object="${olean%.olean}.o"
  inputs+=("$olean" "$object")
  link_inputs+=("$object")
done < "$work/imports"
for input in "${inputs[@]}"; do
  [[ -f "$input" && "$binary" -nt "$input" ]] && continue
  "$LEAN_SYSROOT/bin/lean" -R "$here" -DwarningAsError=true -c "$work/WireCount.c" "$source" >&2
  "${link_environment[@]}" "$LEAN_SYSROOT/bin/leanc" -O2 "${link_inputs[@]}" -linitialize_minimal \
    -o "$work/wire-count" >&2
  mv "$work/wire-count" "$binary"
  break
done
status=0
"$binary" "$@" || status=$?
finished=1
exit "$status"
