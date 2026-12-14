#!/bin/bash
# The modular checker and its soundness library use the pinned checker's own Lean ABI.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd -P)
"$root/engine/gate.py" --require-slot
cd "$root"
install_root="$root/.cache/arta-modules"
# The resolved root of the pinned compiler, whose commit it checks; it names what is missing otherwise.
compiler=$(python3 -m engine.modules.toolchain)
mode=${1:-build}
case "$mode" in
  build) ;;
  --controls)
    exporter="$(lean --print-prefix)/bin/leanexport"
    mkdir -p "$install_root"
    roots=(Nat.shiftLeft Nat.ble Nat.sub)
    while IFS= read -r name; do roots+=("$name"); done < engine/kernel/foundation.txt
    "$exporter" Init -- "${roots[@]}" > "$install_root/early-foundation.ndjson"
    ;;
  *) echo "usage: $0 [--controls]" >&2; exit 2 ;;
esac
unset LEAN LAKE LEAN_PATH LEAN_SRC_PATH ELAN_TOOLCHAIN LEAN_SYSROOT LD_LIBRARY_PATH DYLD_LIBRARY_PATH DYLD_FALLBACK_LIBRARY_PATH
export LEAN_SYSROOT="$compiler"
gate=$(engine/gate.py --path) || exit $?
module_lake=("$gate" "$compiler/bin/lake" -d engine/modules)
python3 -m engine.modules.pins locked
pkg="$root/engine/modules/.lake/packages/con-leche"
# Loading Lake can reset an existing checkout. Inspect it as found, and ask Lake
# to materialize the locked commit only when the checkout is absent.
if [[ ! -d "$pkg" ]]; then "${module_lake[@]}" env true; fi
python3 -m engine.modules.pins checkout
audit_lib="$install_root/source-audit"
mkdir -p "$audit_lib"
"$gate" "$compiler/bin/lean" -R engine/runtime -DwarningAsError=true \
  -o "$audit_lib/ArtaSealRegistry.olean" engine/runtime/ArtaSealRegistry.lean
LEAN_PATH="$audit_lib" find engine/modules/Worker.lean engine/modules/ArtaModules -type f -name '*.lean' \
  -exec "$gate" "$compiler/bin/lean" -DwarningAsError=true --run engine/runtime/SourceAudit.lean \
    --forbid-import=ArtaEngineSoundness --forbid-import=ConLeche.Verify --forbid-import=ConLeche.MainTheorem {} +
"${module_lake[@]}" build --wfail
python3 -m engine.modules.check_link engine/modules/.lake/build/bin/arta-module-worker

if [[ $mode == --controls ]]; then
  "${module_lake[@]}" build --wfail +ConLeche.Driver.Worker:olean
  "${module_lake[@]}" env "$compiler/bin/lean" -DwarningAsError=true --run \
    validation/arta-engine/modules/AdapterControls.lean "$install_root/early-foundation.ndjson"
  "${module_lake[@]}" env "$compiler/bin/lean" -DwarningAsError=true validation/arta-engine/modules/AxiomControls.lean
  python3 validation/arta-engine/modules/worker_controls.py
  python3 validation/arta-engine/modules/probe_controls.py
fi
