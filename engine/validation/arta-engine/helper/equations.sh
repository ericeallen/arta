#!/usr/bin/env bash
# Run under `lake -d engine/runtime env`, through the gate, after ArtaEngine:static is built.
set -euo pipefail
"$(dirname "$0")/../../../engine/gate.py" --require-slot
src=validation/arta-engine/helper
out="$PWD/.cache/helper-equations"
mkdir -p "$out"
export LEAN_PATH="$out:$LEAN_PATH"
bash validation/arta-engine/closer-launcher/compile-fixture-view.sh "$out"
for module in Fixture EquationReference; do
  lean -DwarningAsError=true -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
lean -DwarningAsError=true -c "$out/EquationControls.c" "$src/EquationControls.lean"
leanc -O2 -o "$out/EquationControls" "$out/EquationControls.c" "$out/FixtureView.o" \
  engine/runtime/.lake/build/lib/libartaRuntime_ArtaEngine.a -linitialize_minimal
"$out/EquationControls" "$(lean --print-prefix)/bin/leanexport"
