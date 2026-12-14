#!/bin/bash
# Run inside the standalone kernel package's Lean gate slot.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
"$root/engine/gate.py" --require-slot
cd "$root"
src=validation/arta-engine/kernel
out=.cache/arta-kernel
python3 -m unittest validation.arta-engine.kernel.test_link
engine/kernel/build.sh --stack-control
python3 -m validation.arta-engine.kernel.test_link --reject-parser "$out/obj" "$(lean --print-prefix)"
"$src/fixtures.sh"
python3 "$src/test_lake_targets.py"
LEAN_PATH="$root/$out/obj" lean -DwarningAsError=true -R "$src" -o "$out/obj/RecordFixture.olean" "$src/RecordFixture.lean"
LEAN_PATH="$root/$out/obj" lean -DwarningAsError=true "$src/Protocol.lean"
LEAN_PATH="$root/$out/obj" lean -DwarningAsError=true "$src/ReplyControls.lean"
echo "Checker protocols and reference definitions passed."
python3 "$src/primitives.py" --fixtures "$out/fixtures"
python3 "$src/test_verdict.py" --fixtures "$out/fixtures" "$@"
python3 "$src/extra_declarations.py"
python3 "$src/shared_work.py"
python3 "$src/generated_spellings.py"
python3 "$src/admitted_axioms.py"
python3 "$src/test_process.py" "$out/bin/arta-kernel" "$out/fixtures/valid.ndjson"
if [[ ${1:-} == --chapter ]]; then
  python3 "$src/lift_pilot.py" "$2/chapter-a.ndjson"
fi
