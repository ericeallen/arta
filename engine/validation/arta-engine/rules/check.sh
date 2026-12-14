#!/usr/bin/env bash
# Run under the runtime Lake environment inside the Lean gate.
set -euo pipefail
"$(dirname "$0")/../../../engine/gate.py" --require-slot
out="$PWD/.cache/br1/rules"
mkdir -p "$out"
export LEAN_PATH="$out:$LEAN_PATH"
bash validation/arta-engine/closer-launcher/compile-fixture-view.sh "$out"
lean -R validation/arta-engine/rules -DwarningAsError=true -o "$out/RuleFixtures.olean" -c "$out/RuleFixtures.c" \
  validation/arta-engine/rules/RuleFixtures.lean
leanc -O2 -c "$out/RuleFixtures.c" -o "$out/RuleFixtures.o"
case "${1:-readings}" in
  readings) program=ReadingControls; set -- ;;
  sentences) program=SentenceControls; set -- ;;
  rows|origins)
    case "$1" in rows) program=RowControls ;; origins) program=OriginControls ;; esac
    mkdir -p "$out/KernelFixture"
    lean -R validation/arta-engine/rules -DwarningAsError=true -o "$out/KernelFixture/Environment.olean" \
      validation/arta-engine/rules/KernelFixture/Environment.lean
    lean -R validation/arta-engine/rules -DwarningAsError=true -o "$out/KernelFixture.olean" \
      validation/arta-engine/rules/KernelFixture.lean
    exec lean -DwarningAsError=true "validation/arta-engine/rules/$program.lean" ;;
  *) echo "expected readings, sentences, rows or origins" >&2; exit 64 ;;
esac
lean -DwarningAsError=true -c "$out/$program.c" "validation/arta-engine/rules/$program.lean"
leanc -O2 -o "$out/$program" "$out/$program.c" "$out/RuleFixtures.o" "$out/FixtureView.o" engine/runtime/.lake/build/lib/libartaRuntime_ArtaEngine.a -linitialize_minimal
"$out/$program" "$@"
