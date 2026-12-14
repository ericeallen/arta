#!/usr/bin/env bash
# The published engine controls. Run from the repository root, or from a public clone's engine/:
#
#   validation/arta-engine/run_public_controls.sh               every published control (--full)
#   validation/arta-engine/run_public_controls.sh --core-only   the controls that need only Lean
#
# --core-only builds the trusted runtime and the fixed reader with the Lean release lean-toolchain
# names, and needs nothing else: no Mathlib, no Rust, no Python packages. --full also runs the
# kernel, modular worker and one-command controls. They need the staged checkers
# (engine/kernel/README.md), Lean 4.35.0 for the modular worker, and the jsonschema package
# (requirements.txt, read through uv when uv is installed). --full stages the registered book with
# modules/parallelogram/stage_book.py, keeping a book already staged.
#
# Each step prints `== step` as it starts and its result, with its time, as it ends. A failed step
# does not stop the run: the run goes on, and at its end exits non-zero, naming every step that
# failed.
set -uo pipefail
cd "$(dirname "$0")/../.."

usage() { echo "usage: validation/arta-engine/run_public_controls.sh [--core-only | --full]" >&2; exit 2; }
full=1
case $# in
  0) ;;
  1) case $1 in --core-only) full=0 ;; --full) ;; *) usage ;; esac ;;
  *) usage ;;
esac

wrapper=$(engine/gate.py --suite-wrapper) || exit $?
if [[ -n "$wrapper" ]]; then exec "$wrapper" bash validation/arta-engine/run_public_controls.sh "$@"; fi
gate=$(engine/gate.py --path) || exit $?

source tests/steps.sh || exit 1
run_started=$SECONDS

runtime=("$gate" lake -d engine/runtime env)
kernel=("$gate" lake -d engine/kernel env)
lean_run=(lean -DwarningAsError=true --run)
controls=validation/arta-engine
mkdir -p .cache/arta-runtime

# The static libraries need every module of both libraries, and every module build first runs the
# trusted runtime's build and audits (engine/runtime/lakefile.lean), so this step builds the trusted
# runtime too.
step "build the trusted runtime and the shared reader and source-shaper libraries" "$gate" lake -d engine/runtime \
  build --wfail ArtaReader:static ArtaEngine:static
step "build fixed reader" "${kernel[@]}" python3 engine/reader/build.py --startup-controls
step "module source snapshots and chapter scopes" "${runtime[@]}" "${lean_run[@]}" \
  "$controls/modules/ShapeControls.lean"
step "module scope and interface encoding budgets" "${runtime[@]}" "${lean_run[@]}" \
  "$controls/modules/TraversalControls.lean"
step "chapter command boundaries and original source spans" "${runtime[@]}" "${lean_run[@]}" \
  "$controls/modules/ScanControls.lean"
step "book manifest and canonical interfaces" "${runtime[@]}" "${lean_run[@]}" \
  "$controls/modules/ManifestControls.lean"
step "citation components and link dependencies" "${runtime[@]}" "${lean_run[@]}" \
  "$controls/modules/LinkControls.lean"
step "provider universe matching" "${runtime[@]}" "${lean_run[@]}" "$controls/modules/LevelControls.lean"
step "an author's text through the source edge, however it was saved" "${runtime[@]}" "${lean_run[@]}" \
  "$controls/modules/SourceBoundary.lean"
step "public verdict words and exit statuses" "${runtime[@]}" lean -DwarningAsError=true \
  "$controls/statement-page/VerdictControls.lean"
step "statement editions, fresh readback, failure classes and publication" "${runtime[@]}" "${lean_run[@]}" \
  "$controls/statement-page/Controls.lean" .cache/arta-runtime/record-examples.ndjson
step "no constructor for a checked page, a published page or a final record outside its module, and no record of an unread input, an unobserved occurrence or an unchecked audit" \
  "${runtime[@]}" python3 "$controls/statement-page/seals.py"
step "public final record schema" "${runtime[@]}" "${lean_run[@]}" engine/runtime/FinalRecordSchema.lean \
  --check engine/runtime/final-record.schema.json
step "command arguments, kernel answers, the shaper's classes, the audit probes and stopping the kernel" \
  "${runtime[@]}" "${lean_run[@]}" "$controls/statement-page/DriverControls.lean" \
  .cache/arta-runtime/driver-records.ndjson
step "sealed core controls" bash ArtaEngine/Core/controls/check.sh
step "trusted object store reuse controls" "${runtime[@]}" python3 "$controls/runtime/object_controls.py"
step "trusted runtime red controls" python3 -m validation.arta-engine.runtime.controls
step "sealed differential certificates" python3 "$controls/runtime/test_sealed_differential.py"
step "bounded expression transformation" "${runtime[@]}" "${lean_run[@]}" "$controls/runtime/TraversalControls.lean"
step "whole-value book equations against Lean's reference theorems" "${runtime[@]}" bash \
  "$controls/helper/equations.sh"
step "closer reply bounds on guarded stacks" "${runtime[@]}" bash "$controls/closer-launcher/reply-bounds/check.sh"
step "scoped rule and reading judgments" "${runtime[@]}" bash "$controls/rules/check.sh"
step "directed Show and dependent Let" "${runtime[@]}" bash "$controls/rules/check.sh" sentences
step "remaining rule rows and their kernel-typed assemblies" "${runtime[@]}" bash "$controls/rules/check.sh" rows
step "written origins and Take witnesses" "${runtime[@]}" bash "$controls/rules/check.sh" origins
step "sentence and row controls against deleted premises" "${runtime[@]}" python3 "$controls/rules/mutations.py"
step "fixed reader scope and native responses" "${kernel[@]}" python3 "$controls/reader/smoke.py"

if [ "$full" -eq 1 ]; then
  python=(python3)
  if command -v uv >/dev/null 2>&1; then
    python=(uv run --no-project --with-requirements "$controls/requirements.txt" python)
  fi
  step "kernel build, link, verdict and subprocess controls" "${kernel[@]}" bash "$controls/kernel/run.sh"
  step "wire counter import closure" "${kernel[@]}" python3 "$controls/kernel/wire_count_controls.py"
  step "verified inert module jobs and provider comparisons" "${kernel[@]}" \
    python3 -m engine.modules.toolchain --exec bash engine/modules/build.sh --controls
  step "registered book staged and pinned" python3 "$controls/modules/parallelogram/stage_book.py" --if-missing
  step "one-command statement check" "${kernel[@]}" "${python[@]}" "$controls/statement-page/command.py"
  step "valid control records, and no accepted record with an absent fact or a failed audit" "${python[@]}" \
    "$controls/statement-page/accepted.py" engine/runtime/final-record.schema.json \
    .cache/arta-runtime/record-examples.ndjson .cache/arta-runtime/driver-records.ndjson
fi

echo "== $((SECONDS - run_started)) s in all"
if [ ${#failed[@]} -gt 0 ]; then
  echo "== failed steps:"
  printf '   %s\n' "${failed[@]}"
  exit 1
fi
echo "== all published controls passed"
