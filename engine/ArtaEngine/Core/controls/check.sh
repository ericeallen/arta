#!/usr/bin/env bash
# The build itself enforces the seal. These fixtures also exercise the public operations and codec.
set -euo pipefail
cd "$(dirname "$0")/../../.."
tests="$PWD/ArtaEngine/Core/controls"
if [[ $# == 0 ]]; then
  gate=$(engine/gate.py --path) || exit $?
  # The standing fresh build: every trusted module compiles, and an object the store already holds
  # must be byte-identical to the fresh one. The mutation builds in seals.py reuse stored objects.
  ARTA_RUNTIME_FRESH=1 "$gate" lake -d engine/runtime build --wfail ArtaEngine:static
  "$gate" lake -d engine/runtime env bash "$tests/check.sh" --fixtures
  exec python3 "$tests/seals.py"
fi
[[ $# == 1 && ( $1 == --fixtures || $1 == --controls ) ]]
engine/gate.py --require-slot
out="$PWD/.cache/core1"
mkdir -p "$out"
lib="$PWD/engine/runtime/.lake/build/lib"
export LEAN_PATH="$out:$LEAN_PATH"
bash validation/arta-engine/closer-launcher/compile-fixture-view.sh "$out"
lean -DwarningAsError=true -c "$out/ProfileTm.c" "$tests/ProfileTm.lean.in"
bash "$tests/link-stack.sh" "$out/ProfileTm" "$out/ProfileTm.c" 8372224 2093056 "$lib/libartaRuntime_ArtaEngine.a"
for operation in open-beta rebase-replacement; do "$out/ProfileTm" "$operation"; done
lean -DwarningAsError=true "$tests/ReadSurface.lean.in"
for program in RequestEncoding SourceInput Pilot RoundTrip ArenaReplay Step3 CodecBounds ExportForm WitnessSharing CloserResults Units Install Formation KernelObservations ViewPrefix Identifiers Origins Operations Pins KernelBudget KReduction; do
  lean -DwarningAsError=true -c "$out/$program.c" "$tests/$program.lean.in"
  leanc -O2 -o "$out/$program" "$out/$program.c" "$out/FixtureView.o" "$lib/libartaRuntime_ArtaEngine.a" -linitialize_minimal
done
# The records' term hash is defined on the Core's API, so a change to that API that breaks it
# fails here, not at the next re-record (validation/arta-engine/integration/core3-records).
lean -DwarningAsError=true -c "$out/Hash.c" validation/arta-engine/integration/core3-records/Hash.lean
leanc -O2 -o "$out/Hash" "$out/Hash.c" "$lib/libartaRuntime_ArtaEngine.a" -linitialize_minimal
exporter="$(lean --print-prefix)/bin/leanexport"
# The installation's foundation, as engine/kernel/build.sh exports it, and the build's pin for it.
foundation=()
while IFS= read -r name; do foundation+=("$name"); done < engine/kernel/foundation.txt
"$exporter" Init -- "${foundation[@]}" > "$out/foundation.ndjson"
pin=engine/kernel/foundation.sha256
"$out/Pilot" "$tests/take.arta" | tee "$out/pilot.log"
"$out/RequestEncoding"
"$out/Step3"
"$out/CodecBounds"
"$out/ExportForm" "$tests/rewritten-rows.jsonl"
"$out/WitnessSharing"
"$(lean --print-prefix)/bin/leanexport" Init -- False.elim True.intro > "$out/closer-result-host.ndjson"
"$out/CloserResults" "$out/closer-result-host.ndjson"
"$out/Units"
"$out/SourceInput" "$tests/take.arta" "$out" | tee "$out/source-input.log"
"$out/Identifiers"
"$out/Origins"
"$out/Operations"
"$out/Formation"
"$out/KernelObservations"
"$exporter" Init -- Eq Eq.mp True True.intro False > "$out/pins-genuine.ndjson"
"$out/Pins" "$out/foundation.ndjson" "$pin" "$out/pins-genuine.ndjson"
"$exporter" Init -- Nat Eq.refl True.intro > "$out/budget-host.ndjson"
"$out/KernelBudget" "$out/budget-host.ndjson"
"$exporter" Init -- Eq Eq.refl Eq.rec Iff Iff.intro propext True True.intro > "$out/k-host.ndjson"
"$out/KReduction" "$out/k-host.ndjson"
"$(lean --print-prefix)/bin/leanexport" Init -- Eq.mp Eq.mpr congrArg Nat.zero Nat.succ Prod.mk > "$out/view-host.ndjson"
"$out/ViewPrefix" "$out/view-host.ndjson"
digest=$(openssl dgst -sha256 -r "$tests/take.arta" | cut -d' ' -f1)
grep -F "Source SHA-256 $digest" "$out/pilot.log"
# The same text saved with a byte-order mark and CR LF line endings: as a source it has the
# text's digest, and as a record it has the digest of its own file.
grep -F "Source SHA-256 $digest" "$out/source-input.log"
grep -F "Artifact SHA-256 $(openssl dgst -sha256 -r "$out/saved.arta" | cut -d' ' -f1)" "$out/source-input.log"
xz -dc validation/arta-engine/regression/ch6a.ndjson.xz > "$out/ch6a.ndjson"
lean -DwarningAsError=true -c "$out/StackPipeline.c" "$tests/StackPipeline.lean.in"
bash "$tests/link-stack.sh" "$out/StackPipeline" "$out/StackPipeline.c" 1048576 262144 "$lib/libartaRuntime_ArtaEngine.a"
"$out/StackPipeline" "$out/ch6a.ndjson" "$out/foundation.ndjson" "$pin"
# The native control times installation alone. Its OS high-water mark includes the read arena.
LEAN_ABORT_ON_PANIC=1 python3 "$tests/measure_install.py" "$out/Install" "$out/ch6a.ndjson" "$out/foundation.ndjson" "$pin"
"$out/RoundTrip" "$out/ch6a.ndjson" "$out/foundation.ndjson" "$pin" | tee "$out/roundtrip.log"
"$out/ArenaReplay" "$out/ch6a.ndjson" "$out/ch6a.core.ndjson"
cmp "$out/ch6a.ndjson" "$out/ch6a.core.ndjson"
# The arena counts one declaration record for each declaration row.
records=$(grep -c -E '^\{"(axiom|def|thm|opaque|quot|inductive)":' "$out/ch6a.ndjson")
grep -F "from $records declaration records" "$out/roundtrip.log"
openssl dgst -sha256 -r "$out/ch6a.core.ndjson"
PYTHONPATH="$PWD" python3 "$tests/access.py"
if [[ $1 == --controls ]]; then exec python3 "$tests/seals.py"; fi
