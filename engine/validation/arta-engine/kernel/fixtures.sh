#!/bin/bash
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd -P)
"$root/engine/gate.py" --require-slot
src="$root/validation/arta-engine/kernel"
out="$root/.cache/arta-kernel/fixtures"
mkdir -p "$out"
export LEAN_PATH="$out"
writer="$(lean --print-prefix)/bin/leanexport"
foundation=()
while IFS= read -r name; do foundation+=("$name"); done < "$src/../step0/foundation.txt"
foundation+=(Eq Iff Nonempty)
for name in Fixture Other Auxiliaries; do
  (cd "$src" && lean -DwarningAsError=true -o "$out/$name.olean" "$name.lean")
done
(cd "$src/../step0" && lean -DwarningAsError=true -o "$out/MutualProbe.olean" MutualProbe.lean)
"$writer" MutualProbe -- MutualProbe.Tree > "$out/mutual.ndjson"
(cd "$src" && lean -DwarningAsError=true -o "$out/MutualTarget.olean" MutualTarget.lean)
"$writer" MutualTarget -- MutualProbe.emptyExists "${foundation[@]}" > "$out/mutual-target.ndjson"
heads=(KernelTest.first KernelTest.second KernelTest.flag KernelTest.mentionsFlag
  KernelTest.assembled KernelTest.alternate KernelTest.stableAssembly KernelTest.stableSentence)
"$writer" Fixture -- "${heads[@]}" KernelTest.naturalLiterals KernelTest.comparisons KernelTest.unicodeLiteral \
  "${foundation[@]}" > "$out/valid.ndjson"
"$writer" Other -- "${heads[@]}" "${foundation[@]}" > "$out/other.ndjson"
for module in Fixture Other; do
  "$writer" "$module" -- KernelTest.first KernelTest.localClaim "${foundation[@]}" > "$out/predicate-$module.ndjson"
  "$writer" "$module" -- KernelTest.outline "${foundation[@]}" > "$out/outline-$module.ndjson"
done
"$writer" Fixture -- KernelTest.first "${foundation[@]}" > "$out/ref-first.ndjson"
"$writer" Auxiliaries -- KernelTest.witness ProofLibrary.unused ProofLibrary.color "${foundation[@]}" > "$out/auxiliaries.ndjson"
"$writer" Auxiliaries -- KernelTest.witness ProofLibrary.unusedWrapper "${foundation[@]}" > "$out/unused-aux.ndjson"
"$writer" Auxiliaries -- KernelTest.witness KernelTest.otherWitness "${foundation[@]}" > "$out/cross-slot.ndjson"
"$writer" Auxiliaries -- KernelTest.witness Arta.unregistered "${foundation[@]}" > "$out/reserved.ndjson"
"$writer" Auxiliaries -- KernelTest.outline "${foundation[@]}" > "$out/outline-statement.ndjson"
"$writer" Fixture -- KernelTest.witness "${foundation[@]}" > "$out/slot-statement.ndjson"
"$writer" Fixture -- KernelTest.helperWitness "${foundation[@]}" > "$out/helper-statement.ndjson"
"$writer" Auxiliaries -- KernelTest.helperWitness "${foundation[@]}" > "$out/helper-proof.ndjson"
"$writer" Fixture -- KernelTest.groupWitness "${foundation[@]}" > "$out/group-statement.ndjson"
"$writer" Auxiliaries -- KernelTest.groupWitness ProofLibrary.groupRight "${foundation[@]}" > "$out/group-proof.ndjson"
"$writer" Fixture -- KernelTest.witness KernelTest.otherWitness "${foundation[@]}" > "$out/two-slots.ndjson"
for head in second flag mentionsFlag stableAssembly assembled naturalLiterals; do
  "$writer" Fixture -- "KernelTest.$head" "${foundation[@]}" > "$out/ref-$head.ndjson"
done
"$writer" Other -- KernelTest.flag "${foundation[@]}" > "$out/other-flag.ndjson"
# Put the controls first and the prerequisites of the eight certified operations in scope.
"$writer" Fixture -- KernelTest.keep KernelTest.left KernelTest.yes KernelTest.pick \
  KernelTest.noChars KernelTest.zero Nat.pred Nat.add Nat.sub Nat.mul Nat.beq Nat.ble \
  Nat.pow Nat.div Nat.mod Nat.gcd Nat.bitwise Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight \
  Char.ofNat String.ofList > "$out/operations.ndjson"
for op in land lor xor; do
  "$writer" Fixture -- KernelTest.pick Nat.ble Nat.sub Nat.mul Nat.bitwise "Nat.$op" > "$out/$op.ndjson"
done
python3 "$src/primitives.py" --fixtures "$out" --prepare
