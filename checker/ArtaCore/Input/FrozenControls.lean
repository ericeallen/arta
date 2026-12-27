import ArtaCore.Input.ParserRun
import Corpus.Axler.Counterparts

namespace ArtaCore.Input.FrozenPermissions
open Lean Meta Elab Term Command
open ArtaCore.Input.Parser

-- A consumer cannot construct, update, or install its own release authority.
#check_failure FrozenInterface.mk
#check_failure fun (_raw : Interface) => (⟨_raw, {}, #[]⟩ : FrozenInterface)
#check_failure fun (i : FrozenInterface) (_raw : Interface) => {i with permissions := _raw}
#check_failure fun (c : Context) (i : Interface) => c.withInterface i
#check_failure fun (c : FrozenContext) (_raw : Context) => {c with checked := _raw}
#check_failure WrittenGoal.mk
#check_failure fun (g : WrittenGoal) => {g with witnessName := some `x}
#check_failure fun (c : Context) (g : Expr) => c.readTakeUsing .checked g

-- These selections contain no arm proof or certificate.
run_cmd liftTermElabM do
  let i ← FrozenInterface.forTarget ``Corpus.Axler.zero_smul
  unless i.excludes ``Corpus.Axler.zero_smul && i.excludes ``_root_.zero_smul do
    throwError "the theorem or its declared counterpart is missing from the exclusion"
  unless i.contains ``Nat.rec do throwError "missing native recursor for Nat"
  i.assertSubsetOf i
  let other ← FrozenInterface.forTarget ``Corpus.Axler.norm_basic
  let mismatch ← try other.assertSubsetOf i; pure none catch e => pure (some (← e.toMessageData.toString))
  unless mismatch.any (·.contains "signature outside the frozen interface:") do
    throwError "the pre-certificate subset check did not refuse another theorem's interface"
  logInfo "PASS the subset check refused another theorem's genuine interface"
  for name in [``Nat.binaryRec, ``Corpus.Axler.InnerProductSpace.casesOn,
      ``Corpus.Axler.LinearMap.casesOn, ``MulActionWithZero.casesOn] do
    if i.contains name then throwError "invalid control: {name} already belongs to zero_smul"
    let choice : ParsedInduction := {sentence := .missing, targets := #[`n], eliminator := name, path := #[]}
    let error ← try
      discard <| i.checkInductions #[choice]
      pure none
    catch e => pure (some (← e.toMessageData.toString))
    if error.any (·.contains s!"a principle that the reviewed interface does not have (induction): `{name}`") then
      logInfo m!"PASS zero_smul refused {name} at the interface boundary"
    else
      logError m!"zero_smul: expected refusal naming {name}, got {error.getD "acceptance"}"

-- The canonical extension is available in this control, independently of the
-- release reader's build-time extraction of counterpart declarations.
run_cmd do
  let env ← getEnv
  let rows := Arta.Counterparts.extension.getState env
  let numbered := Arta.Counterparts.numbered env
  let index := include_str "../../ArtaCore/Examples/release-theorems.tsv"
  let mut checked : Nat := 0
  for line in index.splitOn "\n" do
    let [decl, _, _] := line.splitOn "\t" | continue
    let target := decl.toName
    let exclusions := forbiddenForTarget env target
    let mut expected : Signature := {target}
    if let some (book, number) := numbered.find? target then
      for row in rows do
        if row.book == book && row.number == number then
          expected := row.names.foldl (·.insert ·) expected
    unless expected.toList == exclusions.toList do throwError "counterpart mismatch for {target}"
    checked := checked + 1
  unless checked == 11 do throwError "expected eleven release entries; got {checked}"
  logInfo "PASS all eleven exclusions match the book's counterpart declarations"

end ArtaCore.Input.FrozenPermissions
