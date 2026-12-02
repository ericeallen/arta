import ArtaCore.RecordFuzzer
set_option autoImplicit false
namespace ArtaCore.RecordFuzzerTests
open Lean Meta Elab Term Command
elab "#record_fuzzer_oracle_controls" : command => liftTermElabM do
  let openLevel ← mkFreshLevelMVar
  let nativeInput := Lean.mkConst ``PUnit [openLevel]
  let nativeOutput := Lean.mkConst ``PUnit.unit [openLevel]
  let actualInput := Lean.mkConst ``PUnit [.zero]
  let inconsistentOutput := Lean.mkConst ``PUnit.unit [.succ .zero]
  let consistentOutput := Lean.mkConst ``PUnit.unit [.zero]
  let accepted ← if (← IO.getEnv "ARTA_FUZZER_ORACLE_RED") == some "1" then do
      -- Exact previous oracle: independent fresh maps for input and output.
      let inputMatches ← RecordFuzzer.matchesNativeReading nativeInput actualInput
      let outputMatches ← RecordFuzzer.matchesNativeReading nativeOutput inconsistentOutput
      pure (inputMatches && outputMatches)
    else
      RecordFuzzer.matchesNativeReadingAt nativeInput actualInput nativeOutput inconsistentOutput
  if accepted then throwError "ORACLE_FALSE_ACCEPTANCE: one native level assigned both zero and one"
  unless ← RecordFuzzer.matchesNativeReadingAt nativeInput actualInput nativeOutput consistentOutput do
    throwError "oracle rejected consistent native-open level assignment"
  if ← RecordFuzzer.matchesNativeReadingAt nativeInput actualInput nativeOutput consistentOutput
      #[(openLevel, .succ .zero)] then
    throwError "the oracle discarded a residual native universe equation"
  let otherLevel ← mkFreshLevelMVar
  unless ← RecordFuzzer.matchesNativeReadingAt nativeInput actualInput
      (Lean.mkConst ``PUnit.unit [otherLevel]) inconsistentOutput do
    throwError "oracle conflated independent native-open levels"
  logInfo "FUZZER_CONSISTENCY_PASSED: conflicting assignment refused; shared and independent levels accepted"
  let ambient ← getEnv
  let signature : Signature := ambient.constants.fold (init := {}) fun ns n _ => ns.insert n
  withLocalDeclD `A (.sort (.succ .zero)) fun carrier => do
    let ctx ← getLCtx
    let expected ← mkArrow carrier (← mkFreshTypeMVar)
    let independent ← withOptions (·.setBool `artaCore.compareNative true) <|
      NativeOracle.observe ambient signature ctx ctx {} "fun x ↦ x" (some expected)
    let some (.ok observed) := independent | throwError "isolated identity read failed"
    let closed := ctx.mkForall #[carrier] (← mkArrow carrier carrier) false
    unless !observed.input.hasFVar && (← RecordFuzzer.matchesNativeReading observed.input closed) do
      throwError "the oracle left a local type free in the identity's codomain"
  let independent ← withOptions (·.setBool `artaCore.compareNative true) <|
    NativeOracle.observe ambient signature {} {} {} "0" none
  let .some (.ok observedNumeral) := independent | throwError "isolated numeral read failed"
  let native := observedNumeral.term
  let intZero ← elabTermEnsuringType (← `(0)) (some (Lean.mkConst ``Int))
  synthesizeSyntheticMVarsNoPostponing
  let intZero ← instantiateMVars intZero
  let observed (term : Expr) (clean : term.hasMVar = false) : Reading := {
    ambient, source := "0", telescope := {}, term, independent,
    noMVars := clean, noTelescopeMVars := by native_decide, noExpectedMVars := rfl }
  if h : native.hasMVar = false then
    RecordFuzzer.verifyIndependent "native numeral" #[observed native h]
  else throwError "native numeral has a hole"
  if h : intZero.hasMVar = false then
    let mismatch ← try
      RecordFuzzer.verifyIndependent "shared faulty baseline" #[observed intZero h]
      pure false
    catch error => pure <| (← error.toMessageData.toString).contains "independent native reading differs"
    unless mismatch do throwError "the fuzzer accepted two copies of the same incorrect numeral reading"
  else throwError "integer numeral has a hole"
  logInfo "FUZZER_INDEPENDENT_PASSED: the isolated default distinguishes Nat from Int"
#record_fuzzer_oracle_controls

elab "#native_sort_controls" : command => liftTermElabM do
  -- The expected type and the open sort are separate inputs to the test oracle.
  let u ← mkFreshLevelMVar
  let v ← mkFreshLevelMVar
  if ← RecordFuzzer.matchesNativeReading (.sort u) (.sort (.succ .zero)) then
    logError "ORACLE_SORT: accepted a level for a bare Sort _"
  if ← RecordFuzzer.matchesNativeReadingAt (.sort u) (.sort .zero)
      (Lean.mkConst ``Nat.zero) (Lean.mkConst ``Nat.zero) then
    logError "ORACLE_SORT: the mutant supplied a bare level in the native input"
  let native := mkApp (Lean.mkConst ``Nonempty [u.succ]) (.sort u)
  let actual := mkApp (Lean.mkConst ``Nonempty [.succ .zero]) (.sort .zero)
  unless ← RecordFuzzer.matchesNativeReading native actual do
    logError "ORACLE_SORT: refused a sort determined by its own constant"
  if ← RecordFuzzer.matchesNativeReading (mkApp (Lean.mkConst ``Nonempty [v]) (.sort u)) actual then
    logError "ORACLE_SORT: an unrelated constant supplied the sort level"
  unless ← RecordFuzzer.matchesNativeReading (.sort u) (.sort .zero) #[] #[(u, .zero)] do
    logError "ORACLE_SORT: refused a sort determined by native synthesis"
  logInfo "ORACLE_SORT: checked bare, shared, independent and natively fixed sort levels"

#native_sort_controls

elab "#vector_coverage" : command => do
  let u := Level.param `u
  let choices := RecordFuzzer.vectors [`u] 2
  for level in [Level.succ (.succ .zero), .max u .zero, .imax .zero u] do
    unless choices.contains [u, level] && choices.contains [level, u] do
      logError m!"VECTOR_COVERAGE: missing {repr level} in one or both slots"
  unless choices.contains [.zero, u] && choices.toList.eraseDups.length == choices.size &&
      !(choices.contains [.succ (.succ (.succ .zero)), .zero]) do
    logError "VECTOR_COVERAGE: minimum, uniqueness or upper bound changed"
  logInfo m!"VECTOR_COVERAGE: checked both slots in {choices.size} distinct vectors"

#vector_coverage
end ArtaCore.RecordFuzzerTests
