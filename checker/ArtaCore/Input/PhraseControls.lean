import ArtaCore.ControlFuzzer
import ArtaCore.Input.Parser
import ArtaCore.Input.SurfaceCheck

/-! Phrase controls parse source bytes and independently check the resulting
core proof, its kernel term and its surface premises. -/
namespace ArtaCore.Input.PhraseControls
open Lean Meta Elab Term Command
open Corpus.Axler

/-- What `action` is refused for, if it is. -/
private def refusalOf (action : TermElabM Unit) : TermElabM (Option String) := do
  try
    action
    pure none
  catch error => pure (some (← error.toMessageData.toString))

private def refusal (fragment : String) (action : TermElabM Unit) : TermElabM Unit := do
  match ← refusalOf action with
  | none => throwError "phrase control unexpectedly accepted: {fragment}"
  | some message =>
    unless (message.splitOn fragment).length > 1 do
      throwError "phrase control expected {fragment}, got {message}"

private def formula (source : String) : TermElabM Expr := do
  let stx ← match Lean.Parser.runParserCategory (← getEnv) `term source with
    | .ok stx => pure stx
    | .error message => throwError "{message}"
  instantiateMVars (← elabTermAndSynthesize stx (some (.sort .zero)))

private def source (phrase spelling : String) : String :=
  s!"Theorem phrase_control\n  Then {spelling}\nProof\n  We have {phrase}\n    := phraseFact\n  Then {spelling}, as desired\n    := this\n"

private def check (interface : Interface) (text : String) (goal : Expr) : TermElabM Unit := do
  let parsed ← Parser.parseProof text (some (interface, goal))
  let initial ← getLCtx
  let context : Context := {
    interface, signature := interface.signature, telescope := initial,
    leaves := #[], recordDerivation := true }
  let (checked, measurements) ← (checkProducedControlProof context parsed.proof goal).run {
    environments := #[(interface.signature, interface.ambient)] }
  let _ ← (typed interface.ambient interface.signature initial checked.term goal).run {
    environments := #[(interface.signature, interface.ambient)] }
  Parser.validateControlSurface interface initial parsed measurements.judgments
  unless measurements.kernelCalls > 0 && !measurements.judgments.isEmpty do
    throwError "phrase control omitted core/kernel checks or derivation records"

-- A declaration after importing Grammar must not enlarge its frozen permissions.
private def latePredicate (n : Nat) : Prop := n = n
attribute [phrase "n is a late predicate"] latePredicate

-- These aliases reuse imported predicates and their existing named holes.
-- A kind-only permission table cannot distinguish them from imported words.
attribute [phrase "v is newly independent"] LinIndep
attribute [phrase "v is a freshly named basis of U"] IsBasis

elab "#phrase_controls" : command => liftTermElabM do
  let env ← getEnv
  let info ← getConstInfo ``orthonormal_length_dim
  let roots := constants info.type ++ NameSet.ofList [``LinIndep, ``IsBasis, ``Not,
    ``Rule.note, ``latePredicate, ``Nat, ``OfNat.ofNat, ``instOfNatNat]
  let signature ← match closure env roots with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient := env, signature, base := signature, results := signature,
    rawKinds := pilotRawKinds }
  unless pilotPhraseKinds.contains ``LinIndep && pilotPhraseKinds.contains ``IsBasis do
    throwError "phrase grammar omitted imported predicate declarations"
  if pilotPhraseKinds.contains ``latePredicate then
    throwError "author declaration enlarged the imported grammar"
  forallTelescope info.type fun _ _ => do
    let initial ← getLCtx
    withLCtx initial #[] <| withNewLocalInstances
        (initial.foldl (init := #[]) fun values decl => values.push decl.toExpr) 0 do
      for (phrase, spelling, mutation) in #[
          ("e is linearly independent", "LinIndep e", "e is not linearly independent"),
          ("e is not linearly independent", "¬ LinIndep e", "e is linearly independent"),
          ("e is a basis of V", "IsBasis e V", "e is not a basis of V")] do
        let goal ← formula spelling
        withLocalDeclD `phraseFact goal fun _ => do
          -- This is the old raw check's failure, before phrase permissions.
          refusal "raw: syntax kind not declared: Arta.Phrases.phrase" <|
            check { interface with rawKinds := pilotRawKinds \ pilotPhraseKinds }
              (source phrase spelling) goal
          check interface (source phrase spelling) goal
          logInfo m!"PHRASE_ACCEPTED: parsed bytes, core, kernel, surface: {phrase}"
          refusal "read at [0], `phraseFact`: Type mismatch" <| check interface (source mutation spelling) goal
          logInfo m!"PHRASE_MUTATION_REFUSED: {mutation}"
      -- A split on a notion names both cases, `is` and `is not`. Each heading states one of them,
      -- as the sentence spells it or another way, and in either order.
      let excluded := "LinIndep e ∨ ¬ LinIndep e"
      let arm := fun (heading side : String) =>
        s!"  Case {heading}\n    Then {excluded}, as desired\n      := Or.{side} this\n"
      let split := fun (cases arms : String) =>
        s!"Theorem phrase_split\n  Then {excluded}\nProof\n  We consider the cases {cases}\n{arms}"
      let notion := "e is linearly independent"
      let isNot := "e is not linearly independent"
      let denied := s!"¬ ({notion})"
      let splitting ← match closure env (roots ++ NameSet.ofList [``Or.elim, ``Classical.em]) with
        | .ok signature => pure { interface with
            signature, base := signature, results := signature
            eliminators := #[{
              name := ``Or.elim, cases := #[(`inl, 1), (`inr, 1)]
              positions := #[0, 1, 2, 5, 3, 4] }] }
        | .error message => throwError "{message}"
      let goal ← formula excluded
      for cases in [s!"{notion} and {isNot}", s!"{notion} and {denied}",
          s!"{notion} and {isNot}\n    := Classical.em (LinIndep e)"] do
        for heading in [isNot, denied] do
          check splitting (split cases (arm notion "inl" ++ arm heading "inr")) goal
          check splitting (split cases (arm heading "inr" ++ arm notion "inl")) goal
          logInfo m!"PHRASE_SPLIT_ACCEPTED: the cases {cases}, headed {heading}, in either order"
      let pair := s!"{notion} and {isNot}"
      let other := "e is a basis of V"
      refusal "missing justification" <|
        check splitting (split s!"{notion} and {other}" (arm notion "inl" ++ arm other "inr")) goal
      logInfo "PHRASE_SPLIT_REFUSED: a notion and another notion"
      let differs := "case heading differs from the listed proposition"
      for (stray, said, arms) in [
          ("e is not a basis of V", differs, arm notion "inl" ++ arm "e is not a basis of V" "inr"),
          (other, differs, arm other "inl" ++ arm isNot "inr"),
          -- One case under both spellings leaves the other out.
          (isNot, "repeated case heading", arm denied "inr" ++ arm isNot "inr")] do
        refusal s!"{said}: `{stray}`" <|
          check splitting (split pair arms) goal
        logInfo m!"PHRASE_SPLIT_REFUSED: a heading that states neither case left, {stray}"
      -- What the refusal of `the cases of` a notion says to write is read under the headings there were.
      for heading in [isNot, denied] do
        let arms := arm notion "inl" ++ arm heading "inr"
        let some message ← refusalOf (check splitting (split s!"of {notion}" arms) goal)
          | throwError "phrase control unexpectedly accepted `the cases of` a notion"
        let some written := (message.splitOn "Write We consider the cases ")[1]?
          | throwError "phrase control: the refusal says nothing to write: {message}"
        check splitting (split (written.dropEnd 1).toString arms) goal
        logInfo m!"PHRASE_SPLIT_ACCEPTED: what a refusal says to write, headed {heading}"
      let goal ← formula "LinIndep e"
      withLocalDeclD `phraseFact goal fun _ => do
        let reduced := signature.erase ``LinIndep
        refusal "raw: identifier outside current signature: LinIndep" <| check
          { interface with signature := reduced, base := reduced, results := reduced }
          (source "e is linearly independent" "LinIndep e") goal
      logInfo "PHRASE_SIGNATURE_REFUSED: permitted syntax cannot import a predicate"
      for (lateSpelling, spelling) in #[
          ("e is newly independent", "LinIndep e"),
          ("e is a freshly named basis of V", "IsBasis e V")] do
        let goal ← formula spelling
        withLocalDeclD `phraseFact goal fun _ => do
          refusal "frozen reading" <| check interface (source lateSpelling spelling) goal
          logInfo m!"PHRASE_ALIAS_REFUSED: imported predicate cannot grant late words: {lateSpelling}"
  let goal ← formula "latePredicate 0"
  withLocalDeclD `phraseFact goal fun _ =>
    refusal "frozen reading" <| check interface
      (source "(0 : Nat) is a late predicate" "latePredicate 0") goal
  logInfo "PHRASE_EXTENSION_REFUSED: author phrase does not extend frozen grammar"

#phrase_controls
end ArtaCore.Input.PhraseControls
