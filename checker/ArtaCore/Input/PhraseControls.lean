import ArtaCore.ControlFuzzer
import ArtaCore.Input.Parser
import ArtaCore.Input.SurfaceCheck

/-! Phrase controls parse source bytes and independently check the resulting
core proof, its kernel term and its surface premises. -/
namespace ArtaCore.Input.PhraseControls
open Lean Meta Elab Term Command
open Corpus.Axler

private def refusal (fragment : String) (action : TermElabM Unit) : TermElabM Unit := do
  let error ← try
    action
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  match error with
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
  s!"Theorem phrase_control\n  Then {spelling}.\nProof\n  We have {phrase}\n    := phraseFact\n  Then {spelling}, as desired\n    := this\n"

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
