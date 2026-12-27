import ArtaCore.ControlFuzzer
import ArtaCore.Input.Parser
import ArtaCore.Input.Compare
import ArtaCore.Input.SurfaceCheck

/-! Regression controls demonstrate what the raw core accepts before applying
the added surface premises. No producer, model, or tactic search is involved. -/
namespace ArtaCore.Input
open Lean Meta Elab Term Command

private def requireDifference (left right : Proof) (fragment : String) : TermElabM Unit := do
  let differences := structuralDifferences left right
  unless differences.any (fun entry => (entry.splitOn fragment).length > 1) do
    throwError "comparison control: missing path {fragment}: {differences}"

private def requireRefusal (fragment : String) (action : TermElabM Unit) : TermElabM Unit := do
  let error ← try
    action
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  match error with
  | none => throwError "surface control unexpectedly accepted: {fragment}"
  | some message =>
    unless (message.splitOn fragment).length > 1 do
      throwError "surface control expected {fragment}, got {message}"

run_cmd liftTermElabM do
  let source := "Theorem grouped\n  Then (0 : ℕ) = 0\nProof\n" ++
    "  Choose x, y ∈ ℕ such that x = y := ⟨0, 0, rfl⟩\n  Then (0 : ℕ) = 0, as desired := rfl\n"
  requireRefusal "outside the indexed grammar: multiple witnesses in one Choose (choice)" do
    discard <| Parser.parseProof source

run_cmd liftTermElabM do
  let header := "Theorem form\n  Then (0 : ℕ) = 0\nProof\n"
  let cases (arm : String) :=
    "  We consider the cases (0 : ℕ) = 0 and (0 : ℕ) ≠ 0 := Classical.em _\n" ++
    s!"  Case {arm}\n    Then 0 = 0 := rfl\n  Case (0 : ℕ) ≠ 0\n    Then 0 = 0 := rfl\n"
  for (row, form, body) in [
      ("witnesses", "a claim that supplies a witness with taking",
        "  Then ∃ x : ℕ, x = 0, taking x = 0 := ⟨0, rfl⟩\n"),
      ("chains", "naming an intermediate link of a chain",
        "  We have 0 = 0\n              := rfl\n            = 0, and call this h := rfl\n            = 0 := rfl\n"),
      ("consequences", "an inline consequence of a claim",
        "  We have 0 = 0 := rfl\n    which implies that 0 = 0 := rfl\n"),
      ("reasons", "a sentence introduced by Because or Since",
        "  Because 0 = 0, we have 0 = 0, as desired := rfl\n"),
      ("case arms", "a labeled Case in a split on propositions", cases "(a) (0 : ℕ) = 0"),
      ("case arms", "additional patterns in a case arm", cases "(0 : ℕ) = 0, (0 : ℕ) = 0"),
      ("case arms", "a naming clause on a case arm", cases "(0 : ℕ) = 0, and call this hp"),
      ("case arms", "where premises on a case arm", cases "(0 : ℕ) = 0, where (0 : ℕ) = 0"),
      ("labeled parts", "an inline ending proving that one labeled part implies another",
        "  Then 0 = 0, proving that (a) implies (b) := rfl\n"),
      ("operations", "an operation other than adding a term to both sides",
        "  Multiplying both sides of the equation above by 1, we get 0 = 0 := rfl\n"),
      ("pointwise choice", "a pointwise choice with an explicit prefix domain",
        "  For each k : ℕ, choose f k : ℕ such that f k = f k using h := h\n  Then 0 = 0 := rfl\n")] do
    requireRefusal s!"outside the indexed grammar: {form} ({row})" do
      discard <| Parser.parseProof (header ++ body)
  logInfo "PROTOTYPE_FORMS: boundary clauses refused"

/-! The summary of the indexed grammar says that a manuscript can have each kind of sentence in
`Parser.indexedSentences`. So the reader must have a reading for each: here is a sentence of every
kind, which it reads, or refuses for a reason other than its kind. -/
run_cmd liftTermElabM do
  let done := "  Then (0 : ℕ) = 0 := rfl\n"
  let cases (opening : String) := opening ++
    "  Case (0 : ℕ) = 0\n    Then 0 = 0 := rfl\n  Case (0 : ℕ) ≠ 0\n    Then 0 = 0 := rfl\n"
  let induction (opening : String) := opening ++
    "  Case 0\n    Then 0 = 0 := rfl\n  Case m + 1\n    Then m + 1 = m + 1 := rfl\n"
  let mut known : NameSet := {}
  for body in [
      "  Remark: (0 : ℕ) = 0 := rfl\n" ++ done,
      "  Remark: we have (0 : ℕ) = 0 := rfl\n" ++ done,
      "  Let x ∈ ℕ\n  Define y = x\n  Suppose x = y\n" ++ done,
      "  Suppose for a contradiction that (0 : ℕ) = 1\n  This is a contradiction\n",
      "  Suppose (0 : ℕ) = 1, and call this h\n  We have 0 = 0 := rfl\n  This contradicts h\n",
      "  First suppose (0 : ℕ) = 0\n    Then 0 = 0 := rfl\n  Conversely, suppose 0 = 0\n    Then 0 = 0 := rfl\n",
      "  We claim that (0 : ℕ) = 0\n    Then (0 : ℕ) = 0 := rfl\n" ++ done,
      "  Choose x such that x = (0 : ℕ) := ⟨0, rfl⟩\n" ++ done,
      "  There exists x such that x = (0 : ℕ) := ⟨0, rfl⟩\n" ++ done,
      "  For each k, choose f k : ℕ such that f k = k using h := h\n" ++ done,
      "  Take 0\n" ++ done,
      "  It suffices to show (0 : ℕ) = 0 := fun h ↦ h\n" ++ done,
      "  We have (0 : ℕ) = 0 := rfl\n" ++
        "  Adding 1 to both sides of the equation above, we get 0 + 1 = 0 + 1 := rfl\n",
      cases "  We consider the cases (0 : ℕ) = 0 and (0 : ℕ) ≠ 0 := Classical.em _\n",
      induction "  We use induction on n\n",
      "  We use strong induction on n\n" ++ done,
      induction "  We use induction on the size of n\n",
      "  The desired result follows from h\n",
      done ++ "  This completes the proof\n"] do
    let source := "Theorem form\n  Then (0 : ℕ) = 0\nProof\n" ++ body
    let stx ← ofExcept <| Lean.Parser.runParserCategory (← getEnv) `command source
    known := Parser.indexedSentences.foldl (init := known) fun known kind =>
      if (stx.find? (·.isOfKind kind)).isSome then known.insert kind else known
    let refused ← try
      discard <| Parser.parseProof source
      pure ""
    catch error => error.toMessageData.toString
    if (refused.splitOn "outside the indexed grammar: a sentence of the form").length > 1 then
      throwError "the reader has no reading for a sentence of{indentD body}\n{refused}"
  -- The manuscripts' own induction production, imported here, comes before the book reader's.
  let missing := (Parser.indexedSentences.erase ``Arta.inductionProduction).filter (!known.contains ·)
  unless missing.isEmpty do throwError "no control has a sentence of the kinds {missing}"
  requireRefusal "outside the indexed grammar: a sentence of the form `If p, then q` (sentences)" do
    discard <| Parser.parseProof
      "Theorem form\n  Then (0 : ℕ) = 0\nProof\n  If (0 : ℕ) = 0, then 0 = 0 := fun _ ↦ rfl\n"
  logInfo "SENTENCE_FORMS: a reading for each kind of sentence in the summary"

elab "#parser_controls" : command => liftTermElabM do
  let base : Proof := .show {} "P" (.term "hp")
  unless (structuralDifferences base base).isEmpty do
    throwError "comparison control: self-comparison differs"
  requireDifference base (.show {} " P " (.term "hp")) "$[\"formula\"][\"source\"]"
  requireDifference base (.show { hence := true } "P" (.term "hp"))
    "$[\"reason\"][\"hence\"]"
  requireDifference (.let `x "Nat" base) (.let `y "Nat" base)
    "$[\"name\"][\"value\"]"
  logInfo "STRUCTURAL_CONTROLS: self, literal whitespace, binder name, Hence passed"

  let body := "\n  Then (0 : Nat) = 0\nProof\n  Then (0 : Nat) = 0 := rfl\n"
  discard <| Parser.parseProof ("Theorem ordinary" ++ body)
  for (heading, form) in [
      ("private Theorem concealed", "a theorem heading with declaration modifiers"),
      ("Theorem ranked.{u}", "explicit universe binders on a theorem heading")] do
    requireRefusal ("outside the indexed grammar: " ++ form ++ " (theorem headings)") do
      discard <| Parser.parseProof (heading ++ body)

  let heading := "Theorem parser_optional_slot\n  Then 0 = 0\nProof\n"
  for (suffix, message) in [
      (", since 0 = 0", "outside the indexed grammar: a claim link with a since clause (reasons)"),
      (" for every c : ℕ", "outside the indexed grammar: a claim link with a range (ranges)")] do
    for body in ["  We have 0 = 0", "  We have 0 = 0\n             := rfl\n            = 0"] do
      requireRefusal message do
        let _ ← Parser.parseProof (heading ++ body ++ suffix ++ "\n              := rfl\n")
        pure ()
  logInfo "SOURCE_CONTROL_REJECTED: range and since clauses on the first and later links"

  let statement := "Theorem multipart\n  the following hold:\n    (a) (0 : ℕ) = 0;\n    (b) (1 : ℕ) = 1\n"
  let parts := statement ++ "Proof of (a)\n  Then 0 = 0 := rfl\nProof of (b)\n  Then 1 = 1"
  requireRefusal "outside the indexed grammar: the claim ending `completing the proof` in a proof of labeled parts (proof endings)" do
    discard <| Parser.parseProof (parts ++ ", completing the proof := rfl\n")
  requireRefusal "outside the indexed grammar: the sentence `This completes the proof` in a proof of labeled parts (proof endings)" do
    discard <| Parser.parseProof (parts ++ " := rfl\n  This completes the proof\n")

  let inductionSupposition (clause : String) :=
    "Theorem clause\n  Let n ∈ ℕ\n  Then n = n → n = n\nProof\n  Suppose n = n" ++
    clause ++ "\n  Then n = n, as desired := this\n"
  discard <| Parser.parseProof (inductionSupposition "")
  for values in ["all smaller values of n", "n - 1"] do
    requireRefusal ("outside the indexed grammar: a supposition that cites the strong " ++
        "induction hypothesis for smaller values (induction)") do
      discard <| Parser.parseProof (inductionSupposition (", and the desired result holds for " ++ values))

  -- Sentence reasons belong to the enclosing O-Block; `using` stays on
  -- its own link. Check terminal chains and chains with a continuation.
  let chainSource := "Theorem parser_chain\n  Then 0 = 0\nProof\n  By Eq.symm, 0 = 0 using Eq.refl\n                 := Eq.refl 0\n                = 0 using Eq.trans\n                 := Eq.refl 0\n"
  for terminal in [true, false] do
    let source := chainSource ++ if terminal then "" else "  Then 0 = 0 := this\n"
    let parsed ← Parser.parseProof source
    let (outer, body) ← match parsed.proof.tree with
      | .show r (.bareEnding _ (.chainFormula _)) (.block body) => pure (r, body)
      | .have false r _ (.chainFormula _) (.block body) _ => pure (r, body)
      | _ => throwError "chain control: sentence reason has no enclosing O-Block"
    unless (match outer.results with | .only #[n] => n == ``Eq.symm | _ => false) do
      throwError "chain control: leading citation missing from O-Block"
    match body with
    | .have false first _ _ _ (.have false second _ _ _ _) =>
      unless (match first.results with | .only #[n] => n == ``Eq.refl | _ => false) &&
          (match second.results with | .only #[n] => n == ``Eq.trans | _ => false) do
        throwError "chain control: link citations changed or inherited sentence reasons"
    | _ => throwError "chain control: expected two link claims"
  logInfo "CHAIN_SCOPE_CONTROLS: terminal and continuing O-Blocks; link citations preserved"

  let ambient ← getEnv
  let signature ← match closure ambient (NameSet.ofList [``ArtaCore.Rule.note]) with
    | .ok signature => pure signature
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := rootRawKinds }
  withLocalDeclD `P (.sort .zero) fun p =>
    withLocalDeclD `Q (.sort .zero) fun q =>
      withLocalDeclD `R (.sort .zero) fun r =>
        withLocalDeclD `hp p fun _ =>
          withLocalDeclD `f (.forallE `h p q .default) fun _ =>
            withLocalDeclD `hr r fun _ => do
              let initial ← getLCtx
              let context : Context := {
                interface, signature, telescope := initial, leaves := #[],
                recordDerivation := true }
              let decorative : Proof :=
                .have false {} `h1 "P" (.term "hp") <|
                  .have true {} `h2 "Q" (.term "f h1") <|
                    .show {} "R" (.term "hr")
              -- Before the fix: h1 occurs in the unused remark's justification.
              let (_, measurements) ← (checkProducedControlProof context decorative r).run {}
              logInfo "RAW_CORE_ACCEPTED: dependency through unused remark"
              requireRefusal "h1 unused after normalization" <|
                validateSurface initial decorative measurements.judgments
              logInfo "SURFACE_REJECTED: dependency through unused remark"

              let unusedCitation : Proof :=
                .show { facts := .only #[.label `hp] } "R"
                  (.term "ArtaCore.Rule.note hp (fun _ => hr)")
              let (_, measurements) ← (checkProducedControlProof context unusedCitation r).run {}
              logInfo "RAW_CORE_ACCEPTED: citation in unused note"
              requireRefusal "cited fact hp absent after normalization" <|
                validateSurface initial unusedCitation measurements.judgments
              logInfo "SURFACE_REJECTED: citation in unused note"

              let headingHence : Proof := .show { hence := true } "P" (.term "hp")
              -- R2 counts the heading's hypotheses as facts of the argument.
              let (_, measurements) ← (checkProducedControlProof context headingHence p).run {}
              logInfo "RAW_CORE_ACCEPTED: Hence using only heading fact"
              validateSurface initial headingHence measurements.judgments
              logInfo "SURFACE_ACCEPTED: Hence using heading fact"

              let direct : Proof :=
                .have false {} `h1 "P" (.term "hp") <|
                  .show { hence := true } "P" (.term "h1")
              let (_, measurements) ← (checkProducedControlProof context direct p).run {}
              validateSurface initial direct measurements.judgments
              logInfo "SURFACE_ACCEPTED: normalized direct claim use and argument fact"

#parser_controls
end ArtaCore.Input
