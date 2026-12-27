import ArtaCore.Input.ParserRun

/-! Check the published spellings and their expansions against the same theorem.
The twins must assemble the same closed proof. -/
namespace ArtaCore.Input.PrintedFormsControls
open Lean Meta Elab Term Command

private def fixture : TermElabM Interface := do
  let roots := NameSet.ofList [``Nat, ``OfNat.ofNat, ``instOfNatNat, ``Eq.refl, ``rfl,
    ``And, ``And.intro, ``And.left, ``And.right, ``Iff, ``Iff.intro, ``Exists, ``Exists.intro, ``Exists.elim, ``ExistsUnique, ``id, ``Or.elim, ``Classical.em, ``Not, ``Ne,
    ``Set, ``Set.univ, ``Set.instMembership, ``Membership.mem, ``Subtype,
    ``congrArg, ``Eq.trans, ``Trans.trans, ``instTransEq, ``instTransEq_1, ``False.elim, ``False, ``True, ``True.intro, ``Nat.add, ``instAddNat, ``HAdd.hAdd, ``instHAdd, ``PUnit, ``PUnit.unit]
  let i ← interfaceFromRoots (← getEnv) roots #[{name := `trans, theory := #[``Eq.trans]}] #[]
  return {i with rawKinds := i.rawKinds.insert `«term_∈_» |>.insert `Lean.«term∀__,_» |>.insert `Lean.«binderPred∈_»}

private def checked (i : Interface) (goalText body : String) (declared : String := goalText) : TermElabM Expr := do
  let source := s!"Theorem spelling\n  Then {goalText}\nProof\n{body}\n"
  let ctx := {Parser.readingContext i {} with recordDerivation := true}
  let goal ← ctx.readWritten (.text declared) (some (.sort .zero)) |>.run' {}
  let parsed ← Parser.parseProof source (some (i, goal))
  let (value, produced) ← (checkProof {ctx with producer := some (produceGeneral i.ambient)}
    parsed.proof goal).run {}
  let leaves := produced.generatedLeaves.map fun (path, term) => ({path, term} : Leaf)
  let frozen ← ({ctx with leaves}.withUniverseRecords produced).run' {}
  let (_, replayed) ← (checkArtifact frozen parsed.proof goal goal value.term).run {}
  let exported ← Parser.checkedParsedProof i {} parsed replayed.judgments
  discard <| (checkArtifact frozen exported goal goal value.term).run' {}
  return value.term

private def twins (i : Interface) (name goal short long : String) : TermElabM Unit := do
  let expanded ← checked i goal long
  let abbreviated ← checked i goal short
  unless abbreviated.equal expanded do throwError "{name}: the two spellings assembled different terms"
  logInfo m!"PASS {name}: both proofs replay the same term"

private def refuses (i : Interface) (name goal body fragment : String) (declared : String := goal) : TermElabM Unit := do
  let error ← try discard <| checked i goal body declared; pure none catch e => pure (some (← e.toMessageData.toString))
  let some message := error | throwError "{name}: unexpectedly accepted"
  unless message.contains fragment do throwError "{name}: expected {fragment}, got {message}"
  logInfo m!"PASS {name}: refused ({fragment})"

run_cmd liftTermElabM do
  let i ← fixture
  let finish := "\n  Then x = x ∧ y = y, as desired := And.intro rfl rfl"
  for domain in ["∈ ℕ", ": ℕ"] do
    twins i s!"Let {domain}" "∀ x y : ℕ, x = x ∧ y = y" ("  Let x, y " ++ domain ++ finish)
      ("  Let x " ++ domain ++ "\n  Let y " ++ domain ++ finish)
  let set := "(Set.univ : Set ℕ)"
  twins i "Let over a set" s!"∀ x ∈ {set}, ∀ y ∈ {set}, x = x ∧ y = y"
    (s!"  Let x, y ∈ {set}" ++ finish) (s!"  Let x ∈ {set}\n  Let y ∈ {set}" ++ finish)

run_cmd liftTermElabM do
  let i ← fixture
  let p := "(0 : ℕ) = 0"
  let q := "(1 : ℕ) = 1"
  let finish := s!"\n  By hp and hq, {p} ∧ {q}, as desired := And.intro hp hq"
  twins i "several suppositions" s!"{p} → {q} → {p} ∧ {q}"
    (s!"  Suppose {p}, and call this hp and {q}, and call this hq" ++ finish)
    (s!"  Suppose {p}, and call this hp\n  Suppose {q}, and call this hq" ++ finish)
  discard <| checked i s!"({p} ∧ {q}) → {p}" (s!"  Suppose {p} ∧ {q}\n  Then {p}, as desired := And.left this")

run_cmd liftTermElabM do
  let i ← fixture
  refuses i "duplicate Let" "∀ x y : ℕ, x = y" "  Let x, x ∈ ℕ\n  Then x = x := rfl" "earlier binder"

-- `Let B be such that φ`, with `be` and without it, is `Let B`, then `Suppose φ`.
run_cmd liftTermElabM do
  let i ← fixture
  let zero := "∀ x : ℕ, x = 0 → x = 0"
  let finish := "\n  Then x = 0, as desired := this"
  for be in ["be ", ""] do
    twins i s!"a condition, `{be}such that`" zero (s!"  Let x ∈ ℕ {be}such that x = 0" ++ finish)
      ("  Let x ∈ ℕ\n  Suppose x = 0" ++ finish)
  let equal := "\n  Then x = y, as desired := this"
  twins i "a condition on two variables" "∀ x y : ℕ, x = y → x = y"
    ("  Let x, y ∈ ℕ be such that x = y" ++ equal) ("  Let x, y ∈ ℕ\n  Suppose x = y" ++ equal)
  refuses i "a condition that the goal does not suppose" zero ("  Let x ∈ ℕ be such that x = 1" ++ finish)
    "the goal's next premise is `x = 0`, not `x = 1`"
  refuses i "a condition that the goal supposes after another" "∀ x : ℕ, x ≠ 5 → x = 0 → x = 0"
    ("  Let x ∈ ℕ be such that x = 0" ++ finish) "the goal's next premise is `x ≠ 5`, not `x = 0`"
  -- `Suppose x ≠ 0` would begin a proof of `x = 0` by contradiction.
  refuses i "a condition is no supposition for a contradiction" "∀ x : ℕ, x = 0"
    "  Let x ∈ ℕ be such that x ≠ 0\n  Then False := False.elim this" "the goal has no premise `x ≠ 0`"

run_cmd liftTermElabM do
  let i ← fixture
  let goal := "(0 : ℕ) = 0"
  let start := "  We have (0 : ℕ) = 0 := rfl\n  "
  let step := goal ++ ", as desired := this"
  for (kind, words) in Arta.claimWords do
    if kind == .consequence then
      for word in words do
        try
          twins i word goal (start ++ word ++ " " ++ step) (start ++ "Hence " ++ step)
          refuses i word goal ("  " ++ word ++ " " ++ goal ++ ", as desired := rfl") "hence has no fact occurrence"
        catch e => logError e.toMessageData

run_cmd liftTermElabM do
  let i ← fixture
  let goal := "(0 : ℕ) = 0"
  let finish := "\n  Then (0 : ℕ) = 0, as desired := rfl"
  discard <| checked i goal ("  Remark: We have (1 : ℕ) = 1 := rfl" ++ finish)
  refuses i "ordinary unused claim" goal ("  We have (1 : ℕ) = 1 := rfl" ++ finish) "unused"
  refuses i "unproved aside" goal ("  Remark: We have (1 : ℕ) = 0 := rfl" ++ finish) "mismatch"
  logInfo "PASS explicit aside"

run_cmd liftTermElabM do
  let i ← fixture
  let finish := "\n  Then (0 : ℕ) = 0, as desired := rfl"
  twins i "Table 1 bare remark" "(0 : ℕ) = 0"
    ("  Remark: (1 : ℕ) = 1 := rfl" ++ finish)
    ("  Remark: We have (1 : ℕ) = 1 := rfl" ++ finish)

run_cmd liftTermElabM do
  let i ← fixture
  let goal := "(0 : ℕ) = 0"
  let finish := "\n  Then (0 : ℕ) = 0, as desired := rfl"
  for (sentence, proof) in [("Choose z : ℕ such that z = 0", "⟨0, rfl⟩"),
      ("there is z ∈ ℕ such that z = 0", "⟨0, rfl⟩"), ("If (1 : ℕ) = 0, then (2 : ℕ) = 2", "rfl")] do
    refuses i sentence goal ("  Remark: " ++ sentence ++ " := " ++ proof ++ finish)
      "outside the indexed grammar: a non-claim Remark (remarks)"

run_cmd liftTermElabM do
  let i ← fixture
  refuses i "justified Take" "∃ z : ℕ, z = 0"
    "  Take 0 := rfl\n  Then (0 : ℕ) = 0 := rfl"
    "outside the indexed grammar: Take with a justification (witness justifications)"

private def uniqueWitness (take : String) : String :=
  "  It suffices to show ∃! z : ℕ, z = 0 := fun h ↦ Exists.elim h (fun z hz ↦ Exists.intro z (And.left hz))\n  " ++
  take ++ "\n  Then (0 : ℕ) = 0 ∧ ∀ y : ℕ, y = 0 → y = 0, as desired := And.intro rfl (fun _y h ↦ h)"

run_cmd liftTermElabM do
  let i ← fixture
  for (heading, opener, witness, conclusion) in [
      ("∀ n : ℕ, ∃ fresh : ℕ, fresh = n", "Let n : ℕ", "n", "n = n"),
      ("(0 : ℕ) = 0 → ∃ fresh : ℕ, fresh = 0", "Suppose (0 : ℕ) = 0", "0", "(0 : ℕ) = 0"),
      ("∃ n : ℕ, ∃ fresh : ℕ, fresh = n", "Take n = 0", "0", "(0 : ℕ) = 0")] do
    let declared := heading.replace "fresh" "old"
    let body := fun spelling => s!"  {opener}\n  Take {spelling}\n  Then {conclusion} := rfl"
    refuses i s!"imported witness name after {opener}" heading (body ("old = " ++ witness))
      "Take names old, but the existential binder is fresh" declared
    let named ← checked i heading (body ("fresh = " ++ witness)) declared
    let anonymous ← checked i heading (body witness) declared
    let original ← checked i declared (body witness)
    unless named.equal original && anonymous.equal original do
      throwError "the heading's binder name changed the kernel term after {opener}"
    logInfo m!"PASS heading witness after {opener} produces the same kernel term with either spelling"

run_cmd liftTermElabM do
  let i ← fixture
  withLocalDeclD `limit (mkConst ``Nat) fun limit => do
    let c := Parser.readingContext i (← getLCtx)
    let goal ← (c.readWritten (.text "∃ old : ℕ, old = limit") (some (.sort .zero))).run' {}
    let source := "Theorem bound\n  Then ∃ fresh : ℕ, fresh = limit\nProof\n" ++
      "  Take fresh = limit\n  Then limit = limit := rfl\n"
    let standing := ({} : FVarIdSet).insert limit.fvarId!
    let manuscript ← Parser.parseManuscript i source goal {standing}
    let standalone ← Parser.parseProof source (some (i, goal))
    unless manuscript.proof.headingBinders == some #[`fresh] &&
        standalone.proof.headingBinders == manuscript.proof.headingBinders do
      throwError "a reader lost the written binder in a heading with a section variable"
    logInfo "PASS a named witness can use a standing variable in both readers"

run_cmd liftTermElabM do
  let i ← fixture
  refuses i "unique witness with the unfolded name" "∃ z : ℕ, z = 0"
    (uniqueWitness "Take x = 0") "Take names x, but the existential binder is z"

run_cmd liftTermElabM do
  let i ← fixture
  twins i "unique witness with its written name" "∃ z : ℕ, z = 0"
    (uniqueWitness "Take z = 0") (uniqueWitness "Take 0")

run_cmd liftTermElabM do
  let i ← fixture
  let goal := "id (∃ z : ℕ, z = 0)"
  let finish := "\n  Then (0 : ℕ) = 0 := rfl"
  discard <| checked i goal ("  Take 0" ++ finish)
  refuses i "hidden existential binder" goal ("  Take z = 0" ++ finish) "write `Take a`"
  let unnamed := "∃ _ : ℕ, (0 : ℕ) = 0"
  discard <| checked i unnamed ("  Take 0" ++ finish)
  refuses i "anonymous existential binder" unnamed ("  Take x = 0" ++ finish) "write `Take a`"

/-- Its second parameter can be supplied by name or by field notation. -/
def _root_.Nat.artaWitnessRelation (first : Bool) (_n : Nat) : Prop := first = true

/-- Filling the trailing default eta-expands the partial application to its seed. -/
private def withDefault (_seed : Nat) (first : Bool) (_unit : Unit := ()) : Prop := first = true

run_cmd liftTermElabM do
  let base ← fixture
  let i ← interfaceFromRoots (← getEnv) (base.signature ++ NameSet.ofList [
    ``Nat.artaWitnessRelation, ``withDefault, ``Bool.true, ``Unit.unit]) #[] #[]
  let i := {i with rawKinds := i.rawKinds.insert ``Lean.Parser.Term.proj}
  let relation := "Nat.artaWitnessRelation fresh 3"
  for (label, formula, property) in [
      ("named argument", "Exists (Nat.artaWitnessRelation (_n := 3))", relation),
      ("field notation", "Exists (3 : ℕ).artaWitnessRelation", relation),
      ("partial application", "Exists (withDefault 3)", "withDefault 3 fresh")] do
    let declared := "∃ fresh : Bool, " ++ property
    let finish := "\n  Then " ++ property.replace "fresh" "true" ++ " := rfl"
    for localGoal in [false, true] do
      let (heading, start) := if localGoal then
        (declared, s!"  It suffices to show {formula} := id\n") else (formula, "")
      let position := if localGoal then "local goal" else "heading"
      let proof := fun witness => start ++ "  Take " ++ witness ++ finish
      discard <| checked i heading (proof "true") declared
      refuses i s!"{label} in the {position}" heading (proof "first = true") "write `Take a`" declared
  let declared := "∃ fresh : Bool, " ++ relation
  let finish := "\n  Then Nat.artaWitnessRelation true 3 := rfl"
  for formula in [declared, "Exists (fun fresh : Bool ↦ Nat.artaWitnessRelation fresh 3)"] do
    twins i "written predicate in a heading" formula ("  Take fresh = true" ++ finish) ("  Take true" ++ finish)
    let start := s!"  It suffices to show {formula} := id\n  Take "
    twins i "written predicate in a local formula" declared
      (start ++ "fresh = true" ++ finish) (start ++ "true" ++ finish)

run_cmd liftTermElabM do
  let base ← fixture
  let i ← interfaceFromRoots (← getEnv) (base.signature.insert ``Nat.artaWitnessRelation) #[] #[]
  let i := {i with rawKinds := i.rawKinds.insert ``Lean.Parser.Term.prop}
  let written := "∃ first : Bool, Nat.artaWitnessRelation first 3"
  let created := "Exists (Nat.artaWitnessRelation (_n := 3))"
  let finish := "Then Nat.artaWitnessRelation true 3 := rfl"
  for (label, goal, opener, indent, after) in [
      ("a claim", written, "  We claim " ++ created, "    ", "\n  The desired result follows := this"),
      ("a preceding Take", "∃ P : Prop, P", "  Take P = (" ++ created ++ ")", "  ", "")] do
    let body := fun start witness => start ++ "\n" ++ indent ++ "Take " ++ witness ++ "\n" ++ indent ++ finish ++ after
    discard <| checked i goal (body opener "true")
    refuses i ("created binder in " ++ label) goal (body opener "first = true") "write `Take a`"
    discard <| checked i goal (body (opener.replace created written) "first = true")
  let goal := "(" ++ written ++ ") ↔ " ++ created
  let proof := fun witness => "  First suppose " ++ written ++ "\n    Take " ++ witness ++ "\n    " ++ finish ++
    "\n  Conversely, suppose " ++ created ++ "\n    Take first = true\n    " ++ finish
  discard <| checked i goal (proof "true")
  refuses i "binder written only in the opposite field" goal (proof "first = true") "write `Take a`"

run_cmd liftTermElabM do
  let i ← fixture
  let predicateGoal := "Exists (Eq (0 : ℕ))"
  let endProof := "\n  Then (0 : ℕ) = 0, as desired := rfl"
  refuses i "partially applied existential predicate" predicateGoal
    ("  Take 0" ++ endProof) "Take requires the exposed existential predicate to be a lambda"
  discard <| checked i "Exists (fun x : ℕ ↦ 0 = x)" ("  Take 0" ++ endProof)
  refuses i "partially applied predicate has no written witness name" predicateGoal
    ("  Take x = 0" ++ endProof) "write `Take a`"

run_cmd liftTermElabM do
  let i ← fixture
  let finish := "\n  Then (0 : ℕ) = 0, as desired := rfl"
  for (goal, intro) in [
      ("id (∀ n : ℕ, ∃ k : ℕ, k = n)", "Let n : ℕ"),
      ("id ((0 : ℕ) = 0 → ∃ k : ℕ, k = 0)", "Suppose (0 : ℕ) = 0"),
      ("id (∃ n : ℕ, ∃ k : ℕ, k = n)", "Take 0")] do
    let value := if intro.startsWith "Let" then "n" else "0"
    let closing := if value == "n" then finish.replace "(0 : ℕ) = 0" "n = n" else finish
    let proof := "  " ++ intro ++ "\n  Take "
    discard <| checked i goal (proof ++ value ++ closing)
    refuses i ("hidden witness after " ++ intro) goal (proof ++ "k = " ++ value ++ closing) "write `Take a`"
  twins i "named inner witness after substitution" "∃ a : ℕ, ∃ k : ℕ, k = a"
    ("  Take a = 0\n  Take k = 0" ++ finish) ("  Take 0\n  Take 0" ++ finish)
  for witness in ["True", "False"] do
    discard <| checked {i with rawKinds := i.rawKinds.insert ``Lean.Parser.Term.prop} "∃ P : Prop, P → P"
      ("  Take " ++ witness ++ "\n  The desired result follows := id")

run_cmd liftTermElabM do
  let base ← fixture
  let casesRule : Eliminator := {
    name := ``Or.elim, cases := #[(`inl, 1), (`inr, 1)], positions := #[0, 1, 2, 5, 3, 4] }
  let i := {base with eliminators := #[casesRule]}
  let goal := "∀ a b : ℕ, b = a → a = b"
  let cases := "  Let a, b : ℕ\n  Suppose b = a, and call this h\n  We consider the cases a = b and ¬ (a = b)\n" ++
    "  Case a = b\n    Then (b : ℕ) = a, as desired := Eq.symm this\n" ++
    "  Case ¬ (a = b)\n    By h, b = a, as desired := And.left (And.intro h this)"
  discard <| checked i goal cases
  refuses i "unrelated equation in a case arm" goal
    (cases.replace "(b : ℕ) = a, as desired" "(b : ℕ) = b, as desired") "Show states a different goal"
  logInfo "PASS C6 in both case arms"

run_cmd liftTermElabM do
  let i ← fixture
  let p := "(0 : ℕ) = 0"
  let q := "(1 : ℕ) = 1"
  let sides := s!"  First suppose {p}\n    Then {q} := rfl\n  Conversely, suppose {q}\n    Then {p} := rfl"
  discard <| checked i s!"∀ n : ℕ, ({p} ↔ {q})" ("  Let n : ℕ\n" ++ sides)
  refuses i "scoped sibling suppositions require an iff, even for two converse implications" s!"({p} → {q}) ∧ ({q} → {p})"
    sides "scoped sibling suppositions require an iff goal"
  refuses i "the first supposition must match the first premise of the iff" s!"{q} ↔ {p}" sides "different domain"

private inductive WitnessFields (P : Prop) : Prop where
  | intro (fixed : ∃ k : Nat, k = 0) (parameter : P)

run_cmd liftTermElabM do
  let roots := (← fixture).signature.insert ``WitnessFields.intro
  let i ← interfaceFromRoots (← getEnv) roots #[] #[]
  let fixed := (← getConstInfoCtor ``WitnessFields.intro).type.bindingBody!.bindingDomain!
  -- The author supplies exactly the same proposition as the constructor's fixed field.
  let goal := mkApp (mkConst ``WitnessFields) fixed
  let close (first second : Written) := do
    let finish := Proof.show {} (.text "(0 : ℕ) = 0") (.term "rfl")
    let proof := Proof.split #[(`first, .take first finish), (`second, .take second finish)]
    let initial := Parser.readingContext i {}
    let written ← (initial.formulaSource (.text "WitnessFields (∃ k : Nat, k = 0)") goal).run' {}
    let c ← (produceContext {initial with goalSource := written} (fun c => checkProof c proof goal)).run' {}
    discard <| (checkProof c proof goal).run' {}
  let anonymousWitness := Written.text "0"
  let namedWitness := Written.namedWitness `k "0"
  close anonymousWitness namedWitness
  let failure ← try close namedWitness anonymousWitness; pure none catch error => pure (some (← error.toMessageData.toString))
  unless failure.any (·.contains "write `Take a`") do
    throwError "the fixed constructor field borrowed the parameter's binder: {failure}"
  logInfo "PASS Take names only binders from the corresponding parameter of a split"

run_cmd liftTermElabM do
  let i ← fixture
  let goal := "(0 : ℕ) = 0"
  twins i "desired result" goal "  The desired result follows := rfl"
    "  Then (0 : ℕ) = 0, as desired := rfl"
  let prior := "  We have (0 : ℕ) = 0 := rfl\n  "
  twins i "standalone completion" goal (prior ++ "This completes the proof") (prior ++ "The desired result follows")
  twins i "completion claim" goal "  Then (0 : ℕ) = 0, completing the proof := rfl"
    "  Then (0 : ℕ) = 0, as desired := rfl"
  for ending in ["This completes the proof", "The desired result follows"] do
    refuses i ending goal ("  Then (0 : ℕ) = 0, as desired := rfl\n  " ++ ending) "following sentences"

run_cmd liftTermElabM do
  let i ← fixture
  let goal := "∃ x : ℕ, x = 0"
  let finish := "\n  Then (0 : ℕ) = 0, as desired := rfl"
  twins i "bare witness" goal ("  Take 0" ++ finish) ("  Take x = 0" ++ finish)
  for witness in ["1", "x = 1"] do
    refuses i "wrong witness" goal ("  Take " ++ witness ++ finish) "different goal"
  refuses i "wrong existential binder" goal ("  Take y = 0" ++ finish) "binder"
  let reduction := "  It suffices to show (0 : ℕ) = 0 := fun h ↦ Exists.intro 0 h"
  discard <| checked i goal (reduction ++ finish)
  refuses i "failed sufficiency" goal ("  It suffices to show (0 : ℕ) = 0 := fun h ↦ h" ++ finish) "mismatch"
  logInfo "PASS sufficiency"

run_cmd liftTermElabM do
  let i ← fixture
  let goal := "(∃ b : ℕ, b = 0) → ∃ b : ℕ, b = 0"
  let start := "  Suppose ∃ b : ℕ, b = 0, and call this h\n  "
  let finish := "\n  Then ∃ b : ℕ, b = 0, as desired := ⟨b, this⟩"
  twins i "existential choice" goal (start ++ "By h, there is b ∈ ℕ such that b = 0 := h" ++ finish)
    (start ++ "Choose b ∈ ℕ such that b = 0 using h := h" ++ finish)

run_cmd liftTermElabM do
  let i ← fixture
  let goal := "(∃ b : ℕ, b = 0) → ∃ b : ℕ, b = 0"
  let start := "  Suppose ∃ b : ℕ, b = 0, and call this «(2)»\n  "
  let finish := "\n  Then ∃ b : ℕ, b = 0, as desired := ⟨b, this⟩"
  twins i "printed numbered choice" goal
    (start ++ "By (2), there is b ∈ ℕ such that b = 0 := «(2)»" ++ finish)
    (start ++ "Choose b ∈ ℕ such that b = 0 using «(2)» := «(2)»" ++ finish)

run_cmd liftTermElabM do
  let i ← fixture
  let goal := "∀ a b : ℕ, a = b → a + 1 = b + 1"
  let start := "  Let a, b : ℕ\n  Suppose a = b, and call this h\n  "
  let chain := " gives\n      a + 1 = b + 1\n                := this\n            = b + 1\n                := rfl"
  let finish := "\n  Then a + 1 = b + 1, as desired := this"
  let full := "Adding 1 to both sides of "
  let base := "  Let a, b : ℕ\n  Suppose a = b\n  " ++ full
  for ref in ["this", "‹a = b›"] do
    twins i s!"addition using {ref}" goal (base ++ ref ++ chain ++ finish)
      (base ++ "the equation above" ++ chain ++ finish)
  discard <| checked i goal (start ++ "Remark: We have (0 : ℕ) = 0 := rfl\n  " ++ full ++ "h" ++ chain ++ finish)
  let negGoal := "(0 : ℕ) ≠ 1 → (1 : ℕ) = 1"
  refuses i "operation on a non-equation" negGoal
    "  Suppose (0 : ℕ) ≠ 1, and call this h\n  Remark: We have (0 : ℕ) = 0 := rfl\n  Adding 1 to both sides of h gives 1 = 1 := rfl" "not an equation"
  let independent := "  Suppose (0 : ℕ) = 0, and call this h\n  Adding 1 to both sides of h gives\n      (1 : ℕ) = 1\n                := rfl\n              = 1\n                := rfl"
  refuses i "unused operation in a chain" "(0 : ℕ) = 0 → (1 : ℕ) = 1" independent "cited fact does not occur"

run_cmd liftTermElabM do
  let i ← fixture
  let chain := "  We have 0 = 0\n              := rfl\n            = 0"
  let assumption := "  Suppose ¬ (0 : ℕ) = 0"
  let goal := "¬ (0 : ℕ) = 0 → (0 : ℕ) = 1"
  for (suffix, ending) in [("", ", a contradiction"), (", and call this h", ", which contradicts h")] do
    discard <| checked i goal (assumption ++ suffix ++ "\n" ++ chain ++ ending ++ " := rfl")
    let other := "  Suppose ¬ (0 : ℕ) = 1" ++ suffix
    let error := if suffix.isEmpty then "no fact has the quoted formula" else "does not contradict h"
    refuses i ending "¬ (0 : ℕ) = 1 → (0 : ℕ) = 1" (other ++ "\n" ++ chain ++ ending ++ " := rfl") error
  let name := ", and call this h"
  let finish := "\n  By h, (0 : ℕ) = 0, as desired := h"
  twins i "naming the chain's composite" "(0 : ℕ) = 0" (chain ++ name ++ " := rfl" ++ finish)
    ("  We have 0 = 0" ++ name ++ "\n              := rfl\n            = 0 := rfl" ++ finish)

run_cmd liftTermElabM do
  let i ← fixture
  let intro := "  Let a, b, c : ℕ\n  Suppose a = b, and call this hab\n  Suppose b = c, and call this hbc\n"
  let chain := "  We have a = b using hab\n              := hab\n            = c"
  let goal := "∀ a b c : ℕ, a = b → b = c → "
  let proof := fun neg => intro ++ "  Suppose ¬ " ++ neg ++ ", and call this hn\n" ++ chain ++
    ", which contradicts hn using hbc := hbc"
  discard <| checked i (goal ++ "¬ a = c → (0 : ℕ) = 1") (proof "a = c")
  refuses i "only the final link contradicts hn" (goal ++ "¬ b = c → (0 : ℕ) = 1")
    (proof "b = c") "does not contradict hn"
  discard <| checked i (goal ++ "a = c") (intro ++ chain ++
    ", and call this hac using hbc := hbc\n  By hac, a = c, as desired := hac")
  logInfo "PASS the chain ending names and contradicts the composite a = c"

run_cmd liftTermElabM do
  let i ← fixture
  let goal := "(0 : ℕ) = 0"
  refuses i "truth value in a Remark" goal
    "  Remark: We have True := True.intro\n  Then (0 : ℕ) = 0, as desired := rfl" "True"
  refuses i "truth value in Suffices" goal
    "  It suffices to show True := fun _ ↦ rfl\n  The desired result follows := True.intro" "True"
  refuses i "spelling in a Remark" goal
    "  Remark: We have 0 = 0 -> 0 = 0 := fun h ↦ h\n  Then 0 = 0 := rfl" "→"

end ArtaCore.Input.PrintedFormsControls
