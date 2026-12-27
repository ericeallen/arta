import ArtaCore.Input.ParserRun

/-! These controls parse each manuscript, check its reconstructed theorem in the kernel, and
check the premises read from the text. They cover citations on operations, part headings,
contradictions, case splits, scoped names, and set membership in a choice. -/
namespace ArtaCore.Input.ClauseReadingControls
open Lean Meta Elab Term Command

theorem unrelated : (2 : Nat) = 2 := rfl
def impossible : Prop := False

def P : Prop := 0 = 1
def Q : Prop := 1 = 2
abbrev Pr : Type := Prop
def Unlike : Prop := ¬ P
def carried (n : Nat) (_ : n = n) : Nat := n
theorem carried_eq (n : Nat) (h : n = n) : carried n h = n := rfl

private def orElim : Eliminator :=
  {name := ``Or.elim, cases := #[(`inl, 1), (`inr, 1)], positions := #[0, 1, 2, 5, 3, 4]}

private def compose (_ : Name) (ctx : Telescope) (facts : Array Expr) (goal : Expr) : TermElabM Expr :=
  withLCtx ctx #[] do
    let some first := facts[0]? | mkEqRefl (← whnf goal).getAppArgs[1]!
    (facts.extract 1 facts.size).foldlM (fun chain fact => mkEqTrans chain fact) first

/-- The text pipeline of `HeadingReadingControls`, with the proof's telescope named by the
heading (`Parser.headingTelescope`). With `refusal := some s`, the run must refuse with a message
containing `s`; with `none`, it must accept. A mismatch is logged as an error. -/
private def checkText (refusal : Option String) (label : String) (interface : Interface)
    (source : String) (goal : Expr) (frozen : Telescope := {})
    (producer := compose) : TermElabM Unit := do
  let saved ← Term.saveState
  let failure ← try
      let ctx ← try Parser.headingTelescope interface (← Parser.parseStatement source) frozen catch _ => pure frozen
      withLCtx ctx #[] <| withNewLocalInstances (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) 0 do
        let parsed ← Parser.parseProof source (some (interface, goal))
        let base : ArtaCore.Context := {
          interface, signature := interface.signature, telescope := ctx, leaves := #[], recordDerivation := true }
        let (_, supplied) ← (checkProof {base with producer := some producer} parsed.proof goal).run {}
        let leaves := supplied.generatedLeaves.map fun (path, term) => ({path, term} : Leaf)
        let frozenContext ← (produceContext {base with leaves} (fun c => checkProof c parsed.proof goal)).run' {}
        let result ← (checkProof frozenContext parsed.proof goal).run' {}
        let xs := ctx.foldl (init := #[]) fun values d => values.push d.toExpr
        let type := ctx.mkForall xs goal false
        let term := ctx.mkLambda xs result.term false
        match interface.ambient.addDeclCore 0 0 (.thmDecl {
            name := `ArtaCore.BoundaryClauseEvidence, levelParams := [], type, value := term}) none with
        | .error e => throwError "kernel: {e.toMessageData {}}"
        | .ok _ => pure ()
        let (_, checked) ← (checkArtifact frozenContext parsed.proof goal type term).run {}
        Parser.validateParsedSurface interface ctx parsed checked.judgments
      pure none
    catch e => pure (some (← e.toMessageData.toString))
    finally saved.restore (restoreInfo := true)
  match refusal, failure with
  | none, none => logInfo m!"BOUNDARY_ACCEPTED/{label}"
  | some expected, some actual =>
    if actual.contains expected then logInfo m!"BOUNDARY_REFUSED/{label}: {expected}"
    else logError m!"{label}: expected {expected}, got {actual}"
  | none, some actual => logError m!"{label}: refused: {actual}"
  | some expected, none => logError m!"{label}: accepted, expected {expected}"

private def interface : TermElabM Interface := do
  let roots : Signature := [``impossible, ``True, ``True.intro, ``False, ``Eq, ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat,
    ``instOfNatNat, ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices, ``Not, ``And, ``And.intro, ``Or,
    ``Or.inl, ``Or.inr, ``Or.elim, ``Classical.em, ``absurd, ``Eq.symm, ``Eq.trans, ``HAdd.hAdd,
    ``instHAdd, ``instAddNat, ``Nat.add, ``Nat.add_comm, ``of_not_not, ``id, ``congrArg, ``LE.le,
    ``instLENat, ``Nat.le, ``Nat.le_refl, ``unrelated, ``carried, ``carried_eq, ``P, ``Q, ``Pr,
    ``Set, ``Set.instMembership, ``Membership.mem, ``Set.Mem, ``Set.Elem, ``Subtype, ``Subtype.mk, ``Subtype.val,
    ``Exists, ``Exists.intro].foldl (·.insert ·) {}
  let i ← interfaceFromRoots (← getEnv) roots #[{name := `trans, theory := #[]}] #[orElim]
  -- The term allowlist of this signature also admits membership, which the set texts write.
  return {i with rawKinds := i.rawKinds.insert `«term_∈_» |>.insert `Lean.«term∀__,_» |>.insert `Lean.«binderPred∈_»}

private def nat : Expr := Lean.mkConst ``Nat

elab "#boundary_quoted_reasons" : command => liftTermElabM do
  let i ← interface
  let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
  let (ctx, _) ← (addVariable {} `h zeroEq).run' {}
  let proofText (citation term : String) :=
    s!"Theorem quote_reason\n  Suppose 0 = 0\n  Then 0 = 0\nProof\n  By {citation}, 0 = 0, as desired := {term}\n"
  checkText none "ordinary quoted fact" i (proofText "‹0 = 0›" "‹0 = 0›") zeroEq ctx
  checkText (some "cited fact does not occur") "unused quoted fact" i
    (proofText "‹0 = 0›" "Eq.refl 0") zeroEq ctx
  checkText (some "absent after normalization") "unused anonymous quoted fact" i
    (proofText "‹0 = 0›" "ArtaCore.Rule.note ‹0 = 0› (fun _ ↦ Eq.refl 0)") zeroEq ctx
  -- Citing the explicit heading name satisfies V7. The quotation is checked first.
  for citation in ["‹0 = 0› and h", "h"] do
    let source := (proofText citation "ArtaCore.Rule.note h (fun _ ↦ Eq.refl 0)").replace
      "Suppose 0 = 0\n" "Suppose 0 = 0, and call this h\n"
    checkText (some "cited fact h absent after normalization") s!"normalized unused {citation}" i
      source zeroEq ctx
  checkText (some "cited fact does not occur") "unused labeled fact" i
    ((proofText "h" "Eq.refl 0").replace "Suppose 0 = 0\n" "Suppose 0 = 0, and call this h\n") zeroEq ctx
  checkText (some "no fact has the quoted formula") "unknown quoted fact" i
    (proofText "‹1 = 1›" "‹0 = 0›") zeroEq ctx
#boundary_quoted_reasons

elab "#recorded_quoted_reason" : command => liftTermElabM do
  let original ← interface
  let i ← interfaceFromRoots (← getEnv)
    ([``Unit, ``PUnit, ``PUnit.unit].foldl (·.insert ·) original.signature)
    original.closers original.eliminators
  let i := {i with rawKinds := original.rawKinds}
  let one := Level.succ .zero
  let unit := Lean.mkConst ``PUnit.unit [one]
  let eq := mkApp3 (Lean.mkConst ``Eq [one]) (Lean.mkConst ``PUnit [one]) unit unit
  let (ctx, _) ← (addVariable {} `h eq).run' {}
  let stated := "PUnit.unit = (PUnit.unit : Unit)"
  let source := s!"Theorem recorded_reason\n  Suppose {stated}\n  Then {stated}\nProof\n  By ‹PUnit.unit = PUnit.unit›, {stated}, as desired := ‹PUnit.unit = PUnit.unit›\n"
  checkText none "quoted prose reason at the recorded instance" i source eq ctx

#recorded_quoted_reason

/-- The frozen telescope `a b : ℕ` and `h : a = b`, and the goal `a + 1 = b + 1`. -/
private def additionContext : TermElabM (Telescope × Expr) := do
  let (ctx, a, b) ← (do
    let (c1, a) ← addVariable {} `a nat
    let (c2, b) ← addVariable c1 `b nat
    let (c3, _) ← addVariable c2 `h (← withLCtx c2 #[] <| mkEq a b)
    return (c3, a, b) : CheckM _).run' {}
  return (ctx, ← withLCtx ctx #[] <| mkEq (mkNatAdd a (mkNatLit 1)) (mkNatAdd b (mkNatLit 1)))

elab "#boundary_operation_clauses" : command => liftTermElabM do
  let interface ← interface
  let (ctx, goal) ← additionContext
  let start := "Theorem arithmetic_operation\n  Let a, b ∈ ℕ\n  Suppose a = b\n  Then a + 1 = b + 1\nProof\n  Adding 1 to both sides of the equation above gives a + 1 = b + 1"
  let finish := "\n    := this\n  Then a + 1 = b + 1, as desired\n    := this\n"
  -- the operation's claim is read in full.
  checkText none "control: an operation's plain claim" interface (start ++ finish) goal ctx
  checkText (some "cited result or definition does not occur: Nat.add_comm")
    "an operation's claim cites a result its term does not use" interface
    (start ++ " using Nat.add_comm" ++ finish) goal ctx
  checkText (some "sentences follow a contradiction ending")
    "an operation's claim ends `, a contradiction` and the proof goes on" interface
    (start ++ ", a contradiction" ++ finish) goal ctx
  checkText (some "no fact has the quoted formula")
    "an operation's claim ends `, a contradiction` with nothing it contradicts" interface
    (start ++ ", a contradiction\n    := this\n") goal ctx
  checkText (some "outside the indexed grammar: a claim link with a since clause (reasons)")
    "an operation's claim has `, since 0 = 1`" interface
    (start ++ ", since 0 = 1" ++ finish) goal ctx
  checkText (some "outside the indexed grammar: a claim link with a range (ranges)")
    "an operation's claim has a `for every` range" interface
    (start ++ " for every c : ℕ" ++ finish) goal ctx
  -- a claim that states the goal closes it.
  checkText none "an operation's claim ending `, as desired` closes the goal" interface
    (start ++ ", as desired\n    := this\n") goal ctx
  -- `from both sides` belongs to `Subtracting`.
  checkText (some "Adding a term to both sides requires the preposition to") "`Adding 1 from both sides`" interface
    ((start.replace "Adding 1 to both sides" "Adding 1 from both sides") ++ finish) goal ctx
#boundary_operation_clauses

elab "#boundary_part_headings" : command => liftTermElabM do
  let roots : Signature := [``True, ``True.intro, ``Eq, ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat, ``instOfNatNat,
    ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices, ``And, ``And.intro, ``Eq.symm, ``Eq.trans,
    ``congrArg].foldl (·.insert ·) {}
  let interface ← interfaceFromRoots (← getEnv) roots #[] #[]
  let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
  let goal := mkAnd zeroEq (← mkEq (mkNatLit 1) (mkNatLit 1))
  let (ctx, _) ← (addVariable {} `hk zeroEq).run' {}
  let statement := "Theorem proof_parts\n  the following hold:\n    (a) (0 : ℕ) = 0;\n    (b) (1 : ℕ) = 1\n"
  let second := "\n  Then (0 : ℕ) = 0 := Eq.refl 0\nProof of (b)\n  Then (1 : ℕ) = 1 := Eq.refl 1\n"
  -- a part heading's formula is stated, read before it is elaborated.
  checkText none "control: `Proof that` states the part" interface
    (statement ++ "Proof that (0 : ℕ) = 0" ++ second) goal
  checkText (some "tactic blocks are forbidden") "a part heading holds a tactic block" interface
    (statement ++ "Proof that (by exact (0 : ℕ) = 0)" ++ second) goal
  checkText (some "identifier names a result: rfl") "a part heading names a result" interface
    (statement ++ "Proof that (fun (_ : (0 : ℕ) = 0) ↦ (0 : ℕ)) rfl = 0" ++ second) goal
  checkText (some "identifier names a fact: hk") "a part heading names a fact and a result" interface
    (statement ++ "Proof that (fun (_ : hk = hk) ↦ (0 : ℕ)) rfl = 0" ++ second) goal ctx
#boundary_part_headings

elab "#boundary_unread_clauses" : command => liftTermElabM do
  let interface ← interface
  let p := Lean.mkConst ``P
  let q := Lean.mkConst ``Q
  let (opposed, _) ← (do
    let (c1, h) ← addVariable {} `hp p
    let (c2, _) ← addVariable c1 `hn (mkNot p)
    pure (c2, h) : CheckM _).run' {}
  let heading := "  Suppose P\n  Suppose ¬ P\n  Then Q\n"
  let named := "  Suppose P, and call this hp\n  Suppose ¬ P, and call this hn\n  Then Q\n"

  checkText none "control: `, a contradiction`" interface
    s!"Theorem unnamed_contradiction\n{heading}Proof\n  Then P, a contradiction\n    := ‹P›\n" q opposed
  checkText none "`, which contradicts hn` naming the fact it contradicts" interface
    s!"Theorem named_contradiction\n{named}Proof\n  By hp, P, which contradicts hn\n    := hp\n" q opposed
  checkText (some "a contradiction partner must refer to a fact")
    "`, which contradicts X` where X is a result unrelated to the contradiction" interface
    s!"Theorem unrelated_result\n{heading}Proof\n  Then P, which contradicts unrelated\n    := ‹P›\n" q opposed
  checkText (some "a contradiction partner must refer to a fact") "`, contradicting X`, X unrelated" interface
    s!"Theorem unrelated_contradicting_result\n{heading}Proof\n  Then P, contradicting unrelated\n    := ‹P›\n" q opposed
  checkText (some "cannot resolve citation `noSuchResultAnywhere`")
    "`, which contradicts X` where X is a name nothing declares" interface
    s!"Theorem missing_result\n{heading}Proof\n  Then P, which contradicts noSuchResultAnywhere\n    := ‹P›\n" q opposed
  let (three, _) ← (do
    let (c1, h) ← addVariable {} `hp p
    let (c2, _) ← addVariable c1 `hn (mkNot p)
    let (c3, _) ← addVariable c2 `hz (← mkEq (mkNatLit 0) (mkNatLit 0))
    pure (c3, h) : CheckM _).run' {}
  let unrelatedEnding :=
    s!"Theorem unrelated_local_fact\n{named.replace "  Then Q.\n" "  Suppose 0 = 0, and call this hz.\n  Then Q.\n"}Proof\n  By hp, P, which contradicts hz\n    := hp\n"
  checkText (some "no sentence cites the name hn") "unrelated ending also leaves hn uncited"
    interface unrelatedEnding q three
  checkText (some "the claim does not contradict hz")
    "`, which contradicts hz` where hz is a fact the claim does not contradict" interface
    (unrelatedEnding.replace ", and call this hn" "") q three
  let standalone := s!"Theorem renamed_contradiction_fact\n{named}Proof\n  By hp, P\n    := hp\n  This contradicts hn\n"
  checkText none "`This contradicts hn`" interface standalone q opposed
  let unrelatedStandalone := standalone.replace "contradicts hn" "contradicts hp"
  checkText (some "no sentence cites the name hn") "unrelated standalone also leaves hn uncited"
    interface unrelatedStandalone q opposed
  checkText (some "the claim does not contradict hp") "unrelated named fact" interface
    (unrelatedStandalone.replace ", and call this hn" "") q opposed
  checkText (some "cannot resolve citation `missingFact`") "unknown opponent" interface
    (standalone.replace "contradicts hn" "contradicts missingFact") q opposed
  checkText (some "sentences follow a contradiction ending") "nonterminal sentence" interface
    (standalone ++ "  Then Q, as desired := unrelated\n") q opposed
  -- the Cases rule checks the sentence's reason at the side premise.
  let excluded := mkOr p (mkNot p)
  let casesBody := "  Case P\n    Then P ∨ ¬ P, as desired\n      := Or.inl this\n  Case ¬ P\n    Then P ∨ ¬ P, as desired\n      := Or.inr this\n"
  checkText (some "cited result or definition does not occur")
    "`By R, we consider the cases P and ¬ P`, R unused" interface
    s!"Theorem unused_case_reason\n  Then P ∨ ¬ P\nProof\n  By unrelated, we consider the cases P and ¬ P\n{casesBody}" excluded
  checkText none "control: no reason on the case split" interface
    s!"Theorem case_split\n  Then P ∨ ¬ P\nProof\n  We consider the cases P and ¬ P\n{casesBody}" excluded
  -- a supposition has no obligation, so nothing justifies it.
  let imp : Expr := .forallE `a p p .default
  let suppose := fun (slot : String) =>
    s!"Theorem case_split_supposition\n  Then P → P\nProof\n  Suppose P{slot}\n  Then P, as desired\n    := this\n"
  checkText (some "slot 5 of Arta.supposeSentence") "`Suppose P := j`" interface
    (suppose "\n    := (noSuchTermAnywhere 0 : Nat)") imp
  checkText (some "slot 4 of Arta.supposeSentence") "`Suppose P using R`" interface
    (suppose " using unrelated") imp
  checkText (some "slot 4 of Arta.supposeSentence") "`Suppose P using` an undeclared name" interface
    (suppose " using noSuchResultAnywhere") imp
  checkText none "control: `Suppose P`" interface (suppose "") imp
  checkText none "control: `Now suppose P` where the goal's premise is P" interface
    "Theorem stated_premise\n  Then P → P\nProof\n  Now suppose P\n  Then P, as desired\n    := this\n" imp
  let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
  let negated := "Theorem negated_premise\n  Then 0 = 0\nProof\n  Suppose ¬ 0 = 0\n  Then 0 = 0\n    := rfl\n  This is a contradiction\n"
  checkText none "control: `Suppose ¬ G` read as a supposition for a contradiction" interface negated zeroEq
  checkText (some "outside the indexed grammar: supposing a case without a matching goal premise (case assumptions)")
    "`Now suppose ¬ G` where the goal has no such premise" interface
    (negated.replace "Suppose ¬" "Now suppose ¬") zeroEq
#boundary_unread_clauses

/-- A split names both cases, and each formula it writes is checked: `We consider the cases p and
¬ p`, with no reason, is the excluded middle, and a list with a reason is as it was. -/
elab "#boundary_case_wording" : command => liftTermElabM do
  let interface ← interface
  let p := Lean.mkConst ``P
  let excluded := mkOr p (mkNot p)
  let arm := fun (formula side : String) =>
    s!"  Case {formula}\n    Then P ∨ ¬ P, as desired\n      := Or.{side} this\n"
  let split := fun (opening arms : String) =>
    s!"Theorem case_wording\n  Then P ∨ ¬ P\nProof\n  {opening}\n{arms}"
  let arms := arm "P" "inl" ++ arm "¬ P" "inr"
  let pair := "We consider the cases P and ¬ P"
  checkText none "a proposition and its negation" interface (split pair arms) excluded
  checkText none "the arms in the other order" interface
    (split pair (arm "¬ P" "inr" ++ arm "P" "inl")) excluded
  checkText none "a list with a reason" interface
    (split s!"{pair}\n    := Classical.em P" arms) excluded
  -- Each formula is checked, against the other and against the heading of its case.
  checkText (some "case heading differs") "another proposition denied" interface
    (split "We consider the cases P and ¬ Q" arms) excluded
  checkText (some "missing justification") "another proposition denied, and its case" interface
    (split "We consider the cases P and ¬ Q" (arm "P" "inl" ++ arm "¬ Q" "inr")) excluded
  checkText (some "case heading differs") "another proposition affirmed" interface
    (split "We consider the cases Q and ¬ P" arms) excluded
  checkText (some "missing justification: write `the cases P and ¬ P`, with the negation second, or give a \
      reason on the next line") "the negation first" interface
    (split "We consider the cases ¬ P and P" arms) excluded
  checkText (some "missing justification") "a comma before `and`" interface
    (split "We consider the cases P, and ¬ P" arms) excluded
  checkText (some "case heading differs") "another heading" interface
    (split pair (arm "P" "inl" ++ arm "¬ Q" "inr")) excluded
  checkText (some "repeated case heading") "one heading twice" interface
    (split pair (arm "P" "inl" ++ arm "P" "inl")) excluded
  checkText (some "case heading differs") "another heading, of a list with a reason" interface
    (split s!"{pair}\n    := Classical.em P" (arm "P" "inl" ++ arm "¬ Q" "inr")) excluded
  checkText (some "a split on propositions into other than two cases") "three formulas" interface
    (split "We consider the cases P, P, and ¬ P" arms) excluded
  -- A disequality is the negation of the equation, and a case is supposed as its heading says.
  let equation ← mkEq (mkNatLit 0) (mkNatLit 1)
  let unequal := fun (second heading fact : String) =>
    "Theorem case_wording_equation\n  Then 0 = 1 ∨ 0 ≠ 1\nProof\n" ++
    s!"  We consider the cases 0 = 1 and {second}\n" ++
    "  Case 0 = 1\n    Then 0 = 1 ∨ 0 ≠ 1, as desired\n      := Or.inl this\n" ++
    s!"  Case {heading}\n    Then 0 = 1 ∨ 0 ≠ 1, as desired\n      := Or.inr ‹{fact}›\n"
  let unequalGoal := mkOr equation (← mkAppM ``Ne #[mkNatLit 0, mkNatLit 1])
  let interface := {interface with
    rawKinds := interface.rawKinds.insert `«term_≠_», signature := interface.signature.insert ``Ne}
  checkText none "a disequality" interface (unequal "0 ≠ 1" "0 ≠ 1" "0 ≠ 1") unequalGoal
  checkText none "`¬` listed and `≠` in the heading" interface
    (unequal "¬ 0 = 1" "0 ≠ 1" "0 ≠ 1") unequalGoal
  checkText none "`≠` listed and `¬` in the heading" interface
    (unequal "0 ≠ 1" "¬ 0 = 1" "¬ 0 = 1") unequalGoal
  checkText (some "case heading differs") "another equation denied" interface
    (unequal "0 ≠ 2" "0 ≠ 1" "0 ≠ 1") unequalGoal
  checkText (some "repeated case heading: `0 ≠ 1` is the case `¬ 0 = 1` again")
    "one case under two spellings" interface
    ((unequal "0 ≠ 1" "0 ≠ 1" "0 ≠ 1").replace "Case 0 = 1" "Case ¬ 0 = 1") unequalGoal
  -- The second formula is a negation as it stands, not by a definition. (`PhraseControls`, whose
  -- phrases are imported, shows that a notion's `is not` is one.) A `Bool` listed as a formula is
  -- the proposition that it is true, as in any formula a text states.
  let extended := {interface with
    signature := #[``Unlike, ``Bool, ``Bool.true].foldl (·.insert ·) interface.signature}
  let trivial := fun (binder first second : String) =>
    s!"Theorem case_wording_trivial\n  Then {binder}0 = 0\nProof\n" ++
    (if binder.isEmpty then "" else "  Let b ∈ Bool\n") ++
    s!"  We consider the cases {first} and {second}\n" ++
    s!"  Case {first}\n    Then 0 = 0, as desired := And.left (And.intro rfl this)\n" ++
    s!"  Case {second}\n    Then 0 = 0, as desired := And.left (And.intro rfl this)\n"
  let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
  checkText (some "missing justification") "a negation by a definition" extended
    (trivial "" "P" "Unlike") zeroEq
  checkText (some "case heading differs from the listed proposition: `Unlike`")
    "a heading by a definition" extended
    ((trivial "" "P" "¬ P").replace "Case ¬ P" "Case Unlike") zeroEq
  let forEachBool := Expr.forallE `b (Lean.mkConst ``Bool) zeroEq .default
  checkText none "a Boolean and its negation" extended
    (trivial "∀ b : Bool, " "b" "¬ b") forEachBool
  checkText none "a Boolean equation and its negation" extended
    (trivial "∀ b : Bool, " "b = true" "b ≠ true") forEachBool
  -- `the cases of P` names one case alone. Its refusal comes before any other, whatever its headings.
  let one := "We consider the cases of P"
  for (label, arms) in [("both headings", arms), ("another heading", arm "P" "inl" ++ arm "¬ Q" "inr"),
      ("one heading", arm "P" "inl")] do
    checkText (some "Write We consider the cases P and ¬ P.") s!"`the cases of P`, with {label}"
      interface (split one arms) excluded
#boundary_case_wording

elab "#boundary_names_and_spellings" : command => liftTermElabM do
  let interface ← interface
  let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
  let threeEq ← mkEq (mkNatLit 3) (mkNatLit 3)
  -- `x.y` names the fact labeled `x.y`, the longest local name.
  let bodyGoal : Expr := .forallE `x nat (.forallE `a zeroEq zeroEq .default) .default
  checkText (some "identifier names a fact: x.y") "the claim `carried 0 x.y = 0` names the fact `x.y`" interface
    "Theorem qualified_fact\n  Then ∀ x : ℕ, 0 = 0 → 0 = 0\nProof\n  Let x ∈ ℕ\n  Suppose 0 = 0, and call this x.y\n  By x.y, carried 0 x.y = 0\n    := carried_eq 0 x.y\n  Then 0 = 0, as desired\n    := Eq.trans this.symm this\n"
    bodyGoal
  checkText (some "identifier names a fact: hz") "control: the claim `carried 0 hz = 0` names the fact `hz`" interface
    "Theorem local_fact\n  Then ∀ x : ℕ, 0 = 0 → 0 = 0\nProof\n  Let x ∈ ℕ\n  Suppose 0 = 0, and call this hz\n  By hz, carried 0 hz = 0\n    := carried_eq 0 hz\n  Then 0 = 0, as desired\n    := Eq.trans this.symm this\n"
    bodyGoal

  checkText (some "must mention d") "`By this` past `Let d = 5`, the claim does not mention d" interface
    "Theorem unused_definition\n  Then 0 = 0\nProof\n  We have 0 = 0\n    := rfl\n  Let d = 5\n  By this, 0 = 0, as desired\n    := this\n" zeroEq
  checkText none "control: the claim mentions d" interface
    "Theorem used_definition\n  Then 5 = 5\nProof\n  We have 5 = 5\n    := rfl\n  Let d = 5\n  By this, d = 5, as desired\n    := this\n" (← mkEq (mkNatLit 5) (mkNatLit 5))
  -- reserved names.
  let (ctxN, _) ← (addVariable {} `n nat).run' {}
  checkText (some "`ihn` is the name ArtaReader gives the induction hypothesis for n") "a claim named `ihn`, n in scope" interface
    "Theorem induction_name\n  Let n ∈ ℕ\n  Then 0 = 0\nProof\n  We have 0 = 0, and call this ihn\n    := rfl\n  By ihn, 0 = 0, as desired\n    := ihn\n" zeroEq ctxN
  checkText (some "`this` is the name ArtaReader gives the latest fact") "a definition named `this`" interface
    "Theorem latest_fact_name\n  Then 3 = 3\nProof\n  Let this = 3\n  Then 3 = 3, as desired\n    := rfl\n" threeEq
  checkText (some "`ih` is the name ArtaReader gives the induction hypothesis") "a definition named `ih`" interface
    "Theorem induction_hypothesis_name\n  Then 3 = 3\nProof\n  Let ih = 3\n  Then 3 = 3, as desired\n    := rfl\n" threeEq
  checkText (some "`hypothesis` is a word of the language") "a claim named `hypothesis`" interface
    "Theorem hypothesis_name\n  Then 0 = 0\nProof\n  We have 0 = 0, and call this hypothesis\n    := rfl\n  By hypothesis, 0 = 0, as desired\n    := hypothesis\n" zeroEq
  checkText none "control: an ordinary name" interface
    "Theorem ordinary_claim_name\n  Then 0 = 0\nProof\n  We have 0 = 0, and call this basic\n    := rfl\n  By basic, 0 = 0, as desired\n    := basic\n" zeroEq
  -- The truth-value controls cover both inferred and explicit proposition types.
  let truth := Lean.mkConst ``True
  let falsity := Lean.mkConst ``False
  checkText (some "may not be True") "statement `(True : _)`" interface
    "Theorem inferred_true_type\n  Then (True : _)\nProof\n  Then (True : _), as desired\n    := True.intro\n" truth
  checkText (some "may not be True") "statement `@True`" interface
    "Theorem explicit_true\n  Then @True\nProof\n  Then @True, as desired\n    := True.intro\n" truth
  checkText (some "may not be False") "hypothesis `@False`" interface
    "Theorem explicit_false\n  Then impossible → 0 = 0\nProof\n  Suppose @False\n  Then 0 = 0, as desired\n    := rfl\n" (.forallE `h (Lean.mkConst ``impossible) zeroEq .default)
  checkText (some "may not be True") "statement and claim `(True : Pr)`" interface
    "Theorem ascribed_true\n  Then (True : Pr)\nProof\n  Then (True : Pr), as desired\n    := True.intro\n" truth
  checkText (some "may not be False") "hypothesis `Suppose (False : Pr)`" interface
    "Theorem ascribed_false\n  Then impossible → 0 = 0\nProof\n  Suppose (False : Pr)\n  Then 0 = 0, as desired\n    := rfl\n" (.forallE `a (Lean.mkConst ``impossible) zeroEq .default)
  checkText (some "may not be False") "heading hypothesis `(False : Pr)`" interface
    "Theorem ascribed_false_heading\n  Suppose (False : Pr)\n  Then 0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n" zeroEq
    (← (addVariable {} `h falsity).run' {}).1
  checkText none "T control: a proof that writes neither" interface
    "Theorem ordinary_proposition\n  Then 0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n" zeroEq
  -- the spelling rules cover justifications.
  checkText (some "`=>` is refused") "`fun x => x` in a justification" interface
    "Theorem ascii_lambda_proof\n  Then 0 = 0\nProof\n  Then 0 = 0, as desired\n    := (fun x => x) (rfl : 0 = 0)\n" zeroEq
  checkText (some "`<=` is refused") "`<=` in a justification" interface
    "Theorem ascii_inequality_proof\n  Then 0 = 0\nProof\n  We have 0 ≤ 0\n    := (Nat.le_refl 0 : 0 <= 0)\n  Then 0 = 0, as desired\n    := (fun (_ : 0 ≤ 0) ↦ (rfl : 0 = 0)) this\n" zeroEq
  checkText (some "`Type` is refused") "`Type` in a justification" interface
    "Theorem universe_proof\n  Then 0 = 0\nProof\n  Then 0 = 0, as desired\n    := (fun (_ : Type) ↦ (rfl : 0 = 0)) Nat\n" zeroEq
  checkText none "control: `fun x ↦ x` in a justification" interface
    "Theorem unicode_lambda_proof\n  Then 0 = 0\nProof\n  Then 0 = 0, as desired\n    := (fun x ↦ x) (rfl : 0 = 0)\n" zeroEq
#boundary_names_and_spellings

elab "#boundary_binders_and_restatements" : command => liftTermElabM do
  let interface ← interface
  let zero := mkNatLit 0
  let zeroEq ← mkEq zero zero
  let threeEq ← mkEq (mkNatLit 3) (mkNatLit 3)
  -- over a set, `Choose x ∈ S` chooses `x : ℕ` with `x ∈ S ∧ p`.
  let setNat := mkApp (Lean.mkConst ``Set [0]) nat
  let (ctxS, s) ← (do
    let (c1, s) ← addVariable {} `S setNat
    let member ← withLCtx c1 #[] <| mkAppM ``Membership.mem #[s, zero]
    let (c2, _) ← addVariable c1 `hzero member
    return (c2, s) : CheckM _).run' {}
  let setHeading := "  Let S : Set ℕ\n  Suppose 0 ∈ S\n  Then 0 = 0\n"
  checkText (some "The expected type `ℕ` has more than one constructor") "`Choose x ∈ S` over a set with a subtype witness" interface
    s!"Theorem subtype_witness\n{setHeading}Proof\n  Choose x ∈ S such that x = x\n    := ⟨⟨0, ‹0 ∈ S›⟩, rfl⟩\n  Then 0 = 0, as desired\n    := congrArg (fun _ ↦ 0) this\n" zeroEq ctxS
  checkText none "control: `Choose x ∈ S` over a set chooses an element of ℕ in S" interface
    s!"Theorem set_witness\n{setHeading}Proof\n  Choose x ∈ S such that x = x\n    := ⟨0, ‹0 ∈ S›, rfl⟩\n  Then 0 = 0, as desired\n    := congrArg (fun _ ↦ 0) this.2\n" zeroEq ctxS
  checkText none "control: `Choose x ∈ ℕ` over a type" interface
    "Theorem type_witness\n  Then 0 = 0\nProof\n  Choose x ∈ ℕ such that x = x\n    := ⟨0, rfl⟩\n  Then 0 = 0, as desired\n    := congrArg (fun _ ↦ 0) this\n" zeroEq
  -- Membership binders keep the membership premise.
  let memberGoal ← withLCtx ctxS #[] <| withLocalDeclD `x nat fun x => do
    mkForallFVars #[x] (.forallE `hx (← mkAppM ``Membership.mem #[s, x]) (← mkEq x x) .default)
  checkText none "`Let x ∈ S` at the goal `∀ x ∈ S, x = x`" interface
    s!"Theorem set_membership_binder\n  Let S : Set ℕ\n  Suppose 0 ∈ S\n  Then ∀ x ∈ S, x = x\nProof\n  Let x ∈ S\n  Then x = x, as desired\n    := rfl\n" memberGoal ctxS
  -- `Let x` takes the goal's domain.
  let allEq ← withLocalDeclD `x nat fun x => do mkForallFVars #[x] (← mkEq x x)
  checkText none "`Let x` with no written type" interface
    "Theorem inferred_binder\n  Then ∀ x : ℕ, x = x\nProof\n  Let x\n  Then x = x, as desired\n    := rfl\n" allEq
  checkText none "control: `Let x : ℕ`" interface
    "Theorem typed_binder\n  Then ∀ x : ℕ, x = x\nProof\n  Let x : ℕ\n  Then x = x, as desired\n    := rfl\n" allEq
  -- `Let x : τ = t` defines.
  checkText none "`Let x : ℕ = 3`" interface
    "Theorem typed_definition\n  Then 3 = 3\nProof\n  Let x : ℕ = 3\n  Then x = 3, as desired\n    := rfl\n" threeEq
  checkText none "control: `Let x = 3`" interface
    "Theorem inferred_definition\n  Then 3 = 3\nProof\n  Let x = 3\n  Then x = 3, as desired\n    := rfl\n" threeEq
  -- `x_def` is cited by its name.
  checkText none "`By x_def` after `Let x = 3`" interface
    "Theorem definition_equation\n  Then 3 = 3\nProof\n  Let x = 3\n  By x_def, x = 3, as desired\n    := x_def\n" threeEq
  checkText none "the quoted identifier names the local equation" interface
    "Theorem equation\n  Then 3 = 3\nProof\n  Let x = 3\n  By «x_def», x = 3, as desired := x_def\n" threeEq
  -- the heading's names are the text's.
  let (ctxA, a) ← (addVariable {} `a nat).run' {}
  checkText none "a heading binder named differently from the frozen one" interface
    "Theorem renamed_heading_binder\n  Let b ∈ ℕ\n  Then b = b\nProof\n  Then b = b, as desired\n    := rfl\n"
    (← withLCtx ctxA #[] <| mkEq a a) ctxA
  checkText (some "unresolved identifier a") "control: the proof writes the frozen name the heading renamed" interface
    "Theorem original_binder_name\n  Let b ∈ ℕ\n  Then b = b\nProof\n  Then a = a, as desired\n    := rfl\n"
    (← withLCtx ctxA #[] <| mkEq a a) ctxA
  let (ctxAH, a') ← (do
    let (c1, a) ← addVariable {} `a nat
    let (c2, _) ← addVariable c1 `h (← withLCtx c1 #[] <| mkEq a zero)
    return (c2, a) : CheckM _).run' {}
  let zeroEqA ← withLCtx ctxAH #[] <| mkEq zero a'
  checkText none "the heading calls its supposition `hz`, the frozen binder is `h`" interface
    "Theorem renamed_hypothesis\n  Let a ∈ ℕ\n  Suppose a = 0, and call this hz\n  Then 0 = a\nProof\n  By hz, 0 = a, as desired\n    := Eq.symm hz\n" zeroEqA ctxAH
  checkText none "control: the heading's name is the frozen binder's" interface
    "Theorem original_hypothesis_name\n  Let a ∈ ℕ\n  Suppose a = 0, and call this h\n  Then 0 = a\nProof\n  By h, 0 = a, as desired\n    := Eq.symm h\n" zeroEqA ctxAH
  -- A restating claim is a remark used
  -- when it or what it restates is.
  let (hctx, _) ← (addVariable {} `h zeroEq).run' {}
  checkText none "a restating claim whose original is what the proof uses" interface
    "Theorem used_restatement\n  Suppose 0 = 0, and call this h\n  Then 0 = 0\nProof\n  We have 0 = 0\n    := h\n  By h, 0 = 0, as desired\n    := h\n" zeroEq hctx
  checkText none "a restatement of `h`, unused, with `h` used afterward" interface
    "Theorem unused_restatement_name\n  Let a ∈ ℕ\n  Suppose a = 0, and call this h\n  Then 0 = a\nProof\n  We have a = 0\n    := h\n  By h, 0 = a, as desired\n    := Eq.symm h\n" zeroEqA ctxAH
  for body in ["  We claim that 0 = 0\n    Then 0 = 0 := rfl\n",
      "  We have 0 = 0 + 0\n              := rfl\n            = 0\n              := rfl\n"] do
    checkText none s!"restating {body.trimAsciiStart.toString.take 10}" interface
      ("Theorem restate\n  Suppose 0 = 0, and call this h\n  Then 0 = 0\nProof\n" ++ body ++
       "  By h, 0 = 0, as desired := h\n") zeroEq hctx
  checkText (some "unused") "V4 a restating claim unused, and what it restates unused" interface
    "Theorem unused_restatement\n  Then 0 = 0\nProof\n  We have 1 = 1\n    := rfl\n  We have 1 = 1\n    := this\n  Then 0 = 0, as desired\n    := rfl\n" zeroEq
#boundary_binders_and_restatements

/-- A plain definition distinguishes reducible transparency from the kernel's full conversion. -/
def reverseOrder (a b : Nat) : Prop := b ≤ a

elab "#contradiction_partners" : command => liftTermElabM do
  let original ← interface
  let roots := [``GE.ge, ``GT.gt, ``LT.lt, ``instLTNat, ``reverseOrder, ``And.left]
  let i ← interfaceFromRoots (← getEnv) (roots.foldl (·.insert ·) original.signature)
    original.closers original.eliminators
  let i := {i with rawKinds := original.rawKinds.insert `«term_>_»}
  let (vars, a) ← (addVariable {} `a nat).run' {}
  let (vars, b) ← (addVariable vars `b nat).run' {}
  let formula (text : String) : TermElabM Expr := withLCtx vars #[] do
    let stx ← Lean.ofExcept (Lean.Parser.runParserCategory (← getEnv) `term text)
    instantiateMVars (← elabTermAndSynthesize stx (some (.sort .zero)))
  for (partner, negated, refusal) in #[
      ("b ≤ a", "a ≥ b", none), ("b < a", "a > b", none), ("b ≤ a", "b ≤ a", none),
      ("b ≤ a ∧ a = a", "a ≥ b", none),
      ("b < a", "a ≥ b", some "does not contradict h"),
      ("b ≤ a", "reverseOrder a b", some "does not contradict h")] do
    let (ctx, _) ← (addVariable vars `h (← formula partner)).run' {}
    let goal ← withLCtx vars #[] do mkArrow (mkNot (← formula negated)) (← mkEq a b)
    let text := s!"Theorem partners\n  Let a, b ∈ ℕ\n  Suppose {partner}, and call this h\n  Then ¬ ({negated}) → a = b\nProof\n  Suppose ¬ ({negated}), and call this hn\n  By hn, ¬ ({negated}), which contradicts h := hn\n"
    checkText refusal s!"{negated} against {partner}" i text goal ctx
    let standalone := text.replace ", which contradicts h := hn" " := hn\n  This contradicts h"
    checkText refusal s!"{negated} against {partner}" i standalone goal ctx
    let quote := s!"‹{partner}›"
    let quoted := (standalone.replace ", and call this h\n" "\n").replace "contradicts h" s!"contradicts {quote}"
    checkText refusal s!"S41 quoted partner {partner}" i quoted goal ctx


#contradiction_partners

elab "#listed_contradictions" : command => liftTermElabM do
  let i ← interface
  let p := Lean.mkConst ``P
  let q := Lean.mkConst ``Q
  let neg := mkNot (mkAnd p q)
  let cases := #[
    ("¬ (P ∧ Q)", neg, "P", p, "Q", q, none),
    ("P", p, "¬ (P ∧ Q)", neg, "Q", q, none),
    ("P", p, "Q", q, "¬ (P ∧ Q)", neg, none),
    ("¬ P", mkNot p, "P", p, "Q", q, some "cited fact does not occur"),
    ("¬ (Q ∧ P)", mkNot (mkAnd q p), "P", p, "Q", q, some "no cited fact negates the others"),
    ("P", p, "P", p, "Q", q, some "no cited fact negates the others")]
  for (latest, h, first, x, second, y, refusal) in cases do
    let (ctx, _) ← (addVariable {} `x x).run' {}
    let (ctx, _) ← (addVariable ctx `y y).run' {}
    let (ctx, _) ← (addVariable ctx `h h).run' {}
    let header := s!"Theorem listed\n  Suppose {first}, and call this x\n  Suppose {second}, and call this y\n  Suppose {latest}, and call this h\n  Then Q\nProof\n"
    for (form, ending) in #[("standalone", s!"By h, we have {latest} := h\n  This contradicts x and y"),
                            ("ending", s!"By h, we have {latest}, which contradicts x and y\n    := h")] do
      checkText refusal s!"S41 {form}, {latest} with {first} and {second}" i
        (header ++ "  " ++ ending ++ "\n") q ctx

#listed_contradictions

run_cmd liftTermElabM do
  let env ← getEnv
  let original ← interface
  let instanceUse ← Term.elabTerm (← `(fun {p q r : Prop} (a : p ↔ q) (b : q ↔ r) => Trans.trans a b)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let roots := (`Iff.trans :: `Iff.intro :: (← instantiateMVars instanceUse).getUsedConstants.toList)
    |>.foldl (·.insert ·) original.signature
  let book ← interfaceFromRoots env roots #[{name := `trans, theory := #[``Iff.trans]}] #[]
  let book := {book with rawKinds := original.rawKinds.insert `«term_↔_»}
  let text := "Theorem equivalence\n  Then 0 = 0\nProof\n  We have 1 = 1 ↔ 2 = 2\n                    := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩\n                ↔ 3 = 3\n                    := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩\n  Hence 0 = 0, as desired\n    := And.left (And.intro rfl this)\n"
  let goal ← mkEq (mkNatLit 0) (mkNatLit 0)
  checkText none "equivalence chain" book text goal (producer := produceGeneral env)
  checkText none "first proposition before equivalence" book
    (text.replace "We have 1 = 1 ↔ 2 = 2" "We have 1 = 1\n                ↔ 2 = 2") goal (producer := produceGeneral env)
  let quantifiedRoots := [``Exists, ``Exists.intro, ``Fin, ``Fin.elim0].foldl (·.insert ·) roots
  let quantified ← interfaceFromRoots env quantifiedRoots #[{name := `trans, theory := #[``Iff.trans]}] #[]
  let quantified := {quantified with rawKinds := (book.rawKinds.union pilotRawKinds).insert ``Lean.Parser.Term.prop}
  let first := "We have ∃ x : ℕ, x = 0\n                ↔ 2 = 2\n                    := ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, rfl⟩⟩"
  let displayed := text.replace "We have 1 = 1 ↔ 2 = 2\n                    := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩" first
  checkText none "equivalence from a displayed existential" quantified displayed goal (producer := produceGeneral env)
  let oneLink := displayed.replace "                ↔ 3 = 3\n                    := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩\n" ""
  checkText none "two lines forming one equivalence" quantified oneLink goal (producer := produceGeneral env)
  let (ctx, _) ← (addVariable {} `U (← mkArrow (mkApp (Lean.mkConst ``Fin) (mkNatLit 0)) (.sort .zero))).run' {}
  let universal := (oneLink.replace "  Then 0 = 0\n" "  Let U : Fin 0 → Prop\n  Then 0 = 0\n").replace first
    "We have ∀ x : Fin 0, U x\n                ↔ 0 = 1\n                    := fun x ↦ Fin.elim0 x"
  checkText (some "Type mismatch") "the displayed universal is the left operand of equivalence"
    quantified universal goal ctx (producer := produceGeneral env)
  let mixedUse ← Term.elabTerm (← `(fun {p q r : Prop} (a : p ↔ q) (b : q = r) => Trans.trans a b)) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let mixedRoots := (`propext :: (← instantiateMVars mixedUse).getUsedConstants.toList).foldl (·.insert ·) roots
  let mixed ← interfaceFromRoots env mixedRoots #[{name := `trans, theory := #[``Iff.trans, ``propext]}] #[]
  let mixed := {mixed with rawKinds := book.rawKinds}
  let mixedText := text.replace "↔ 3 = 3" "= (3 = 3)"
  checkText (some "explicit fields") "equality link with an equivalence witness" mixed
    mixedText goal (producer := produceGeneral env)
  let corrected := mixedText.replace "= (3 = 3)\n                    := ⟨" "= (3 = 3)\n                    := propext ⟨"
  checkText none "equivalence continued by equality" mixed corrected goal (producer := produceGeneral env)
  checkText (some "infix") "prefix first link" book
    (text.replace "1 = 1 ↔ 2 = 2" "Iff (1 = 1) (2 = 2)") goal (producer := produceGeneral env)

end ArtaCore.Input.ClauseReadingControls
