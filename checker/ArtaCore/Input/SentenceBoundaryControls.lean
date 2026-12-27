import ArtaCore.Input.ParserRun

/-! Manuscripts exercising the reader's refusal paths. Each refusal
pins its rule, and each positive traverses production, kernel checking,
strict artifact replay and the independently parsed surface premises. -/
namespace ArtaCore.Input.SentenceBoundaryControls
open Lean Meta Elab Term Command

private def impossible : Prop := False

private def compose (_ : Name) (ctx : Telescope) (facts : Array Expr) (goal : Expr) : TermElabM Expr :=
  withLCtx ctx #[] do
    let some first := facts[0]? | mkEqRefl (← whnf goal).getAppArgs[1]!
    (facts.extract 1 facts.size).foldlM (fun chain fact => mkEqTrans chain fact) first

private def checkText (refusal : Option String) (label : String) (interface : Interface)
    (source : String) (goal : Expr) (ctx : Telescope := {}) (observe : Bool := false) : TermElabM Unit := do
  let saved ← Term.saveState
  let failure ← try
    withLCtx ctx #[] do
      let parsed ← Parser.parseProof source (some (interface, goal))
      let base : ArtaCore.Context := {
        interface, signature := interface.signature, telescope := ctx, leaves := #[], recordDerivation := true }
      let (_, supplied) ← (checkProof {base with producer := some compose} parsed.proof goal).run {}
      let leaves := supplied.generatedLeaves.map fun (path, term) => ({path, term} : Leaf)
      let frozen ← (produceContext {base with leaves} (fun c => checkProof c parsed.proof goal)).run' {}
      let result ← (checkProof frozen parsed.proof goal).run' {}
      let xs := ctx.foldl (init := #[]) fun values d => values.push d.toExpr
      let type := ctx.mkForall xs goal false
      let term := ctx.mkLambda xs result.term false
      match interface.ambient.addDeclCore 0 0 (.thmDecl {
          name := `ArtaCore.BoundaryEvidence, levelParams := [], type, value := term}) none with
      | .error e => throwError "kernel: {e.toMessageData {}}"
      | .ok _ => pure ()
      let (_, checked) ← (checkArtifact frozen parsed.proof goal type term).run {}
      Parser.validateControlSurface interface ctx parsed checked.judgments
      if observe then
        let native ← IO.mkRef #[]
        let (_, nodes) ← withoutModifyingState <| withCurrHeartbeats <|
          Observation.capture [] interface.results
            (fun context => Parser.readFormula (Parser.readingContext interface context))
            parsed checked goal native
        let [node] := nodes.toList | throwError "expected one observed cases node"
        unless node.form == Arta.Reading.derived "6.12" 2 && node.rule == some "cases" &&
            node.children.size == 2 && node.readings.size == 5 do
          throwError "unexpected observed cases reading: form={node.form}, rule={node.rule}, children={node.children.size}, readings={node.readings.size}"
      if refusal.isNone then fuzzRecords s!"boundary-{parsed.theoremName}" frozen parsed.proof goal type term
    pure none
  catch e => pure (some (← e.toMessageData.toString))
  finally saved.restore (restoreInfo := true)
  match refusal, failure with
  | none, none => logInfo m!"BOUNDARY_ACCEPTED/{label}"
  | some expected, some actual =>
    unless actual.contains expected do throwError "{label}: expected {expected}, got {actual}"
    logInfo m!"BOUNDARY_REFUSED/{label}: {expected}"
  | none, some actual => throwError "{label}: {actual}"
  | some expected, none => throwError "{label}: accepted, expected {expected}"

elab "#boundary_p1surface" : command => liftTermElabM do
  let env ← getEnv
  let roots : Signature := [``impossible, ``True, ``True.intro, ``False, ``Eq, ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat,
    ``instOfNatNat, ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices, ``Not, ``And, ``And.intro, ``Or,
    ``Eq.symm, ``HAdd.hAdd, ``instHAdd, ``instAddNat, ``Nat.add].foldl (·.insert ·) {}
  let interface ← interfaceFromRoots env roots #[] #[]
  let truth := Lean.mkConst ``True
  let eqZero ← mkAppM ``Eq #[mkNatLit 0, mkNatLit 0]
  let falseImp := Expr.forallE `h (Lean.mkConst ``impossible) (← mkEq (toExpr 0) (toExpr 0)) .default
  -- Semantics lines 961-963: a book never writes True or False as a claim, a hypothesis or a
  -- statement, and the specified checker refuses a text that does so.
  checkText (some "a claim, hypothesis or statement") "statement and claim `True`" interface
    "Theorem true_statement\n  Then True\nProof\n  Then True, as desired\n    := True.intro\n" truth
  checkText (some "a claim, hypothesis or statement") "intermediate claim `True`" interface
    "Theorem intermediate_true\n  Then 0 = 0\nProof\n  We have True\n    := True.intro\n  Then 0 = 0, as desired\n    := (fun (_ : True) ↦ (rfl : 0 = 0)) this\n" eqZero
  checkText (some "a claim, hypothesis or statement") "hypothesis `False`" interface
    "Theorem false_hypothesis\n  Then impossible → 0 = 0\nProof\n  Suppose False\n  Then 0 = 0, as desired\n    := rfl\n" falseImp
  checkText none "control: no True or False written" interface
    "Theorem reflexive_equality\n  Then 0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n" eqZero
  checkText (some "tactic blocks are forbidden") "stated applies to the theorem's own formula" interface
    "Theorem tactic_in_statement\n  Then (by exact (0 = 0) : Prop)\nProof\n  Then 0 = 0, as desired := rfl\n" eqZero
#boundary_p1surface

elab "#boundary_p2surface" : command => liftTermElabM do
  let env ← getEnv
  let roots : Signature := [``True, ``True.intro, ``False, ``Eq, ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat,
    ``instOfNatNat, ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices, ``Not, ``And, ``And.intro, ``Or,
    ``Eq.symm, ``HAdd.hAdd, ``instHAdd, ``instAddNat, ``Nat.add].foldl (·.insert ·) {}
  let interface ← interfaceFromRoots env roots #[] #[]
  let eqZero ← mkAppM ``Eq #[mkNatLit 0, mkNatLit 0]
  -- invisible and bidirectional characters are refused anywhere, comments included.
  checkText (some "U+202E") "U+202E inside a comment" interface
    "Theorem bidi_comment\n  Then 0 = 0\nProof\n  -- \u202e reversed\n  Then 0 = 0, as desired\n    := rfl\n" eqZero
  checkText (some "U+200B") "U+200B inside a comment" interface
    "Theorem zero_width_comment\n  Then 0 = 0\nProof\n  -- zero\u200bwidth\n  Then 0 = 0, as desired\n    := rfl\n" eqZero
  -- `By this, q`: the latest fact joins the cited facts (accepted when it occurs).
  checkText none "By this at a fact that occurs" interface
    "Theorem cited_fact\n  Then 0 = 0\nProof\n  We have 0 = 0\n    := rfl\n  By this, 0 = 0, as desired\n    := this\n" eqZero
#boundary_p2surface

elab "#boundary_p3surface" : command => liftTermElabM do
  let env ← getEnv
  let roots : Signature := [``True, ``True.intro, ``False, ``Eq, ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat,
    ``instOfNatNat, ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices, ``Not, ``And, ``And.intro, ``Or,
    ``Eq.symm, ``Eq.trans, ``HAdd.hAdd, ``instHAdd, ``instAddNat, ``Nat.add, ``of_not_not,
    ``ArtaCore.Rule.choose, ``Exists, ``congrArg, ``GE.ge, ``LE.le, ``instLENat, ``Nat.le, ``Nat.le_refl].foldl (·.insert ·) {}
  let interface ← interfaceFromRoots env roots #[{name := `trans, theory := #[``Nat.le_refl]}] #[]
  let eqZero ← mkAppM ``Eq #[mkNatLit 0, mkNatLit 0]
  -- Semantics lines 293-295 and 617: the text never writes a label the elaborator generates;
  -- generated names fail raw(t). generated names are hygienic.
  checkText (some "unresolved identifier artaParsed0") "justification names a generated label" interface
    "Theorem generated_justification_name\n  Then 0 = 0\nProof\n  We have 0 = 0\n    := rfl\n  Then 0 = 0, as desired\n    := artaParsed0\n" eqZero
  checkText (some "cannot resolve citation") "citation names a generated label" interface
    "Theorem generated_citation_name\n  Then 0 = 0\nProof\n  We have 0 = 0\n    := rfl\n  By artaParsed0, 0 = 0, as desired\n    := artaParsed0\n" eqZero
  checkText none "control: the same proof by `this`" interface
    "Theorem latest_fact\n  Then 0 = 0\nProof\n  We have 0 = 0\n    := rfl\n  Then 0 = 0, as desired\n    := this\n" eqZero
  -- chains are aligned.
  checkText none "control: aligned chain" interface
    "Theorem aligned_chain\n  Then 0 = 0\nProof\n  Then 0 = 0\n           := rfl\n         = 0, as desired\n           := rfl\n" eqZero
  checkText (some "chain links are not aligned") "chain whose links are not aligned" interface
    "Theorem misaligned_chain\n  Then 0 = 0\nProof\n  Then 0 = 0\n           := rfl\n     = 0, as desired\n           := rfl\n" eqZero
#boundary_p3surface

elab "#boundary_p4induction" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := NameSet.ofList [``Nat.recAux, ``Nat.rec, ``Nat, ``Eq, ``Eq.refl, ``Rule.note, ``congrArg,
    ``Eq.trans, ``HAdd.hAdd, ``instHAdd, ``OfNat.ofNat, ``instOfNatNat, ``instAddNat]
  let signature ← match closure ambient roots with
    | .ok s => pure s
    | .error message => throwError "{message}"
  let interface : Interface := {
    ambient, signature, base := signature, results := signature,
    rawKinds := pilotRawKinds, eliminators := Parser.inductionEliminators }
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let goal ← mkEq n n
    let initial ← getLCtx
    -- `unusedFact` mentions the target, so it joins Δ and is passed through ⟨Δ⟩, but no arm uses its copy.
    let unusedThroughDelta (principle : String) :=
      s!"Theorem unused_induction_fact\n  Then n = n\nProof\n  We have n = n\n    := Eq.refl n\n  We use induction on n{principle}\n  Case 0\n    Then 0 = 0 := Eq.refl 0\n  Case n + 1\n    Then n + 1 = n + 1 := congrArg Nat.succ (ih (Eq.refl n))\n"
    let usedThroughDelta (principle : String) :=
      s!"Theorem cited_induction_fact\n  Then n = n\nProof\n  We have n = n, and call this usedFact\n    := Eq.refl n\n  We use induction on n{principle}\n  Case 0\n    By usedFact, 0 = 0 := usedFact\n  Case n + 1\n    Then n + 1 = n + 1 := congrArg Nat.succ (ih (Eq.refl n))\n"
    checkText (some "unused after normalization") "Nat.recAux: a claim that reaches the term only through ⟨Δ⟩" interface
      (unusedThroughDelta "") goal initial
    checkText (some "unused after normalization") "control Nat.rec: the same text, principle a kernel recursor" interface
      (unusedThroughDelta " using Nat.rec") goal initial
    checkText none "control: a claim an arm uses, by Nat.recAux" interface
      (usedThroughDelta "") goal initial
#boundary_p4induction

elab "#boundary_p5names" : command => liftTermElabM do
  let env ← getEnv
  let roots : Signature := [``True, ``True.intro, ``False, ``Eq, ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat,
    ``instOfNatNat, ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices, ``Not, ``And, ``And.intro, ``Or,
    ``Eq.symm, ``Eq.trans, ``HAdd.hAdd, ``instHAdd, ``instAddNat, ``Nat.add, ``LE.le, ``instLENat, ``Nat.le,
    ``Nat.le_refl, ``id, ``congrArg].foldl (·.insert ·) {}
  let interface ← interfaceFromRoots env roots #[{name := `trans, theory := #[]}] #[]
  let eqZero ← mkAppM ``Eq #[mkNatLit 0, mkNatLit 0]
  let leZero ← mkAppM ``LE.le #[mkNatLit 0, mkNatLit 0]
  -- V5, spec "A name is visibly used": a name a clause gives must be cited by a visible sentence.
  checkText (some "no sentence cites the name") "a name used only inside a justification" interface
    "Theorem justification_only_name\n  Then 0 = 0\nProof\n  We have 0 = 0, and call this h\n    := rfl\n  Then 0 = 0, as desired\n    := h\n" eqZero
  checkText none "control: the name is cited by a sentence" interface
    "Theorem cited_claim_name\n  Then 0 = 0\nProof\n  We have 0 = 0, and call this h\n    := rfl\n  By h, 0 = 0, as desired\n    := h\n" eqZero
  -- V5, spec "Implicit names": `ih` and `this` are names the text may not choose.
  checkText (some "reserved name: `ih`") "a claim named `ih`" interface
    "Theorem reserved_induction_name\n  Then 0 = 0\nProof\n  We have 0 = 0, and call this ih\n    := rfl\n  By ih, 0 = 0, as desired\n    := ih\n" eqZero
  checkText (some "reserved name: `this`") "a claim named `this`" interface
    "Theorem reserved_fact_name\n  Then 0 = 0\nProof\n  We have 0 = 0, and call this this\n    := rfl\n  By this, 0 = 0, as desired\n    := this\n" eqZero
  -- V9, spec "One spelling per symbol": ASCII alternatives are refused in ArtaReader text.
  checkText (some "is refused") "`<=`" interface
    "Theorem ascii_inequality\n  Then 0 ≤ 0\nProof\n  Then 0 <= 0, as desired\n    := Nat.le_refl 0\n" leZero
  checkText (some "is refused") "`fun x => x` and `λ`" interface
    "Theorem lambda_spellings\n  Then 0 = 0\nProof\n  We have (fun (x : ℕ) => x) 0 = 0, and call this k\n    := rfl\n  By k, 0 = 0, as desired\n    := k\n" eqZero
  checkText (some "is refused") "`->` in a formula" interface
    "Theorem ascii_implication\n  Then 0 = 0\nProof\n  We have (0 = 0 -> 0 = 0), and call this k\n    := id\n  By k, 0 = 0, as desired\n    := k rfl\n" eqZero
  checkText (some "is refused") "`forall` in a formula" interface
    "Theorem ascii_universal\n  Then 0 = 0\nProof\n  We have forall (n : ℕ), n = n, and call this k\n    := fun n => rfl\n  By k, 0 = 0, as desired\n    := k 0\n" eqZero
  -- V9, spec "Types only by phrases": ArtaReader text never mentions `Type`.
  checkText (some "is refused") "`Type` in a formula" interface
    "Theorem universe_keyword\n  Then 0 = 0\nProof\n  We have (fun (T : Type) => T) ℕ = ℕ, and call this k\n    := rfl\n  By k, 0 = 0, as desired\n    := congrArg (fun (_ : Type) => (0 : ℕ)) k\n" eqZero
#boundary_p5names

elab "#boundary_p6rejections" : command => liftTermElabM do
  let env ← getEnv
  let roots : Signature := [``Bool, ``Bool.true, ``Bool.false, ``And.left, ``True, ``True.intro, ``False, ``Eq, ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat,
    ``instOfNatNat, ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices, ``Not, ``And, ``And.intro, ``Or, ``Or.elim, ``absurd,
    ``Eq.symm, ``Eq.trans, ``HAdd.hAdd, ``instHAdd, ``instAddNat, ``Nat.add, ``Classical.em].foldl (·.insert ·) {}
  let orElim : Eliminator := { name := ``Or.elim, cases := #[(`inl, 1), (`inr, 1)], positions := #[0, 1, 2, 5, 3, 4] }
  let interface ← interfaceFromRoots env roots #[{name := `trans, theory := #[]}] #[orElim]
  let eqZero ← mkAppM ``Eq #[mkNatLit 0, mkNatLit 0]
  let eqOne ← mkAppM ``Eq #[mkNatLit 0, mkNatLit 1]
  let boolGoal := Expr.forallE `b (mkConst ``Bool) eqZero .default
  let boolCases (cases subject : String) :=
    s!"Theorem boolcase\n  Then ∀ b : Bool, 0 = 0\nProof\n  Let b ∈ Bool\n  We consider the cases {cases}\n  Case {subject}\n    Then 0 = 0, as desired := And.left (And.intro rfl this)\n  Case ¬ ({subject})\n    Then 0 = 0, as desired := And.left (And.intro rfl this)\n"
  checkText (some "outside the indexed grammar: constructor cases on a data variable (case analysis)")
    "constructor cases on a Boolean variable" interface (boolCases "of b" "b") boolGoal
  checkText none "excluded middle on the equality b = true" interface
    (boolCases "b = true and ¬ (b = true)" "b = true") boolGoal
  -- R2: `Let x ∈ S` does not end the argument, so the heading's fact counts for `Hence`.
  let (ctxA, _) ← (addVariable {} `ha eqZero).run' {}
  let forallK : Expr := .forallE `k (Lean.mkConst ``Nat) eqZero .default
  checkText none "Hence after `Let k ∈ ℕ` uses the heading's fact" interface
    "Theorem membership_binder_fact\n  Then ∀ k : ℕ, 0 = 0\nProof\n  Let k ∈ ℕ\n  Hence 0 = 0, as desired\n    := ha\n" forallK ctxA
  checkText (some "Hence has no normalized fact") "control: Hence after `Let k : ℕ`, a variable alone" interface
    "Theorem typed_binder_fact\n  Then ∀ k : ℕ, 0 = 0\nProof\n  Let k : ℕ\n  Hence 0 = 0, as desired\n    := ha\n" forallK ctxA
  -- R8: `By x`, x a local definition: x or x_def occurs.
  checkText none "citing a local definition" interface
    "Theorem cited_definition\n  Then 0 = 0\nProof\n  Let x = 0\n  By x, x = 0, as desired\n    := x_def\n" eqZero
  -- C9: `φ, a contradiction` closes any goal.
  let notEq ← mkAppM ``Not #[eqZero]
  let (ctxB, _) ← (addVariable {} `hn notEq).run' {}
  checkText none "a contradiction closes a goal that is not False" interface
    "Theorem contradiction_goal\n  Then 0 = 1\nProof\n  We have 0 = 0, a contradiction\n    := rfl\n" eqOne ctxB
  -- S21: arms may come in any order. Γ = p q r : Prop, hor : p ∨ q, hp : p → r, hq : q → r.
  let propT := Expr.sort .zero
  let (ctxC, r) ← (do
    let (c1, p) ← addVariable {} `p propT
    let (c2, q) ← addVariable c1 `q propT
    let (c3, r) ← addVariable c2 `r propT
    let orTy ← withLCtx c3 #[] <| mkAppM ``Or #[p, q]
    let (c4, _) ← addVariable c3 `hor orTy
    let (c5, _) ← addVariable c4 `hp (.forallE `h p r .default)
    let (c6, _) ← addVariable c5 `hq (.forallE `h q r .default)
    return (c6, r)).run' {}
  checkText none "control: arms in the listed order" interface
    "Theorem ordered_cases\n  Then r\nProof\n  We consider the cases p and q\n    := hor\n  Case p\n    Then r, as desired\n      := hp this\n  Case q\n    Then r, as desired\n      := hq this\n" r ctxC (observe := true)
  checkText none "arms in another order" interface
    "Theorem reordered_cases\n  Then r\nProof\n  We consider the cases p and q\n    := hor\n  Case q\n    Then r, as desired\n      := hq this\n  Case p\n    Then r, as desired\n      := hp this\n" r ctxC (observe := true)
  let (ctxNested, rNested) ← (do
    let (c1, p) ← addVariable {} `p propT
    let (c2, q) ← addVariable c1 `q propT
    let (c3, r) ← addVariable c2 `r propT
    let qpTy ← withLCtx c3 #[] <| mkAppM ``Or #[q, p]
    let orTy ← withLCtx c3 #[] <| mkAppM ``Or #[p, qpTy]
    let (c4, _) ← addVariable c3 `hor orTy
    let (c5, _) ← addVariable c4 `hp (.forallE `h p r .default)
    let (c6, _) ← addVariable c5 `hq (.forallE `h qpTy r .default)
    return (c6, r)).run' {}
  checkText none "listed cases with nested disjunction in second formula" interface
    "Theorem nested_or_cases\n  Then r\nProof\n  We consider the cases p and (q ∨ p)\n    := hor\n  Case p\n    Then r, as desired\n      := hp this\n  Case (q ∨ p)\n    Then r, as desired\n      := hq this\n" rNested ctxNested (observe := true)
#boundary_p6rejections

elab "#boundary_p7capture" : command => liftTermElabM do
  let env ← getEnv
  let roots : Signature := [``True, ``True.intro, ``Eq, ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat, ``instOfNatNat,
    ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices, ``congrArg, ``Eq.symm, ``Eq.trans, ``HAdd.hAdd, ``instHAdd,
    ``instAddNat, ``Nat.add, ``LE.le, ``instLENat, ``Nat.le, ``Nat.add_comm].foldl (·.insert ·) {}
  let interface ← interfaceFromRoots env roots #[{name := `trans, theory := #[]}] #[]
  -- Γ = a b y : ℕ, h : a = b.
  let (ctx, a, b, y) ← (do
    let (c1, a) ← addVariable {} `a (Lean.mkConst ``Nat)
    let (c2, b) ← addVariable c1 `b (Lean.mkConst ``Nat)
    let (c3, y) ← addVariable c2 `y (Lean.mkConst ``Nat)
    let hTy ← withLCtx c3 #[] <| mkEq a b
    let (c4, _) ← addVariable c3 `h hTy
    return (c4, a, b, y)).run' {}
  let doubled ← withLCtx ctx #[] <| mkEq (mkNatAdd a a) (mkNatAdd b b)
  let added ← withLCtx ctx #[] <| mkEq (mkNatAdd a y) (mkNatAdd b y)
  -- `Adding t to both sides of a = b` gives `a + t = b + t`, with t the written term.
  checkText (some "Type mismatch") "Adding (y : ℕ) where y is a variable of Γ, claim `a + a = b + b`" interface
    "Theorem doubled_summands\n  Then a + a = b + b\nProof\n  Adding (y : ℕ) to both sides of the equation above gives a + a = b + b\n    := this\n  Then a + a = b + b, as desired\n    := this\n" doubled ctx
  checkText none "control EXPECT-ACCEPT: Adding (y : ℕ), the claim the rule gives, `a + y = b + y`" interface
    "Theorem stated_sum\n  Then a + y = b + y\nProof\n  Adding (y : ℕ) to both sides of the equation above gives a + y = b + y\n    := this\n  Then a + y = b + y, as desired\n    := this\n" added ctx
  checkText none "Adding y, a variable of Γ" interface
    "Theorem variable_summand\n  Then a + y = b + y\nProof\n  Adding y to both sides of the equation above gives a + y = b + y\n    := this\n  Then a + y = b + y, as desired\n    := this\n" added ctx
  checkText none "control: the operand is not named y" interface
    "Theorem renamed_operand\n  Then a + 1 = b + 1\nProof\n  Adding 1 to both sides of the equation above gives a + 1 = b + 1\n    := this\n  Then a + 1 = b + 1, as desired\n    := this\n" (← withLCtx ctx #[] <| mkEq (mkNatAdd a (mkNatLit 1)) (mkNatAdd b (mkNatLit 1))) ctx
  -- the fact operated on is the one the sentence names; "the inequality above"
  -- is the latest inequality, c ≤ d here, not the latest equation a = b.
  let (ctx2, a2, b2) ← (do
    let (c1, a) ← addVariable {} `a (Lean.mkConst ``Nat)
    let (c2, b) ← addVariable c1 `b (Lean.mkConst ``Nat)
    let (c3, c) ← addVariable c2 `c (Lean.mkConst ``Nat)
    let (c4, d) ← addVariable c3 `d (Lean.mkConst ``Nat)
    let eqTy ← withLCtx c4 #[] <| mkEq a b
    let (c5, _) ← addVariable c4 `heq eqTy
    let leTy ← withLCtx c5 #[] <| mkAppM ``LE.le #[c, d]
    let (c6, _) ← addVariable c5 `hle leTy
    return (c6, a, b)).run' {}
  let plusOne ← withLCtx ctx2 #[] <| mkEq (mkNatAdd a2 (mkNatLit 1)) (mkNatAdd b2 (mkNatLit 1))
  checkText (some "outside the indexed grammar: adding a term to both sides of an inequality (operations)") "Adding 1 to both sides of the inequality above, claim about the equation" interface
    "Theorem inequality_as_equation\n  Then a + 1 = b + 1\nProof\n  Adding 1 to both sides of the inequality above gives a + 1 = b + 1\n    := this\n  Then a + 1 = b + 1, as desired\n    := this\n" plusOne ctx2
  checkText none "control: the sentence says the equation above" interface
    "Theorem stated_equation\n  Then a + 1 = b + 1\nProof\n  Adding 1 to both sides of the equation above gives a + 1 = b + 1\n    := this\n  Then a + 1 = b + 1, as desired\n    := this\n" plusOne ctx2
  -- The operation derives f a = f b, and the claim q then
  -- follows from it by its own justification; q need not be the derived fact itself.
  let swapped ← withLCtx ctx2 #[] <| mkEq (mkNatAdd (mkNatLit 1) a2) (mkNatAdd (mkNatLit 1) b2)
  checkText none "the claim follows from the derived fact by its own justification" interface
    "Theorem justified_sum\n  Then 1 + a = 1 + b\nProof\n  Adding 1 to both sides of the equation above gives 1 + a = 1 + b\n    := Eq.trans (Nat.add_comm 1 a) (Eq.trans this (Nat.add_comm b 1))\n  Then 1 + a = 1 + b, as desired\n    := this\n" swapped ctx2
#boundary_p7capture

def guarded (n : Nat) (_h : n ≠ 0 := by assumption) : Nat := n

elab "#boundary_carried_facts" : command => liftTermElabM do
  let env ← getEnv
  let roots : Signature := {``Nat, ``guarded, ``Eq, ``Eq.refl, ``rfl, ``Ne, ``OfNat.ofNat, ``instOfNatNat}
  let interface ← interfaceFromRoots env roots #[] #[]
  withLocalDeclD `n (Lean.mkConst ``Nat) fun n => do
    let nonzero ← mkAppM ``Ne #[n, mkNatLit 0]
    withLocalDeclD `h nonzero fun h => do
      let goal ← mkEq (mkApp2 (Lean.mkConst ``guarded) n h) n
      checkText none "a stated autoParam carries the exact local fact" interface
        "Theorem stated_parameter\n  Then guarded n = n\nProof\n  Then guarded n = n, as desired := rfl\n" goal (← getLCtx)
  let eqZero ← mkEq (mkNatLit 0) (mkNatLit 0)
  let refl ← mkEqRefl (mkNatLit 0)
  withLetDecl `pf eqZero refl fun pf => do
    checkText (some "carried proof argument is a definition") "requires a fact for each argument of equality" interface
      "Theorem carried_definition\n  Then pf = pf\nProof\n  Then pf = pf, as desired := rfl\n" (← mkEq pf pf) (← getLCtx)
#boundary_carried_facts

end ArtaCore.Input.SentenceBoundaryControls
