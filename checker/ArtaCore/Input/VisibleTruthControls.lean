import ArtaCore.Input.ParserRun

/-! A book never writes `True` or `False` as a claim, a hypothesis or a statement, however spelled: the check reads the formula as
Lean expands its notations, so `⊥` in `Prop` and a notation expanding exactly to `False` are
visible `False` too. The checker decides it at the native reading of each authored subterm.

* A heading `Let`'s `such that False`.
* `⊤` and `⊥` in `Prop`, as statement, hypothesis and claim.
* A labelled part `(a) True`, `if True, then …`, `Choose … such
  that True`, and a part heading `Proof that True`.
* Further examples include a word quantifier's condition, `if p, then True`, a notation
  expanding exactly to `False`, and `@Bot.bot Prop _`.
* Lean's Boolean `==` stated where a proposition is meant, alone or joined
  by a connective (a shape not tried); its control compares the Boolean, `(0 == 0) = true`.
* Controls: a notation hiding `False` inside a larger expansion, and
  each slot with an ordinary formula, are accepted. -/
namespace ArtaCore.Input.VisibleTruthControls
open Lean Meta Elab Term Command

/-- `True` by definition, not as written. -/
def T : Prop := True
def F : Prop := False
def Index : Type := Nat
def ignoreFunction {α : Type} (_ : α) : Prop := 0 = 0

abbrev Statement := Prop
def PlainStatement := Prop
instance : Bot PlainStatement := ⟨False⟩

/-- A notation expanding exactly to `False`. -/
notation "absurdity" => False
/-- A notation hiding `False` inside a larger expansion (not flagged). -/
notation "nope " p => p ∧ False
notation "truthTag " p => (p = p) ∧ True
notation "trueTest " b => (b = true) ∧ True
notation "provided " p => p → (0 : Nat) = 0

private def compose (_ : Name) (ctx : Telescope) (facts : Array Expr) (goal : Expr) : TermElabM Expr :=
  withLCtx ctx #[] do
    let some first := facts[0]? | mkEqRefl (← whnf goal).getAppArgs[1]!
    (facts.extract 1 facts.size).foldlM (fun chain fact => mkEqTrans chain fact) first

/-- The runners' pipeline on `source`, as `ClauseReadingControls.checkText` runs it. -/
private def checkText (refusal : Option String) (label : String) (interface : Interface)
    (source : String) (goal : Expr) (frozen : Telescope := {}) (headingOnly := false) : TermElabM Unit := do
  let saved ← Term.saveState
  let failure ← try
      let ctx ← try Parser.headingTelescope interface (← Parser.parseStatement source) frozen
        catch _ => pure frozen
      withLCtx ctx #[] <| withNewLocalInstances (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) 0 do
        Parser.verifyHeading interface (← Parser.parseStatement source) ctx goal
        if headingOnly then return
        let parsed ← Parser.parseProof source (some (interface, goal))
        let base : ArtaCore.Context := {
          interface, signature := interface.signature, telescope := ctx, leaves := #[], recordDerivation := true }
        let (_, supplied) ← (checkProof {base with producer := some compose} parsed.proof goal).run {}
        let leaves := supplied.generatedLeaves.map fun (path, term) => ({path, term} : Leaf)
        let frozenContext ← (produceContext {base with leaves} (fun c => checkProof c parsed.proof goal)).run' {}
        let result ← (checkProof frozenContext parsed.proof goal).run' {}
        let xs := ctx.foldl (init := #[]) fun values d => values.push d.toExpr
        let type := ctx.mkForall xs goal false
        let term := ctx.mkLambda xs result.term false
        match interface.ambient.addDeclCore 0 0 (.thmDecl {
            name := `ArtaCore.VisibleTruthEvidence, levelParams := [], type, value := term}) none with
        | .error e => throwError "kernel: {e.toMessageData {}}"
        | .ok _ => pure ()
        let (_, checked) ← (checkArtifact frozenContext parsed.proof goal type term).run {}
        Parser.validateParsedSurface interface ctx parsed checked.judgments
        if (← getOptions).getBool `artaCore.compareNative false then
          RecordFuzzer.verifyIndependent label checked.completedReadings
      pure none
    catch e => pure (some (← e.toMessageData.toString))
    finally saved.restore (restoreInfo := true)
  match refusal, failure with
  | none, none => logInfo m!"TRUTH_ACCEPTED/{label}"
  | some expected, some actual =>
    if actual.contains expected then logInfo m!"TRUTH_REFUSED/{label}: {expected}"
    else logError m!"{label}: expected {expected}, got {actual}"
  | none, some actual => logError m!"{label}: refused: {actual}"
  | some expected, none => logError m!"{label}: accepted, expected {expected}"

private def readProp (text : String) : TermElabM Expr := do
  let .ok stx := Lean.Parser.runParserCategory (← getEnv) `term text | throwError "parse: {text}"
  let value ← Term.withoutErrToSorry <| Term.elabType stx
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars value

private def baseRoots : List Name := [``True, ``True.intro, ``trivial, ``False, ``False.elim, ``Eq,
  ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat, ``instOfNatNat, ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices,
  ``Arta.Equivalent, ``Not, ``And, ``And.intro, ``And.left, ``And.right, ``Or, ``Eq.symm, ``Eq.trans, ``Exists, ``Exists.intro,
  ``id, ``congrArg, ``absurd, ``T, ``F, ``Index, ``ignoreFunction, ``Arta.Rule.eachChoice]

elab "#visible_truth" : command => liftTermElabM do
  let env ← getEnv
  let top ← readProp "(⊤ : Prop)"
  let bot ← readProp "(⊥ : Prop)"
  let roots := (top.getUsedConstants ++ bot.getUsedConstants).toList ++ baseRoots
  let i ← interfaceFromRoots env (roots.foldl (·.insert ·) {}) #[{name := `trans, theory := #[]}] #[]
  let kindOf (text : String) : TermElabM Name := do
    let .ok stx := Lean.Parser.runParserCategory env `term text | throwError "parse: {text}"
    return stx.getKind
  let kinds := [`«term⊥», `«term⊤», ``Lean.Parser.Term.prop, ← kindOf "absurdity", ← kindOf "nope 0 = 0", `«term∃_,_»,
    ← kindOf "truthTag True", ← kindOf "trueTest true", ← kindOf "provided True", `«term_∧_», `«term_=_»]
  let interface := {i with rawKinds := kinds.foldl (·.insert ·) i.rawKinds}
  let refused := some "may not be"
  let nat := Lean.mkConst ``Nat
  let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
  let zeroEqOne ← mkEq (mkNatLit 0) (mkNatLit 1)
  let quantified ← interfaceFromRoots env
    ((roots ++ [``ExistsUnique, ``Exists.elim]).foldl (·.insert ·) {}) #[] #[]
  let quantified := {quantified with rawKinds := interface.rawKinds.union pilotRawKinds}
  for (formula, proof) in [
      ("∃ h : True, (0 : ℕ) = 0", "⟨trivial, rfl⟩"),
      ("∃ (x : ℕ) (h : True), x = x", "⟨0, trivial, rfl⟩"),
      ("∃! h : True, (0 : ℕ) = 0", "⟨trivial, rfl, fun _ _ ↦ rfl⟩")] do
    checkText refused s!"{formula}" quantified
      s!"Theorem statement\n  Then {formula}\nProof\n  Then {formula}, as desired := {proof}\n"
      (← readProp formula)
  for (formula, proof) in [
      ("∃ h : False, (0 : ℕ) = 0", "this.elim fun h _ ↦ h.elim"),
      ("∃ (x : ℕ) (h : False), x = x", "this.elim fun _ hx ↦ hx.elim fun h _ ↦ h.elim"),
      ("∃! h : False, (0 : ℕ) = 0", "Exists.elim this fun h _ ↦ h.elim")] do
    let (ctx, _) ← (addVariable {} `h (← readProp formula)).run' {}
    checkText refused s!"Suppose {formula}" quantified
      s!"Theorem hypothesis\n  Suppose {formula}\n  Then 0 = 1\nProof\n  Then 0 = 1, as desired := {proof}\n"
      zeroEqOne ctx
  let valid := "∃ h : (0 : ℕ) = 0, (1 : ℕ) = 1"
  checkText none "propositional witness" quantified
    s!"Theorem witness\n  Then {valid}\nProof\n  Then {valid}, as desired := ⟨rfl, rfl⟩\n" (← readProp valid)
  let heading (expected : Option String) (formula : String) := do
    checkText expected s!"formula position {formula}" quantified
      s!"Theorem position\n  Then {formula}\nProof\n  Then 0 = 0 := rfl\n"
      (← readProp formula) (headingOnly := true)
  for quantifier in ["Exists", "ExistsUnique"] do
    for truth in ["True", "False"] do
      let refusal := some s!"may not be {truth}"
      heading refusal s!"{quantifier} (fun (h : {truth}) ↦ (0 : ℕ) = 0)"
      heading refusal s!"{quantifier} (α := {truth}) (fun h ↦ (0 : ℕ) = 0)"
      heading refusal s!"(@{quantifier} {truth}) (fun h ↦ (0 : ℕ) = 0)"
    -- A predicate need not reduce to a lambda. The domain still belongs to the quantifier.
    heading (some "may not be True") s!"∀ P : True → Prop, {quantifier} (α := True) P"
    heading none s!"{quantifier} (α := (0 : ℕ) = 0) (fun h ↦ (1 : ℕ) = 1)"
  -- Each formula states a truth value, and can also occur as a term in an equality.
  for formula in ["¬ False", "True ∧ (0 = 0)", "(0 = 0) ∨ False", "(0 = 0) ↔ True",
      "∀ h : True, (0 : ℕ) = 0", "∃ h : False, (0 : ℕ) = 0", "∃! n : ℕ, True",
      "Arta.Equivalent (List.cons False (List.cons True List.nil))"] do
    heading refused formula
    heading none s!"({formula}) = ({formula})"
  for sentence in ["Let P = ¬ False", "Remark: (¬ False) = (¬ False) := Eq.refl (¬ False)"] do
    checkText none s!"{sentence}" quantified
      s!"Theorem position\n  Then 0 = 0\nProof\n  {sentence}\n  Then 0 = 0, as desired := rfl\n" zeroEq
  for binder in ["h : True", "h ∈ True"] do
    checkText refused s!"choice domain {binder}" quantified
      s!"Theorem domain\n  Then 0 = 0\nProof\n  Choose {binder} such that 0 = 0 := ⟨True.intro, rfl⟩\n  Hence 0 = 0, as desired := this\n" zeroEq
  checkText refused "typed proof definition" quantified
    "Theorem annotation\n  Then 0 = 0\nProof\n  Let h : False → False = fun f ↦ f\n  Then 0 = 0, as desired := rfl\n" zeroEq
  checkText refused "pointwise choice range" quantified
    ("Theorem range\n  Then 0 = 0\nProof\n  Let G = ∀ i : ℕ, ∃ a : True, i = i\n" ++
     "  We have G, and call this hg := fun i ↦ ⟨True.intro, rfl⟩\n" ++
     "  For each i, choose A i : True such that i = i using hg := hg\n  Hence 0 = 0, as desired := this 0\n") zeroEq
  heading (some "may not be False") "@Exists (⊥ : Prop) (fun h ↦ (0 : ℕ) = 0)"
  heading none "id (¬ False)"
  let wordRoots := (roots ++ [``Exists.elim, ``Unit, ``Unit.unit, ``letFun]).foldl (·.insert ·) {}
  let words ← interfaceFromRoots env wordRoots #[] #[]
  let words := {words with rawKinds := words.rawKinds.union pilotRawKinds}
  for (word, separator, proof) in [
      ("there exists a unique", " such that ", "Exists.elim this (fun _ h ↦ False.elim (And.left h))"),
      ("there exists", " such that ", "Exists.elim this (fun _ h ↦ False.elim h)"),
      ("for all", ", ", "False.elim (this 0)")] do
    for binder in ["x : ℕ", "x ∈ ℕ"] do
      let premise := word ++ " " ++ binder ++ separator ++ "False"
      let (ctx, _) ← (addVariable {} `h (← readProp premise)).run' {}
      checkText refused s!"Suppose {premise}" words
        s!"Theorem word\n  Suppose {premise}\n  Then 0 = 1\nProof\n  Then 0 = 1, as desired := {proof}\n" zeroEqOne ctx
    let formula := word ++ " x : Unit" ++ separator ++ "True"
    let goal ← readProp formula
    checkText refused s!"conclusion {formula}" words
      s!"Theorem word\n  Then {formula}\nProof\n  Then 0 = 0 := rfl\n" goal (headingOnly := true)
    checkText refused s!"listed {formula}" words
      s!"Theorem listed\n  the following hold:\n    (a) {formula};\n    (b) 0 = 0\nProof\n  Then 0 = 0 := rfl\n"
      (mkAnd goal zeroEq) (headingOnly := true)
  let predicate := "Exists (show ℕ → Prop from fun _ ↦ True)"
  let wrappedKinds := [``Lean.Parser.Term.show, ``Lean.Parser.Term.fromTerm, ``Lean.Parser.Term.prop]
  let wrapped := {words with rawKinds := wrappedKinds.foldl (·.insert ·) words.rawKinds}
  checkText refused "ascribed existential predicate" wrapped
    s!"Theorem wrapped\n  Then {predicate}\nProof\n  Then 0 = 0 := rfl\n" (← readProp predicate) (headingOnly := true)
  for formula in ["Exists (id (fun _ : ℕ ↦ True))",
      "@Exists ℕ ((fun p : ℕ → Prop ↦ p) (fun _ ↦ False))"] do
    checkText none s!"authored predicate application {formula}" wrapped
      s!"Theorem wrapped\n  Then {formula}\nProof\n  Then 0 = 0 := rfl\n" (← readProp formula) (headingOnly := true)
  -- Check all four spellings against the same goal, including the legacy letFun form.
  let existential ← readProp "∃ _ : True, (0 : ℕ) = 0"
  for formula in ["Exists ((fun h ↦ (0 : ℕ) = 0) : True → Prop)",
      "Exists (show True → Prop from fun h ↦ (0 : ℕ) = 0)",
      "(show (True → Prop) → Prop from @Exists True) (fun h ↦ (0 : ℕ) = 0)",
      "letFun (@Exists True) (fun q ↦ q) (fun h ↦ (0 : ℕ) = 0)"] do
    checkText (some "may not be True") s!"wrapped domain {formula}" wrapped
      s!"Theorem wrapped\n  Then {formula}\nProof\n  Then 0 = 0 := rfl\n" existential (headingOnly := true)
  for (expected, formula) in [
      (refused, "Arta.Equivalent (show List Prop from List.cons (¬ False) List.nil)"),
      (refused, "∀ ps : List Prop, Arta.Equivalent (List.cons (¬ False) ps)"),
      (refused, "Arta.Equivalent (show List Prop from List.cons (@Exists True fun h ↦ (0 : ℕ) = 0) List.nil)"),
      (none, "Arta.Equivalent (id (List.cons (¬ False) List.nil))")] do
    checkText expected s!"formula position {formula}" wrapped
      s!"Theorem listed\n  Then {formula}\nProof\n  Then 0 = 0 := rfl\n" (← readProp formula) (headingOnly := true)
  for spelling in ["(⊥ : Statement)", "(⊥ : outParam Prop)", "(⊥ : PlainStatement)"] do
    let premise ← readProp spelling
    let roots := (roots ++ [``Statement, ``PlainStatement, ``outParam] ++ premise.getUsedConstants.toList)
    let book ← interfaceFromRoots env (roots.foldl (·.insert ·) {}) #[] #[]
    let (ctx, _) ← (addVariable {} `h premise).run' {}
    checkText refused s!"{spelling}" {book with rawKinds := interface.rawKinds}
      s!"Theorem carrier\n  Suppose {spelling}\n  Then 0 = 0\nProof\n  Then 0 = 0, as desired := rfl\n" zeroEq ctx
  let letBot := "Theorem localCarrier\n  Then T\nProof\n  Let P = Prop\n  We have (⊤ : P)\n    := trivial\n  Then T, as desired := this\n"
  checkText refused "let-bound carrier" interface letBot (mkConst ``T)
  for (formula, proof) in [("And True (0 = 0)", "⟨trivial, rfl⟩"), ("(And True) (0 = 0)", "⟨trivial, rfl⟩"),
      ("Or False (0 = 0)", "Or.inr rfl"), ("Iff True (0 = 0)", "⟨fun _ ↦ rfl, fun _ ↦ trivial⟩"),
      ("Not False", "id"), ("And (b := True) (a := 0 = 0)", "⟨rfl, trivial⟩"),
      ("provided True", "fun _ ↦ rfl")] do
    let goal ← readProp formula
    let book ← interfaceFromRoots env ((roots ++ [``Or.inr, ``Iff.intro] ++ goal.getUsedConstants.toList).foldl
      (·.insert ·) {}) #[] #[]
    checkText refused s!"prefix connective {formula}" {book with rawKinds := interface.rawKinds}
      s!"Theorem connective\n  Then {formula}\nProof\n  Then {formula}, as desired := {proof}\n" goal
  for (formula, proof) in [("id True", "trivial"), ("And (id True) (0 = 0)", "⟨trivial, rfl⟩"),
      ("True = True", "rfl"), ("truthTag True", "⟨rfl, trivial⟩"),
      ("trueTest (decide True)", "⟨rfl, trivial⟩"),
      ("decide False = false", "rfl"),
      ("ite False 0 1 = 1", "rfl"), ("(⊥ : Set Nat) = ⊥", "rfl")] do
    let goal ← readProp formula
    let book ← interfaceFromRoots env ((roots ++ goal.getUsedConstants.toList).foldl (·.insert ·) {}) #[] #[]
    checkText none s!"data {formula}" {book with rawKinds := interface.rawKinds}
      s!"Theorem data\n  Then {formula}\nProof\n  Then {formula}, as desired := {proof}\n" goal
  for formula in ["∀ h : True, (0 : Nat) = 0", "(x : Nat) → True", "Nat → True",
      "(h : 0 = 0) → True", "Exists fun (x : Nat) ↦ True", "@Exists Nat fun _ ↦ True",
      "0 = 0 ∧ ((x : Nat) → True)"] do
    checkText refused s!"{formula}" interface
      s!"Theorem quantified\n  Then {formula}\nProof\n  Then 0 = 0 := rfl\n" (← readProp formula)
  for formula in ["True", "False", "(⊤ : Prop)", "(⊥ : Prop)"] do
    for heading in [s!"the following are equivalent:\n    (a) {formula};\n    (b) 0 = 0",
                    s!"the following hold:\n    (a) {formula}"] do
      checkText refused s!"{heading}" interface
        s!"Theorem listed\n  {heading}\nProof\n  Then 0 = 0 := rfl\n" zeroEq
  let vals ← Term.elabTerm (← `((decide True, fun (_ : True) ↦ (0 : Nat)))) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let book ← interfaceFromRoots env ((roots ++ (← instantiateMVars vals).getUsedConstants.toList).foldl (·.insert ·) {}) #[] #[]
  for binding in ["b = decide True", "P = False", "f : True → Nat = fun _ ↦ 0"] do
    checkText none s!"definition {binding}" {book with rawKinds := interface.rawKinds}
      s!"Theorem data\n  Then 0 = 0\nProof\n  Let {binding}\n  Then 0 = 0, as desired := rfl\n" zeroEq
  -- `Let n ∈ ℕ such that p. Then n = 0.` over `∀ (n : ℕ) (h : p), n = 0`.
  let suchThat (p : Expr → TermElabM Expr) : TermElabM (Telescope × Expr) := do
    let (c1, n) ← (addVariable {} `n nat).run' {}
    let hTy ← withLCtx c1 #[] (p n)
    let (c2, _) ← (addVariable c1 `h hTy).run' {}
    return (c2, ← withLCtx c2 #[] <| mkEq n (mkNatLit 0))
  let (ctxF, goalF) ← suchThat fun _ => pure (Lean.mkConst ``False)
  checkText refused "heading `such that False`" interface
    "Theorem t1\n  Let n ∈ ℕ such that False\n  Then n = 0\nProof\n  Then n = 0, as desired\n    := False.elim ‹False›\n" goalF ctxF
  let (ctxE, goalE) ← suchThat fun n => mkEq n (mkNatLit 0)
  checkText none "control `such that n = 0`" interface
    "Theorem t1c\n  Let n ∈ ℕ such that n = 0\n  Then n = 0\nProof\n  Then n = 0, as desired\n    := ‹n = 0›\n" goalE ctxE
  -- `⊤` and `⊥` in `Prop`.
  checkText refused "statement `⊤`" interface
    "Theorem b1\n  Then ⊤\nProof\n  Then ⊤, as desired\n    := trivial\n" top
  let (ctxB, _) ← (addVariable {} `h bot).run' {}
  checkText refused "hypothesis `Suppose ⊥`" interface
    "Theorem b2\n  Suppose ⊥\n  Then 0 = 1\nProof\n  Then 0 = 1, as desired\n    := False.elim ‹⊥›\n" zeroEqOne ctxB
  let topAnd ← readProp "(⊤ : Prop) ∧ 0 = 0"
  let hiddenAnd ← mkAppM ``And #[mkConst ``T, zeroEq]
  checkText refused "claim `⊤`" interface
    "Theorem b3\n  Then T ∧ 0 = 0\nProof\n  We have ⊤\n    := trivial\n  Then T ∧ 0 = 0, as desired\n    := ⟨this, rfl⟩\n" hiddenAnd
  checkText refused "written truth as a conjunct" interface
    "Theorem b3p\n  Then ⊤ ∧ 0 = 0\nProof\n  Then ⊤ ∧ 0 = 0, as desired\n    := ⟨trivial, rfl⟩\n" topAnd
  checkText refused "S7 `@Bot.bot Prop _` as a hypothesis" interface
    "Theorem s7\n  Suppose @Bot.bot Prop _\n  Then 0 = 1\nProof\n  Then 0 = 1, as desired\n    := False.elim ‹⊥›\n" zeroEqOne ctxB
  -- A statement’s labeled part `(a) True`.
  let trueAnd ← mkAppM ``And #[Lean.mkConst ``True, zeroEq]
  checkText refused "labeled part `(a) True`" interface
    "Theorem t3\n  the following hold:\n    (a) True;\n    (b) 0 = 0\nProof\n  Then True ∧ 0 = 0, as desired\n    := ⟨trivial, rfl⟩\n" trueAnd
  let oneAnd ← mkAppM ``And #[← mkEq (mkNatLit 1) (mkNatLit 1), zeroEq]
  checkText none "control `(a) 1 = 1`" interface
    "Theorem t3c\n  the following hold:\n    (a) 1 = 1;\n    (b) 0 = 0\nProof\n  Then 1 = 1 ∧ 0 = 0, as desired\n    := ⟨rfl, rfl⟩\n" oneAnd
  -- P4 (2c) and shapes not tried: inside a heading hypothesis, `if p, then q` with `p` or `q` a
  -- truth value, and a word quantifier's `such that False`; the proof writes neither.
  let hypothesis (formula : String) :=
    s!"Theorem t4\n  Suppose {formula}\n  Then 0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n"
  let atHypothesis (p : Expr) : TermElabM Telescope := do return (← (addVariable {} `h p).run' {}).1
  let trueImp := Expr.forallE `h (Lean.mkConst ``True) zeroEq .default
  checkText refused "hypothesis `if True, then 0 = 0`" interface (hypothesis "if True, then 0 = 0")
    zeroEq (← atHypothesis trueImp)
  let impTrue := Expr.forallE `h zeroEq (Lean.mkConst ``True) .default
  checkText refused "S8 hypothesis `if 0 = 0, then True`" interface (hypothesis "if 0 = 0, then True")
    zeroEq (← atHypothesis impTrue)
  let allFalse ← withLocalDeclD `n nat fun n => do
    mkForallFVars #[n] (Expr.forallE `h (Lean.mkConst ``False) (← mkEq n n) .default)
  checkText refused "S9 hypothesis `for all n ∈ ℕ such that False, n = n`" interface
    (hypothesis "for all n ∈ ℕ such that False, n = n") zeroEq (← atHypothesis allFalse)
  let impEq := Expr.forallE `h zeroEq zeroEq .default
  checkText none "S8 control: hypothesis `if 0 = 0, then 0 = 0`" interface (hypothesis "if 0 = 0, then 0 = 0")
    zeroEq (← atHypothesis impEq)
  -- A shape not tried: a notation expanding exactly to `False`, and its control, `nope p`.
  let (ctxA, _) ← (addVariable {} `h (Lean.mkConst ``False)).run' {}
  checkText refused "S10 `Suppose absurdity`" interface
    "Theorem s10\n  Suppose absurdity\n  Then 0 = 1\nProof\n  Then 0 = 1, as desired\n    := False.elim ‹False›\n" zeroEqOne ctxA
  let nopeFalse ← mkAppM ``And #[zeroEq, Lean.mkConst ``False]
  let (ctxN, _) ← (addVariable {} `h nopeFalse).run' {}
  checkText none "S10 control `Suppose nope 0 = 0`" interface
    "Theorem s10c\n  Suppose nope 0 = 0\n  Then 0 = 1\nProof\n  Then 0 = 1, as desired\n    := False.elim (‹0 = 0 ∧ False›).2\n" zeroEqOne ctxN
  -- P4 (2e) and a shape not tried: what `Choose` and `There exists` claim.
  let existsTrue ← readProp "∃ m : ℕ, m = m"
  let (ctxC, _) ← (addVariable {} `hx existsTrue).run' {}
  checkText refused "`Choose m such that True`" interface
    "Theorem t5\n  Suppose there exists m ∈ ℕ such that m = m\n  Then 0 = 0\nProof\n  Choose m ∈ ℕ such that True\n    := ⟨0, trivial⟩\n  Then 0 = 0, as desired\n    := rfl\n" zeroEq ctxC
  let deep ← readProp "∀ i : Nat, ∃ j : Nat, True"
  checkText refused "truth in a nested quantifier" interface
    "Theorem deep\n  Then ∀ i : Nat, ∃ j : Nat, True\nProof\n  Then ∀ i : Nat, ∃ j : Nat, True, as desired := fun _ ↦ ⟨0, trivial⟩\n" deep
  let choice (domain property name claim indexValue : String) :=
    s!"Theorem pointwise\n  Suppose ∀ k : {domain}, ∃ v : Nat, {property}, and call this h\n  Then 0 = 0\nProof\n  For each k, choose {name} k : Nat such that {claim} using h := h\n  Hence 0 = 0, as desired := And.left (And.intro rfl (this {indexValue}))\n"
  let choiceTest (result : Option String) (label domain property name claim indexValue : String) := do
    let premise ← readProp s!"∀ k : {domain}, ∃ v : Nat, {property}"
    withOptions (·.setBool `artaCore.compareNative true) do
      checkText result label interface (choice domain property name claim indexValue) zeroEq (← atHypothesis premise)
  for (spelling, aliasName) in [("True", "T"), ("False", "F")] do
    choiceTest refused s!"choice writes {spelling} only in its property" "Nat" aliasName "x" spelling "0"
  choiceTest none "an arrow is the entire index type" "Nat → Nat" "v = v" "x" "x k = x k" "(fun n ↦ n)"
  choiceTest none "the index type precedes the function" "Index" "v = v" "Index" "Index k = Index k" "(0 : Nat)"
  -- A quantifier in the condition of such a choice takes neither the index's letter nor the function's.
  for (letter, result) in [("k", some "k already has a meaning here"), ("x", some "the function x the choice makes is written applied"), ("j", none)] do
    choiceTest result s!"the condition of a choice for each k binds {letter}" "Nat" "∀ j : Nat, j = j" "x"
      s!"∀ {letter} : Nat, {letter} = {letter}" "0"
  choiceTest (some "written applied") "unapplied function in a property" "Nat" "ignoreFunction v" "x"
    "ignoreFunction x" "0"
  -- P4 (2a): a part heading `Proof that True`, selecting by conversion the part `T`, which is
  -- `True` by definition but not as written.
  let statement := "Theorem t6\n  the following hold:\n    (a) ArtaCore.Input.VisibleTruthControls.T;\n    (b) (1 : ℕ) = 1\n"
  let second := "\n  Then ArtaCore.Input.VisibleTruthControls.T, as desired := trivial\nProof of (b)\n  Then (1 : ℕ) = 1 := Eq.refl 1\n"
  let parts := mkAnd (Lean.mkConst ``T) (← mkEq (mkNatLit 1) (mkNatLit 1))
  checkText refused "part heading `Proof that True`" interface
    (statement ++ "Proof that True" ++ second) parts
  checkText none "control `Proof of (a)`" interface
    (statement ++ "Proof of (a)" ++ second) parts

elab "#boolean_spellings" : command => liftTermElabM do
  -- Lean's Boolean operators are refused where a proposition is meant,
  -- with an interface that admits their kinds; a Boolean compared, `b = true`, is no proposition.
  let roots : Signature := (baseRoots ++ [``Bool, ``Bool.false, ``Bool.true, ``BEq.beq, ``instBEqOfDecidableEq,
    ``instDecidableEqNat, ``Nat.decEq, ``bne, ``Bool.and, ``Bool.or, ``Bool.not, ``and, ``or, ``not]).foldl
    (·.insert ·) {}
  let i ← interfaceFromRoots (← getEnv) roots #[{name := `trans, theory := #[]}] #[]
  let kinds := [``Lean.Parser.Term.show, ``Lean.Parser.Term.fromTerm, `«term∃_,_», `«term_==_», `«term_!=_», `«term_&&_», `«term_||_», `«term!_», `«term_=_», `«term_∧_»]
  let interface := {i with rawKinds := kinds.foldl (·.insert ·) i.rawKinds}
  let beq ← mkAppM ``BEq.beq #[mkNatLit 0, mkNatLit 0]
  let beqTrue ← mkEq beq (Lean.mkConst ``Bool.true)
  let logicalFormula := "And (0 == 0 : Bool) (0 = 0)"
  checkText (some "Boolean") s!"prefix connective {logicalFormula}" interface
    s!"Theorem logical\n  Then {logicalFormula}\nProof\n  Then {logicalFormula}, as desired := ⟨rfl, rfl⟩\n"
    (← readProp logicalFormula)
  let domain := "Exists (α := (0 == 0)) (fun h ↦ (0 : ℕ) = 0)"
  checkText (some "Boolean") "V9 Boolean in an explicit witness domain" interface
    s!"Theorem domain\n  Then {domain}\nProof\n  Then 0 = 0 := rfl\n" (← readProp domain) (headingOnly := true)
  checkText (some "Boolean") "`Then 0 == 0.`" interface
    "Theorem b1\n  Then 0 == 0\nProof\n  Then 0 == 0, as desired\n    := rfl\n" beqTrue
  checkText none "control (positive): `Then (0 == 0) = true.`" interface
    "Theorem b1p\n  Then (0 == 0) = true\nProof\n  Then (0 == 0) = true, as desired\n    := rfl\n" beqTrue
  for spelling in ["(0 == 0 : Bool)", "((0 == 0 : Bool))", "show Bool from 0 == 0"] do
    checkText (some "Boolean") s!"heading {spelling}" interface
      s!"Theorem wrapper\n  Then {spelling}\nProof\n  Then (0 == 0) = true, as desired := rfl\n" beqTrue
    checkText (some "Boolean") s!"claim {spelling}" interface
      s!"Theorem wrapper\n  Then (0 == 0) = true\nProof\n  We have {spelling} := rfl\n  Then (0 == 0) = true, as desired := this\n" beqTrue
  for heading in ["the following hold:\n    (a) (0 == 0 : Bool)",
      "the following are equivalent:\n    (a) (0 == 0 : Bool);\n    (b) 0 = 0"] do
    checkText (some "Boolean") s!"{heading}" interface
      s!"Theorem listed\n  {heading}\nProof\n  Then 0 = 0 := rfl\n" beqTrue
  let idBool ← mkEq (← mkAppM ``id #[beq]) (Lean.mkConst ``Bool.true)
  checkText none "id receives a Boolean argument" interface
    "Theorem data\n  Then id (0 == 0)\nProof\n  Then id (0 == 0), as desired := rfl\n" idBool
  -- A shape not tried: a Boolean joined to a hypothesis by a connective.
  let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
  let both ← mkAppM ``And #[zeroEq, beqTrue]
  let (ctx, _) ← (addVariable {} `h both).run' {}
  checkText (some "Boolean") "S17 `Suppose 0 = 0 ∧ 0 == 0.`" interface
    "Theorem s17\n  Suppose 0 = 0 ∧ 0 == 0\n  Then 0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n" zeroEq ctx

  for (spelling, proof) in #[("∀ x : Nat, 0 == 0", "fun _ ↦ rfl"), ("∃ x : Nat, x == x", "⟨0, rfl⟩")] do
    let goal ← readProp spelling
    checkText (some "Boolean") s!"{spelling}" interface
      s!"Theorem quant\n  Then {spelling}\nProof\n  Then {spelling}, as desired := {proof}\n" goal
  let letValue (value : String) := s!"Theorem data\n  Then 0 = 0\nProof\n  Let b = {value}\n  Then 0 = 0, as desired := rfl\n"
  checkText none "Boolean data" interface (letValue "true && false") zeroEq
  checkText (some "Boolean") "conjunction with proposition operands" interface
    (letValue "(0 = 0) && (1 = 1)") zeroEq

#visible_truth
#boolean_spellings

end ArtaCore.Input.VisibleTruthControls
