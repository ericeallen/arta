import ArtaCore.Input.ParserRun

/-! What a heading says, read as written (semantics, "Written terms" and lines 1093-1121).

* `Then, under total nonsense division, q.` names a convention no import registers;
  the clause is read, never passed over.
* (lines 1105-1107): the heading is compared with the theorem structurally; only the
  visibility of the theorem's own parameters is ArtaReader's to decide. A hypothesis `∀ n : ℕ, n = n`
  is not the theorem's `∀ {n : ℕ}, n = n`, which the proof would read differently.
* A proof cannot write a name for a parameter its
  text does not declare, because the telescope it reads gives such a parameter no writable name;
  every name the text declares, the heading's or the proof's own, is the latest binder of that
  name.
* Two proofs try to use the original name of a parameter the heading renames or leaves unnamed.
  Another heading swaps two names.
* Controls accept the same texts with the registered convention, the explicit binder, and names
  that shadow nothing. -/
namespace ArtaCore.Input.HeadingTextControls
open Lean Meta Elab Term Command

def fromFact (n : Nat) (_ : n = n := by assumption) : Nat := n

def MyNat : Type := Nat
def EqAlias (a b : Nat) : Prop := b = a
def tensor (a b : Nat) : Nat := a + b
infixl:70 " ⊗₆ " => tensor
run_cmd Arta.Spelling.addInfixSpelling ``tensor "⊗₆" .global

def shift (a b : Nat) : Nat → Nat := fun n ↦ a + b + n
infixl:70 " ⋆₆ " => shift
run_cmd Arta.Spelling.addInfixSpelling ``shift "⋆₆" .global

private def compose (name : Name) (ctx : Telescope) (facts : Array Expr) (goal : Expr) : TermElabM Expr :=
  withLCtx ctx #[] do
    if name == `evident then
      if ctx.numIndices == 1 then return ← mkEqRefl (← whnf goal).getAppArgs[1]!
      let some auxiliary := ctx.getAt? 0 | throwError "missing inspection fixture's fact"
      let impossible := mkApp2 facts[0]! auxiliary.toExpr (← mkEqRefl (mkNatLit 1))
      return ← mkAppOptM ``False.elim #[some goal, some impossible]
    let some first := facts[0]? | mkEqRefl (← whnf goal).getAppArgs[1]!
    (facts.extract 1 facts.size).foldlM (fun chain fact => mkEqTrans chain fact) first

/-- The runners' pipeline on `source`, as `ClauseReadingControls.checkText` runs it. -/
private def checkText (refusal : Option String) (label : String) (interface : Interface)
    (source : String) (goal : Expr) (frozen : Telescope := {}) (standing : FVarIdSet := {})
    (refusalLine : Option Nat := none) : TermElabM Unit := do
  let saved ← Term.saveState
  let failure ← try
      let ctx ← try Parser.headingTelescope interface (← Parser.parseStatement source) frozen standing
        catch _ => pure frozen
      withLCtx ctx #[] <| withNewLocalInstances (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) 0 do
        Parser.verifyHeading interface (← Parser.parseStatement source) ctx goal {standing}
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
            name := `ArtaCore.HeadingTextEvidence, levelParams := [], type, value := term}) none with
        | .error e => throwError "kernel: {e.toMessageData {}}"
        | .ok _ => pure ()
        let (_, checked) ← (checkArtifact frozenContext parsed.proof goal type term).run {}
        Parser.validateParsedSurface interface ctx parsed checked.judgments (scope := {standing})
      pure none
    catch e =>
      let line := e.getRef.getPos?.map fun pos => ((FileMap.ofString source).toPosition pos).line
      pure (some (← e.toMessageData.toString, line))
    finally saved.restore (restoreInfo := true)
  match refusal, failure with
  | none, none => logInfo m!"HEADING_ACCEPTED/{label}"
  | some expected, some (actual, line) =>
    if !actual.contains expected then logError m!"{label}: expected {expected}, got {actual}"
    else if refusalLine.isSome && line != refusalLine then
      logError m!"{label}: expected a refusal on {refusalLine}, got {line}"
    else logInfo m!"HEADING_REFUSED/{label}: {expected}"
  | none, some (actual, _) => logError m!"{label}: refused: {actual}"
  | some expected, none => logError m!"{label}: accepted, expected {expected}"

elab "#heading_text" : command => liftTermElabM do
  let roots : Signature := [``Int, ``Fin, ``fromFact, ``MyNat, ``EqAlias, ``tensor, ``shift, ``of_not_not, ``True, ``True.intro, ``False, ``Eq, ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat,
    ``instOfNatNat, ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices, ``And, ``And.intro, ``Eq.symm,
    ``Eq.trans, ``Not, ``absurd, ``And.left, ``And.right, ``id, ``congrArg, ``HAdd.hAdd, ``instHAdd, ``instAddNat, ``Nat.add].foldl (·.insert ·) {}
  let decision ← Term.elabType (← `(decide ((0 : Nat) = 0) = true))
  Term.synthesizeSyntheticMVarsNoPostponing
  let decision ← instantiateMVars decision
  let roots := decision.getUsedConstants.foldl (·.insert ·) roots
  let mut orderRoots := roots
  for orderSyntax in [← `(fun a b : Nat ↦ a ≥ b), ← `(fun a b : Nat ↦ b ≤ a)] do
    let order ← Term.elabTerm orderSyntax none
    Term.synthesizeSyntheticMVarsNoPostponing
    orderRoots := (← instantiateMVars order).getUsedConstants.foldl (·.insert ·) orderRoots
  let realTerms ← Term.elabTerm (← `((fun n : Nat ↦ (n : ℝ), (2 : ℝ)))) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let roots := (← instantiateMVars realTerms).getUsedConstants.foldl (·.insert ·) orderRoots
  let i ← interfaceFromRoots (← getEnv) roots #[{name := `trans, theory := #[]}] #[]
  let real ← `(ℝ)
  let kinds := [``Lean.Parser.Term.prop, `«term_=_», `«term_+_», real.raw.getKind,
    (← `(1 ≥ 0)).raw.getKind, (← `(0 ≤ 1)).raw.getKind,
    (← `(1 ⊗₆ 2)).raw.getKind, (← `(1 ⋆₆ 2)).raw.getKind]
  let interface := {i with rawKinds := kinds.foldl (·.insert ·) i.rawKinds}
  let nat := Lean.mkConst ``Nat
  let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
  -- the conventions a conclusion cites are read.
  checkText (some "convention") "J1 `Then, under total nonsense division, 0 = 0.`" interface
    "Theorem j1\n  Then, under total nonsense division, 0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n" zeroEq
  checkText (some "convention") "J1b `Under total nonsense division, 0 = 0.`" interface
    "Theorem j1b\n  Under total nonsense division, 0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n" zeroEq
  checkText none "J1c control: the registered `total real division`" interface
    "Theorem j1c\n  Then, under total real division, 0 = 0\nProof\n  Then 0 = 0, as desired\n    := rfl\n" zeroEq
  let (outerX, x) ← (addVariable {} `x nat).run' {}
  let xZero ← withLCtx outerX #[] <| mkEq x (mkNatLit 0)
  let innerEq ← withLocalDeclD `x nat fun inner => do mkForallFVars #[inner] (← mkEq inner inner)
  checkText none "a formula quantifier may reuse the name of a sentence variable" interface
    "Theorem formula\n  Let x ∈ ℕ\n  Then ∀ x : Nat, x = x\nProof\n  Then ∀ x : Nat, x = x, as desired := fun x ↦ Eq.refl x\n" innerEq outerX
  let xEq ← withLCtx outerX #[] <| mkEq x x
  let (withCondition, _) ← (addVariable outerX `h innerEq).run' {}
  let takenX := some "x already has a meaning here (x ∈ ℕ)"
  checkText takenX "a quantifier in a heading's condition takes the letter of its own `Let`" interface
    "Theorem condition\n  Let x ∈ ℕ be such that ∀ x : ℕ, x = x\n  Then x = x\nProof\n  Then x = x, as desired := Eq.refl x\n" xEq withCondition
  let conditional ← withLocalDeclD `x nat fun x => do mkForallFVars #[x] (← mkArrow innerEq (← mkEq x x))
  for (opening, refusal) in [("Let x ∈ ℕ be such that ∀ x : ℕ, x = x", takenX), ("Let x ∈ ℕ\n  Suppose ∀ x : ℕ, x = x", none)] do
    checkText refusal s!"a quantifier in a proof, `{opening.replace "\n" ""}`" interface
      s!"Theorem condition\n  Then ∀ x : ℕ, ((∀ y : ℕ, y = y) → x = x)\nProof\n  {opening}\n  Then x = x, as desired := Eq.refl x\n" conditional
  let (namedX, _) ← (addVariable outerX `hx xZero).run' {}
  checkText (some "x already has a meaning here (x ∈ ℕ)") "a named heading fact repeats its variable" interface
    "Theorem duplicate\n  Let x ∈ ℕ\n  Suppose x = 0, and call this x\n  Then 0 = 0\nProof\n  Then 0 = 0 := rfl\n" zeroEq namedX
  let (overStanding, _) ← (do
    let (ctx, _) ← addVariable outerX `y (mkApp (Lean.mkConst ``Fin) x)
    addVariable ctx `x (Lean.mkConst ``Int)).run' {}
  let integers ← `(ℤ)
  let intInterface := {interface with rawKinds := interface.rawKinds.insert integers.raw.getKind}
  checkText (some "x already has a meaning here (x ∈ ℕ)") "a heading rebinds a standing variable" intInterface
    "Theorem standing\n  Let y ∈ Fin x\n  Let x ∈ ℤ\n  Then 0 = 0\nProof\n  Then 0 = 0 := rfl\n"
    zeroEq overStanding (({} : FVarIdSet).insert x.fvarId!)
  let threeEq ← mkEq (mkNatLit 3) (mkNatLit 3)
  let allThree ← withLocalDeclD `n nat fun n => mkForallFVars #[n] threeEq
  let afterDefinition (name : String) :=
    s!"Theorem equation\n  Then ∀ n : Nat, 3 = 3\nProof\n  Let x = 3\n  Let {name} ∈ Nat\n  By x_def, 3 = 3, as desired := Eq.trans (Eq.symm x_def) x_def\n"
  checkText (some "earlier binder `x`") "the Let repeats a definition" interface (afterDefinition "x") allThree
  checkText none "another Let leaves the equation writable" interface (afterDefinition "y") allThree
  -- a hypothesis's own binder visibility is part of the statement.
  let implicitAll ← withLocalDecl `n .implicit nat fun m => do mkForallFVars #[m] (← mkEq m m)
  let explicitAll ← withLocalDeclD `n nat fun m => do mkForallFVars #[m] (← mkEq m m)
  let (ctxI, _) ← (addVariable {} `h implicitAll).run' {}
  let (ctxE, _) ← (addVariable {} `h explicitAll).run' {}
  let v1 (justification : String) :=
    s!"Theorem v1\n  Suppose ∀ n : ℕ, n = n, and call this h\n  Then 0 = 0\nProof\n  By h, 0 = 0, as desired\n    := {justification}\n"
  checkText (some "parsed heading differs") "`∀ n : ℕ` over `∀ {n : ℕ}`, `:= h`" interface (v1 "h") zeroEq ctxI
  checkText (some "parsed heading differs") "V1b `∀ n : ℕ` over `∀ {n : ℕ}`, `:= h 0`" interface (v1 "h 0") zeroEq ctxI
  checkText none "control (positive): `h 0` over the explicit binder" interface (v1 "h 0") zeroEq ctxE
  -- a supposition the heading leaves unnamed has no writable name; the proof's own `h`
  -- is its own claim.
  let (ctxH, _) ← (addVariable {} `h zeroEq).run' {}
  checkText none "the proof names its own claim `h`" interface
    "Theorem named_claim\n  Suppose 0 = 0\n  Then 0 = 0\nProof\n  We have 1 = 1, and call this h\n    := rfl\n  By h, 0 = 0, as desired\n    := congrArg (fun _ ↦ 0) h\n" zeroEq ctxH
  checkText (some "h") "S15 the proof writes the unnamed supposition's frozen name `h`" interface
    "Theorem s15\n  Suppose 0 = 0\n  Then 0 = 0\nProof\n  Then 0 = 0, as desired\n    := h\n" zeroEq ctxH
  let proofOf (prelude ending : String) :=
    s!"Theorem names\n{prelude}  Then 0 = 0\nProof\n{ending}\n"
  let operator := mkApp2 (Lean.mkConst ``tensor) (mkNatLit 1) (mkNatLit 2)
  let operatorEq ← mkEq operator operator
  let operatorText (lhs proof : String) :=
    s!"Theorem symbol\n  Then 1 ⊗₆ 2 = 1 ⊗₆ 2\nProof\n  Then {lhs} = 1 ⊗₆ 2, as desired := {proof}\n"
  for lhs in ["tensor 1 2", "(tensor 1) 2", "@tensor 1 2", "(tensor : Nat → Nat → Nat) 1 2"] do
    checkText (some "writes the operator") s!"{lhs}" interface (operatorText lhs "rfl") operatorEq
  checkText none "prefix notation inside a justification" interface
    (operatorText "1 ⊗₆ 2" "Eq.refl (@tensor 1 2)") operatorEq
  let shifted := mkApp3 (Lean.mkConst ``shift) (mkNatLit 1) (mkNatLit 2) (mkNatLit 3)
  checkText none "applying the function returned by infix notation" interface
    "Theorem symbol\n  Then (1 ⋆₆ 2) 3 = (1 ⋆₆ 2) 3\nProof\n  Then (1 ⋆₆ 2) 3 = (1 ⋆₆ 2) 3 := rfl\n" (← mkEq shifted shifted)
  for (fn, value) in [("tensor", Lean.mkConst ``tensor), ("tensor 1", mkApp (Lean.mkConst ``tensor) (mkNatLit 1))] do
    checkText none s!"{fn} used as a function" interface
      s!"Theorem symbol\n  Then {fn} = {fn}\nProof\n  Then {fn} = {fn}, as desired := rfl\n" (← mkEq value value)
  let prefixChain (indent : String) :=
    proofOf "" s!"  We have Eq 0 (0 + 0)\n              := rfl\n{indent}= 0\n              := rfl\n  Hence 0 = 0, as desired := this"
  for indent in ["      ", "          "] do
    checkText (some "first link writes its relation as an infix symbol") "continued prefix equality"
      interface (prefixChain indent) zeroEq
  for (letter, refusal) in [("x", takenX), ("y", none)] do
    checkText refusal s!"a choice of x whose condition binds {letter}" interface
      (proofOf "" s!"  Choose x ∈ ℕ such that ∀ {letter} : ℕ, {letter} = {letter}\n    := ⟨0, fun y ↦ Eq.refl y⟩\n  Then 0 = 0, as desired := this 0") zeroEq
  checkText none "one-line prefix equality" interface
    (proofOf "" "  We have Eq 0 (0 + 0) := rfl\n  Hence 0 = 0, as desired := this") zeroEq
  let unnamed := "  Suppose 0 = 0\n"
  let hidden := some "generated or internal identifier"
  checkText hidden "By an inaccessible supposition" interface
    (proofOf unnamed "  By «h✝», 0 = 0, as desired := this") zeroEq ctxH
  checkText hidden "using an inaccessible supposition" interface
    (proofOf unnamed "  We have 0 = 0 using «h✝» := this\n  Then 0 = 0, as desired := this") zeroEq ctxH
  checkText hidden "justification argument names an inaccessible supposition" interface
    (proofOf unnamed "  Then 0 = 0, as desired := id «h✝»") zeroEq ctxH
  checkText hidden "an inaccessible name in a quotation" interface
    (proofOf unnamed "  Then 0 = 0, as desired := ‹«h✝» = «h✝»›") zeroEq ctxH
  checkText (some "h") "the frozen name cannot be cited" interface
    (proofOf unnamed "  By h, 0 = 0, as desired := this") zeroEq ctxH
  checkText none "By this" interface (proofOf unnamed "  By this, 0 = 0, as desired := this") zeroEq ctxH
  checkText none "named hypothesis" interface
    (proofOf "  Suppose 0 = 0, and call this h\n" "  By h, 0 = 0, as desired := h") zeroEq ctxH
  let (ctxTwo, _) ← (addVariable ctxH `k zeroEq).run' {}
  checkText hidden "cites the second unnamed supposition" interface
    (proofOf (unnamed ++ unnamed) "  By «k✝», 0 = 0, as desired := ‹0 = 0›") zeroEq ctxTwo
  let (ctxSelf, _) ← (addVariable {} `h (mkAnd zeroEq (mkNot zeroEq))).run' {}
  checkText none "the latest conjunction contradicts itself" interface
    (proofOf "  Suppose (0 = 0) ∧ ¬(0 = 0)\n" "  This is a contradiction") zeroEq ctxSelf
  let (withHp, _) ← (addVariable {} `hp zeroEq).run' {}
  let oneEq ← mkEq (mkNatLit 1) (mkNatLit 1)
  let contradiction := Expr.forallE .anonymous zeroEq (mkNot oneEq) .default
  let (withContradiction, _) ← (addVariable withHp `h contradiction).run' {}
  let evid ← interfaceFromRoots (← getEnv) (roots.insert ``False.elim) #[{name := `evident, theory := #[]}] #[]
  let evident := {interface with closers := evid.closers, signature := evid.signature, base := evid.base}
  checkText none "inspection uses the latest fact and an auxiliary fact" evident
    (proofOf "  Suppose 0 = 0\n  Suppose (0 = 0) → ¬(1 = 1)\n"
      "  This is a contradiction") zeroEq withContradiction
  checkText (some "cited fact does not occur") "inspection must use the latest fact" evident
    (proofOf "  Suppose 0 = 0\n" "  This is a contradiction") zeroEq withHp
  let (ctxNeg, _) ← (addVariable {} `h (mkNot zeroEq)).run' {}
  let (ctxBoth, _) ← (addVariable ctxNeg `hp zeroEq).run' {}
  checkText hidden "which contradicts an inaccessible name" interface
    (proofOf "  Suppose ¬(0 = 0)\n  Suppose 0 = 0, and call this hp\n"
      "  By hp, we have 0 = 0, which contradicts «h✝» := hp") zeroEq ctxBoth
  let (twins, _) ← (addVariable ctxNeg `h (← mkEq (mkNatLit 1) (mkNatLit 1))).run' {}
  let (distinct, _) ← (addVariable ctxNeg `g (← mkEq (mkNatLit 1) (mkNatLit 1))).run' {}
  for (label, facts) in [("same name", twins), ("different names", distinct)] do
    checkText none s!"earlier unnamed contradiction partner, {label}" interface
      (proofOf "  Suppose ¬(0 = 0)\n  Suppose 1 = 1\n" "  We have 0 = 0, a contradiction := rfl") zeroEq facts
  let sourceRing (fact goal : String) :=
    s!"Theorem shadow\n  Suppose {fact}, and call this ring\n  Then {goal}\nProof\n  By ring, {goal}, as desired := ring\n"
  let ring := {interface with closers := interface.closers.push {name := `ring, theory := #[]}}
  let (oneFact, _) ← (addVariable {} `h oneEq).run' {}
  let sumEq ← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit 0, mkNatLit 0]) (mkNatLit 0)
  let useRing (name : String) :=
    s!"Theorem shadow\n  Suppose 1 = 1, and call this {name}\n  Then 0 + 0 = 0 ∧ 1 = 1\nProof\n  We have 0 + 0 = 0 := ring\n  By {name}, 0 + 0 = 0 ∧ 1 = 1, as desired := And.intro this {name}\n"
  checkText (some "Type mismatch") "ring cannot prove a different equality" ring
    (useRing "ring") (mkAnd sumEq oneEq) oneFact
  checkText none "ring proves the equality when the local is named hr" ring
    (useRing "hr") (mkAnd sumEq oneEq) oneFact
  checkText (some "Type mismatch") "a local ring is read as the wrong-typed fact" ring
    (sourceRing "1 = 1" "0 = 0") zeroEq oneFact
  checkText none "a local ring proves the stated goal" ring (sourceRing "0 = 0" "0 = 0") zeroEq ctxH
  checkText none "the closer is available after the local fact's part" ring
    "Theorem endpoints\n  the following hold:\n    (a) 0 = 0;\n    (b) 1 = 1\nProof of (a)\n  We have 0 = 0, and call this ring := rfl\n  By ring, 0 = 0, as desired := ring\nProof of (b)\n  Then 1 = 1, as desired := ring\n"
    (mkAnd zeroEq oneEq)
  let (withP, p) ← (addVariable {} `p (.sort .zero)).run' {}
  let (withHn, _) ← (addVariable withP `hn (mkNot p)).run' {}
  let localNot (name : String) :=
    s!"Theorem localnot\n  Let {name} ∈ Prop\n  Suppose ¬{name}, and call this hn\n  Then ¬{name}\nProof\n  Suppose {name}\n"
  checkText (some "Type mismatch") "Suppose not reads the named proposition" interface
    (localNot "not" ++ "  We have ¬¬not, which contradicts hn := this\n") (mkNot p) withHn
  for name in ["not", "p"] do
    checkText none s!"local proposition {name}" interface
      (localNot name ++ s!"  By hn, ¬{name}, a contradiction := hn\n") (mkNot p) withHn
  checkText none "Suppose not outside the local proposition's scope" interface
    (proofOf "" "  Suppose not\n  We have 0 = 0, a contradiction := rfl") zeroEq
  let (withN, n) ← (addVariable {} `n nat).run' {}
  let nn ← withLCtx withN #[] (mkEq n n)
  let (withFact, h) ← (addVariable withN `h nn).run' {}
  let carried ← withLCtx withFact #[] (mkEq (mkApp2 (mkConst ``fromFact) n h) n)
  checkText none "a heading carries an earlier fact" interface
    "Theorem carry\n  Let n ∈ Nat\n  Suppose n = n\n  Then fromFact n = n\nProof\n  Then fromFact n = n, as desired := rfl\n" carried withFact
  let (beforeInstance, _) ← (addVariable {} `h decision).run' {}
  let (laterInstance, inst) ← (addVariable beforeInstance `i (← mkAppM ``Decidable #[zeroEq])).run' {}
  checkText none "an earlier premise cannot use the later instance" interface
    (proofOf "  Suppose decide (0 = 0) = true\n  Let i ∈ Decidable (0 = 0)\n" "  Then 0 = 0, as desired := rfl")
    zeroEq (laterInstance.setBinderInfo inst.fvarId! .instImplicit)
  let premise := Expr.forallE `h zeroEq zeroEq .default
  let (withPremise, _) ← (addVariable {} `h premise).run' {}
  checkText none "parenthesized word formula" interface
    (proofOf "  Suppose (if 0 = 0, then 0 = 0)\n" "  Then 0 = 0, as desired := rfl") zeroEq withPremise
  let nested ← withLocalDeclD `x nat fun x => do
    let p ← mkEq x (mkNatLit 0)
    mkForallFVars #[x] (← mkArrow p p)
  let (ctxNested, _) ← (addVariable {} `h nested).run' {}
  checkText none "an ordinary quantifier binds x inside a word formula" interface
    (proofOf "  Suppose ∀ x : Nat, (if x = 0, then x = 0)\n" "  Then 0 = 0, as desired := rfl") zeroEq ctxNested
  checkText (some "unresolved identifier y") "a word formula cannot introduce y" interface
    (proofOf "  Suppose ∀ x : Nat, (if x = 0, then y = 0)\n" "  Then 0 = 0, as desired := rfl") zeroEq ctxNested
  let (twoN, _) ← (addVariable withN `m nat).run' {}
  checkText none "a later x cannot reserve the earlier ihx" interface
    (proofOf "  Let ihx ∈ Nat\n  Let x ∈ Nat\n" "  Then 0 = 0, as desired := rfl") zeroEq twoN
  checkText (some "the name ArtaReader gives") "dotted reserved heading name" interface
    (proofOf "  Let this.left ∈ Nat\n" "  Then 0 = 0, as desired := rfl") zeroEq withN
  for keyword in ["Let", "Define"] do
    checkText none s!"typed {keyword} with its definition equation" interface
      s!"Theorem typedAlias\n  Let n ∈ Nat\n  Then n = n\nProof\n  {keyword} x : MyNat = n\n  By x_def, n = n := Eq.trans (Eq.symm x_def) x_def\n"
      nn withN
  checkText (some "Type mismatch") "typed definition with incompatible value" interface
    (proofOf "  Let n ∈ Nat\n" "  Let x : MyNat = False\n  Then 0 = 0, as desired := rfl") zeroEq withN
  for value in ["2", "n"] do
    checkText none s!"real definition from {value}" interface
      (proofOf "  Let n ∈ Nat\n" s!"  Let x : ℝ = {value}\n  Then 0 = 0, as desired := rfl") zeroEq withN
  let (orderContext, a) ← (addVariable {} `a nat).run' {}
  let (orderContext, b) ← (addVariable orderContext `b nat).run' {}
  let le ← withLCtx orderContext #[] (mkAppM ``LE.le #[b, a])
  let (withOrder, _) ← (addVariable orderContext `h le).run' {}
  checkText none "bare claim closes by reducible order notation" interface
    "Theorem order\n  Let a, b ∈ Nat\n  Suppose b ≤ a, and call this h\n  Then b ≤ a\nProof\n  By h, a ≥ b := h\n"
    le withOrder
  let ab ← withLCtx orderContext #[] (mkEq a b)
  let (withEquality, _) ← (addVariable orderContext `h ab).run' {}
  let aliased := mkApp2 (mkConst ``EqAlias) a b
  for ending in ["", ", as desired"] do
    let refusal := if ending.isEmpty then some "bare ending does not state the goal" else none
    checkText refusal s!"swapped equality against an ordinary definition ({ending})" interface
      s!"Theorem reversed\n  Let a, b ∈ Nat\n  Suppose a = b, and call this h\n  Then EqAlias a b\nProof\n  By h, a = b{ending} := h\n"
      aliased withEquality (refusalLine := refusal.map fun _ => 6)
  for ending in ["", ", as desired", ", completing the proof"] do
    let refusal := if ending.isEmpty then some "bare ending does not state the goal" else none
    checkText refusal s!"closing chain against an ordinary definition ({ending})" interface
      s!"Theorem chain\n  Let n ∈ Nat\n  Then EqAlias n n\nProof\n  We have n = n := rfl\n            = n{ending} := rfl\n"
      (mkApp2 (mkConst ``EqAlias) n n) withN (refusalLine := refusal.map fun _ => 6)
  let bom := String.singleton (Char.ofNat 0xfeff)
  checkText none "leading byte order mark with CRLF" interface
    (bom ++ ((proofOf "" "  Then 0 = 0, as desired := rfl").replace "\n" "\r\n")) zeroEq
  for (label, use) in [("h", "h"), ("the zero hypothesis", "zeroHypothesis")] do
    let chain := s!"  We have 0 = 0 + 0, and call this {label}\n              := rfl\n            = 0\n              := rfl\n  By {label}, 0 = 0, as desired := {use}"
    checkText none s!"continued chain named {label}" interface (proofOf "" chain) zeroEq
  let phrase := "  Suppose 0 = 0, and call this the zero hypothesis\n"
  checkText none "phrase citation and identifier justification" interface
    (proofOf phrase "  By the zero hypothesis, 0 = 0, as desired := zeroHypothesis") zeroEq ctxH
  checkText none "using the declared phrase" interface
    (proofOf phrase "  We have 0 = 0 using the zero hypothesis := zeroHypothesis\n  Then 0 = 0, as desired := this") zeroEq ctxH
  let negativePhrase := "  Suppose ¬(0 = 0), and call this the negative hypothesis\n  Suppose 0 = 0, and call this hp\n"
  checkText none "contradiction cites the declared phrase" interface
    (proofOf negativePhrase "  By hp, we have 0 = 0, which contradicts the negative hypothesis := hp") zeroEq ctxBoth
  checkText (some "phrase") "identifier as a prose citation" interface
    (proofOf phrase "  By zeroHypothesis, 0 = 0, as desired := zeroHypothesis") zeroEq ctxH
  checkText (some "phrase") "undefined phrase" interface
    (proofOf "" "  By the zero hypothesis, 0 = 0, as desired := rfl") zeroEq
  let (ctxN, n) ← (addVariable {} `n nat).run' {}
  let nZero ← withLCtx ctxN #[] <| mkEq n (mkNatLit 0)
  let (ctxNH, _) ← (addVariable ctxN `hn nZero).run' {}
  checkText hidden "heading Let's unnamed such-that" interface
    "Theorem names\n  Let n ∈ Nat such that n = 0\n  Then n = 0\nProof\n  By «hn✝», n = 0, as desired := this\n" nZero ctxNH
  for be in ["be ", ""] do
    checkText none s!"a heading's condition, `{be}such that`" interface
      s!"Theorem condition\n  Let n ∈ ℕ {be}such that n = 0\n  Then n = 0\nProof\n  Then n = 0, as desired := this\n" nZero ctxNH
  -- A second group about n binds a second n, a natural number by itself.
  let (ctxSecond, second) ← (addVariable ctxN `n nat).run' {}
  let secondZero ← withLCtx ctxSecond #[] <| mkEq second (mkNatLit 0)
  let (ctxTwice, _) ← (addVariable ctxSecond `h secondZero).run' {}
  for (join, line) in [(", ", 2), (" and ", 2), ("\n  Let ", 3)] do
    checkText (some "n already has a meaning here (n ∈ ℕ). To say more about it, write `Let n ∈ ℕ be such that n ≥ 1`.")
      s!"a heading binds its variable again after `{join.replace "\n" ""}`" interface
      s!"Theorem again\n  Let n ∈ ℕ{join}n ≥ 1\n  Then 0 = 0\nProof\n  Then 0 = 0, as desired := rfl\n" zeroEq ctxTwice (refusalLine := some line)
  -- P6 (1), U1, U2: a heading's names are the text's.
  let (ctxA, aVar) ← (addVariable {} `a nat).run' {}
  let allEq ← withLocalDeclD `y nat fun y => do mkForallFVars #[y] (← mkEq y y)
  checkText none "heading renames `a` to `b`; the proof's formula binds its own `a`" interface
    "Theorem u1\n  Let b ∈ ℕ\n  Then ∀ y : ℕ, y = y\nProof\n  Then ∀ a : ℕ, a = a, as desired\n    := fun _ ↦ rfl\n" allEq ctxA
  let (ctxAB, ab) ← (do
    let (c1, a) ← addVariable {} `a nat
    let (c2, b) ← addVariable c1 `b nat
    return (c2, (a, b)) : CheckM _).run' {}
  let (a, b) := ab
  let abGoal ← withLCtx ctxAB #[] <| mkEq (mkNatAdd a b) (mkNatAdd a b)
  checkText none "heading `Let b, a ∈ ℕ` over the frozen `a b`" interface
    "Theorem u2\n  Let b, a ∈ ℕ\n  Then b + a = b + a\nProof\n  Then b + a = b + a, as desired\n    := rfl\n" abGoal ctxAB
  let aEq ← withLCtx ctxA #[] <| mkEq aVar aVar
  checkText (some "a") "the proof writes `a`, the frozen name the heading renamed `b`" interface
    "Theorem s16\n  Let b ∈ ℕ\n  Then b = b\nProof\n  Then b = b, as desired\n    := Eq.refl a\n" aEq ctxA

#heading_text

section
Throughout, suppose (0 : Nat) = 0, and call this the zero hypothesis

run_cmd Command.runTermElabM fun _ => do
  let ctx ← getLCtx
  let some fact := ctx.findFromUserName? `zeroHypothesis | throwError "missing standing hypothesis"
  Term.synthesizeSyntheticMVarsNoPostponing
  let proposition ← instantiateMVars fact.type
  let standing := ({} : Telescope).mkLocalDecl fact.fvarId fact.userName proposition fact.binderInfo
  let roots := NameSet.ofList [``Eq, ``Nat, ``OfNat.ofNat, ``instOfNatNat, ``rfl, ``Eq.refl,
    ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices]
  let i ← interfaceFromRoots (← getEnv) roots #[] #[]
  let i := {i with rawKinds := i.rawKinds.insert `«term_=_»}
  for (spelling, expected) in [("the zero hypothesis", none), ("zeroHypothesis", some "phrase")] do
    let proof := s!"Theorem standing\n  Then 0 = 0\nProof\n  By {spelling}, 0 = 0, as desired := zeroHypothesis\n"
    checkText expected s!"standing citation {spelling}" i proof proposition standing (({} : FVarIdSet).insert fact.fvarId)
end

section
Throughout, let n ∈ ℕ
Throughout, suppose n = n, and call this the reflexive hypothesis

run_cmd Command.runTermElabM fun _ => do
  Term.synthesizeSyntheticMVarsNoPostponing
  let ctx ← instantiateReadingTelescope (← getLCtx)
  let some fact := ctx.findFromUserName? `reflexiveHypothesis | throwError "missing standing hypothesis"
  let standing := ctx.foldl (init := {}) fun ids d => ids.insert d.fvarId
  let roots := NameSet.ofList [``Nat, ``Nat.succ, ``Nat.recAux, ``Nat.rec, ``Eq, ``Eq.refl, ``rfl,
    ``OfNat.ofNat, ``instOfNatNat, ``HAdd.hAdd, ``instHAdd, ``instAddNat, ``congrArg, ``ArtaCore.Rule.note]
  let base ← interfaceFromRoots (← getEnv) roots #[] Parser.inductionEliminators
  let i := {base with rawKinds := pilotRawKinds}
  for (spelling, expected) in [("the reflexive hypothesis", none), ("reflexiveHypothesis", some "phrase")] do
    let source := s!"Theorem dependent_phrase\n  Then n = n\nProof\n  We use induction on n\n  Case 0\n    By {spelling}, 0 = 0, as desired := reflexiveHypothesis\n  Case n + 1\n    By ih, n + 1 = n + 1, as desired := congrArg Nat.succ (ih rfl)\n"
    checkText expected s!"arm citation {spelling}" i source fact.type ctx standing
end

end ArtaCore.Input.HeadingTextControls
