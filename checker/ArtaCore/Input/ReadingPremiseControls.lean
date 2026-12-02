import ArtaCore.Input.ParserRun

/-! These controls check how the reader identifies the latest fact after a definition, a
heading supposition, or a chain. They cover shadowed names and claims that restate a fact. -/
namespace ArtaCore.Input.ReadingPremiseControls
open Lean Meta Elab Term Command

def P : Prop := 0 = 0
def Q : Prop := 0 = 0
def c : Nat := 0
theorem zero_of {x : Nat} {S : Set Nat} (_ : x ∈ S) : 0 = 0 := rfl

private def orElim : Eliminator :=
  {name := ``Or.elim, cases := #[(`inl, 1), (`inr, 1)], positions := #[0, 1, 2, 5, 3, 4]}

private def compose (_ : Name) (ctx : Telescope) (facts : Array Expr) (goal : Expr) : TermElabM Expr :=
  withLCtx ctx #[] do
    let some first := facts[0]? | mkEqRefl (← whnf goal).getAppArgs[1]!
    (facts.extract 1 facts.size).foldlM (fun chain fact => mkEqTrans chain fact) first

/-- The runners' pipeline on `source`, as `ClauseReadingControls.checkText` runs it. -/
private def checkText (refusal : Option String) (label : String) (interface : Interface)
    (source : String) (goal : Expr) (frozen : Telescope := {}) : TermElabM Unit := do
  let saved ← Term.saveState
  let failure ← try
      let ctx ← try Parser.headingTelescope interface (← Parser.parseStatement source) frozen
        catch _ => pure frozen
      withLCtx ctx #[] <| withNewLocalInstances (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) 0 do
        Parser.verifyHeading interface (← Parser.parseStatement source) ctx goal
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
            name := `ArtaCore.ReadingPremiseEvidence, levelParams := [], type, value := term}) none with
        | .error e => throwError "kernel: {e.toMessageData {}}"
        | .ok _ => pure ()
        let (_, checked) ← (checkArtifact frozenContext parsed.proof goal type term).run {}
        Parser.validateParsedSurface interface ctx parsed checked.judgments
      pure none
    catch e => pure (some (← e.toMessageData.toString))
    finally saved.restore (restoreInfo := true)
  match refusal, failure with
  | none, none => logInfo m!"READING_ACCEPTED/{label}"
  | some expected, some actual =>
    if actual.contains expected then logInfo m!"READING_REFUSED/{label}: {expected}"
    else logError m!"{label}: expected {expected}, got {actual}"
  | none, some actual => logError m!"{label}: refused: {actual}"
  | some expected, none => logError m!"{label}: accepted, expected {expected}"

elab "#reading_premises" : command => liftTermElabM do
  let roots : Signature := [``True, ``True.intro, ``False, ``Eq, ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat,
    ``instOfNatNat, ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices, ``Not, ``And, ``And.intro, ``Or,
    ``Or.inl, ``Or.inr, ``Or.elim, ``absurd, ``Eq.symm, ``Eq.trans, ``id, ``congrArg, ``Set,
    ``Set.instMembership, ``Membership.mem, ``Set.Mem, ``Exists, ``Exists.intro, ``P, ``Q, ``c,
    ``zero_of, ``Ne, ``HAdd.hAdd, ``instHAdd, ``instAddNat, ``Nat.add].foldl (·.insert ·) {}
  let i ← interfaceFromRoots (← getEnv) roots #[{name := `trans, theory := #[]}] #[orElim]
  let kinds := [`«term_+_», `«term_≠_», `«term_∈_», `Lean.«term∀__,_», `Lean.«binderPred∈_», `«term_=_», `«term∃_,_»]
  let interface := {i with rawKinds := kinds.foldl (·.insert ·) i.rawKinds}
  let r9 := some "must mention d"
  let nat := Lean.mkConst ``Nat
  let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
  -- `q` binds its own `d`.
  let allZero ← withLocalDeclD `x nat fun x => mkForallFVars #[x] zeroEq
  checkText r9 "`q` binds its own `d`" interface
    "Theorem m1\n  Then ∀ x : ℕ, 0 = 0.\nProof\n  We have 0 = 0\n    := rfl\n  Let d = 5\n  By this, ∀ d : ℕ, 0 = 0, as desired\n    := fun _ ↦ this\n" allZero
  checkText r9 "control: `q` binds `y`" interface
    "Theorem m1c\n  Then ∀ x : ℕ, 0 = 0.\nProof\n  We have 0 = 0\n    := rfl\n  Let d = 5\n  By this, ∀ y : ℕ, 0 = 0, as desired\n    := fun _ ↦ this\n" allZero
  -- R9, (M2): the latest fact is the heading's unnamed supposition.
  let (ctxH, _) ← (addVariable {} `h zeroEq).run' {}
  checkText r9 "latest fact an unnamed heading supposition" interface
    "Theorem m2\n  Suppose 0 = 0.\n  Then 0 = 0.\nProof\n  Let d = 5\n  By this, 0 = 0, as desired\n    := this\n" zeroEq ctxH
  checkText none "control (positive): `q` mentions d" interface
    "Theorem m2p\n  Suppose 0 = 0.\n  Then 5 = 5.\nProof\n  Let d = 5\n  By this, d = 5, as desired\n    := Eq.trans (congrArg (fun _ ↦ d) this) rfl\n" (← mkEq (mkNatLit 5) (mkNatLit 5)) ctxH
  -- R9, (M2b): the latest fact is the membership `Let x ∈ S` supposes.
  let setNat := mkApp (Lean.mkConst ``Set [0]) nat
  let (ctxS, s) ← (addVariable {} `S setNat).run' {}
  let memberGoal ← withLCtx ctxS #[] <| withLocalDeclD `x nat fun x => do
    mkForallFVars #[x] (.forallE `hx (← mkAppM ``Membership.mem #[s, x]) zeroEq .default)
  checkText r9 "latest fact the membership `Let x ∈ S` supposes" interface
    "Theorem m2b\n  Let S : Set ℕ.\n  Then ∀ x ∈ S, 0 = 0.\nProof\n  Let x ∈ S\n  Let d = 5\n  By this, 0 = 0, as desired\n    := zero_of this\n" memberGoal ctxS
  checkText none "control: no definition in between" interface
    "Theorem m2bc\n  Let S : Set ℕ.\n  Then ∀ x ∈ S, 0 = 0.\nProof\n  Let x ∈ S\n  By this, 0 = 0, as desired\n    := zero_of this\n" memberGoal ctxS
  -- (M3, M3b): `using this` names the latest fact.
  checkText r9 "`q using this` past `Let d = 5`" interface
    "Theorem m3\n  Then 0 = 0.\nProof\n  We have 0 = 0\n    := rfl\n  Let d = 5\n  Then 0 = 0, as desired using this\n    := this\n" zeroEq
  checkText none "an intermediate claim `q using this`" interface
    "Theorem m3b\n  Then 0 = 0.\nProof\n  We have 0 = 0\n    := rfl\n  We have 0 = 0 using this\n    := this\n  Then 0 = 0, as desired\n    := this\n" zeroEq
  -- A shape not tried: the latest fact is the hypothesis a heading `Let`'s `such that` states.
  let (ctxN, n) ← (addVariable {} `n nat).run' {}
  let nEq ← withLCtx ctxN #[] <| mkEq n (mkNatLit 0)
  let (ctxNH, _) ← (addVariable ctxN `h nEq).run' {}
  checkText r9 "S13 latest fact a heading `Let`'s `such that`" interface
    "Theorem s13\n  Let n ∈ ℕ such that n = 0.\n  Then 0 = 0.\nProof\n  Let d = 5\n  By this, 0 = 0, as desired\n    := congrArg (fun _ ↦ 0) this\n" zeroEq ctxNH
  checkText none "S13 control: no definition in between" interface
    "Theorem s13c\n  Let n ∈ ℕ such that n = 0.\n  Then 0 = 0.\nProof\n  By this, 0 = 0, as desired\n    := congrArg (fun _ ↦ 0) this\n" zeroEq ctxNH
  -- V4, the restated fact found through a name a later claim shadows.
  let p := Lean.mkConst ``P
  let q := Lean.mkConst ``Q
  let (ctxP, _) ← (addVariable {} `h p).run' {}
  let heading := "  Suppose P, and call this h.\n  Then Q.\n"
  checkText (some "earlier binder `h`") "the restated `h : P` is shadowed by a later `h`" interface
    s!"Theorem r1\n{heading}Proof\n  By h, we have Q, and call this h\n    := h\n  We have P\n    := ‹P›\n  By h, Q, as desired\n    := h\n" q ctxP
  checkText (some "unused") "control: the later claim is named `k`" interface
    s!"Theorem r1c\n{heading}Proof\n  By h, we have Q, and call this k\n    := h\n  We have P\n    := ‹P›\n  By k, Q, as desired\n    := k\n" q ctxP
  checkText none "control (positive): the restating claim is used" interface
    s!"Theorem r1p\n{heading}Proof\n  By h, we have Q\n    := h\n  We have P\n    := ‹P›\n  By this, Q, as desired\n    := this\n" q ctxP
  let two := mkNatLit 2
  let twoEq ← mkEq two two
  let (typedCtx, _) ← (addVariable {} `h (← mkEq (mkNatLit 0) (mkNatLit 0))).run' {}
  let claim (fact statement witness goal : String) :=
    s!"Theorem restated\n  Suppose {fact}, and call this h.\n  Then {goal}.\nProof\n  We have {statement} := {witness}\n  By h, {goal}, as desired := h\n"
  checkText none "identical sealed formulas with different spelling" interface
    (claim "(0 : ℕ) = 0" "0 = 0" "rfl" "0 = 0") zeroEq typedCtx
  let onePlus ← mkEq (mkNatAdd (mkNatLit 1) (mkNatLit 1)) two
  let (quoteCtx, _) ← (addVariable {} `h onePlus).run' {}
  checkText none "a quotation supplies exactly the fact" interface
    (claim "1 + 1 = 2" "2 = 2" "‹1 + 1 = 2›" "2 = 2") twoEq quoteCtx
  checkText (some "unused") "unfolding alone leaves an argument claim" interface
    (claim "1 + 1 = 2" "2 = 2" "rfl" "2 = 2") twoEq quoteCtx
  -- V4, `c = c` after `Let c ∈ ℕ` reads the new `c`, restating nothing.
  let cc := Lean.mkConst ``c
  let cEq ← mkEq cc cc
  let (ctxC, _) ← (addVariable {} `hc cEq).run' {}
  let allC ← withLocalDeclD `y nat fun y => mkForallFVars #[y] cEq
  let headingC := "  Suppose c = c, and call this hc.\n  Then ∀ y : ℕ, c = c.\n"
  checkText (some "unused") "`c = c` after `Let c ∈ ℕ`, unused" interface
    s!"Theorem r2\n{headingC}Proof\n  Let c ∈ ℕ\n  We have c = c\n    := rfl\n  By hc, ArtaCore.Input.ReadingPremiseControls.c = ArtaCore.Input.ReadingPremiseControls.c, as desired\n    := hc\n" allC ctxC
  checkText none "control: no shadowing, `c = c` restates the heading's fact" interface
    s!"Theorem r2c\n{headingC}Proof\n  Let z ∈ ℕ\n  We have c = c\n    := rfl\n  By hc, c = c, as desired\n    := hc\n" allC ctxC
  -- A definition rebinds the formula's variable.
  let (ctxX, x) ← (addVariable {} `x nat).run' {}
  let xEq ← withLCtx ctxX #[] <| mkEq x (mkNatLit 0)
  let (ctxXH, _) ← (addVariable ctxX `h1 xEq).run' {}
  checkText (some "earlier binder `x`") "`x = 0` after `Let x = 0`, unused" interface
    "Theorem p3\n  Let x ∈ ℕ.\n  Suppose x = 0, and call this h1.\n  Then 0 = 0.\nProof\n  Let x = 0\n  We have x = 0\n    := Eq.refl 0\n  By h1, 0 = 0, as desired\n    := congrArg (fun _ ↦ 0) h1\n" zeroEq ctxXH
  checkText none "control: no definition rebinds `x`" interface
    "Theorem p3c\n  Let x ∈ ℕ.\n  Suppose x = 0, and call this h1.\n  Then 0 = 0.\nProof\n  We have x = 0\n    := h1\n  By h1, 0 = 0, as desired\n    := congrArg (fun _ ↦ 0) h1\n" zeroEq ctxXH

  -- A chain's fact stood in the parser's list under its first link, so an
  -- unused claim spelled as that link was taken to restate the chain's fact `a = c`.
  let (ctxABC, abc) ← (do
    let (c1, a) ← addVariable {} `a nat
    let (c2, b) ← addVariable c1 `b nat
    let (c3, c) ← addVariable c2 `c nat
    let (c4, _) ← addVariable c3 `h (← withLCtx c3 #[] <| mkEq a b)
    let (c5, _) ← addVariable c4 `k (← withLCtx c4 #[] <| mkEq b c)
    return (c5, (a, c)) : CheckM _).run' {}
  let acEq ← withLCtx ctxABC #[] <| mkEq abc.1 abc.2
  let chain (final : String) :=
    "Theorem p3c\n  Let a, b, c ∈ ℕ.\n  Suppose a = b.\n  Suppose b = c.\n  Then a = c.\nProof\n" ++
    "  We have a = b\n              := ‹a = b›\n            = c\n              := ‹b = c›\n" ++
    "  We have a = b\n    := ‹a = b›\n" ++ final
  checkText (some "unused") "(2) an unused claim spelled as a chain's first link" interface
    (chain "  Then a = c, as desired\n    := ‹a = c›\n") acEq ctxABC
  checkText none "(2) control: the claim is used" interface
    (chain "  Then a = c, as desired\n    := Eq.trans this (Eq.trans (Eq.symm this) ‹a = c›)\n") acEq ctxABC

  -- A continued chain leaves its endpoint as the latest fact. A first link can
  -- have the same left side and still fail to contradict the earlier hypothesis.
  let b := (ctxABC.findFromUserName? `b).get!.toExpr
  let chainContradiction (endName : String) (extraLink : Bool) :=
    "Theorem chain_contradiction\n  Let a, b, c ∈ ℕ.\n  Suppose a = b.\n  Suppose b = c.\n" ++
    s!"  Suppose a ≠ {endName}.\n  Then 0 = 0.\nProof\n" ++
    "  We have a = b\n              := ‹a = b›\n" ++
    (if extraLink then "            = b\n              := Eq.refl b\n" else "") ++
    "            = c\n              := ‹b = c›\n  This is a contradiction\n"
  for (name, rhs) in [("c", abc.2), ("b", b)] do
    let neq ← withLCtx ctxABC #[] <| mkAppM ``Ne #[abc.1, rhs]
    let (ctx, _) ← (addVariable ctxABC `opposed neq).run' {}
    for extra in [false, true] do
      let expected := if name == "c" then none else some "no fact"
      checkText expected s!"chain contradiction with a ≠ {name}, extra link {extra}" interface
        (chainContradiction name extra) zeroEq ctx

#reading_premises

end ArtaCore.Input.ReadingPremiseControls
