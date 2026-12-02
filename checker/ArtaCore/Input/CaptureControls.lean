import ArtaCore.Input.ParserRun

/-! S1 and S39 read a collection before introducing the element it binds. These
controls distinguish the outer constant or variable from a witness of the same
name, and independently compare both binder scopes with the source bytes. -/
namespace ArtaCore.Input.CaptureControls
open Lean Meta Elab Term Command

def c : Nat := 5
def Family (k : Nat) := Fin (k + 1)
def sing (n : Nat) : Set Nat := fun m => m = n
theorem mem_sing (n : Nat) : n ∈ sing n := rfl

private def orElim : Eliminator :=
  {name := ``Or.elim, cases := #[(`inl, 1), (`inr, 1)], positions := #[0, 1, 2, 5, 3, 4]}

private def compose (_ : Name) (ctx : Telescope) (facts : Array Expr) (goal : Expr) : TermElabM Expr :=
  withLCtx ctx #[] do
    let some first := facts[0]? | mkEqRefl (← whnf goal).getAppArgs[1]!
    (facts.extract 1 facts.size).foldlM (fun chain fact => mkEqTrans chain fact) first

/-- The runners' pipeline on `source`, as `ClauseReadingControls.checkText` runs it. -/
private def checkText (refusal : Option String) (label : String) (interface : Interface)
    (source : String) (goal : Expr) (frozen : Telescope := {}) (original : Option String := none)
    (standing : FVarIdSet := {}) : TermElabM Unit := do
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
            name := `ArtaCore.CaptureEvidence, levelParams := [], type, value := term}) none with
        | .error e => throwError "kernel: {e.toMessageData {}}"
        | .ok _ => pure ()
        let (_, checked) ← (checkArtifact frozenContext parsed.proof goal type term).run {}
        -- Pair the checked judgments with the original bytes. Reparsing those
        -- bytes belongs to the independent surface check being exercised.
        let authored := {parsed with source := original.getD source}
        withOptions (·.setBool `artaCore.compareNative true) <|
          Parser.validateParsedSurface interface ctx authored checked.judgments (scope := {standing})
      pure none
    catch e => pure (some (← e.toMessageData.toString))
    finally saved.restore (restoreInfo := true)
  match refusal, failure with
  | none, none => logInfo m!"CAPTURE_ACCEPTED/{label}"
  | some expected, some actual =>
    if actual.contains expected then logInfo m!"CAPTURE_REFUSED/{label}: {expected}"
    else logError m!"{label}: expected {expected}, got {actual}"
  | none, some actual => logError m!"{label}: refused: {actual}"
  | some expected, none => logError m!"{label}: accepted, expected {expected}"

elab "#capture" : command => liftTermElabM do
  let roots : Signature := [``True, ``True.intro, ``False, ``Eq, ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat,
    ``instOfNatNat, ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices, ``Not, ``And, ``And.intro, ``And.left,
    ``And.right, ``Or, ``Or.inl, ``Or.inr, ``Or.elim, ``absurd, ``Eq.symm, ``Eq.trans, ``id, ``congrArg,
    ``Set, ``Set.instMembership, ``Membership.mem, ``Set.Mem, ``Exists, ``Exists.intro, ``c, ``sing,
    ``mem_sing, ``Family, ``Arta.Rule.eachChoice].foldl (·.insert ·) {}
  let i ← interfaceFromRoots (← getEnv) roots #[{name := `trans, theory := #[]}] #[orElim]
  let kinds := [`«term_∈_», `Lean.«term∀__,_», `Lean.«binderPred∈_», `«term_=_», `«term∃_,_», `Lean.«term∃__,_»]
  let interface := {i with rawKinds := kinds.foldl (·.insert ·) i.rawKinds}
  let captured := some "the earlier binder `n` is still in scope; choose a new name"
  let nat := Lean.mkConst ``Nat
  let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
  let choose (binder collection : String) (witness : String) :=
    s!"Theorem c1\n  Then 0 = 0.\nProof\n  Choose {binder} ∈ {collection} such that {binder} = {binder}\n    := ⟨{witness}, mem_sing {witness}, rfl⟩\n  Then 0 = 0, as desired\n    := congrArg (fun _ ↦ 0) this.2\n"
  checkText (some "mem_sing") "C1 zero is outside the outer singleton" interface
    (choose "c" "sing c" "0") zeroEq
  checkText none "a witness satisfying both possible readings" interface
    (choose "c" "sing c" "5") zeroEq
  checkText none "the collection denotes the outer c and the property the witness" interface
    ((choose "c" "sing c" "5").replace "such that c = c" "such that c = 5") zeroEq
  checkText none "C1 control (positive): binder `y`, the witness `c` in `sing c`" interface
    (choose "y" "sing c" "c") zeroEq
  let pointwise ← Term.elabType (← `(∀ _ : Nat, ∃ v ∈ sing c, v = 5))
  Term.synthesizeSyntheticMVarsNoPostponing
  let (hasPointwise, fact) ← (addVariable {} `h (← instantiateMVars pointwise)).run' {}
  let hypothesis := "  Suppose ∀ k : Nat, ∃ v ∈ sing c, v = 5, and call this h.\n"
  let valued := "Theorem valued\n" ++ hypothesis ++ "  Then 0 = 0.\nProof\n  For each k, choose c k ∈ sing c such that c k = 5 using h := h\n  Hence 0 = 0, as desired := And.left (And.intro rfl (this 0))\n"
  checkText none "pointwise membership reads the outer singleton before the function" interface
    valued zeroEq hasPointwise
  checkText (some "source binder") "the oracle detects a different constant collection" interface
    valued zeroEq hasPointwise (some (valued.replace "choose c k ∈ sing c" "choose c k ∈ sing 0"))
  checkText none "a standing universal has no source position in the proof" interface
    (valued.replace hypothesis "") zeroEq hasPointwise none (({} : FVarIdSet).insert fact.fvarId!)
  let dependent ← Term.elabType (← `(∀ k : Nat, ∃ v ∈ sing k, v = k))
  Term.synthesizeSyntheticMVarsNoPostponing
  let (withDependent, _) ← (addVariable {} `h (← instantiateMVars dependent)).run' {}
  let dependentChoice := "Theorem each\n  Suppose ∀ k : Nat, ∃ v ∈ sing k, v = k, and call this h.\n  Then 0 = 0.\nProof\n  For each k, choose x k ∈ sing k such that x k = k using h := h\n  Hence 0 = 0, as desired := And.left (And.intro rfl (this 0))\n"
  checkText none "the collection depends on the index" interface dependentChoice zeroEq withDependent
  checkText (some "source binder") "independent check of the pointwise collection" interface
    dependentChoice zeroEq withDependent (some (dependentChoice.replace "x k ∈ sing k" "x k ∈ sing c"))
  checkText (some "source binder") "independent check of the pointwise property" interface
    dependentChoice zeroEq withDependent (some (dependentChoice.replace "such that x k = k" "such that x k = c"))
  let dependentType ← Term.elabType (← `(∀ k : Nat, ∃ v : Family k, v = v))
  Term.synthesizeSyntheticMVarsNoPostponing
  let (typedPremise, _) ← (addVariable {} `h (← instantiateMVars dependentType)).run' {}
  let typedChoice := "Theorem typedChoice\n  Suppose ∀ k : Nat, ∃ v : Family k, v = v, and call this h.\n  Then 0 = 0.\nProof\n  For each k, choose x k : Family k such that x k = x k using h := h\n  Hence 0 = 0, as desired := And.left (And.intro rfl (this 0))\n"
  checkText none "dependent witness type" interface typedChoice zeroEq typedPremise
  checkText (some "source binder") "independent check of the dependent type" interface
    typedChoice zeroEq typedPremise (some (typedChoice.replace "choose x k : Family k" "choose x k : Family 0"))
  -- These are kernel-checked judgments for the wrong source. Every low-level
  -- read agrees with Lean at its own call site, including the wrong collection.
  let genuine := choose "y" "sing c" "c"
  checkText (some "source binder") "source oracle compares the outer collection" interface
    genuine zeroEq {} (some (choose "y" "sing 0" "0"))
  checkText (some "source binder") "source oracle compares the property under its witness" interface
    genuine zeroEq {} (some (genuine.replace "such that y = y" "such that c = c"))
  checkText none "source oracle accepts the same bytes and both binding scopes" interface
    genuine zeroEq {} (some genuine)
  let (ctxN, n) ← (addVariable {} `n nat).run' {}
  let chooseN (binder : String) :=
    s!"Theorem c1b\n  Let n ∈ ℕ.\n  Then 0 = 0.\nProof\n  Choose {binder} ∈ sing n such that {binder} = {binder}\n    := ⟨n, mem_sing n, rfl⟩\n  Then 0 = 0, as desired\n    := congrArg (fun _ ↦ 0) this.2\n"
  checkText captured "C1b the witness `n` would rebind the heading's `n`" interface (chooseN "n") zeroEq ctxN
  checkText none "C1b control: binder `y`" interface (chooseN "y") zeroEq ctxN
  let memberGoal ← withLCtx ctxN #[] <| withLocalDeclD `m nat fun m => do
    mkForallFVars #[m] (.forallE `hm (← mkAppM ``Membership.mem #[mkApp (Lean.mkConst ``sing) n, m]) zeroEq .default)
  let letting (binder : String) :=
    s!"Theorem l1\n  Let n ∈ ℕ.\n  Then ∀ m ∈ sing n, 0 = 0.\nProof\n  Let {binder} ∈ sing n\n  Then 0 = 0, as desired\n    := rfl\n"
  checkText captured "L1 `Let n ∈ sing n` would rebind the heading's `n`" interface (letting "n") memberGoal ctxN
  checkText none "L1 control: binder `m`" interface (letting "m") memberGoal ctxN
  let originalLet := letting "m"
  let changedLet := originalLet.replace "Let m ∈ sing n" "Let m ∈ sing 0"
  checkText (some "source binder") "source oracle compares the outer collection of Let" interface
    originalLet memberGoal ctxN (some changedLet)
  checkText none "source oracle accepts the written Let collection" interface
    originalLet memberGoal ctxN (some originalLet)

#capture

end ArtaCore.Input.CaptureControls
