import ArtaCore.Input.CorpusFixtureControls
import ArtaCore.Input.ParserRun
import ArtaCore.Input.HeadingScopeLaterDeclarative

/-! Boundary findings on the theorem's heading and on names, through the whole
public text pipeline: parse the bytes, produce untrusted records, have the kernel
check the assembled theorem, replay `checkArtifact`, and check the parsed surface
premises, which include the heading against the theorem.

* the kernel's type must be the statement as read, compared structurally up to
  bound names, not up to definitional equality (semantics, lines 1093-1096).
* a heading states every binder
  except the section variables, and a proof names only
  binders its text declares (semantics, lines 293-295 and 612-617).
* a written name denotes the latest binder of that name, so
  a citation does not pass over a variable to reach a result (line 879).
* Arta has no elaboration for a fact noted in
  a preamble, so a heading that notes one is refused.
* from text: a justification is read
  at its goal before defaults apply, and a stuck reading is refused for itself. -/
namespace ArtaCore.Input.HeadingReadingControls
open Lean Meta Elab Term Command

structure W where
  tag : Nat
def w0 : W := ⟨0⟩
instance instOfNatW : OfNat W 0 := ⟨w0⟩

theorem testResult : (0 : Nat) = 0 := rfl

private def compose (_ : Name) (ctx : Telescope) (facts : Array Expr) (goal : Expr) : TermElabM Expr :=
  withLCtx ctx #[] do
    let some first := facts[0]? | mkEqRefl (← whnf goal).getAppArgs[1]!
    (facts.extract 1 facts.size).foldlM (fun chain fact => mkEqTrans chain fact) first

/-- The text pipeline of `SentenceBoundaryControls`, with no section variables: every
binder of `ctx` is the theorem's own. A mismatch is logged as an error, so that
every line reports. -/
private def checkText (refusal : Option String) (label : String) (interface : Interface)
    (source : String) (goal : Expr) (ctx : Telescope := {}) : TermElabM Unit := do
  let saved ← Term.saveState
  let failure ← try
    -- The proof reads the theorem's binders under the names its heading gives them, as the
    -- runners read them (`Parser.headingTelescope`).
    let ctx ← try Parser.headingTelescope interface (← Parser.parseStatement source) ctx catch _ => pure ctx
    withLCtx ctx #[] <| withNewLocalInstances (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr) 0 do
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
          name := `ArtaCore.BoundaryHeadingEvidence, levelParams := [], type, value := term}) none with
      | .error e => throwError "kernel: {e.toMessageData {}}"
      | .ok _ => pure ()
      let (_, checked) ← (checkArtifact frozen parsed.proof goal type term).run {}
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
  let roots : Signature := [``True, ``True.intro, ``False, ``Eq, ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat,
    ``instOfNatNat, ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices, ``Not, ``And, ``And.intro, ``Or,
    ``Eq.symm, ``Eq.trans, ``HAdd.hAdd, ``instHAdd, ``instAddNat, ``Nat.add, ``Nat.add_comm,
    ``W, ``W.mk, ``w0, ``instOfNatW, ``testResult, ``of_not_not, ``id, ``congrArg,
    ``Inhabited, ``Inhabited.default].foldl (·.insert ·) {}
  interfaceFromRoots (← getEnv) roots #[{name := `trans, theory := #[]}] #[]

elab "#boundary_heading_structure" : command => liftTermElabM do
  let interface ← interface
  let nat := Lean.mkConst ``Nat
  let one := mkNatLit 1
  let two := mkNatLit 2
  let twoEqTwo ← mkEq two two
  -- `1 + 1 = 2` is only definitionally `2 = 2`.
  checkText (some "parsed heading differs") "heading `1 + 1 = 2` over the theorem `2 = 2`" interface
    "Theorem reduced_arithmetic_heading\n  Then 1 + 1 = 2.\nProof\n  Then 1 + 1 = 2, as desired\n    := rfl\n" twoEqTwo
  checkText none "control: the heading states the theorem" interface
    "Theorem literal_arithmetic_heading\n  Then 2 = 2.\nProof\n  Then 2 = 2, as desired\n    := rfl\n" twoEqTwo
  let (ctx, goal) ← withLocalDeclD `n nat fun n => do
    return ((← getLCtx), ← mkEq (← mkAdd n (mkNatLit 0)) n)
  checkText (some "parsed heading differs") "heading `n = n` over the theorem `n + 0 = n`" interface
    "Theorem reflexive_heading\n  Let n ∈ ℕ.\n  Then n = n.\nProof\n  Then n = n, as desired\n    := rfl\n" goal ctx
  checkText none "control: the heading states the theorem" interface
    "Theorem unreduced_heading\n  Let n ∈ ℕ.\n  Then n + 0 = n.\nProof\n  Then n + 0 = n, as desired\n    := rfl\n" goal ctx
  -- a hypothesis that is not a section variable must be stated.
  let (hctx, _) ← (addVariable {} `h (← mkEq (mkNatLit 0) one)).run' {}
  checkText (some "heading states 0 parameters, but the theorem has 1") "heading omits the hypothesis `0 = 1`" interface
    "Theorem omitted_hypothesis\n  Then 2 = 2.\nProof\n  Then 2 = 2, as desired\n    := rfl\n" twoEqTwo hctx
  checkText none "control: the heading states the hypothesis" interface
    "Theorem stated_hypothesis\n  Suppose 0 = 1.\n  Then 2 = 2.\nProof\n  Then 2 = 2, as desired\n    := rfl\n" twoEqTwo hctx
  let (h4ctx, _) ← (addVariable {} `h twoEqTwo).run' {}
  checkText (some "parsed heading differs") "heading hypothesis `1 + 1 = 2` over `2 = 2`" interface
    "Theorem changed_hypothesis\n  Suppose 1 + 1 = 2.\n  Then 2 = 2.\nProof\n  Then 2 = 2, as desired\n    := rfl\n" twoEqTwo h4ctx
#boundary_heading_structure

elab "#boundary_heading_binders" : command => liftTermElabM do
  let interface ← interface
  let nat := Lean.mkConst ``Nat
  let zero := mkNatLit 0
  -- The frozen theorem `∀ (a : ℕ) (h : a = 0), …`, whose binder `h` has a writable name.
  let (ctx, a) ← (do
    let (c1, a) ← addVariable {} `a nat
    let (c2, _) ← addVariable c1 `h (← withLCtx c1 #[] <| mkEq a zero)
    return (c2, a)).run' {}
  let aEqA ← withLCtx ctx #[] <| mkEq a a
  let zeroEqA ← withLCtx ctx #[] <| mkEq zero a
  -- the heading never declares `a`, which is not a section variable.
  checkText (some "heading states 1 parameters, but the theorem has 2") "heading never declares `a`" interface
    "Theorem undeclared_heading_variable\n  Suppose a = 0.\n  Then a = a.\nProof\n  Then a = a, as desired\n    := rfl\n" aEqA ctx
  -- the proof names the frozen hypothesis `h`, which the text never names.
  -- A parameter the heading leaves unnamed has no writable name (`Parser.headingTelescope`).
  checkText (some "unresolved identifier h")
    "justification names the undeclared hypothesis `h`" interface
    "Theorem undeclared_proof_name\n  Let a ∈ ℕ.\n  Suppose a = 0.\n  Then 0 = a.\nProof\n  Then 0 = a, as desired\n    := Eq.symm h\n" zeroEqA ctx
  checkText none "control: the proof quotes the supposition" interface
    "Theorem quoted_supposition\n  Let a ∈ ℕ.\n  Suppose a = 0.\n  Then 0 = a.\nProof\n  Then 0 = a, as desired\n    := Eq.symm ‹a = 0›\n" zeroEqA ctx
  checkText (some "cannot resolve citation `h`")
    "citation names the undeclared hypothesis `h`" interface
    "Theorem undeclared_citation\n  Let a ∈ ℕ.\n  Suppose a = 0.\n  Then 0 = a.\nProof\n  By h, 0 = a, as desired\n    := Eq.symm h\n" zeroEqA ctx
  checkText none "control: the heading names the hypothesis `h`" interface
    "Theorem named_supposition\n  Let a ∈ ℕ.\n  Suppose a = 0, and call this h.\n  Then 0 = a.\nProof\n  By h, 0 = a, as desired\n    := Eq.symm h\n" zeroEqA ctx
#boundary_heading_binders

elab "#boundary_heading_names" : command => liftTermElabM do
  let interface ← interface
  let zeroEq ← mkEq (mkNatLit 0) (mkNatLit 0)
  -- `testResult` denotes the heading's variable; a reason cannot cite it.
  let (vctx, _) ← (addVariable {} `testResult (Lean.mkConst ``Nat)).run' {}
  checkText (some "a reason cannot cite the variable `testResult`") "`By testResult` where the name denotes a variable" interface
    "Theorem shadowed_result\n  Let testResult ∈ ℕ.\n  Then 0 = 0.\nProof\n  By testResult, 0 = 0, as desired\n    := ArtaCore.Input.HeadingReadingControls.testResult\n" zeroEq vctx
  checkText none "control: the result, with no variable of that name" interface
    "Theorem unshadowed_result\n  Then 0 = 0.\nProof\n  By testResult, 0 = 0, as desired\n    := ArtaCore.Input.HeadingReadingControls.testResult\n" zeroEq
  -- a preamble cannot note a fact, true or false, justified or not.
  checkText (some "a heading cannot note a fact") "preamble notes `0 = 0`" interface
    "Theorem true_preamble\n  Note that 0 = 0.\n    := rfl\n  Then 0 = 0.\nProof\n  Then 0 = 0, as desired\n    := rfl\n" zeroEq
  checkText (some "a heading cannot note a fact") "preamble notes the false `0 = 1` by `rfl`" interface
    "Theorem false_preamble\n  Note that 0 = 1.\n    := rfl\n  Then 0 = 0.\nProof\n  Then 0 = 0, as desired\n    := rfl\n" zeroEq
  checkText (some "a heading cannot note a fact") "preamble notes `0 = 1` by a name that resolves to nothing" interface
    "Theorem unresolved_preamble\n  Note that 0 = 1.\n    := noSuchLemma\n  Then 0 = 0.\nProof\n  Then 0 = 0, as desired\n    := rfl\n" zeroEq
#boundary_heading_names

elab "#boundary_text_readings" : command => liftTermElabM do
  let interface ← interface
  -- from text: Lean reads `(Eq.refl 0 : _)` at `(0 : W) = 0`.
  let zero ← mkAppOptM ``OfNat.ofNat #[Lean.mkConst ``W, mkRawNatLit 0, Lean.mkConst ``instOfNatW]
  let wZero ← mkEq zero zero
  checkText none "`(Eq.refl 0 : _)` at `(0 : W) = 0`" interface
    "Theorem inferred_justification_type\n  Then (0 : W) = 0.\nProof\n  Then (0 : W) = 0, as desired\n    := (Eq.refl 0 : _)\n" wZero
  checkText none "control: `Eq.refl 0` at `(0 : W) = 0`" interface
    "Theorem expected_justification_type\n  Then (0 : W) = 0.\nProof\n  Then (0 : W) = 0, as desired\n    := Eq.refl 0\n" wZero
  -- from text: refused for its own stuck problem, not for a leaked one.
  let (ctx, goal) ← withLocalDeclD `n (Lean.mkConst ``Nat) fun n => do
    return ((← getLCtx), ← mkEq n n)
  checkText (some "typeclass instance problem is stuck") "justification with a stuck instance problem" interface
    "Theorem unresolved_instance\n  Let n ∈ ℕ.\n  Then n = n.\nProof\n  Then n = n, as desired\n    := Eq.refl (n : (fun _ ↦ Nat) default)\n" goal ctx
  checkText none "control: the same justification without the stuck problem" interface
    "Theorem resolved_instance\n  Let n ∈ ℕ.\n  Then n = n.\nProof\n  Then n = n, as desired\n    := Eq.refl (n : Nat)\n" goal ctx
#boundary_text_readings

/-- The heading check alone, with `scope`, logging a mismatch as an error. -/
private def checkHeading (refusal : Option String) (label : String) (interface : Interface)
    (source : String) (goal : Expr) (scope : Parser.HeadingScope) : TermElabM Unit := do
  let saved ← Term.saveState
  let failure ← try
      Parser.verifyHeading interface (← Parser.parseStatement source) {} goal scope
      pure none
    catch e => pure (some (← e.toMessageData.toString))
  saved.restore (restoreInfo := true)
  match refusal, failure with
  | none, none => logInfo m!"BOUNDARY_ACCEPTED/{label}"
  | some expected, some actual =>
    if actual.contains expected then logInfo m!"BOUNDARY_REFUSED/{label}: {expected}"
    else logError m!"{label}: expected {expected}, got {actual}"
  | none, some actual => logError m!"{label}: refused: {actual}"
  | some expected, none => logError m!"{label}: accepted, expected {expected}"

open ArtaCore.Input.HeadingScope in
elab "#boundary_heading_environment" : command => liftTermElabM do
  -- A heading is read
  -- where its theorem stands, in its module's import closure. `laterPick`, from a
  -- later module, wins native resolution in this file's environment.
  let roots : Signature := [``Eq, ``Nat, ``Pick, ``Pick.mk, ``Pick.value, ``picked, ``basePick,
    ``laterPick, ``baseTheorem].foldl (·.insert ·) {}
  let interface ← interfaceFromRoots (← getEnv) roots #[] #[]
  requireExternalHeadingRefusal ``baseTheorem
  let atScope := fun (resolved : Name) => mkEq (mkApp (Lean.mkConst ``picked) (Lean.mkConst resolved))
    (mkApp (Lean.mkConst ``picked) (Lean.mkConst resolved))
  let source := "Theorem baseTheorem\n  Then ArtaCore.Input.HeadingScope.picked = ArtaCore.Input.HeadingScope.picked.\nProof\n  Then 0 = 0, as desired\n    := rfl\n"
  let baseType := (← getConstInfo ``baseTheorem).type
  unless baseType == (← atScope ``basePick) do throwError "the fixture theorem must use basePick"
  -- The same heading read in the full environment means `laterPick`: refused, as zero_smul was.
  checkHeading (some "parsed heading differs") "control: the same heading read in the full environment"
    interface source baseType {}
  checkHeading none "control: that statement read in the full environment" interface source
    (← atScope ``laterPick) {}
#boundary_heading_environment

end ArtaCore.Input.HeadingReadingControls
