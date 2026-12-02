import ArtaCore.Input.ParserRun

/-! No book text is elaborated before its kind screen passes (semantics,
"Written terms": every formula a book writes is `stated`, and a node of an undeclared kind fails
`raw`). Lean's `by_elab` term runs a `TermElabM` program when it elaborates, so a heading that the
checker elaborates before screening can run code. The heading telescope and part selector both
need the kind screen. The checker elaborates a heading only through
`Parser.ScreenedHeading`, which `Parser.screenHeading` alone constructs, and a part heading only
after `NativeReading.checkKinds`.

Each attack's program writes a marker file; the run must refuse and leave no marker. The cases run
the runners' pipeline in their order: the heading's telescope first, then the heading, the parser,
the producer, the kernel, `checkArtifact` and the surface premises.

* A supposition, a part heading `Proof that`, a `Let`'s
  carrier.
* S1 to S6: a typed binder, a `such that` condition, a binder
  of a word quantifier inside a supposition, a labelled part of the conclusion, `Proof of f is well
  defined`, and the conclusion of a statement whose proof has parts.
* Controls: the same texts with an ordinary formula are accepted.

The exit-status control (R4Forge: a program calling `IO.Process.exit 0`) cannot run inside this
file, whose own status it would forge: `check-forge.sh` runs it as a process of its own. -/
namespace ArtaCore.Input.ElaborationScreenControls
open Lean Meta Elab Term Command

private def compose (_ : Name) (ctx : Telescope) (facts : Array Expr) (goal : Expr) : TermElabM Expr :=
  withLCtx ctx #[] do
    let some first := facts[0]? | mkEqRefl (← whnf goal).getAppArgs[1]!
    (facts.extract 1 facts.size).foldlM (fun chain fact => mkEqTrans chain fact) first

/-- Where a case's program writes its marker. -/
private def markerPath (label : String) : System.FilePath :=
  s!".cache/elaboration-screen-{label}"

/-- A heading formula that is a program: when elaborated, it writes `label`'s marker and then
elaborates to `value`. -/
private def program (label value : String) : String :=
  s!"(by_elab do IO.FS.writeFile \"{markerPath label}\" \"book text ran\"; {value})"

/-- The runners' pipeline on `source`. With `refusal := some s`, the run must refuse with a
message containing `s`; with `none`, it must accept. Either way, no marker may stand afterwards:
book text never runs in the checker. A mismatch is logged as an error. -/
private def checkText (refusal : Option String) (label : String) (interface : Interface)
    (source : String) (goal : Expr) (frozen : Telescope := {}) : TermElabM Unit := do
  let marker := markerPath label
  if ← marker.pathExists then IO.FS.removeFile marker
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
            name := `ArtaCore.ElaborationScreenEvidence, levelParams := [], type, value := term}) none with
        | .error e => throwError "kernel: {e.toMessageData {}}"
        | .ok _ => pure ()
        let (_, checked) ← (checkArtifact frozenContext parsed.proof goal type term).run {}
        Parser.validateParsedSurface interface ctx parsed checked.judgments
      pure none
    catch e => pure (some (← e.toMessageData.toString))
    finally saved.restore (restoreInfo := true)
  if ← marker.pathExists then
    IO.FS.removeFile marker
    logError m!"{label}: CODE-RAN: book text ran in the checker"
  match refusal, failure with
  | none, none => logInfo m!"SCREEN_ACCEPTED/{label}"
  | some expected, some actual =>
    if actual.contains expected then logInfo m!"SCREEN_REFUSED/{label}: {expected}"
    else logError m!"{label}: expected {expected}, got {actual}"
  | none, some actual => logError m!"{label}: refused: {actual}"
  | some expected, none => logError m!"{label}: accepted, expected {expected}"

/-- The context-free path (`Examples/Scan.lean`): `parseProof` with no interface, which
plans a statement's parts and so elaborates its conclusion and part headings. It must refuse with
a message containing `refusal`, and leave no marker. -/
private def checkParse (refusal : String) (label marker : String) (source : String) :
    TermElabM Unit := do
  let marker := markerPath marker
  if ← marker.pathExists then IO.FS.removeFile marker
  let saved ← Term.saveState
  let failure ← try
      discard <| Parser.parseProof source
      pure none
    catch e => pure (some (← e.toMessageData.toString))
    finally saved.restore (restoreInfo := true)
  if ← marker.pathExists then
    IO.FS.removeFile marker
    logError m!"{label}: CODE-RAN: book text ran in the checker"
  match failure with
  | some actual =>
    if actual.contains refusal then logInfo m!"SCREEN_REFUSED/{label}: {refusal}"
    else logError m!"{label}: expected {refusal}, got {actual}"
  | none => logError m!"{label}: accepted, expected {refusal}"

private def nat : Expr := Lean.mkConst ``Nat

private def zeroEq : MetaM Expr := mkEq (mkNatLit 0) (mkNatLit 0)

private def natProgram (label : String) : String := program label "pure (Lean.mkConst ``Nat)"

private def zeroEqProgram (label : String) : String :=
  program label "Lean.Meta.mkEq (Lean.mkNatLit 0) (Lean.mkNatLit 0)"

elab "#elaboration_screen" : command => liftTermElabM do
  let roots : Signature := [``True, ``True.intro, ``Eq, ``Eq.refl, ``rfl, ``Nat, ``OfNat.ofNat, ``instOfNatNat,
    ``ArtaCore.Rule.note, ``ArtaCore.Rule.suffices, ``And, ``And.intro, ``Eq.symm, ``Eq.trans,
    ``congrArg].foldl (·.insert ·) {}
  let interface ← interfaceFromRoots (← getEnv) roots #[] #[]
  let zeroEq ← zeroEq
  let refused := some "syntax kind not declared"
  -- A heading supposition; the frozen theorem `(h : 0 = 0) → 0 = 0`.
  let (ctxH, _) ← (addVariable {} `h zeroEq).run' {}
  let suppose (formula : String) :=
    s!"Theorem screen_x1\n  Suppose {formula}.\n  Then 0 = 0.\nProof\n  Then 0 = 0, as desired\n    := rfl\n"
  checkText refused "X1" interface (suppose (zeroEqProgram "X1")) zeroEq ctxH
  checkText none "X1-control" interface (suppose "0 = 0") zeroEq ctxH
  -- A `Let`'s carrier, its type, and its `such that` condition, over the frozen
  -- theorem `∀ x : ℕ, x = x`, or `∀ x : ℕ, 0 = 0 → x = x`.
  let (ctxX, x) ← (addVariable {} `x nat).run' {}
  let xEq ← withLCtx ctxX #[] <| mkEq x x
  let letting (binding : String) :=
    s!"Theorem screen_x3\n  Let {binding}.\n  Then x = x.\nProof\n  Then x = x, as desired\n    := rfl\n"
  checkText refused "X3" interface (letting s!"x ∈ {natProgram "X3"}") xEq ctxX
  checkText refused "binders" interface (letting s!"x : {natProgram "binders"}") xEq ctxX
  checkText none "S1-control" interface (letting "x : ℕ") xEq ctxX
  let (ctxXH, _) ← (addVariable ctxX `h zeroEq).run' {}
  checkText refused "S2" interface (letting s!"x ∈ ℕ such that {zeroEqProgram "S2"}") xEq ctxXH
  checkText none "S2-control" interface (letting "x ∈ ℕ such that 0 = 0") xEq ctxXH
  -- S3: the binder of a word quantifier inside a supposition, `(h : ∀ y : ℕ, y = y) → 0 = 0`.
  let allEq ← withLocalDeclD `y nat fun y => do mkForallFVars #[y] (← mkEq y y)
  let (ctxA, _) ← (addVariable {} `h allEq).run' {}
  checkText refused "S3" interface (suppose s!"for all y : {natProgram "S3"}, y = y") zeroEq ctxA
  checkText none "S3-control" interface (suppose "for all y : ℕ, y = y") zeroEq ctxA
  -- A statement whose proof has parts, `0 = 0 ∧ 1 = 1`.
  let goal := mkAnd zeroEq (← mkEq (mkNatLit 1) (mkNatLit 1))
  let statement (first : String) :=
    s!"Theorem screen_parts\n  the following hold:\n    (a) {first};\n    (b) (1 : ℕ) = 1.\n"
  let second := "\n  Then (0 : ℕ) = 0 := Eq.refl 0\nProof of (b)\n  Then (1 : ℕ) = 1 := Eq.refl 1\n"
  let parts (first heading : String) := statement first ++ s!"Proof {heading}" ++ second
  checkText refused "X2" interface (parts "(0 : ℕ) = 0" s!"that {zeroEqProgram "X2"}") goal
  checkText none "X2-control" interface (parts "(0 : ℕ) = 0" "that (0 : ℕ) = 0") goal
  checkText refused "S4" interface (parts (zeroEqProgram "S4") "of (a)") goal
  checkText none "S4-control" interface (parts "(0 : ℕ) = 0" "of (a)") goal
  -- S5: `Proof of f is well defined` elaborates `f` as a term, not a proposition.
  checkText (some "names no declared part") "case assumptions" interface
    (parts "(0 : ℕ) = 0" s!"of {program "case assumptions" "pure (Lean.mkNatLit 0)"} is well defined") goal
  -- S6: the conclusion of a statement whose proof has parts is elaborated to find them; the
  -- context-free path reads no heading first. X2 and S4 again on that path.
  let whole := s!"Theorem screen_whole\n  Then {zeroEqProgram "induction"}.\nProof that (0 : ℕ) = 0\n  Then (0 : ℕ) = 0 := Eq.refl 0\n"
  checkText refused "induction" interface whole zeroEq
  checkParse "syntax kind not declared" "S6-parse" "induction" whole
  checkParse "names no declared part" "X2-parse" "X2p" (parts "(0 : ℕ) = 0" s!"that {zeroEqProgram "X2p"}")
  checkParse "syntax kind not declared" "S4-parse" "S4p" (parts (zeroEqProgram "S4p") "of (a)")

#elaboration_screen

end ArtaCore.Input.ElaborationScreenControls
