import ArtaCore.RecordFuzzer

set_option autoImplicit false
namespace ArtaCore.CompletenessSweep
open Lean Meta Elab Term Command

/-- Transparent heads ensure that the controls exercise conversion and `whnf`. -/
def Wrapped (P : Prop) : Prop := P
def Universally.{u} (A : Sort u) : Prop := ∀ x : A, Wrapped (x = x)
def SomeEqual.{u} (A : Sort u) : Prop := ∃ x : A, Wrapped (x = x)

theorem echo.{u} {A : Sort u} (x : A) (h : x = x) : x = x := h
theorem explicitEcho.{u} (A : Sort u) (x : A) (h : x = x) : x = x := h

/-- A valid polymorphic eliminator with both a target and a side premise. -/
theorem eliminate.{u} (A : Sort u) (C : A → Prop) (minor : ∀ y, C y)
    (x : A) (_major : x = x) : C x := minor x

def Depends.{u} {A : Sort u} {x : A} (_proof : x = x) : Prop := x = x

structure Joint.{u} (A : Sort u) (x : A) : Prop where
  first : x = x
  second : Depends first

private def heading (body : Proof) : Proof :=
  .let `A "Type 1" <| .let `x "A" <| .suppose `h "x = x" body

private def statement (conclusion : String) : String :=
  s!"∀ A : Type 1, ∀ x : A, x = x → {conclusion}"

private def finish : Proof := .show {} "x = x" (.term "h")

/-- The producer supplies witnesses only. The acceptance pass below replays its
recorded leaves without calling it, and checks the assembled artifact. -/
private def witnesses (name : Name) (telescope : Telescope) (_premises : Array Expr)
    (_goal : Expr) : TermElabM Expr := withLCtx telescope #[] do
  let some a := telescope.findFromUserName? `A | throwError "missing witness type"
  if name.isAnonymous then return a.toExpr
  let some x := telescope.findFromUserName? `x | throwError "missing witness value"
  let some h := telescope.findFromUserName? `h | throwError "missing witness fact"
  mkAppM ``echo #[x.toExpr, h.toExpr]

elab "#completeness_sweep" : command => liftTermElabM do
  let ambient ← getEnv
  let roots := ([``Eq, ``Eq.symm, ``Eq.trans, ``Exists, ``Wrapped, ``Universally, ``SomeEqual,
    ``Joint, ``echo, ``explicitEcho, ``eliminate,
    ``Rule.note, ``Rule.suffices, ``Rule.choose, ``Rule.take] : List Name).foldl (·.insert ·) {}
  let signature ← match closure ambient roots with
    | .ok signature => pure signature
    | .error error => throwError "{error}"
  let interface : Interface := {
    ambient, signature, base := signature.erase ``echo, results := signature,
    rawKinds := rootRawKinds.insert `«term_=_»,
    closers := #[{ name := `evidence, theory := #[``echo] }],
    eliminators := #[{ name := ``eliminate, cases := #[(`minor, 1)], positions := #[0, 1, 2, 3, 4] }] }
  let context : Context := {
    interface, signature, telescope := {}, leaves := #[],
    producer := some witnesses, recordDerivation := true }
  let controls : Array (String × String × Proof) := #[
    ("Have/arg", statement "Wrapped (x = x)", heading <|
      .have false {} `claimed "Wrapped (x = x)" (.term "echo x h") <|
      .show { facts := .only #[.label `claimed] } "x = x" (.term "claimed")),
    ("Have/remark", statement "Wrapped (x = x)", heading <|
      .have true {} `unused "Wrapped (x = x)" (.term "echo x h") finish),
    ("Show/conversion", statement "Wrapped (x = x)", heading finish),
    ("Suffices/nested block", statement "Wrapped (x = x)", heading <|
      .suffices {} "Wrapped (x = x)"
        (.block <| .suppose `sufficient "x = x" <|
          .show {} "Wrapped (x = x)" (.term "sufficient")) finish),
    ("Let/exposed dependent binder", statement "Universally A", heading <|
      .let `y "A" <| .show {} "y = y" (.term "Eq.refl y")),
    ("LetDef/polymorphic value and marked equation", statement "Wrapped (x = x)", heading <|
      .letDef `defined "x" <|
      .show { results := .only #[`defined] } "x = x"
        (.term "Rule.note defined_def (fun _ => h)")),
    ("Suppose/exposed implication", statement "Wrapped (x = x → Wrapped (x = x))", heading <|
      .suppose `again "Wrapped (x = x)" <| .show {} "x = x" (.term "again")),
    ("Choose/dependent formula", statement "Wrapped (x = x)", heading <|
      .choose {} `chosen "A" `chosenFact "Wrapped (chosen = x)"
        (.tuple #[.term "x", .term "h"]) <|
      .show {} "x = x" (.term "Eq.trans (Eq.symm chosenFact) chosenFact")),
    ("Take/exposed existential", statement "SomeEqual A", heading <|
      .take "x" finish),
    ("Split/polymorphic proposition", statement "Wrapped (Joint A x)", heading <|
      .split #[(`first, finish), (`second, .show {} "x = x" (.term "first"))]),
    ("Cases/parameters side premise and copied definition", statement "Wrapped (x = x)", heading <|
      .letDef `dependent "x" <|
      .cases #[`x] ``eliminate #["A"] (some ({}, .term "h"))
        #[(`minor, #[`y], .show { results := .only #[`dependent] } "y = y"
          (.term "Rule.note dependent_def (fun _ => h)"))]),
    ("O-Just/occurrence", statement "Wrapped (x = x)", heading <|
      .show { hence := true, facts := .only #[.label `h] }
        "Wrapped (x = x)" (.term "echo x h")),
    ("O-Block/occurrence", statement "Wrapped (x = x)", heading <|
      .show { hence := true, facts := .only #[.label `h] }
        "Wrapped (x = x)" (.block finish)),
    ("J-Term/polymorphic result", statement "Wrapped (x = x)", heading <|
      .show {} "x = x" (.term "echo x h")),
    ("J-App/implicit polymorphic parameter", statement "Wrapped (x = x)", heading <|
      .show {} "x = x" (.app (.label ``echo) #[.term "x", .closer `evidence #["h"]])),
    ("J-Tuple/exposed dependent fields", statement "SomeEqual A", heading <|
      .show {} "SomeEqual A" (.tuple #[.term "x", .justification (.term "h")])),
    ("J-Closer/polymorphic witness and restricted fact", statement "Wrapped (x = x)", heading <|
      .show {} "x = x" (.closer `evidence #["h"])),
    ("A-Term/polymorphic data", statement "SomeEqual A", heading <|
      .show {} "SomeEqual A" (.tuple #[.term "x", .term "h"])),
    ("A-Hole/data parameter", statement "Wrapped (x = x)", heading <|
      .show {} "x = x" (.app (.label ``explicitEcho)
        #[.hole, .term "x", .closer `evidence #["h"]])),
    ("A-Closer/proof parameter", statement "Wrapped (x = x)", heading <|
      .show {} "x = x" (.app (.label ``explicitEcho)
        #[.term "A", .term "x", .closer `evidence #["h"]])),
    ("A-Just/nested tuple justification", statement "SomeEqual A", heading <|
      .show {} "SomeEqual A" (.tuple #[.term "x", .justification (.closer `evidence #["h"])])) ]
  let mut failures := 0
  for index in [:controls.size] do
    let (name, source, proof) := controls[index]!
    let saved ← Term.saveState
    let outcome ← withCurrHeartbeats <| try
      let (_, stats) ← (do
        let goal ← context.readWritten source (some (.sort .zero))
        let assembled ← checkProof {context with produceUniverses := true} proof goal
        let leaves := (← get).generatedLeaves.map fun (path, term) => ({ path, term } : Leaf)
        let replay := { context with producer := none, leaves }
        let replay ← produceContext replay (fun c => checkProof c proof goal)
        let accepted ← checkArtifact replay proof goal goal assembled.term
        unless sameTerm accepted.term assembled.term do throwError "replayed term differs"
        unless (← get).usedLeaves.size == leaves.size do throwError "recorded leaf was not checked"
        typed ambient signature {} accepted.term goal
        fuzzRecords s!"completeness-{index}" replay proof goal goal assembled.term
        : CheckM Unit).run {}
      pure (Except.ok stats.kernelCalls : Except String Nat)
    catch error =>
      pure (.error (← error.toMessageData.toString))
    saved.restore
    match outcome with
    | .ok kernelCalls => logInfo m!"{name}: passed ({kernelCalls} kernel calls)"
    | .error message =>
      failures := failures + 1
      logError m!"{name}: {message}"
  if failures != 0 then throwError "{failures} completeness sweep controls failed"
  logInfo m!"Completeness sweep: {controls.size} positive controls cover all twenty printed rules"

#completeness_sweep
end ArtaCore.CompletenessSweep
