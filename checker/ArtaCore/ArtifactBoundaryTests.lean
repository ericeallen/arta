import ArtaCore.ControlFuzzer

/-! Regression controls on assembled artifacts. `checkArtifact` assembles the term from frozen records,
requires it to be the kernel-accepted value structurally, and accounts for every
record. Each line also adds the assembled theorem to the kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Lean Meta Elab Term Command ArtaCore

class AdvMarker : Prop where
instance advMarkerResult : AdvMarker := ⟨⟩
def advUseMarker [AdvMarker] : Nat := 0

namespace ArtaCore.ArtifactBoundaryTests

structure Box where
  A : Type
  value : A
def pack {A : Type} (x : A) : Box := ⟨A, x⟩
theorem needInt (b : Box) (_h : b.A = Int) (_k : True) : True := True.intro
theorem elimTwo (b : Box) (_n : b.A) (C : Prop) (minor : C) : C := minor
structure Unitlike where
  deriving Inhabited
instance unitZero : OfNat Unitlike 0 := ⟨⟨⟩⟩
def unitVal : Unitlike := ⟨⟩
structure Discrete where
  val : Nat
instance discreteLE : LE Discrete := ⟨fun a b => a = b⟩
def markedRelation (x y : Nat) : Prop := x = y
infix:50 " ≋ₐ " => markedRelation
def relationAlias (x y : Nat) : Prop := x ≋ₐ y
def equationAlias (x y : Nat) : Prop := x = y

def abstractLocals (ctx : Telescope) (term : Expr) : Expr :=
  term.abstract (ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr)

/-- Produce untrusted records, assemble the term once, then require `checkArtifact`
to accept exactly that term against frozen records, and the kernel to accept it. -/
private def artifactRefused (expected label : String) (c : ArtaCore.Context) (proof : Proof) (goal : Expr) : TermElabM Unit := do
  let saved ← Term.saveState
  let outcome ← try
      let message ← (do
        let frozen ← produceContext c (fun c => checkProof c proof goal)
        let checked ← (checkProof frozen proof goal).run' {}
        let locals := c.telescope.foldl (init := #[]) fun xs d => xs.push d.toExpr
        let acceptedType := c.telescope.mkForall locals goal false
        let acceptedValue := c.telescope.mkLambda locals checked.term false
        let _ ← (checkArtifact frozen proof goal acceptedType acceptedValue).run' {}
        match (← getEnv).addDeclCore 0 0 (.thmDecl {
            name := `Adv.Accepted ++ Name.mkSimple label, levelParams := [],
            type := acceptedType, value := acceptedValue }) none with
        | .ok _ => pure "checkArtifact accepted; the kernel accepted the assembled theorem"
        | .error e => pure s!"checkArtifact accepted; KERNEL REFUSED: {← (e.toMessageData {}).toString}" : CheckM String).run' {}
      pure (Except.ok message)
    catch e => pure (Except.error (((← e.toMessageData.toString).splitOn "\n")[0]!))
  saved.restore
  match outcome with
  | .ok outcome => throwError "{label}: {outcome}; the record should have been refused"
  | .error actual =>
    unless actual.contains expected do throwError "{label}: expected {expected}, got {actual}"
    logInfo m!"BOUNDARY_ARTIFACT_REFUSED/{label}: {expected}"

elab "#boundary_artifacts" : command => liftTermElabM do
  let truth := Lean.mkConst ``True
  let evidence := Lean.mkConst ``True.intro
  let nat := Lean.mkConst ``Nat
  let kinds := rootRawKinds.insert `«term_=_» |>.insert `«term_+_» |>.insert `«term_≥_»
  let roots : NameSet := {``True, ``True.intro, ``Nat, ``Int, ``Eq, ``Eq.refl, ``rfl, ``congrArg,
    ``OfNat.ofNat, ``instOfNat, ``instOfNatNat, ``Nat.zero, ``pack, ``needInt, ``elimTwo, ``Box.A,
    ``advMarkerResult, ``advUseMarker, ``AdvMarker, ``Rule.note, ``GE.ge, ``LE.le, ``discreteLE,
    ``Discrete, ``markedRelation, ``relationAlias, ``equationAlias, ``unitZero, ``unitVal,
    ``Unitlike, ``HAdd.hAdd, ``instHAdd, ``instAddNat}
  let ambient ← getEnv
  let signature ← match closure ambient roots with
    | .ok s => pure s
    | .error m => throwError "{m}"
  let mut results : NameSet := {}
  for n in signature do
    if let some ci := ambient.find? n then
      if ← Meta.isProp ci.type then results := results.insert n
  let closers : Array Closer := #[{name := `evidence, theory := #[]}]
  let interface : Interface := {ambient, signature, base := signature.erase ``advMarkerResult, results, rawKinds := kinds, closers}
  let base : ArtaCore.Context := {interface, signature, telescope := {}, leaves := #[]}

  -- J-App reads `pack 0` alone at `Box` (H6), as Lean reads it: `pack (0 : Nat)`, so
  -- `rfl` cannot prove `(pack 0).A = Int`. Lean's reading of the whole application,
  -- which unifies across arguments, is not the rule's.
  artifactRefused "Type mismatch" "artifact: J-App batch" {base with leaves := #[{path := #[0, 2], term := evidence}]}
    (.show {} (.supplied truth) (.app (.label ``needInt) #[.term "pack 0", .term "rfl", .closer `evidence #[]])) truth

  let elimDecl : Eliminator := {name := ``elimTwo, cases := #[(`one, 0)], positions := #[0, 1, 2, 3], hasMajor := false}
  artifactRefused "Type mismatch" "artifact: Cases batch" {base with interface := {interface with eliminators := #[elimDecl]}}
    (.cases #[] ``elimTwo #[.text "pack 0", .text "(1 : Int)"] none
      #[(`one, #[], .show {} "True" (.term "True.intro"))]) truth

  let leaf := mkApp (.lam `x nat evidence .default) (.bvar 1)
  artifactRefused "cited result or definition does not occur" "artifact: closer result by user name" {base with leaves := #[{path := #[0, 0], term := leaf}]}
    (.letDef `advMarkerResult (.text "Nat.zero")
      (.show {} "True" (.closer `evidence #["advUseMarker"]))) truth

  artifactRefused "Type mismatch" "artifact: chain batch" base
    (.have true {} `h (.chainFormula #["0 = 0", "= unitVal"]) (.term "rfl")
      (.show {} "True" (.term "True.intro"))) truth

  let discrete := Lean.mkConst ``Discrete
  let (ctx, goal) ← (do
    let (ctx, a) ← addVariable {} `a discrete
    let (ctx, b) ← addVariable ctx `b discrete
    let geType ← withLCtx ctx #[] <| mkAppM ``GE.ge #[a, b]
    let (ctx, _) ← addVariable ctx `h geType
    let goal ← withLCtx ctx #[] <| mkEq b a
    pure (ctx, goal) : CheckM _).run' {}
  artifactRefused "no equation above" "artifact: operation on a `≥` fact" {base with telescope := ctx}
    (.show {} (.supplied (abstractLocals ctx goal)) (.operation "fun x : Discrete => x")) goal

  unless !(PrettyPrinter.Delaborator.appUnexpanderAttribute.getValues ambient ``markedRelation).isEmpty do
    throwError "the relation control needs its own notation"
  for declaration in #[``markedRelation, ``relationAlias, ``equationAlias] do
    let (ctx, goal) ← (do
      let (ctx, x) ← addVariable {} `x nat
      let (ctx, y) ← addVariable ctx `y nat
      let (ctx, _) ← addVariable ctx `h (mkApp2 (Lean.mkConst declaration) x y)
      pure (ctx, ← withLCtx ctx #[] <| mkEq x y) : CheckM _).run' {}
    let c := {base with telescope := ctx}
    let proof := Proof.show {} (.supplied (abstractLocals ctx goal)) (.operation "fun x : Nat => x")
    if declaration == ``equationAlias then
      let frozen ← (produceContext c (fun c => checkProof c proof goal)).run' {}
      let value ← (checkProof frozen proof goal).run' {}
      let xs := ctx.foldl (init := #[]) fun xs d => xs.push d.toExpr
      let _ ← (checkControlArtifact frozen proof goal (ctx.mkForall xs goal false)
        (ctx.mkLambda xs value.term false)).run' {}
    else artifactRefused "no equation above" s!"relation with its own notation: {declaration}" c proof goal

  let (chainCtx, _) ← (do
    let (ctx, a) ← addVariable {} `a nat
    let (ctx, b) ← addVariable ctx `b nat
    let (ctx, c) ← addVariable ctx `c nat
    let bZero ← withLCtx ctx #[] <| mkAdd b (mkNatLit 0)
    let succB ← withLCtx ctx #[] <| mkAdd bZero (mkNatLit 1)
    let (ctx, h₁) ← addVariable ctx `h₁ (← withLCtx ctx #[] <| mkEq a bZero)
    let (ctx, h₂) ← addVariable ctx `h₂ (← withLCtx ctx #[] <| mkEq succB c)
    pure (ctx, (h₁, h₂)) : CheckM _).run' {}
  artifactRefused "chain link must begin at the previous right operand" "artifact: chain link not z ◁ a" {base with telescope := chainCtx}
    (.have true {} `k (.chainEntry #["a = b + 0", "+ 1 = c"] 1) (.term "h₂")
      (.show {} "True" (.term "True.intro"))) truth

#boundary_artifacts

end ArtaCore.ArtifactBoundaryTests
