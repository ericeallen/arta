module
import RuleFixtures
import ArtaEngine.Rules.Derivation
import all ArtaEngine.Rules.Reading
import all ArtaEngine.Rules.Reason
import all ArtaEngine.Core.Types
import all ArtaEngine.Core.Term

open ArtaEngine.Core ArtaEngine.Rules

private def signature : Frozen := ⟨.ofList
  (([`D, `AliasD, `P, `AliasP, `h, `Family, `member].map fun name => (name, {name, arity := 0})) ++
   [(`SortAlias, {name := `SortAlias, arity := 0, transparent := true}),
    (`Eq, {name := `Eq, arity := 1}), (`Eq.refl, {name := `Eq.refl, arity := 1})]), none⟩
private abbrev Term := Tm signature 0
private abbrev Context := Ctx signature 0
private def one : Level 0 := .succ .zero

private def named {s} (t : Term s) (n : Lean.Name) : Work Bool := do
  let .const g _ ← t.view | return false
  return g.header.name == n

private def applied {s} (n : Lean.Name) (a : Term s) : Work (Term s) := do
  Tm.build (.app (← Tm.global n #[]) a)

-- Only these aliases and reflexive pairs convert in the fixture.
private def converts {s} (a b : Term s) : Work Bool := do
  if ← a.same .exact b then return true
  return ((← named a `P) && (← named b `AliasP)) || ((← named a `D) && (← named b `AliasD))

private def familyIndex := BinderId.made `fixture `Family [0]
private def memberIndex := BinderId.made `fixture `member [0]

private def infer {s} (ctx : Context s) (t : Term s) : Work (Term s) := do
  match ← t.view with
  | .const g _ =>
    match g.header.name with
    | `D | `AliasD => Tm.build (.sort one)
    | `P | `AliasP => Tm.build (.sort .zero)
    | `h => Tm.global `P #[]
    -- Definition Section 4's reading places an applied constant's arguments by its type.
    | `Family => Tm.build (.bind .pi familyIndex {name := `x} (← Tm.global `D #[]) (← Tm.build (.sort .zero)))
    | `member => do
      let x : Term (memberIndex :: s) ← Tm.build (.var .here)
      Tm.build (.bind .pi memberIndex {name := `x} (← Tm.global `D #[]) (← applied `Family x))
    | name => refuse s!"no type for fixture global {name}"
  | .var i =>
    match ← ctx.lookup i with
    | .assumption _ ty | .definition _ ty _ => return ty
  | .app f a =>
    if ← named f `Family then Tm.build (.sort .zero)
    else if ← named f `member then applied `Family a
    else refuse "unknown fixture application"
  | _ => refuse "no inferred type for this fixture term"

/-- Inspect both inputs independently. Even at convertible endpoints the
inventory recipe fixes the operand of refl and the order in the equation. -/
private def typeAt {s} (ctx : Context s) (value type : Term s) : Work Unit := do
  if let .app reflAt operand ← value.view then
    if let .app refl common ← reflAt.view then
      if ← named refl `Eq.refl then
        let .app first right ← type.view | refuse "missing right operand"
        let .app eqAt left ← first.view | refuse "missing left operand"
        let .app eq ty ← eqAt.view | refuse "missing common type"
        let .sort level ← common.view | refuse "wrong conversion domain"
        let eqHead : Term s ← Tm.global `Eq #[.succ level]
        let reflHead : Term s ← Tm.global `Eq.refl #[.succ level]
        unless (← eq.same .exact eqHead) && (← refl.same .exact reflHead) && (← ty.same .exact common) do
          refuse "wrong reflexivity type or universe"
        unless ← operand.same .exact left do refuse "reversed reflexivity witness"
        unless ← converts left right do refuse "reversed conversion equation"
        return
  if let .bind .lam xId _ domain body ← value.view then
    let .bind .pi yId _ other codomain ← type.view | refuse "expected product"
    let x : Term (xId :: s) ← Tm.build (.var .here)
    let y : Term (yId :: s) ← Tm.build (.var .here)
    unless (← converts domain other) && (← body.same .exact (← applied `member x)) &&
           (← codomain.same .exact (← applied `Family y)) do refuse "wrong assembled lambda"
    return
  unless ← converts (← infer ctx value) type do refuse "wrong sentence fixture type"

/-- Each refusal names one pair seen only at an assembly premise. The domain
reading has an unreduced inferred type so its Rd-written check still succeeds. -/
private inductive RejectAt where | nowhere | domainSort | showValue | letLambda
  deriving BEq

private def readerFor (reject : RejectAt) : Reader signature 0 where
  Tree := fun s _ => Term s
  Origins := fun _ => Unit
  fixed := fun {_} ctx {_} term _ => do
    let ty ← if reject == .domainSort && (← named term `D) then Tm.global `SortAlias #[] else infer ctx term
    return ⟨.supplied term, ty, ()⟩
  infer := infer
  typeAt := fun ctx term ty => do
    match reject with
    | .domainSort =>
      if ← named term `D then
        if ← named ty `SortAlias then return
        if let .sort level ← ty.view then
          if ← level.same one then refuse "assembled Let domain"
    | .showValue =>
      if (← named term `h) && (← named ty `AliasP) then refuse "assembled Show value"
    | .letLambda =>
      if let .bind .lam .. ← term.view then refuse "assembled Let lambda"
    | .nowhere => pure ()
    typeAt ctx term ty
  converts := fun _ => converts
  formation := fun _ => ⟨fun domain cls value => do
    if value.isSome then refuse "unexpected definition"
    match cls with
    | .data level => if (← named domain `D) && (← level.same one) then return
    | .proposition => if ← named domain `P then return
    refuse "formation did not receive the written domain at its sort"⟩
  reduction := fun _ => { Reduction.opaqueOnly with delta := fun g _ => do
    if g.header.name == `SortAlias then return some (← Tm.build (.sort one))
    return none }

private def reader := readerFor .nowhere

private def outerX : Binder := ⟨BinderId.made `example `outer [0], some (Ident.checked "x")⟩

private def profileFor (reject : RejectAt) : Profile signature 0 := ⟨readerFor reject,
  ⟨fun _ => pure .data, fun _ => pure false, fun _ => pure #[], fun _ _ => pure none⟩,
  RuleFixtures.data signature 0 (some outerX)⟩

private def profile := profileFor .nowhere

private def obligation (reject : RejectAt) {s} (ctx : Context s) (claim : Goal signature 0 s) (proof : Term s) :
    Work (Child (profileFor reject) ctx claim.claim .obligation) := do
  return ⟨.oJust, ← checkOJust (profileFor reject) ctx claim {} fun g => do
    return ⟨.jTerm, ← checkJTerm (profileFor reject) ctx g proof⟩⟩

private def writtenShow (reverse : Bool) (reject : RejectAt := .nowhere) : Work Bool := do
  let ctx ← Ctx.empty
  let p ← Tm.global `P #[]
  let aliasP ← Tm.global `AliasP #[]
  let h ← Tm.global `h #[]
  let claim := if reverse then aliasP else p
  let target := if reverse then p else aliasP
  let checked ← checkShow (profileFor reject) ctx (.supplied target) claim fun f => obligation reject ctx f h
  checked.value.same .exact h

private def wrongWitness : Work Unit := do
  let ctx ← Ctx.empty
  let prop ← Tm.build (.sort .zero)
  let p ← Tm.global `P #[]
  let aliasP ← Tm.global `AliasP #[]
  let good ← reader.conversion ctx one prop p aliasP
  let reverse ← Tm.build (.app (← Tm.build (.app (← Tm.global `Eq.refl #[one]) prop)) aliasP)
  reader.checkType ctx reverse good.equation

private def x := BinderId.made `example `writtenLet [1]
private def z := BinderId.made `example `product [2]

private def writtenLetAt {s} (ctx : Context s) (name : Option Ident) (expectedName : Lean.Name)
    (propDomain : Bool) (reject : RejectAt := .nowhere) : Work Bool := do
  let written ← Tm.global (if propDomain then `P else `D) #[]
  let exposed ← Tm.global (if propDomain then `P else `AliasD) #[]
  let atZ ← Tm.build (.var (.here (x := z) (s := s)))
  let target ← Tm.build (.bind .pi z {name := `z} exposed (← applied `Family atZ))
  let d ← checkLet (profileFor reject) ctx (.supplied target) x name written fun inner body => do
    let .assumption (.data (.succ .zero)) domain ← inner.lookup .here | refuse "child did not receive a data variable"
    unless ← named domain `D do refuse "child did not receive the written domain"
    let atX ← Tm.build (.var (.here (x := x) (s := s)))
    let claim ← applied `Family atX
    unless ← body.claim.same .exact claim do refuse "child did not receive the opened product body"
    let witness ← applied `member atX
    return ⟨.showStep, ← checkShow (profileFor reject) inner body claim fun f => obligation reject inner f witness⟩
  let atX ← Tm.build (.var (.here (x := x) (s := s)))
  let expected ← Tm.build (.bind .lam x {name := expectedName} written (← applied `member atX))
  d.value.same .exact expected

private def writtenLet (propDomain : Bool) (reject : RejectAt := .nowhere) : Work Bool := do
  writtenLetAt (← Ctx.empty) (some (Ident.checked "x")) `x propDomain reject

private def letUnderX (name : Option Ident) (expectedName : Lean.Name) : Work Bool := do
  let empty ← Ctx.empty
  let ctx ← empty.assume (reader.formation empty) outerX.id {name := `x} (← Tm.global `D #[]) (.data one)
  writtenLetAt ctx name expectedName false

private def duplicateLet : Work Unit := do
  let empty ← Ctx.empty
  let ctx ← empty.assume (reader.formation empty) x {} (← Tm.global `D #[]) (.data one)
  let domain ← Tm.global `D #[]
  discard <| checkLet profile ctx (.supplied domain) x (some (Ident.checked "x")) domain fun _ _ => refuse "child ran before freshness"

-- The child callback is polymorphic in the actual context and target selected
-- by the rule, even when the binder list is identical.
#check_failure (fun {s : Scope} (a b : Context s) (g : Term s)
    (d : Derivation profile a g .showStep) => (d : Derivation profile b g .showStep))
#check_failure (fun {s : Scope} (ctx : Context s) (f g : Term s)
    (d : Derivation profile ctx f .oJust) => (d : Derivation profile ctx g .oJust))
#check_failure (RuleProgram.justifies .assemble)
#check_failure (ReadProgram.infer .assemble)
-- A written binder must carry a spelling the lexicon has checked.
#check_failure (fun (id : BinderId) (name : Lean.Name) => (⟨id, name⟩ : Binder))
#check_failure (fun {s : Scope} (ctx : Context s) (g : Term s) (id : BinderId) (name : Lean.Name) =>
  checkLet profile ctx (.supplied g) id name)
-- The same call with a bare claim must fail at the goal argument.
example {s} (ctx : Context s) (g : Goal signature 0 s) := checkShow profile ctx g
#check_failure (fun {s} (ctx : Context s) (g : Term s) => checkShow profile ctx g)
example {s} (ctx : Context s) (g : Goal signature 0 s) (reason : Reason signature s)
    (child : CheckChild profile ctx .justification) :
    checkOJust profile ctx g reason child = evalRule .oJust (.oJust (goal := g) reason child) := rfl
example {s} (ctx : Context s) (g : Goal signature 0 s) (t : profile.reader.Tree s .raw) :
    checkJTerm profile ctx g t = evalRule .jTerm (.jTerm (ctx := ctx) (goal := g) t) := rfl
example : ruleClause .oJust = .justifies (.meetsReason .assemble) := rfl
example : readClause .suppliedInfer = .infer (.typed .assemble) := rfl

private def accepted (action : Work Bool) : IO Unit := do
  match Work.run 4096 action with
  | .ok (true, _) => pure ()
  | .ok (false, _) => throw (IO.userError "assembly differs")
  | .refused why | .unavailable why => throw (IO.userError (reprStr why))

private def rejected {α : Type} (action : Work α) (why : String) : IO Unit := do
  let .refused ⟨reason⟩ := Work.run 4096 action | throw (IO.userError s!"expected {why}")
  unless reason == why do throw (IO.userError s!"expected {why}, got {reason}")

public def main : IO Unit := do
  rejected (writtenLet false .domainSort) "assembled Let domain"
  rejected (writtenShow false .showValue) "assembled Show value"
  rejected (writtenLet false .letLambda) "assembled Let lambda"
  IO.println "PASS the three assembled typing premises propagate their own refusals"
  accepted (writtenShow false)
  rejected (writtenShow true) "the stated operands do not convert"
  rejected wrongWitness "reversed reflexivity witness"
  accepted (writtenLet false)
  rejected (writtenLet true) "Let requires a data domain"
  rejected duplicateLet "duplicate binder identity"
  accepted (letUnderX none .anonymous)
  rejected (letUnderX (some (Ident.checked "x")) `x) "binder already in scope: x"
  IO.println "PASS Show checks the directed Eq.refl and the obligation at the stated claim"
  IO.println "PASS Let checks a dependent child in the fresh context formed at the written domain"
