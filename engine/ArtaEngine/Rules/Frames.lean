module
public import ArtaEngine.Rules.Signature

/-!
# Binder Introduction and Branch Frames

Helpers for introducing non-shadowing user-written binders (`checkWrittenGroup` checks siblings and
`p.data.visible ctx`) and building multi-binder sub-contexts (`Branch`) used by `Split`, `Cases`,
`Have`, `Suppose`, and `Choose`. Each `Branch.push` pairs a context extension with a `close`
continuation and `Assignment` substitution so the closed proof term matches the context's exact
binder order, domains, values, and `nondep` flags; `Branch.copy` preserves binder roles and
reindexed defining-equation marks. -/

public section
set_option genSizeOf false
namespace ArtaEngine.Rules
open Core

variable {I : Frozen} {u : Nat} {s t : Scope}

private def binderHint : Option Ident → Hint
  | some token => {name := .mkSimple token.spelling}
  | none => {}

/-- Builds a lambda abstraction `λ b : domain => body` carrying `b`'s surface spelling hint. -/
def Binder.lam (b : Binder) (domain : Tm I u s) (body : Tm I u (b.id :: s)) : Work (Tm I u s) :=
  Tm.build (.bind .lam b.id (binderHint b.name) domain body)

/-- Builds a dependent `let` expression (`nondep = false`) binding `b : type := value` in `body`. -/
def Binder.letE (b : Binder) (type value : Tm I u s) (body : Tm I u (b.id :: s)) : Work (Tm I u s) :=
  Tm.build (.letE b.id (binderHint b.name) false type value body)

/-- Split and Cases check every label against its siblings and the enclosing scope
before starting a child. A hidden binder still needs its own identity. -/
def checkWrittenGroup (p : Profile I u) (ctx : Ctx I u s) (binders : Array Binder) : Work Unit := do
  let mut names : Std.HashSet Ident := {}
  let mut ids : Std.HashSet BinderId := {}
  for b in binders do
    Work.spend
    if ids.contains b.id then refuse "duplicate binder identity"
    if let some name := b.name then
      if names.contains name || (← p.data.visible ctx name) then refuse s!"binder already in scope: {name.spelling}"
      names := names.insert name
    ids := ids.insert b.id

private def extendLocal (p : Profile I u) (ctx : Ctx I u s) (id : BinderId) (hint : Hint)
    (domain : Tm I u s) (cls : Class u) (value : Option (Tm I u s × Bool)) : Work (Ctx I u (id :: s)) :=
  match value with
  | some (v, nondep) => ctx.define (p.reader.formation ctx) id hint.name nondep domain v cls
  | none => ctx.assume (p.reader.formation ctx) id hint domain cls

/-- A written name enters the telescope only after its spelling is fresh.
Core confirms the class and checks the identity at the actual prefix. -/
def introduceWritten (p : Profile I u) (ctx : Ctx I u s) (b : Binder) (domain : Tm I u s)
    (classify : Work (Class u)) (value : Option (Tm I u s) := none) : Work (Ctx I u (b.id :: s)) := do
  checkWrittenGroup p ctx #[b]
  extendLocal p ctx b.id (binderHint b.name) domain (← classify) (value.map (·, false))

/-- Introduces a fresh local proposition assumption `b : claim`, refusing if `claim` is not in
`Prop` or if `b` shadows a visible name. -/
def assumeFact (p : Profile I u) (ctx : Ctx I u s) (b : Binder) (claim : Tm I u s) :
    Work (Ctx I u (b.id :: s)) :=
  introduceWritten p ctx b claim do
    let .proposition ← p.reader.domainClass ctx claim | refuse "the new hypothesis requires a proposition"
    pure .proposition

/-- Assembles an `Arta.Rule.note` application introducing `h : claim` proved by `proof` before
continuing with `body : goal`. -/
def note (h : Binder) (claim goal proof : Tm I u s) (body : Tm I u (h.id :: s)) : Work (Tm I u s) := do
  applyRule `Arta.Rule.note #[] #[claim, goal, proof, ← h.lam claim body]

/-! ## Scope Assignments and Branch Frames -/

/-- A substitution for the free identities of a source term. Bound positions
are handled by Core's capture-avoiding substitution, including in domains. -/
abbrev Assignment (I : Frozen) (u : Nat) (s : Scope) := BinderId → Work (Tm I u s)

/-- Looks up `id` in scope `s`, returning its de Bruijn proof `At id s` or refusing if absent. -/
def localPosition (s : Scope) (id : BinderId) : Work (LocalRef s) := do
  let rec find : (w : Scope) → Work (LocalRef w)
    | [] => refuse "binder is absent from the selected context"
    | x :: xs => do
      Work.spend
      if x == id then return ⟨x, .here⟩
      let ⟨y, p⟩ ← find xs
      return ⟨y, .there p⟩
  find s

/-- The identity assignment mapping every `BinderId` in scope `s` to its own local variable. -/
def Assignment.locals : Assignment I u s := fun id => do Tm.build (.var (← localPosition s id).pos)

/-- Updates assignment `a` so that `id` maps to `v` while all other binder IDs delegate to `a`. -/
def Assignment.set (a : Assignment I u s) (id : BinderId) (v : Tm I u s) : Assignment I u s :=
  fun key => do Work.spend; if key == id then return v else a key

/-- Transports `term` from scope `s` to scope `t` by applying assignment `a` to every free
variable via capture-avoiding substitution (`Tm.subst`). -/
def transport (a : Assignment I u t) (term : Tm I u s) : Work (Tm I u t) :=
  term.subst fun {id} _ => a id

/-- A branch holds the context made by Core and the abstraction back to its
parent. Both operations use the same binder, domain, value and visibility. -/
structure Branch (I : Frozen) (u : Nat) (s : Scope) where
  scope : Scope
  ctx : Ctx I u scope
  assign : Assignment I u scope
  close : Binding → Tm I u scope → Work (Tm I u s)

/-- Starts an empty `Branch` at context `ctx` with an identity `close` wrapper. -/
def Branch.root (ctx : Ctx I u s) (assign : Assignment I u s := .locals) : Branch I u s :=
  ⟨s, ctx, assign, fun _ e => pure e⟩

/-- Records one newly pushed local binder `id` (replacing `source` in `assign`) and wraps `close`
with the matching `.bind` or `.letE` constructor. -/
private def Branch.push (frame : Branch I u s) (source id : BinderId) (child : Ctx I u (id :: frame.scope))
    (hint : Hint) (domain : Tm I u frame.scope) (value : Option (Tm I u frame.scope × Bool) := none) :
    Branch I u s :=
  let assign : Assignment I u (id :: frame.scope) := fun key => do
    Work.spend
    if key == source then Tm.build (.var .here) else (← frame.assign key).weaken id
  ⟨_, child, assign, fun k body => do
    let node ← match value with
      | some (v, flag) => Tm.build (.letE id hint flag domain v body)
      | none => Tm.build (.bind k id hint domain body)
    frame.close k node⟩

/-- Extends `frame` with a fresh user-written assumption `b : domain` of class `cls`. -/
def Branch.assumeWritten (frame : Branch I u s) (p : Profile I u) (b : Binder)
    (domain : Tm I u frame.scope) (cls : Class u) : Work (Branch I u s) := do
  let child ← introduceWritten p frame.ctx b domain (pure cls)
  return frame.push b.id b.id child (binderHint b.name) domain

/-- Copy the exact declaration at its new prefix. A definition stays a
definition and a copied equation must point to the reindexed owner. -/
def Branch.copy (frame : Branch I u s) (p : Profile I u) (source : Ctx I u t)
    (ref : LocalRef t) (id : BinderId) : Work (Branch I u s) := do
  let (hint, nondep) ← p.data.localHint source ref
  let localValue ← source.lookup ref.pos
  let (domain, value) ← match localValue with
    | .assumption _ ty => pure (← transport frame.assign ty, none)
    | .definition _ ty v => pure (← transport frame.assign ty, some (← transport frame.assign v, nondep))
  let child ← extendLocal p frame.ctx id hint domain localValue.classification value
  let copy := frame.push ref.id id child hint domain value
  let newRef ← localPosition copy.scope id
  unless (← copy.ctx.lookup newRef.pos).slot.role == localValue.slot.role do refuse "copied local changed role"
  let mark ← p.language.markedFor source ref
  let expected ← mark.mapM fun old => do
    let .var (b := owner) _ ← (← frame.assign old).view | refuse "copied equation lost its definition"
    return owner
  unless (← p.language.markedFor copy.ctx newRef) == expected do refuse "copied equation has the wrong owner"
  return copy

end ArtaEngine.Rules
