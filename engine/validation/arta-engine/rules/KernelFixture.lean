module
public import Lean
public import KernelFixture.Environment
import all KernelFixture.Environment
public import ArtaEngine.Rules.Derivation
public import RuleFixtures
import all ArtaEngine.Rules.Reading
import all ArtaEngine.Rules.Reason
import all ArtaEngine.Core.Adapter
import all ArtaEngine.Core.Types

/-! A test environment for the 21 rule rows. The fixture pairs its Lean environment with
a hand-built signature. Core's formation probes check each new entry at its actual prefix. -/
public section

namespace Arta.Rule
theorem note {F G : Prop} (first : F) (rest : F → G) : G := rest first
theorem «suffices» {F G : Prop} (reduce : F → G) (proof : F) : G := reduce proof
theorem choose {A : Sort u} {P : A → Prop} {G : Prop} (existsProof : ∃ x, P x)
    (body : ∀ x, P x → G) : G := Exists.elim existsProof body
theorem take {A : Sort u} {P : A → Prop} (x : A) (proof : P x) : ∃ a, P a := ⟨x, proof⟩
end Arta.Rule

namespace RuleBook
axiom P : Prop
axiom Q : Prop
axiom p : P
axiom q : Q
axiom fromP : P → Q
axiom indexed {A : Type} (x : A) (e : x = x) : P
/-- An axiom whose only argument is an implicit proof. -/
axiom given {e : P} : Q
structure Pair (A : Type) (B : A → Type) where
  first : A
  next : B first
structure Facts (F : Prop) (G : F → Prop) : Prop where
  first : F
  next : G first
/-- A proposition whose one constructor takes data, as Nonempty's does. -/
inductive Holds (A : Type) : Prop where
  | mk (val : A)
/-- Registration fixtures. The kernel knows the actual types of the proposed constructors. -/
axiom Box.{u} (n m : Nat) : Type u
axiom Box.shifted.{u} (n m : Nat) : Box.{u + 1} n m
axiom Box.other.{u} (n m : Nat) : Box.{u} n m = Box.{u} n m
axiom Box.extra.{u} (n m : Nat) : Nat → Box.{u} n m
axiom Box.swapped.{u} (n m : Nat) : Box.{u} m n
axiom Box.fixed.{u} (n _m : Nat) : Box.{u} n Nat.zero
axiom casesNat (F : Prop) (m : Nat → Prop) (zero : m Nat.zero) (n : Nat) (side : F)
    (succ : ∀ k, m k → m (Nat.succ k)) : m n
-- Transparent definitions for Take's lambda premise (G6-3, FA-33). Their headers
-- are transparent; a control decides whether its reduction may unfold them.
def isZero (n : Nat) : Prop := n = Nat.zero
def hidden : Prop := ∃ n : Nat, n = n
/-- A propositional class proved at an instance position, standing in for derived scalar facts. -/
class Scales : Prop
axiom scales : Scales
axiom scaled [Scales] : Q
/-- A statement whose binders appear only when it unfolds. -/
def Unfolds : Prop := ∀ {_ : P}, Q → True
axiom unfolds : Unfolds
/-- Two explicit facts, both read when walking a shared witness. -/
axiom pairTrue : True → True → True
end RuleBook

namespace KernelFixture
open ArtaEngine.Core ArtaEngine.Rules
open Lean (Name Expr LocalContext)

def headers : List Header :=
  [`RuleBook.P, `RuleBook.Q, `RuleBook.p, `RuleBook.q, `RuleBook.fromP, `RuleBook.indexed, `RuleBook.given, `RuleBook.casesNat,
   `RuleBook.scales, `RuleBook.scaled, `RuleBook.unfolds, `RuleBook.pairTrue, `True, `True.intro, `False, `Nat, `Nat.zero, `Nat.succ, `Arta.Rule.note, `Arta.Rule.suffices].map
      (fun name => {name, arity := 0}) ++
  [`Eq, `Eq.refl, `Exists, `Exists.intro, `False.elim, `id, `Arta.Rule.take, `Arta.Rule.choose].map
      (fun name => {name, arity := 1}) ++
  [{name := `And, arity := 0, fields := some 2},
   {name := `And.intro, arity := 0, constructor := some {owner := `And, parameters := 2, fields := 2}},
   {name := `RuleBook.Pair, arity := 0, fields := some 2},
   {name := `RuleBook.Pair.mk, arity := 0, constructor := some {owner := `RuleBook.Pair, parameters := 2, fields := 2}},
   {name := `RuleBook.Facts, arity := 0, fields := some 2},
   {name := `RuleBook.Facts.mk, arity := 0, constructor := some {owner := `RuleBook.Facts, parameters := 2, fields := 2}},
   {name := `RuleBook.Box, arity := 1, fields := some 0},
   {name := `RuleBook.Box.shifted, arity := 1, constructor := some {owner := `RuleBook.Box, parameters := 2, fields := 0}},
   {name := `RuleBook.Box.other, arity := 1, constructor := some {owner := `RuleBook.Box, parameters := 2, fields := 0}},
   {name := `RuleBook.Box.swapped, arity := 1, constructor := some {owner := `RuleBook.Box, parameters := 2, fields := 0}},
   {name := `RuleBook.Box.fixed, arity := 1, constructor := some {owner := `RuleBook.Box, parameters := 2, fields := 0}},
   {name := `RuleBook.Box.extra, arity := 1, constructor := some {owner := `RuleBook.Box, parameters := 2, fields := 1}},
   {name := `RuleBook.Holds, arity := 0, fields := some 1},
   {name := `RuleBook.Holds.mk, arity := 0, constructor := some {owner := `RuleBook.Holds, parameters := 1, fields := 1}},
   {name := `RuleBook.Scales, arity := 0, fields := some 0},
   {name := `RuleBook.Scales.mk, arity := 0, constructor := some {owner := `RuleBook.Scales, parameters := 0, fields := 0}}] ++
  [`RuleBook.isZero, `RuleBook.hidden, `RuleBook.Unfolds].map (fun name => {name, arity := 0, transparent := true})

def signature : Frozen := signatureOf headers
abbrev Term := Tm signature 0
abbrev Context := Ctx signature 0

private def nativeLevel : Level 0 → Lean.Level
  | .zero => .zero
  | .succ l => .succ (nativeLevel l)
  | .max l r => .max (nativeLevel l) (nativeLevel r)
  | .imax l r => .imax (nativeLevel l) (nativeLevel r)
  | .param i => i.elim0

private def level : Lean.Level → Work (Level 0)
  | .zero => pure .zero
  | .succ l => return .succ (← level l)
  | .max l r => return .max (← level l) (← level r)
  | .imax l r => return .imax (← level l) (← level r)
  | .param _ | .mvar _ => refuse "unassigned fixture universe"

private def native {s} (e : Term s) : Work Expr :=
  e.fold (C := fun _ => Expr) fun layer => do
    match layer with
    | .var pos => return .bvar (← pos.offset)
    | .sort l => return .sort (nativeLevel l)
    | .const g ls => return .const g.header.name (ls.toArray.map nativeLevel).toList
    | .lit (.nat n) => return .lit (.natVal n)
    | .lit (.str str) => return .lit (.strVal str)
    | .proj g i base => return .proj g.header.name i.val base
    | .app f a => return .app f a
    | .bind .lam _ _ d b => return .lam .anonymous d b .default
    | .bind .pi _ _ d b => return .forallE .anonymous d b .default
    | .letE _ _ nondep ty v b => return .letE .anonymous ty v b nondep

private def visibility : Lean.BinderInfo → Visibility
  | .default => .explicit
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

private partial def fromExpr (s : Scope) (expression : Expr) (path : List Nat := []) : Work (Term s) := do
  let id := BinderId.made `fixture `inference path
  let bind (k : Binding) (n : Name) (info : Lean.BinderInfo) (ty body : Expr) := do
    Tm.build (.bind k id {name := n, visibility := visibility info} (← fromExpr s ty (0::path))
      (← fromExpr (id::s) body (1::path)))
  match expression with
  | .bvar i => Tm.build (.var (← At.lookup s i).2)
  | .sort l => Tm.build (.sort (← level l))
  | .const n ls => Tm.global n (← ls.toArray.mapM level)
  | .app f a => Tm.build (.app (← fromExpr s f (0::path)) (← fromExpr s a (1::path)))
  | .forallE n d body info => bind .pi n info d body
  | .lam n d body info => bind .lam n info d body
  | .letE n d v body flag => Tm.build (.letE id {name := n} flag (← fromExpr s d (0::path))
      (← fromExpr s v (1::path)) (← fromExpr (id::s) body (2::path)))
  | .lit (.natVal n) => Tm.build (.lit (.nat n))
  | .lit (.strVal str) => Tm.build (.lit (.str str))
  | .mdata _ e => fromExpr s e path
  | .proj n i e =>
    let g ← signature.resolve n
    if h : i < g.header.fields.getD 0 then Tm.build (.proj g ⟨i, h⟩ (← fromExpr s e path)) else refuse "invalid field"
  | .fvar _ | .mvar _ => refuse "unbound variable in fixture inference"

private def prefixAt {s} (ctx : Context s) : Work (LocalContext × Array Expr) := do
  let refs ← positions s
  let vars := refs.mapIdx fun i _ => Lean.mkFVar ⟨.num `fixture i⟩
  let mut lctx := LocalContext.empty
  for h : i in [:refs.size] do
    let name := Name.num `fixture i
    let ref : LocalRef s := refs[i]
    let entry : Local signature 0 s ref.id ← ctx.lookup ref.pos
    match entry with
    | .assumption _ ty =>
      lctx := lctx.mkLocalDecl ⟨name⟩ name ((← native ty).instantiateRev vars)
    | .definition _ ty v =>
      lctx := lctx.mkLetDecl ⟨name⟩ name ((← native ty).instantiateRev vars) ((← native v).instantiateRev vars)
  return (lctx, vars)

private def kernel (what : String) {α} : Except Lean.Kernel.Exception α → Work α
  | .ok v => pure v
  | .error _ => refuse s!"fixture kernel rejected {what}"

private def infer {s} (env : Environment) (ctx : Context s) (e : Term s) : Work (Term s) := do
  let (lctx, vars) ← prefixAt ctx
  let ty ← kernel "inference" (Lean.Kernel.check env.native lctx ((← native e).instantiateRev vars))
  fromExpr s (ty.abstract vars)

private def equal {s} (env : Environment) (ctx : Context s) (a b : Term s) : Work Bool := do
  let (lctx, vars) ← prefixAt ctx
  kernel "conversion" (Lean.Kernel.isDefEq env.native lctx
    ((← native a).instantiateRev vars) ((← native b).instantiateRev vars))

private def checkType {s} (env : Environment) (ctx : Context s) (e ty : Term s) : Work Unit := do
  unless ← equal env ctx (← infer env ctx e) ty do refuse "wrong kernel fixture type"

def reader (env : Environment) : Reader signature 0 where
  Tree := fun s _ => Term s
  Origins := fun _ => Unit
  fixed := fun {_} ctx {_} e _ => do
    return ⟨.supplied e, ← infer env ctx e, ()⟩
  infer := infer env
  converts := equal env
  typeAt := checkType env
  reduction := fun _ => .opaqueOnly
  formation := (env.toKernel signature).formation

/-- δ for the fixture's transparent definitions, at the bodies Lean elaborated. -/
def unfolding (env : Environment) {s : Scope} : Reduction signature 0 s :=
  .ofDeclarations env.base signature fun name part => do
    unless part matches .transparentValue do refuse "the fixture supplies only definition values"
    let some value := (env.native.find? name).bind (·.value?) | refuse "fixture definition has no value"
    return ⟨0, ← fromExpr [] value⟩

def binder (spelling : String) (i := 0) : Binder :=
  ⟨BinderId.made (.mkSimple spelling) `written [i], some (Ident.checked spelling)⟩

/-- The fixture's results outside the base. -/
private def results : List Name :=
  [`RuleBook.p, `RuleBook.q, `RuleBook.fromP, `RuleBook.indexed, `RuleBook.scales, `RuleBook.scaled]

def language (marks : List (BinderId × BinderId)) (outsideBase : List Name := []) : Language signature 0 where
  classify := fun g => pure (if results.contains g.header.name then .result else .data)
  inBase := fun g => pure (!results.contains g.header.name && !outsideBase.contains g.header.name)
  equations := fun _ => pure #[]
  mark := fun ctx h => do
    let some owner := marks.lookup h.id | return none
    let some ref := (← positions _).find? (·.id == owner) | return none
    let .definition .. ← ctx.lookup ref.pos | return none
    return some owner

def checked {α} (label : String) (action : Work α) : Lean.MetaM α := do
  match Work.run 500000 action with
  | .ok (a, _) => return a
  | .refused r => Lean.throwError m!"{label}: {r.message}"
  | .unavailable why => Lean.throwError m!"{label}: no verdict: {repr why}"

def Environment.load : Lean.MetaM Environment := do
  checked "empty rule fixture export" (← Environment.ofNative (← Lean.getEnv))

def refused {α} (label why : String) (action : Work α) : Lean.MetaM Unit := do
  match Work.run 500000 action with
  | .refused ⟨message⟩ =>
    unless message == why do Lean.throwError m!"{label}: expected {why}, got {message}"
  | .ok _ => Lean.throwError m!"{label}: expected refusal {why}, got a derivation"
  | .unavailable limit => Lean.throwError m!"{label}: unexpected {repr limit}"

end KernelFixture
