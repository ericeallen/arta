module
public import Lean.Util.InstantiateLevelParams
public import ArtaEngine.Core.Types
import ArtaEngine.InputLimits

public section
namespace ArtaReader
open Lean

abbrev Ident := ArtaEngine.Core.Ident

def Ident.name (x : Ident) : Lean.Name := .str .anonymous x.spelling
instance : Coe Ident Lean.Name := ⟨Ident.name⟩
instance : ToString Ident := ⟨ArtaEngine.Core.Ident.spelling⟩

/-- Original UTF-8 offsets. An expression's interval excludes bordering trivia. -/
structure OperandSpan where
  startByte : Nat
  endByte : Nat
  deriving BEq, Repr, Inhabited

abbrev Read := Except String

/-- The remaining work belongs to the request. A failed alternative can be
retried with the remainder. Exhaustion ends decoding and all alternatives. -/
abbrev SearchWork := StateT Nat Option
abbrev Search := ExceptT String SearchWork

namespace Search

inductive Failure where
  | grammar (reason : String)
  | exhausted
  deriving BEq, Repr

def defaultFuel := 1048576

def exhaustedReason := "notation search budget exhausted"

def exhausted : SearchWork α := fun _ => none

def step : SearchWork Unit
  | 0 => none
  | n + 1 => some ((), n)

/-- A machine-input error, located by the fold that found it as `place: reason`. Folds nest, so a
row's node reads `bookRows[1]: nodes[0]: …`. Exhaustion is the request's limit, not a place's, and
passes through unlocated. -/
def within (place : String) (search : Search α) : Search α :=
  tryCatch search fun why => throw s!"{place}: {why}"

def evaluate (search : Search α) (fuel : Nat := defaultFuel) : Except Failure α :=
  match search.run.run' fuel with
  | none => .error .exhausted
  | some trial => trial.mapError .grammar

end Search

inductive BinderRole where
  | data | proofLocal | fact
  deriving DecidableEq, Repr, Inhabited

/-- The index of a term includes the identities of its enclosing binders.
The nearest binder is first. Names are used only to resolve and print source. -/
structure Binder where
  name : Name
  visible : Bool := true
  role : BinderRole := .data
  rangeFamily : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- An implication exposes its premise only under its actual kernel binder. -/
def implicationBinder : Binder := {name := .anonymous, role := .proofLocal}

abbrev Binders := List Binder
abbrev Var (Γ : Binders) := Fin Γ.length

/-- A citation can only point to a fact in this telescope. -/
abbrev FactRef (Γ : Binders) := {i : Var Γ // (Γ.get i).role = .fact}

theorem fact_under_nonfact (b : Binder) (ordinary : b.role ≠ .fact) (ref : FactRef (b :: Γ)) :
    ∃ prev : FactRef Γ, ref.val = prev.val.succ := by
  obtain ⟨i, h⟩ := ref
  cases i using Fin.cases with
  | zero => exact (ordinary h).elim
  | succ j => exact ⟨⟨j, h⟩, rfl⟩

/-- Entering a formula binder preserves exactly the previously citable facts. -/
theorem fact_under_formula_binder (n : Name) (ref : FactRef ({name := n} :: Γ)) :
    ∃ prev : FactRef Γ, ref.val = prev.val.succ :=
  fact_under_nonfact _ (by intro h; cases h) ref

/-- A written formula variable is visible data. Facts have a separate judgment. -/
abbrev DataRef (Γ : Binders) := {i : Var Γ // (Γ.get i).visible && (Γ.get i).role == .data}

/-- A subscript can select only a visible range-family binder. -/
abbrev ListRef (Γ : Binders) := {i : DataRef Γ // (Γ.get i.val).rangeFamily}

/-- Identity of a parsed operand. Free references survive weakening, and bound
references below the operand's own binders use de Bruijn indices. -/
inductive Written (ν : Type) where
  | ref (i : ν) | bound (i : Nat) | atom (tag : Name) | numeral (n : Nat)
  | app (fn arg : Written ν)
  deriving BEq, Hashable, Inhabited

def Written.substM [Monad m] (f : ν → m (Written μ)) : Written ν → m (Written μ)
  | .ref i => f i
  | .bound i => pure (.bound i)
  | .atom tag => pure (.atom tag)
  | .numeral n => pure (.numeral n)
  | .app g x => return .app (← g.substM f) (← x.substM f)

def Written.scopedKey (s : Written (Var Γ)) : Written Nat :=
  s.substM (m := Id) fun i => .ref i.rev.val

/-- Kernel expressions with one variable constructor. A binder's body is in its
extended scope. There are no free-name, loose-index or term-hole constructors. -/
inductive Term : Binders → Type where
  | var (i : Var Γ) : Term Γ
  | const (name : Name) (levels : List Level) : Term Γ
  | sort (level : Level) : Term Γ
  | lit (value : Literal) : Term Γ
  | app (fn arg : Term Γ) (written : Option (Written (Var Γ)) := none) : Term Γ
  | forallE (b : Binder) (dom : Term Γ) (body : Term (b :: Γ)) (info : BinderInfo) : Term Γ
  | lam (b : Binder) (dom : Term Γ) (body : Term (b :: Γ)) (info : BinderInfo) : Term Γ
  | letE (b : Binder) (type value : Term Γ) (body : Term (b :: Γ)) (nondep : Bool) : Term Γ
  | proj (typeName : Name) (idx : Nat) (base : Term Γ) : Term Γ

namespace Term

instance : Inhabited (Term Γ) := ⟨.sort .zero⟩

/-- Only parsed applications and references carry an operand identity. Kernel
arguments supplied by a row or by a domain theorem do not acquire one. -/
def written? : Term Γ → Option (Written (Var Γ))
  | .var i => some (.ref i)
  | .app _ _ source => source
  | _ => none

def atSource (t : Term Γ) (source : Option (Written (Var Γ))) : Term Γ :=
  match t with
  | .app f a _ => .app f a source
  | _ => t

private def underM [Monad m] (ρ : Var Γ → m (Var Δ)) (b : Binder) : Var (b :: Γ) → m (Var (b :: Δ)) :=
  Fin.cases (pure 0) (fun i => Fin.succ <$> ρ i)

def renameM [Monad m] (ρ : Var Γ → m (Var Δ)) (constant : Name → Name := id) : Term Γ → m (Term Δ)
  | .var i => return .var (← ρ i)
  | .const n us => return .const (constant n) us
  | .sort u => return .sort u
  | .lit v => return .lit v
  | .app f a s => do
    let source ← s.mapM (·.substM fun i => Written.ref <$> ρ i)
    return .app (← f.renameM ρ constant) (← a.renameM ρ constant) source
  | .forallE b t e bi => return .forallE b (← t.renameM ρ constant) (← e.renameM (underM ρ b) constant) bi
  | .lam b t e bi => return .lam b (← t.renameM ρ constant) (← e.renameM (underM ρ b) constant) bi
  | .letE b t v e d => return .letE b (← t.renameM ρ constant) (← v.renameM ρ constant) (← e.renameM (underM ρ b) constant) d
  | .proj n i e => return .proj (constant n) i (← e.renameM ρ constant)

def mapConstants (e : Term Γ) (constant : Name → Name) : Term Γ :=
  e.renameM (m := Id) id constant

def rename (ρ : Var Γ → Var Δ) (e : Term Γ) : Term Δ := e.renameM (m := Id) ρ

def dropNewest (e : Term (b :: Γ)) : Option (Term Γ) :=
  e.renameM (fun i : Var (b :: Γ) => Fin.cases (motive := fun _ => Option (Var Γ)) none some i)

def weaken (e : Term Γ) (b : Binder) : Term (b :: Γ) := e.rename Fin.succ

private def underSubstM [Monad m] (σ : Var Γ → m (Term Δ)) (b : Binder) :
    Var (b :: Γ) → m (Term (b :: Δ)) :=
  Fin.cases (pure (.var 0)) (fun i => (·.weaken b) <$> σ i)

/-- A row instantiation also substitutes universe parameters and opens a
captured coordinate family. Plain term substitution preserves both forms. -/
structure SubstOps (m : Type → Type) [Monad m] where
  level : Level → m Level := pure
  apply : {Γ : Binders} → Term Γ → Term Γ → Option (Written (Var Γ)) → Term Γ := fun f a written => .app f a written

def substM [Monad m] (ops : SubstOps m) (σ : Var Γ → m (Term Δ)) : Term Γ → m (Term Δ)
  | .var i => σ i
  | .const n us => return .const n (← us.mapM ops.level)
  | .sort u => return .sort (← ops.level u)
  | .lit v => return .lit v
  | .app f a written => do
    let source ← written.mapM fun s =>
      (s.substM (m := OptionT m) fun i => OptionT.mk ((·.written?) <$> σ i)).run
    return ops.apply (← f.substM ops σ) (← a.substM ops σ) source.join
  | .forallE b t e bi => return .forallE b (← t.substM ops σ) (← e.substM ops (underSubstM σ b)) bi
  | .lam b t e bi => return .lam b (← t.substM ops σ) (← e.substM ops (underSubstM σ b)) bi
  | .letE b t v e d =>
    return .letE b (← t.substM ops σ) (← v.substM ops σ) (← e.substM ops (underSubstM σ b)) d
  | .proj n i e => return .proj n i (← e.substM ops σ)

def subst (σ : Var Γ → Term Δ) (e : Term Γ) : Term Δ := e.substM (m := Id) {} σ

def instantiate (body : Term (b :: Γ)) (arg : Term Γ) : Term Γ :=
  @Term.subst (b :: Γ) Γ (fun i => Fin.cases (motive := fun _ => Term Γ) arg Term.var i) body

theorem instantiate_here (b : Binder) (a : Term Γ) : instantiate (b := b) (.var 0) a = a := by rfl

theorem instantiate_outer (b : Binder) (a : Term Γ) (i : Var Γ) :
    instantiate (b := b) (.var i.succ) a = .var i := by rfl

/-- The oldest n binders are external telescope slots on E-A's wire. Binders
inside the term keep their de Bruijn indices. At n = 0 the whole term is abstracted. -/
def eraseWith (n : Nat) (replace : Option (Written Nat → Option Expr)) : Term Γ → Expr
  | .var i =>
    match replace.bind (· (.ref i.rev.val)) with
    | some value => value
    | none => if i.rev.val < n then .fvar ⟨.num .anonymous i.rev.val⟩ else .bvar i.val
  | .const name us => .const name us
  | .sort u => .sort u
  | .lit v => .lit v
  | .app f a s =>
    match replace.bind (fun lookup => s.bind (lookup ∘ Written.scopedKey)) with
    | some param => param
    | none => .app (f.eraseWith n replace) (a.eraseWith n replace)
  | .forallE b t e bi => .forallE b.name (t.eraseWith n replace) (e.eraseWith n replace) bi
  | .lam b t e bi => .lam b.name (t.eraseWith n replace) (e.eraseWith n replace) bi
  | .letE b t v e d => .letE b.name (t.eraseWith n replace) (v.eraseWith n replace) (e.eraseWith n replace) d
  | .proj name i e => .proj name i (e.eraseWith n replace)

def erase (n : Nat) (e : Term Γ) : Expr := e.eraseWith n none

def toWireExpr (e : Term Γ) := e.erase Γ.length

/-- The metatheory's locallyClosedAt condition on erased kernel terms,
including the literal and projection forms needed by the reader. -/
def ScopedAt (depth : Nat) : Expr → Prop
  | .bvar i => i < depth
  | .const .. | .sort .. | .lit .. => True
  | .app f x => ScopedAt depth f ∧ ScopedAt depth x
  | .forallE _ t e _ | .lam _ t e _ => ScopedAt depth t ∧ ScopedAt (depth+1) e
  | .letE _ t v e _ => ScopedAt depth t ∧ ScopedAt depth v ∧ ScopedAt (depth+1) e
  | .proj _ _ e | .mdata _ e => ScopedAt depth e
  | .mvar _ | .fvar _ => False

theorem erase_scoped (e : Term Γ) : ScopedAt Γ.length (e.erase 0) := by
  induction e <;> simp_all [erase, eraseWith, ScopedAt]

private def compareWith (exact : Bool) : Term Γ → Term Δ → Bool
  | .var i, .var j => i.val == j.val
  | .const n us, .const m vs => n == m && us == vs
  | .sort u, .sort v => u == v
  | .lit a, .lit b => a == b
  | .app f a s, .app g b t =>
    (!exact || s.map Written.scopedKey == t.map Written.scopedKey) && compareWith exact f g && compareWith exact a b
  | .lam p t e bi, .lam q u f bj | .forallE p t e bi, .forallE q u f bj =>
    (!exact || p == q) && bi == bj && compareWith exact t u && compareWith exact e f
  | .letE p t a e d, .letE q u b f d' =>
    (!exact || p == q) && d == d' && compareWith exact t u && compareWith exact a b && compareWith exact e f
  | .proj n i a, .proj m j b => n == m && i == j && compareWith exact a b
  | _, _ => false

/-- Compare bound variables by position, even under differently named binders. -/
def sameSyntax (a : Term Γ) (b : Term Δ) := compareWith false a b

abbrev same (a : Term Γ) (b : Term Δ) := a.sameSyntax b

/-- A reused derivation also preserves the binders and each written operand identity. -/
def identical (a : Term Γ) (b : Term Δ) := compareWith true a b

instance : BEq (Term Γ) := ⟨sameSyntax⟩

/-- Instantiate just the universe parameters of this declaration. Term binders
and their variables retain their scope throughout substitution. -/
def mapLevels (level : Level → Level) : Term Γ → Term Γ
  | .var i => .var i
  | .const n us => .const n (us.map level)
  | .sort u => .sort (level u)
  | .lit a => .lit a
  | .app f a written => .app (f.mapLevels level) (a.mapLevels level) written
  | .lam b t e bi => .lam b (t.mapLevels level) (e.mapLevels level) bi
  | .forallE b t e bi => .forallE b (t.mapLevels level) (e.mapLevels level) bi
  | .letE b t v e d => .letE b (t.mapLevels level) (v.mapLevels level) (e.mapLevels level) d
  | .proj n i a => .proj n i (a.mapLevels level)

def atLevels (term : Term []) (values : List (Name × Level)) : Term Γ :=
  (term.mapLevels (fun u => u.substParams (fun n => values.lookup n))).rename Fin.elim0

/-- Test for a subterm under its actual binders. -/
def occurs (needle e : Term Γ) : Bool :=
  needle == e || match e with
    | .var _ | .const .. | .sort _ | .lit _ => false
    | .app f a _ => occurs needle f || occurs needle a
    | .forallE b t body _ | .lam b t body _ => occurs needle t || occurs (needle.weaken b) body
    | .letE b t v body _ => occurs needle t || occurs needle v || occurs (needle.weaken b) body
    | .proj _ _ a => occurs needle a
termination_by structural e

/-- Structural range rules compare authored operands before generated index calls
can distinguish two occurrences of the same selection. -/
def sameOperand : Term Γ → Term Γ → Bool
  | .app _ _ (some a), .app _ _ (some b) => a == b
  | .app f a none, .app g b none => f.sameOperand g && a.sameOperand b
  | a,b => a.sameSyntax b

def getAppFn : Term Γ → Term Γ | .app f _ _ => f.getAppFn | e => e

def getAppArgs (e : Term Γ) : Array (Term Γ) := go e []
where
  go : Term Γ → List (Term Γ) → Array (Term Γ)
    | .app f x _, xs => go f (x :: xs)
    | _, xs => xs.toArray

def apps (f : Term Γ) (args : Array (Term Γ)) := args.foldl (fun g a => .app g a) f

def isConstOf (e : Term Γ) (n : Name) : Bool :=
  match e with | .const m _ => m == n | _ => false

def isAppOf (e : Term Γ) (n : Name) : Bool := e.getAppFn.isConstOf n

def isAppOfArity (e : Term Γ) (n : Name) (k : Nat) := e.isAppOf n && e.getAppArgs.size == k

/-- Evaluate only the fixed natural constructors that occur in range parameters. -/
def natValueWith? (localValue : Var Γ → Option Nat) : Term Γ → Option Nat
  | .var i => localValue i
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const `OfNat.ofNat _) (.const `Nat []) _) (.lit (.natVal n)) _)
      (.app (.const `instOfNatNat []) (.lit (.natVal m)) _) _ =>
    if n == m then some n else none
  | .app (.const `Nat.succ []) a _ => (· + 1) <$> (natValueWith? localValue a)
  | .app (.app (.const `Nat.add []) a _) b _ => return (← (natValueWith? localValue a)) + (← (natValueWith? localValue b))
  | .app (.app (.app (.app (.app (.app (.const `HAdd.hAdd _) (.const `Nat []) _) (.const `Nat []) _)
      (.const `Nat []) _) (.app (.app (.const `instHAdd _) (.const `Nat []) _) (.const `instAddNat []) _) _) a _) b _ =>
    return (← (natValueWith? localValue a)) + (← (natValueWith? localValue b))
  | _ => none

def natValue? (e : Term Γ) : Option Nat := natValueWith? (fun _ => none) e

def isSort : Term Γ → Bool | .sort _ => true | _ => false

def betaArgs (f : Term Γ) (xs : List (Term Γ)) : Term Γ :=
  match xs with
  | [] => f
  | a :: as => match f with
    | .lam _ _ e _ => betaArgs (e.instantiate a) as
    | _ => apps f xs.toArray

def headBeta (e : Term Γ) : Term Γ :=
  let fn := e.getAppFn
  if fn matches .lam .. then betaArgs fn e.getAppArgs.toList else e

/-- Substitute a function family applied to its index, including in a
dependent product. Each contraction is a kernel beta step. -/
def betaTypes : Term Γ → Term Γ
  | .var i => .var i
  | .const n us => .const n us
  | .sort u => .sort u
  | .lit v => .lit v
  | .app f x written =>
    match f.betaTypes with
    | .lam _ _ body _ => body.instantiate x.betaTypes
    | fn => .app fn x.betaTypes written
  | .forallE b d e bi => .forallE b d.betaTypes e.betaTypes bi
  | .lam b d e bi => .lam b d.betaTypes e.betaTypes bi
  | .letE b d v e nd => .letE b d.betaTypes v.betaTypes e.betaTypes nd
  | .proj n i e => .proj n i e.betaTypes

def sameType (a b : Term Γ) := a == b || a.betaTypes == b.betaTypes

/-- Decode serialization at the boundary. A wire local is relative to the
original telescope, a wire bvar only to its surrounding kernel binders. -/
private def decode [Monad m] [MonadExceptOf String m] (holes : Bool) (enter : σ → m σ) (depth : σ) (Γ : Binders)
    (localAt boundAt : Nat → m (Var Γ)) (expr : Expr) : m (Term Γ) := do
  let next ← enter depth
  match expr with
  | .fvar ⟨.num .anonymous i⟩ => return .var (← localAt i)
  | .bvar i => return .var (← boundAt i)
  | .const n us => return .const n us
  | .sort u => return .sort u
  | .lit v => return .lit v
  | .app f a => return .app (← decode holes enter next Γ localAt boundAt f) (← decode holes enter next Γ localAt boundAt a)
  | .forallE n t e bi =>
    return .forallE {name := n} (← decode holes enter next Γ localAt boundAt t)
      (← decode holes enter next ({name := n} :: Γ) (lift localAt) (bind boundAt) e) bi
  | .lam n t e bi =>
    return .lam {name := n} (← decode holes enter next Γ localAt boundAt t)
      (← decode holes enter next ({name := n} :: Γ) (lift localAt) (bind boundAt) e) bi
  | .letE n t v e d =>
    return .letE {name := n} (← decode holes enter next Γ localAt boundAt t) (← decode holes enter next Γ localAt boundAt v)
      (← decode holes enter next ({name := n} :: Γ) (lift localAt) (bind boundAt) e) d
  | .proj n i e => return .proj n i (← decode holes enter next Γ localAt boundAt e)
  | .mdata _ e => decode holes enter next Γ localAt boundAt e
  | .mvar _ => if holes then return .sort .zero else throw "unresolved term metavariable in input"
  | .fvar _ => throw "unknown wire local"
where
  lift {b : Binder} (f : Nat → m (Var Γ)) (i : Nat) : m (Var (b :: Γ)) := Fin.succ <$> f i
  bind {b : Binder} (f : Nat → m (Var Γ)) : Nat → m (Var (b :: Γ))
    | 0 => pure 0
    | i+1 => Fin.succ <$> f i

private def wireEnter : Nat → Search Nat
  | 0 => liftM Search.exhausted
  | remaining + 1 => do Search.step; return remaining

private def fromWireWith (holes : Bool) (Γ : Binders) : Expr → Search (Term Γ) :=
  decode holes wireEnter ArtaEngine.InputLimits.termDepth Γ
    (fun i => if h : i < Γ.length then pure (Fin.rev ⟨i,h⟩) else throw s!"local {i} outside telescope")
    (fun i => throw s!"loose bound variable {i}")

/-- A shared child is charged at every edge that materializes it in the scoped term. -/
def fromWire (Γ : Binders) : Expr → Search (Term Γ) := fromWireWith false Γ

/-- `fromWire`'s wire checks, under `locals` telescope entries, on an expression that may still hold
an unresolved metavariable. That is the author's defect, judged only after every wire check of the
request, so here it is a leaf. Nothing is built. Each wire expression is either checked here or
decoded by `fromWire`, so the allowance is charged for it once. -/
def checkWire (locals : Nat) (e : Expr) : Search Unit :=
  discard <| fromWireWith true (List.replicate locals {name := .anonymous}) e

/-- Decode an installed signature or projection body. Even a closed type in
a captured telescope enters through `fromWire`. -/
def fromExport (Γ : Binders) : Expr → Read (Term Γ) := decode false pure () Γ (fun _ => throw "local in closed declaration")
  (fun i => throw s!"loose bound variable {i} in declaration")

end Term
end ArtaReader
