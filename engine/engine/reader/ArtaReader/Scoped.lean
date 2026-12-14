module
public import Lean.Util.InstantiateLevelParams
public import ArtaEngine.Core.Types
public import ArtaEngine.InputLimits

/-!
# Intrinsically Scoped Reader Terms and Search Fuel

Foundation of the formula reader (`ArtaReader`): defines the fuel-metered `Search` monad, binder
metadata (`Binder`, `Binders`, `Var`), role-refined variable references (`FactRef`, `DataRef`,
`ListRef`), and the intrinsically scoped term representation `Term : Binders → Type`.

**Design choices:**
- **De Bruijn indices indexed by the exact binder list.** `Term Γ` carries `Var Γ := Fin Γ.length`
  as its sole variable constructor, eliminating loose bound variables, free variable IDs, and
  metavariables by construction. `erase_scoped` proves that an erasure of a `Term Γ` at 0, when it
  completes on its allowance, is a locally closed `Expr` at depth `Γ.length`.
- **Separate `SearchWork` fuel and `Read` errors.** `Search := ExceptT String (StateT Nat Option)`
  puts fuel exhaustion (`Option.none`) outside `ExceptT String`, so parser backtracking can catch
  grammar failures while budget exhaustion terminates the whole request immediately.
- **Role-indexed variable subtypes.** `FactRef`, `DataRef`, and `ListRef` refine `Var Γ` by binder
  role and visibility, preventing formulas from referencing proof hypotheses as data or subscripting
  non-range variables.

**Map:**
- `OperandSpan`, `Read`, `SearchWork`, `Search`: byte spans and metered error/search monads.
- `BinderRole`, `Binder`, `Binders`, `Var`, `Var.split`, `FactRef`, `DataRef`, `ListRef`: scoped
  variables.
- `Written`, `Term`: operand identity tracking and intrinsically scoped expressions.
- `Term.renameM`, `Term.substM`, `Term.eraseWith`, `Term.fromWire`: renaming, capture-avoiding
  substitution, wire erasure, β-normalization helpers, and boundary decoding: wire and export terms
  share one decoder, charged per node and capped in depth.
- `Term.sameErasure`: whether two terms' erasures are `Expr.equal`, charged per node pair, level nodes
  included, within the same depth cap.

Lean notation: `{x : A // P x}` is a subtype carrying a value `x` and a proof `P x`; `Fin.rev i`
reverses an index in `Fin n` (converting innermost-first de Bruijn order to oldest-first slot
order); `Var.split newest outer` splits a variable under one more binder into the newest binder
(`newest`) and an outer one (`outer j`). Code splits variables with `Var.split`, never `Fin.cases`:
the build refuses a module whose compiled code uses an eager Fin eliminator.
-/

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
  deriving BEq, Hashable, Repr, Inhabited

/-- Keep the first of each element, in input order, with expected constant-time membership. -/
def _root_.List.eraseDupsHashed [BEq α] [Hashable α] (xs : List α) : List α := Id.run do
  let mut seen : Std.HashSet α := {}
  let mut kept := []
  for x in xs do
    let (present, next) := seen.containsThenInsert x
    seen := next
    unless present do kept := x :: kept
  return kept.reverse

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

/-- A grammar failure keeps its reason; exhaustion becomes `exhaustedReason`. The one conversion of
exhaustion to text, for callers that report a `Failure` as a message. -/
instance : ToString Failure where
  toString
    | .grammar why => why
    | .exhausted => exhaustedReason

/-- Only the exact diagnostic is reserved. A refusal mentioning it stays recoverable.
Actual exhaustion travels in `SearchWork` until the request boundary. -/
def isExhaustion (why : String) : Bool := why == exhaustedReason

def exhausted : SearchWork α := fun _ => none

def step : SearchWork Unit
  | 0 => none
  | n + 1 => some ((), n)

/-- Debit a traversal before starting it, using the same remainder as individual search steps. -/
def spend (units : Nat) : SearchWork Unit := fun fuel =>
  if units ≤ fuel then some ((), fuel - units) else none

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

/-- `work` on an allowance of its own, through `Search.evaluate`, for code outside every request, such
as a test that reads an erasure: running out of the allowance is `.exhausted`, never a value. -/
def SearchWork.evaluate (work : SearchWork α) (fuel : Nat := Search.defaultFuel) : Except Search.Failure α :=
  Search.evaluate (liftM work) fuel

/-- Role of a local binder inside the reader: ordinary `data`, an internal kernel `proofLocal`,
or a citable `fact`. -/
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

/-- A variable under `b` is the newest binder or one of `Γ`'s. Split it by a match, never by
`Fin.cases`: that compiles to an induction which also evaluates its step at every position below
the variable, so a renaming or lookup stacked once per binder doubled its work at each binder. -/
@[expose, inline] def Var.split (newest : α) (outer : Var Γ → α) : Var (b :: Γ) → α
  | ⟨0, _⟩ => newest
  | ⟨j + 1, h⟩ => outer ⟨j, Nat.lt_of_succ_lt_succ h⟩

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

/-- The first universe parameter of `u` outside `declared`. Uses the cached `hasParam` to skip
param-free levels. -/
def Level.undeclaredParam? (declared : List Name) (u : Level) : Option Name :=
  if !u.hasParam then none else
  match u with
  | .param p => if declared.contains p then none else some p
  | .succ v => Level.undeclaredParam? declared v
  | .max a b | .imax a b => Level.undeclaredParam? declared a <|> Level.undeclaredParam? declared b
  | .zero | .mvar _ => none

/-! ## Renaming, Substitution, Erasure, and Wire Decoding -/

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

private def underM [Monad m] (ρ : Var Γ → m (Var Δ)) (b : Binder) : Var (b :: Γ) → m (Var (b :: Δ))
  | i => Var.split (pure 0) (fun j => Fin.succ <$> ρ j) i

/-- Monadic renaming of bound variables and constant names across scopes, preserving written
operand annotations. -/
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
  e.renameM (Var.split (b := b) (none : Option (Var Γ)) some)

def weaken (e : Term Γ) (b : Binder) : Term (b :: Γ) := e.rename Fin.succ

private def underSubstM [Monad m] (σ : Var Γ → m (Term Δ)) (b : Binder) :
    Var (b :: Γ) → m (Term (b :: Δ))
  | i => Var.split (pure (.var 0)) (fun j => (·.weaken b) <$> σ j) i

/-- A row instantiation also substitutes universe parameters and opens a
captured coordinate family. Plain term substitution preserves both forms. -/
structure SubstOps (m : Type → Type) [Monad m] where
  level : Level → m Level := pure
  apply : {Γ : Binders} → Term Γ → Term Γ → Option (Written (Var Γ)) → Term Γ := fun f a written => .app f a written

/-- How the substitution walk reads its environment: `lookup` gives a variable's replacement, and
`under` carries the environment across a binder. -/
private structure SubstEnv (m : Type → Type) (E : Binders → Binders → Type) where
  lookup : {Γ Δ : Binders} → E Γ Δ → Var Γ → m (Term Δ)
  under : {Γ Δ : Binders} → E Γ Δ → (b : Binder) → E (b :: Γ) (b :: Δ)

/-- The one capture-avoiding substitution walk. `substM` runs it over a function environment, and
`instantiate` over one contraction's. -/
@[specialize] private def substWith [Monad m] (ops : SubstOps m) (env : SubstEnv m E) (σ : E Γ Δ) :
    Term Γ → m (Term Δ)
  | .var i => env.lookup σ i
  | .const n us => return .const n (← us.mapM ops.level)
  | .sort u => return .sort (← ops.level u)
  | .lit v => return .lit v
  | .app f a written => do
    let source ← written.mapM fun s =>
      (s.substM (m := OptionT m) fun i => OptionT.mk ((·.written?) <$> env.lookup σ i)).run
    return ops.apply (← f.substWith ops env σ) (← a.substWith ops env σ) source.join
  | .forallE b t e bi => return .forallE b (← t.substWith ops env σ) (← e.substWith ops env (env.under σ b)) bi
  | .lam b t e bi => return .lam b (← t.substWith ops env σ) (← e.substWith ops env (env.under σ b)) bi
  | .letE b t v e d =>
    return .letE b (← t.substWith ops env σ) (← v.substWith ops env σ) (← e.substWith ops env (env.under σ b)) d
  | .proj n i e => return .proj n i (← e.substWith ops env σ)

/-- Monadic capture-avoiding substitution, customizable via `SubstOps` for universe instantiation
and application rewriting. -/
def substM [Monad m] (ops : SubstOps m) (σ : Var Γ → m (Term Δ)) : Term Γ → m (Term Δ) :=
  substWith (E := fun Γ Δ => Var Γ → m (Term Δ)) ops ⟨fun σ i => σ i, fun σ b => underSubstM σ b⟩ σ

def subst (σ : Var Γ → Term Δ) (e : Term Γ) : Term Δ := e.substM (m := Id) {} σ

/-- One contraction's environment. Each variable is kept as a variable of the target scope, or is
the argument (`none`). The argument is in the target scope; under each binder it is weakened once,
when a read below first needs it, and every read below shares that copy. -/
private structure Contraction (Γ Δ : Binders) where
  kept : Var Γ → Option (Var Δ)
  argument : Thunk (Term Δ)

private def Contraction.lookup (c : Contraction Γ Δ) (i : Var Γ) : Id (Term Δ) :=
  match c.kept i with
  | some j => pure (.var j)
  | none => pure c.argument.get

/-- Crosses a binder by `match`, not `Fin.cases`: compiled, `Fin.cases` evaluates its step at every
position below the variable, which would weaken the argument on every read of an outer variable,
once per binder above the read. -/
private def Contraction.under (c : Contraction Γ Δ) (b : Binder) : Contraction (b :: Γ) (b :: Δ) where
  kept := Var.split (some 0) fun j => (c.kept j).map Fin.succ
  argument := Thunk.mk fun _ => c.argument.get.weaken b

/-- Replaces the newest variable by `arg`. The argument is weakened at most once per binder, when a
read below first needs it, not once per read: a body that reads it n times under one binder weakens it
once, where `subst` weakens it n times. -/
def instantiate (body : Term (b :: Γ)) (arg : Term Γ) : Term Γ :=
  substWith (m := Id) {} ⟨Contraction.lookup, Contraction.under⟩
    { kept := Var.split (b := b) none some
      argument := Thunk.pure arg } body

/-- Below a binder, a contraction reads an outer variable as the weakening of what it read above. -/
private theorem Contraction.lookup_under_succ (c : Contraction Γ Δ) (b : Binder) (i : Var Γ) :
    (c.under b).lookup i.succ = Term.weaken (c.lookup i) b := by
  have kept : (c.under b).kept i.succ = (c.kept i).map Fin.succ := rfl
  unfold Contraction.lookup
  rw [kept]
  cases c.kept i <;> rfl

/-- Crossing a binder keeps a contraction reading as a function environment does. -/
private theorem Contraction.under_agrees (c : Contraction Γ Δ) (σ : Var Γ → Term Δ)
    (agrees : ∀ i, c.lookup i = σ i) (b : Binder) :
    ∀ i, (c.under b).lookup i = underSubstM (m := Id) σ b i
  | ⟨0, _⟩ => rfl
  | ⟨j + 1, h⟩ => by
    have step := c.lookup_under_succ b ⟨j, Nat.lt_of_succ_lt_succ h⟩
    rw [agrees] at step
    exact step

/-- A contraction substitutes as any function environment that reads alike. -/
private theorem substWith_contraction (c : Contraction Γ Δ) (σ : Var Γ → Term Δ)
    (agrees : ∀ i, c.lookup i = σ i) (t : Term Γ) :
    substWith (m := Id) {} ⟨Contraction.lookup, Contraction.under⟩ c t =
      substWith (E := fun Γ Δ => Var Γ → Id (Term Δ)) (m := Id) {}
        ⟨fun σ i => σ i, fun σ b => underSubstM σ b⟩ σ t := by
  induction t generalizing Δ with
  | var i => exact agrees i
  | const n us => rfl
  | sort u => rfl
  | lit v => rfl
  | app f a w ihf iha => simp only [substWith, agrees, ihf c σ agrees, iha c σ agrees]
  | forallE b t e bi iht ihe =>
    simp only [substWith, iht c σ agrees,
      ihe (c.under b) (underSubstM (m := Id) σ b) (c.under_agrees σ agrees b)]
  | lam b t e bi iht ihe =>
    simp only [substWith, iht c σ agrees,
      ihe (c.under b) (underSubstM (m := Id) σ b) (c.under_agrees σ agrees b)]
  | letE b t v e d iht ihv ihe =>
    simp only [substWith, iht c σ agrees, ihv c σ agrees,
      ihe (c.under b) (underSubstM (m := Id) σ b) (c.under_agrees σ agrees b)]
  | proj n i e ih => simp only [substWith, ih c σ agrees]

/-- `instantiate` is `subst` with the argument for index 0 and `var j` for `j + 1`: the contraction
changes how much it copies, never what it returns. -/
theorem instantiate_eq_subst (body : Term (b :: Γ)) (arg : Term Γ) :
    body.instantiate arg =
      @Term.subst (b :: Γ) Γ (fun i => Fin.cases (motive := fun _ => Term Γ) arg Term.var i) body := by
  unfold instantiate subst substM
  exact substWith_contraction _ _ (fun ⟨i, h⟩ => by cases i <;> rfl) body

theorem instantiate_here (b : Binder) (a : Term Γ) : instantiate (b := b) (.var 0) a = a := by rfl

theorem instantiate_outer (b : Binder) (a : Term Γ) (i : Var Γ) :
    instantiate (b := b) (.var i.succ) a = .var i := by rfl

/-- The oldest n binders are external telescope slots on E-A's wire. Binders
inside the term keep their de Bruijn indices. At n = 0 the whole term is abstracted.
An erasure spends one step of the caller's allowance per node it visits; a written application
that `replace` maps is one node, and its operands are not visited. -/
def eraseWith (n : Nat) (replace : Option (Written Nat → Option Expr)) (e : Term Γ) : SearchWork Expr := do
  Search.step
  match e with
  | .var i =>
    match replace.bind (· (.ref i.rev.val)) with
    | some value => return value
    | none => return if i.rev.val < n then .fvar ⟨.num .anonymous i.rev.val⟩ else .bvar i.val
  | .const name us => return .const name us
  | .sort u => return .sort u
  | .lit v => return .lit v
  | .app f a s =>
    match replace.bind (fun lookup => s.bind (lookup ∘ Written.scopedKey)) with
    | some param => return param
    | none => return .app (← f.eraseWith n replace) (← a.eraseWith n replace)
  | .forallE b t e bi => return .forallE b.name (← t.eraseWith n replace) (← e.eraseWith n replace) bi
  | .lam b t e bi => return .lam b.name (← t.eraseWith n replace) (← e.eraseWith n replace) bi
  | .letE b t v e d =>
    return .letE b.name (← t.eraseWith n replace) (← v.eraseWith n replace) (← e.eraseWith n replace) d
  | .proj name i e => return .proj name i (← e.eraseWith n replace)

def erase (n : Nat) (e : Term Γ) : SearchWork Expr := e.eraseWith n none

def toWireExpr (e : Term Γ) : SearchWork Expr := e.erase Γ.length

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

private theorem eraseWith_scoped (e : Term Γ) :
    ∀ {fuel x rest}, (e.eraseWith 0 none).run fuel = some (x, rest) → ScopedAt Γ.length x := by
  induction e with
  | var i =>
    intro _ _ _ h
    simp [eraseWith] at h
    obtain ⟨-, rfl⟩ := h
    exact i.isLt
  | const | sort | lit =>
    intro _ _ _ h
    simp [eraseWith] at h
    obtain ⟨-, rfl⟩ := h
    trivial
  | app _ _ _ ihf iha =>
    intro _ _ _ h
    simp [eraseWith, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, hf, _, ha, rfl⟩ := h
    exact ⟨ihf hf, iha ha⟩
  | forallE _ _ _ _ iht ihe | lam _ _ _ _ iht ihe =>
    intro _ _ _ h
    simp [eraseWith, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, ht, _, he, rfl⟩ := h
    exact ⟨iht ht, ihe he⟩
  | letE _ _ _ _ _ iht ihv ihe =>
    intro _ _ _ h
    simp [eraseWith, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, ht, _, _, hv, _, he, rfl⟩ := h
    exact ⟨iht ht, ihv hv, ihe he⟩
  | proj _ _ _ ih =>
    intro _ _ _ h
    simp [eraseWith, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, he, rfl⟩ := h
    simpa only [ScopedAt] using ih he

/-- An erasure at 0 that completes on its allowance is locally closed at the context's length. -/
theorem erase_scoped (e : Term Γ) : (e.erase 0).run' fuel = some x → ScopedAt Γ.length x := by
  intro h
  simp only [erase, StateT.run'_eq, Functor.map, Option.map_eq_some_iff] at h
  obtain ⟨⟨_, _⟩, h, rfl⟩ := h
  exact eraseWith_scoped e h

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

/-- The first universe parameter named in `t` outside `declared`. -/
def undeclaredUniverse? (declared : List Name) : Term Γ → Option Name
  | .var _ | .lit _ => none
  | .const _ us => us.findSome? (Level.undeclaredParam? declared)
  | .sort u => Level.undeclaredParam? declared u
  | .app f a _ => f.undeclaredUniverse? declared <|> a.undeclaredUniverse? declared
  | .lam _ t e _ => t.undeclaredUniverse? declared <|> e.undeclaredUniverse? declared
  | .forallE _ t e _ => t.undeclaredUniverse? declared <|> e.undeclaredUniverse? declared
  | .letE _ t v e _ =>
    t.undeclaredUniverse? declared <|> v.undeclaredUniverse? declared <|> e.undeclaredUniverse? declared
  | .proj _ _ a => a.undeclaredUniverse? declared

/-- Test for a subterm under its actual binders. -/
def occurs (needle e : Term Γ) : Bool :=
  needle == e || match e with
    | .var _ | .const .. | .sort _ | .lit _ => false
    | .app f a _ => occurs needle f || occurs needle a
    | .forallE b t body _ | .lam b t body _ => occurs needle t || occurs (needle.weaken b) body
    | .letE b t v body _ => occurs needle t || occurs needle v || occurs (needle.weaken b) body
    | .proj _ _ a => occurs needle a
termination_by structural e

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

/-- One node's entry: a step of the request's allowance and one of the `InputLimits.termDepth`
levels a path may nest. The decoder and the comparison of erasures enter every node through it. -/
private def enter : Nat → SearchWork Nat
  | 0 => Search.exhausted
  | remaining + 1 => do Search.step; return remaining

/-- Evaluate the fixed natural constructors in a range parameter, entering each operand before
inspecting it. An unrecognized left summand ends evaluation before the right summand. -/
private def evalNat [Monad m] (visit : σ → m σ) (localValue : Var Γ → m (Option Nat))
    (depth : σ) (e : Term Γ) : OptionT m Nat := do
  let next ← liftM (visit depth)
  match e with
  | .var i => OptionT.mk (localValue i)
  | .lit (.natVal n) => return n
  | .app (.app (.app (.const `OfNat.ofNat _) (.const `Nat []) _) (.lit (.natVal n)) _)
      (.app (.const `instOfNatNat []) (.lit (.natVal m)) _) _ =>
    guard (n == m)
    return n
  | .app (.const `Nat.succ []) a _ => return (← evalNat visit localValue next a) + 1
  | .app (.app (.const `Nat.add []) a _) b _
  | .app (.app (.app (.app (.app (.app (.const `HAdd.hAdd _) (.const `Nat []) _) (.const `Nat []) _)
      (.const `Nat []) _) (.app (.app (.const `instHAdd _) (.const `Nat []) _) (.const `instAddNat []) _) _) a _) b _ =>
    return (← evalNat visit localValue next a) + (← evalNat visit localValue next b)
  | _ => failure
termination_by structural e

def natValueWith? (localValue : Var Γ → Option Nat) (e : Term Γ) : Option Nat :=
  (evalNat (m := Id) pure localValue () e).run

def natValue? (e : Term Γ) : Option Nat := natValueWith? (fun _ => none) e

/-- Numeric evaluation on the request's allowance. Only a visited variable demands a local value. -/
def natValueWorkWith? [Monad m] [MonadLiftT SearchWork m] (localValue : Var Γ → m (Option Nat))
    (e : Term Γ) : m (Option Nat) :=
  (evalNat (fun d => liftM (enter d)) localValue ArtaEngine.InputLimits.termDepth e).run

def isSort : Term Γ → Bool | .sort _ => true | _ => false

def betaArgs (f : Term Γ) (xs : List (Term Γ)) : Term Γ :=
  match xs with
  | [] => f
  | a :: as => match f with
    | .lam _ _ e _ => betaArgs (e.instantiate a) as
    | _ => apps f xs.toArray

/-- Reduces head β-redexes when `e` is a lambda applied to arguments. -/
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

/-! ### Comparing erasures

The reader compares terms through their erasures without building them: one lockstep walk, charged
per node pair, reads two terms as `Expr.equal`, as `Term`'s `==` or as `Expr.lt` would read their
erasures. -/

/-- What a comparison of two erasures reads besides their shape. -/
private inductive ErasureReading where
  /-- `Expr.equal`: binder names, binder information and a let's nondependence. -/
  | exact
  /-- The reader's interface equality (`Term`'s `==`): binder information and nondependence, not
  binder names. -/
  | interface
  /-- `Expr.lt`, and its equivalence `==`: nondependence only, and an order. -/
  | order
  /-- `sameType`'s: the interface reading, with each pair of levels, at a sort or in a constant's
  levels, compared as Lean's kernel compares them (`levelKernelOrder`). Only whether the answer is
  `.eq` means anything. -/
  | type
  /-- Compare authored operands at paired applications with keys. -/
  | operand
  /-- Carrier offers compare the interface and every in-place scoped written key. -/
  | offer
  /-- Full binder metadata, scoped written keys and all term children, as in `Term.identical`. -/
  | identical
  deriving BEq

/-- `Expr.lt`'s order on names: their components from the root, a numeral before a string, numerals
by value and strings by `<`, a proper prefix first. It is not `Name.cmp`. Linear in the two names and
uncharged. -/
private def nameOrder (a b : Name) : Ordering :=
  go (rootFirst a []) (rootFirst b [])
where
  /-- A name's components from its root, before `rest`, collected tail-recursively. -/
  rootFirst : Name → List (Nat ⊕ String) → List (Nat ⊕ String)
    | .anonymous, rest => rest
    | .num p k, rest => rootFirst p (.inl k :: rest)
    | .str p s, rest => rootFirst p (.inr s :: rest)
  component : Nat ⊕ String → Nat ⊕ String → Ordering
    | .inl i, .inl j => compare i j
    | .inl _, .inr _ => .lt
    | .inr _, .inl _ => .gt
    | .inr s, .inr t => compare s t
  go : List (Nat ⊕ String) → List (Nat ⊕ String) → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | x :: xs, y :: ys =>
      match component x y with
      | .eq => go xs ys
      | c => c

/-- The rank `Expr.lt` gives a level's constructor. -/
private def levelRank : Level → Nat
  | .zero => 0 | .succ _ => 1 | .max .. => 2 | .imax .. => 3 | .param _ => 4 | .mvar _ => 5

/-- `Expr.lt`'s order on levels: the cached `Level.depth` first, then the constructor, then the parts
(a successor's level; a maximum's left, then its right; a parameter's or metavariable's name). One
`enter` per node pair, from the depth left below the term node that holds the levels, stopping at the
first difference. `.eq` exactly when `Level.beq` holds. -/
private def levelOrder (remaining : Nat) (a b : Level) : SearchWork Ordering := do
  let next ← enter remaining
  if a.depth != b.depth then return compare a.depth b.depth
  match a, b with
  | .zero, .zero => return .eq
  | .succ x, .succ y => levelOrder next x y
  | .max x y, .max u v | .imax x y, .imax u v =>
    match ← levelOrder next x u with
    | .eq => levelOrder next y v
    | c => return c
  | .param x, .param y => return nameOrder x y
  | .mvar x, .mvar y => return nameOrder x.name y.name
  | _, _ => return compare (levelRank a) (levelRank b)

/-- `Level.beq`'s answer, decided by the one level walk: one step and one level of the remaining depth
per node pair, from the depth left below the term node that holds the level, stopping at the first
difference. -/
private def sameLevel (remaining : Nat) (a b : Level) : Search Bool :=
  (· == .eq) <$> liftM (levelOrder remaining a b)

/-! #### Levels as Lean's kernel compares them

Lean's kernel identifies `Sort a` with `Sort b`, and a constant's levels pointwise, by `is_equivalent(a,
b) = a == b || normalize(a) == normalize(b)` (src/kernel/level.cpp at Lean v4.36.0-rc1). That is not
Lean's own `Level.isEquiv`: the two disagree in both directions, through `imax`, and the kernel decides
whether a reading type-checks. So the functions below transcribe the kernel's `normalize`, rule for
rule. Each one that walks a level takes the remaining depth and enters it as `enter` does, one step of
the allowance per call; `mkSuccs` and `insertSorted` recurse on the successors they add and on the list
they insert into, one step per iteration (the insertion's through its comparison). Every structural `==`
of the C++ is `levelOrder`. Lean core's sorts take pure comparators and `normLt` is charged, so the
kernel's `std::sort` becomes an insertion sort here. Any correct sort gives the kernel's sequence:
`is_norm_lt` is a strict total order on levels that are not `Level.beq`. -/

/-- `to_offset`: the level below a run of successors, and their number. -/
private def toOffset : Nat → Level → Nat → SearchWork (Level × Nat)
  | 0, _, _ => Search.exhausted
  | remaining + 1, .succ l, k => do Search.step; toOffset remaining l (k + 1)
  | _ + 1, l, k => do Search.step; return (l, k)

private def sameLevelAt (remaining : Nat) (a b : Level) : SearchWork Bool :=
  (· == .eq) <$> levelOrder remaining a b

/-- `is_explicit`: a numeral, successors of zero. -/
private def isExplicit (remaining : Nat) (l : Level) : SearchWork Bool := do
  return (← toOffset remaining l 0).1 matches .zero

/-- `is_not_zero`: a successor, a maximum with such a part, or an `imax` whose right part is one. -/
private def isNotZero : Nat → Level → SearchWork Bool
  | 0, _ => Search.exhausted
  | remaining + 1, l => do
    Search.step
    match l with
    | .zero | .param _ | .mvar _ => return false
    | .succ _ => return true
    | .max a b => if ← isNotZero remaining a then return true else isNotZero remaining b
    | .imax _ b => isNotZero remaining b

/-- `is_norm_lt`: by base, then by offset. Bases differ by constructor (`levelRank`, the order of the
kernel's `kind`), by a parameter's or metavariable's name (`nameOrder`, the kernel's name `<`), or by a
maximum's left part, then its right. -/
private def normLt : Nat → Level → Level → SearchWork Bool
  | 0, _, _ => Search.exhausted
  | remaining + 1, a, b => do
    Search.step
    let (l1, k1) ← toOffset remaining a 0
    let (l2, k2) ← toOffset remaining b 0
    if ← sameLevelAt remaining l1 l2 then return k1 < k2
    if levelRank l1 != levelRank l2 then return levelRank l1 < levelRank l2
    match l1, l2 with
    | .param x, .param y => return nameOrder x y == .lt
    | .mvar x, .mvar y => return nameOrder x.name y.name == .lt
    | .max a1 b1, .max a2 b2 | .imax a1 b1, .imax a2 b2 =>
      if ← sameLevelAt remaining a1 a2 then normLt remaining b1 b2 else normLt remaining a1 a2
    | _, _ => return false

/-- The kernel's binary `mk_max`, its simplifications in its order. -/
private def mkMax (remaining : Nat) (l1 l2 : Level) : SearchWork Level := do
  if ← isExplicit remaining l1 then
    if ← isExplicit remaining l2 then return if l1.depth >= l2.depth then l1 else l2
  if ← sameLevelAt remaining l1 l2 then return l1
  if l1 matches .zero then return l2
  if l2 matches .zero then return l1
  if let .max a b := l2 then
    if ← sameLevelAt remaining a l1 then return l2
    if ← sameLevelAt remaining b l1 then return l2
  if let .max a b := l1 then
    if ← sameLevelAt remaining a l2 then return l1
    if ← sameLevelAt remaining b l2 then return l1
  let (b1, k1) ← toOffset remaining l1 0
  let (b2, k2) ← toOffset remaining l2 0
  if ← sameLevelAt remaining b1 b2 then return if k1 > k2 then l1 else l2
  return .max l1 l2

/-- The kernel's `mk_imax`. -/
private def mkIMax (remaining : Nat) (l1 l2 : Level) : SearchWork Level := do
  if ← isNotZero remaining l2 then return ← mkMax remaining l1 l2
  if l2 matches .zero then return l2
  if l1 matches .zero then return l2
  if ← sameLevelAt remaining l1 (.succ .zero) then return l2
  if ← sameLevelAt remaining l1 l2 then return l1
  return .imax l1 l2

/-- `push_max_args`: the parts of nested maxima, left to right, after `acc`. -/
private def pushMaxArgs : Nat → Level → Array Level → SearchWork (Array Level)
  | 0, _, _ => Search.exhausted
  | remaining + 1, l, acc => do
    Search.step
    match l with
    | .max a b => pushMaxArgs remaining b (← pushMaxArgs remaining a acc)
    | _ => return acc.push l

/-- `mk_succ(l, k)`, one step per successor it adds. -/
private def mkSuccs (l : Level) : Nat → SearchWork Level
  | 0 => return l
  | k + 1 => do Search.step; mkSuccs (.succ l) k

/-- The kernel's `mk_max` of a buffer, right-nested through the binary one. -/
private def mkMaxList (remaining : Nat) (args : Array Level) : SearchWork Level := do
  if h : 2 ≤ args.size then
    (args.extract 0 (args.size - 2)).foldrM (mkMax remaining)
      (← mkMax remaining args[args.size - 2] args[args.size - 1])
  else return args[0]?.getD .zero

/-- `x` inserted into a list sorted by `is_norm_lt`, after the levels it does not precede. -/
private def insertSorted (remaining : Nat) (x : Level) : List Level → SearchWork (List Level)
  | [] => return [x]
  | y :: ys => do
    if ← normLt remaining x y then return x :: y :: ys
    return y :: (← insertSorted remaining x ys)

/-- The kernel's `normalize`. -/
private def normalizeLevel : Nat → Level → SearchWork Level
  | 0, _ => Search.exhausted
  | remaining + 1, l => do
    Search.step
    let (base, k) ← toOffset remaining l 0
    match base with
    | .imax a b => mkSuccs (← mkIMax remaining (← normalizeLevel remaining a) (← normalizeLevel remaining b)) k
    | .max .. =>
      let parts ← pushMaxArgs remaining base #[]
      let mut flat := #[]
      for part in parts do
        flat ← pushMaxArgs remaining (← normalizeLevel remaining part) flat
      let args := (← flat.foldlM (fun sorted a => insertSorted remaining a sorted) []).toArray
      -- An explicit universe k is subsumed by succ^k' l with k' ≥ k.
      let mut i := 0
      if ← isExplicit remaining args[0]! then
        while i + 1 < args.size do
          if ← isExplicit remaining args[i+1]! then i := i + 1 else break
        let top := (← toOffset remaining args[i]! 0).2
        for j in [i+1:args.size] do
          if (← toOffset remaining args[j]! 0).2 ≥ top then
            i := i + 1
            break
      -- Of the parts with one base, the one with the most successors.
      let mut kept := #[args[i]!]
      let mut previous ← toOffset remaining args[i]! 0
      for j in [i+1:args.size] do
        let current ← toOffset remaining args[j]! 0
        if ← sameLevelAt remaining previous.1 current.1 then
          if previous.2 < current.2 then
            previous := current
            kept := kept.pop.push args[j]!
        else
          previous := current
          kept := kept.push args[j]!
      mkMaxList remaining (← kept.mapM (mkSuccs · k))
    | _ => return l

/-- The kernel's `is_equivalent` as an `Ordering`: `.eq` exactly when Lean's kernel identifies `Sort a`
with `Sort b`. `levelOrder` first, so that levels that are `Level.beq` cost what they cost there; after a
difference, `levelOrder` on the two normal forms. Only whether it is `.eq` means anything. -/
private def levelKernelOrder (remaining : Nat) (a b : Level) : SearchWork Ordering := do
  match ← levelOrder remaining a b with
  | .eq => return .eq
  | order =>
    let na ← normalizeLevel remaining a
    let nb ← normalizeLevel remaining b
    if (← levelOrder remaining na nb) == .eq then return .eq
    return order

/-- A pair of levels as `reading` reads it: as Lean's kernel identifies them for `sameType`, by
`Expr.lt`'s order otherwise. -/
private def levelReading (reading : ErasureReading) (remaining : Nat) (a b : Level) : SearchWork Ordering :=
  if reading == .type then levelKernelOrder remaining a b else levelOrder remaining a b

/-- `Expr.lt`'s order on a constant's levels: lexicographic, a proper prefix first; each pair as
`reading` reads it. -/
private def levelsOrder (reading : ErasureReading) (remaining : Nat) : List Level → List Level → SearchWork Ordering
  | [], [] => return .eq
  | [], _ :: _ => return .lt
  | _ :: _, [] => return .gt
  | u :: us, v :: vs => do
    match ← levelReading reading remaining u v with
    | .eq => levelsOrder reading remaining us vs
    | c => return c

/-- `Expr.lt`'s order on literals: a numeral before a string, then by value. -/
private def literalOrder : Literal → Literal → Ordering
  | .natVal a, .natVal b => compare a b
  | .natVal _, .strVal _ => .lt
  | .strVal _, .natVal _ => .gt
  | .strVal a, .strVal b => compare a b

private def binderInfoRank : BinderInfo → Nat
  | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3

/-- A variable's erasure at depth `n` as `Expr.lt` orders it: bound, `(0, its index)`, before free,
`(1, the numeral that names it)`. -/
private def erasedLeaf (n : Nat) (i : Var Γ) : Nat × Nat :=
  if i.rev.val < n then (1, i.rev.val) else (0, i.val)

/-- The rank `Expr.lt` gives the constructor of a term's erasure at depth `n`. -/
private def erasedRank (n : Nat) : Term Γ → Nat
  | .var i => (erasedLeaf n i).1
  | .sort _ => 3 | .const .. => 4 | .app .. => 5 | .lam .. => 6 | .forallE .. => 7 | .letE .. => 8
  | .lit _ => 9 | .proj .. => 11

/-- Operand references use indices. Offers and derivations compare their positions from the
outside of each telescope, as `Written.scopedKey` does. -/
private def sameWritten (scopedRefs : Bool) (remaining : Nat) (a : Written (Var Γ))
    (b : Written (Var Δ)) : SearchWork Bool := do
  let next ← enter remaining
  match a, b with
  | .ref i, .ref j => return if scopedRefs then i.rev.val == j.rev.val else i.val == j.val
  | .bound i, .bound j | .numeral i, .numeral j => return i == j
  | .atom x, .atom y => return x == y
  | .app f x, .app g y => sameWritten scopedRefs next f g <&&> sameWritten scopedRefs next x y
  | _, _ => return false
termination_by structural a

/-- Compares `a.erase na` with `b.erase nb` under `reading` without building either: a lockstep walk
that enters each node pair once, compares levels through `levelReading`, and stops at the first
difference. Under `order` the answer is `Expr.lt`'s: `.lt` exactly when the first erasure is less,
`.eq` exactly when the two are `==`. Under `exact` and `interface` it is also a strict total order, whose
equivalence is the reading's equality: the walk is lexicographic in the same fields, each compared by a
total order. Under `type` only whether it is `.eq` means anything, since levels that the kernel
identifies compare `.eq` whatever their order.
A node's own fields that the reading reads come before its subterms, so an equality stops at a node
whose fields differ. The order reading compares a projection's base first, as `Expr.lt` does.
Only `operand`, `offer` and `identical` read written identities. Only equality is meaningful in those modes. -/
private def compareErasures (reading : ErasureReading) (na nb remaining : Nat) (a : Term Γ)
    (b : Term Δ) : SearchWork Ordering := do
  let next ← enter remaining
  let nested := if reading == .operand then .interface else reading
  let scopedKeys := reading == .offer || reading == .identical
  match a, b with
  | .var i, .var j =>
    let (p, x) := erasedLeaf na i
    let (q, y) := erasedLeaf nb j
    return if p != q then compare p q else compare x y
  | .const n us, .const m vs =>
    match nameOrder n m with
    | .eq => levelsOrder reading next us vs
    | c => return c
  | .sort u, .sort v => levelReading reading next u v
  | .lit x, .lit y => return literalOrder x y
  | .app f x s, .app g y t =>
    match reading, s, t with
    | .operand, some w, some v => return if ← sameWritten false next w v then .eq else .lt
    | _, some w, some v =>
      if scopedKeys then
        unless ← sameWritten true next w v do return .lt
    | _, none, some _ | _, some _, none => if scopedKeys then return .lt
    | _, none, none => pure ()
    let children := if s.isNone && t.isNone then reading else nested
    match ← compareErasures children na nb next f g with
    | .eq => compareErasures children na nb next x y
    | c => return c
  | .lam p t e bi, .lam q u f bj | .forallE p t e bi, .forallE q u f bj =>
    if reading == .identical && p != q then return .lt
    if reading == .exact && p.name != q.name then return nameOrder p.name q.name
    if reading != .order && bi != bj then return compare (binderInfoRank bi) (binderInfoRank bj)
    match ← compareErasures nested na nb next t u with
    | .eq => compareErasures nested na nb next e f
    | c => return c
  | .letE p t v e d, .letE q u w f d' =>
    if d != d' then return compare d.toNat d'.toNat
    if reading == .identical && p != q then return .lt
    if reading == .exact && p.name != q.name then return nameOrder p.name q.name
    match ← compareErasures nested na nb next t u with
    | .eq =>
      match ← compareErasures nested na nb next v w with
      | .eq => compareErasures nested na nb next e f
      | c => return c
    | c => return c
  | .proj n i x, .proj m j y =>
    if scopedKeys && (n != m || i != j) then return .lt
    match ← compareErasures nested na nb next x y with
    | .eq =>
      match nameOrder n m with
      | .eq => return compare i j
      | c => return c
    | c => return c
  | a, b => return compare (erasedRank na a) (erasedRank nb b)
termination_by structural a

/-- Whether the erasures are `Expr.equal`, decided in lockstep through `enter`: one step and one level of
`InputLimits.termDepth` per node pair, a level's nodes included, stopping at the first difference. It
compares what `Expr.equal` compares on `erase 0`: a variable's index, a constant's name and levels, a
sort's level, a literal, a binder's name and `BinderInfo`, `letE`'s name and `nondep`, and a projection's
name and index; never a written operand's identity, nor a `Binder`'s other fields. -/
def sameErasure (a : Term Γ) (b : Term Δ) : Search Bool :=
  (· == .eq) <$> liftM (compareErasures .exact 0 0 ArtaEngine.InputLimits.termDepth a b)

/-- Whether two terms present one interface, as `Term`'s `==` reads them: binder information and a
let's nondependence count, binder names do not. -/
def sameInterface (a : Term Γ) (b : Term Δ) : SearchWork Bool :=
  (· == .eq) <$> compareErasures .interface 0 0 ArtaEngine.InputLimits.termDepth a b

/-- Structural range rules compare paired written operands by key, two unwritten applications
recursively, and every other pair by interface throughout that subtree. -/
def sameOperand (a b : Term Γ) : SearchWork Bool :=
  (· == .eq) <$> compareErasures .operand 0 0 ArtaEngine.InputLimits.termDepth a b

/-- Interface equality with scoped written keys compared at every application, including
those below another written application. -/
def sameOffer (a b : Term Γ) : SearchWork Bool :=
  (· == .eq) <$> compareErasures .offer 0 0 ArtaEngine.InputLimits.termDepth a b

/-- The charged counterpart of `identical` for derivations. -/
def identicalWork (a : Term Γ) (b : Term Δ) : SearchWork Bool :=
  (· == .eq) <$> compareErasures .identical 0 0 ArtaEngine.InputLimits.termDepth a b

/-- Whether `a`'s wire erasure precedes `b`'s in `Expr.lt`. -/
def erasureLt (a b : Term Γ) : SearchWork Bool :=
  (· == .lt) <$> compareErasures .order Γ.length Γ.length ArtaEngine.InputLimits.termDepth a b

/-- Whether `a` precedes `b` in carrier election's order: `erasureLt`'s, and between terms whose
erasures tie there, the interface reading's, which reads binder information as well. Any two terms that
are not `==` are ordered, so a least element is the same whatever order the terms come in. Both walks
are charged. -/
def electionLt (a b : Term Γ) : SearchWork Bool := do
  match ← compareErasures .order Γ.length Γ.length ArtaEngine.InputLimits.termDepth a b with
  | .eq => return (← compareErasures .interface Γ.length Γ.length ArtaEngine.InputLimits.termDepth a b) == .lt
  | order => return order == .lt

/-- Whether two types agree as `Term`'s `==` reads them (`sameInterface`), but with each pair of levels
compared as Lean's kernel compares them, directly or after contracting the redexes of a function
family applied to its index (`betaTypes`). Both comparisons are charged. -/
def sameType (a b : Term Γ) : SearchWork Bool := do
  if ← agree a b then return true
  agree a.betaTypes b.betaTypes
where
  agree (a b : Term Γ) : SearchWork Bool :=
    (· == .eq) <$> compareErasures .type 0 0 ArtaEngine.InputLimits.termDepth a b

/-- Whether Lean's kernel identifies `Sort a` with `Sort b` (`is_equivalent`), from the full depth of
`InputLimits.termDepth`. -/
def levelEquiv (a b : Level) : SearchWork Bool :=
  (· == .eq) <$> levelKernelOrder ArtaEngine.InputLimits.termDepth a b

/-- Recover the universe of a Type argument. A literal successor gives it directly.
For a composite sort, even a successful Level.dec can change the kernel's answer
(e.g. on imax (v+1) (u+1)), so check the proposed successor before emitting it. -/
def typeUniverse? (l : Level) : SearchWork (Option Level) := do
  if let .succ u := l then return some u
  let some u := (← normalizeLevel ArtaEngine.InputLimits.termDepth l).dec | return none
  return if ← levelEquiv l (.succ u) then some u else none

/-- Decode serialization at the boundary: the one decoder of wire and export terms. Every node passes
through `enter`, so the request's allowance bounds the work and `InputLimits.termDepth` the nesting. A
wire local is relative to the original telescope, a wire bvar only to its surrounding kernel binders. -/
private def decode (holes : Bool) (remaining : Nat) (Γ : Binders) (localAt boundAt : Nat → Search (Var Γ))
    (expr : Expr) : Search (Term Γ) := do
  let next ← enter remaining
  match expr with
  | .fvar ⟨.num .anonymous i⟩ => return .var (← localAt i)
  | .bvar i => return .var (← boundAt i)
  | .const n us => return .const n us
  | .sort u => return .sort u
  | .lit v => return .lit v
  | .app f a => return .app (← decode holes next Γ localAt boundAt f) (← decode holes next Γ localAt boundAt a)
  | .forallE n t e bi =>
    return .forallE {name := n} (← decode holes next Γ localAt boundAt t)
      (← decode holes next ({name := n} :: Γ) (lift localAt) (bind boundAt) e) bi
  | .lam n t e bi =>
    return .lam {name := n} (← decode holes next Γ localAt boundAt t)
      (← decode holes next ({name := n} :: Γ) (lift localAt) (bind boundAt) e) bi
  | .letE n t v e d =>
    return .letE {name := n} (← decode holes next Γ localAt boundAt t) (← decode holes next Γ localAt boundAt v)
      (← decode holes next ({name := n} :: Γ) (lift localAt) (bind boundAt) e) d
  | .proj n i e => return .proj n i (← decode holes next Γ localAt boundAt e)
  | .mdata _ e => decode holes next Γ localAt boundAt e
  | .mvar _ => if holes then return .sort .zero else throw "unresolved term metavariable in input"
  | .fvar _ => throw "unknown wire local"
where
  lift {b : Binder} (f : Nat → Search (Var Γ)) (i : Nat) : Search (Var (b :: Γ)) := Fin.succ <$> f i
  bind {b : Binder} (f : Nat → Search (Var Γ)) : Nat → Search (Var (b :: Γ))
    | 0 => pure 0
    | i+1 => Fin.succ <$> f i

private def fromWireWith (holes : Bool) (Γ : Binders) : Expr → Search (Term Γ) :=
  decode holes ArtaEngine.InputLimits.termDepth Γ
    (fun i => if h : i < Γ.length then pure (Fin.rev ⟨i,h⟩) else throw s!"local {i} outside telescope")
    (fun i => throw s!"loose bound variable {i}")

/-- A shared child is charged at every edge that materializes it in the scoped term. An export's
signature and projection bodies decode here too, through `ClosedExpr.fromWire`: even a closed type in a
captured telescope enters through `fromWire`. -/
def fromWire (Γ : Binders) : Expr → Search (Term Γ) := fromWireWith false Γ

/-- `fromWire`'s wire checks, under `locals` telescope entries, on an expression that may still hold
an unresolved metavariable. That is the author's defect, judged only after every wire check of the
request, so here it is a leaf. Nothing is built. Each wire expression is either checked here or
decoded by `fromWire`, so the allowance is charged for it once. -/
def checkWire (locals : Nat) (e : Expr) : Search Unit :=
  discard <| fromWireWith true (List.replicate locals {name := .anonymous}) e

end Term
end ArtaReader
