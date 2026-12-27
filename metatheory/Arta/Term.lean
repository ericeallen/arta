/-! The host language of terms. Read universe levels and binding operations first,
then telescopes (local entries) and signatures (global declarations).
Free variables have names. Under a binder, an index counts intervening binders. -/
namespace Arta
/-- A natural number identifies a free variable or a signature constant. -/
abbrev Name := Nat
/-- Universe expressions give the level u of Sort u and the instances of polymorphic constants. -/
inductive Level where
  /-- The bottom universe level, 0. -/
  | zero
  /-- The successor u + 1. -/
  | succ (u : Level)
  /-- The maximum of two levels. -/
  | max (u v : Level)
  /-- The impredicative maximum used for dependent products. -/
  | imax (u v : Level)
  /-- The universe parameter at position i in a declaration. -/
  | param (i : Nat)
  deriving DecidableEq, Repr, Inhabited
namespace Level
/-- The numeral n denotes n successors of universe zero. -/
def ofNat : Nat → Level | 0 => .zero | n + 1 => .succ (ofNat n)
/-- A numeral in a universe expression denotes its finite level. -/
instance (n : Nat) : OfNat Level n := ⟨ofNat n⟩
/-- A level is in scope when each of its parameters is among the item's U parameters. -/
def wf (U : Nat) : Level → Prop
  | .zero => True
  | .param i => i < U
  | .succ u => u.wf U
  | .max u v | .imax u v => u.wf U ∧ v.wf U
/-- Substitute the levels of one universe instance for the parameters of a declaration. -/
def instantiate (us : List Level) : Level → Level
  | .param n => us[n]!
  | .succ u => .succ (instantiate us u)
  | .max u v => .max (instantiate us u) (instantiate us v)
  | .imax u v => .imax (instantiate us u) (instantiate us v)
  | .zero => .zero
end Level
/-- Host syntax for names, sorts, application, dependent products, functions and local definitions.
-/
inductive Term where
  /-- The variable bound index binders outward, with zero for the nearest binder. -/
  | bound (index : Nat)
  /-- The local variable x. -/
  | free (x : Name)
  /-- The constant c at universe instance us. -/
  | const (c : Name) (us : List Level)
  /-- The sort at level u. -/
  | sort (u : Level)
  /-- Application f a. -/
  | app (f a : Term)
  /-- The dependent product Π x : A · B, with x bound in B. -/
  | pi (A B : Term)
  /-- The abstraction λ x : A · e, with x bound in e. -/
  | lam (A e : Term)
  /-- The local definition let x : A := a in e, with x bound in e. -/
  | letE (A a e : Term)
  deriving DecidableEq, Repr, Inhabited
namespace Term
/-- Every sort and every instance of a constant uses levels in the item's universe context. -/
def levelsWF (U : Nat) : Term → Prop
  | .bound _ | .free _ => True
  | .sort u => u.wf U
  | .const _ us => ∀ l ∈ us, l.wf U
  | .app f a | .pi f a | .lam f a => f.levelsWF U ∧ a.levelsWF U
  | .letE A a b => A.levelsWF U ∧ a.levelsWF U ∧ b.levelsWF U

/-- Instantiate all universe parameters in the sorts and constants of a term. -/
def instantiateLevels (us : List Level) : Term → Term
  | .sort u => .sort (Level.instantiate us u)
  | .const c vs => .const c (vs.map (Level.instantiate us))
  | .app f a => .app (instantiateLevels us f) (instantiateLevels us a)
  | .pi A B => .pi (instantiateLevels us A) (instantiateLevels us B)
  | .lam A b => .lam (instantiateLevels us A) (instantiateLevels us b)
  | .letE A a b => .letE (instantiateLevels us A) (instantiateLevels us a) (instantiateLevels us b)
  | t => t
/-- Prop is the sort at universe zero. -/
def prop : Term := .sort 0
/-- The spine f a₁ … aₙ associates to the left. -/
def apps (f : Term) (as : List Term) : Term := as.foldl .app f
/-- Close a free telescope name under `depth` binders. -/
def close (x : Name) (depth : Nat) : Term → Term
  | .free y => if y = x then .bound depth else .free y
  | .app f a => .app (close x depth f) (close x depth a)
  | .pi A B => .pi (close x depth A) (close x (depth + 1) B)
  | .lam A b => .lam (close x depth A) (close x (depth + 1) b)
  | .letE A a b => .letE (close x depth A) (close x depth a) (close x (depth + 1) b)
  | t => t
/-- Open one binder with a locally closed term. No shifting is needed for it. -/
def openAt (a : Term) (depth : Nat) : Term → Term
  | .bound i => if i = depth then a else .bound i
  | .app f b => .app (openAt a depth f) (openAt a depth b)
  | .pi A B => .pi (openAt a depth A) (openAt a (depth + 1) B)
  | .lam A b => .lam (openAt a depth A) (openAt a (depth + 1) b)
  | .letE A v b => .letE (openAt a depth A) (openAt a depth v) (openAt a (depth + 1) b)
  | t => t
/-- Substitute a for each free occurrence of x in a term. -/
def subst (x : Name) (a : Term) : Term → Term
  | .free y => if y = x then a else .free y
  | .app f b => .app (subst x a f) (subst x a b)
  | .pi A B => .pi (subst x a A) (subst x a B)
  | .lam A b => .lam (subst x a A) (subst x a b)
  | .letE A v b => .letE (subst x a A) (subst x a v) (subst x a b)
  | t => t
/-- At depth n every bound index must refer to one of the enclosing binders. -/
def locallyClosedAt : Nat → Term → Prop
  | n, .bound i => i < n
  | _, .free _ | _, .const _ _ | _, .sort _ => True
  | n, .app f a => locallyClosedAt n f ∧ locallyClosedAt n a
  | n, .pi A B | n, .lam A B => locallyClosedAt n A ∧ locallyClosedAt (n + 1) B
  | n, .letE A a b => locallyClosedAt n A ∧ locallyClosedAt n a ∧ locallyClosedAt (n + 1) b
/-- The name x occurs free in the term. -/
def occurs (x : Name) : Term → Prop
  | .free y => y = x
  | .app f a | .pi f a | .lam f a => occurs x f ∨ occurs x a
  | .letE A a b => occurs x A ∨ occurs x a ∨ occurs x b
  | _ => False
/-- The term mentions the signature constant c at some universe instance. -/
def constant (c : Name) : Term → Prop
  | .const d _ => d = c
  | .app f a | .pi f a | .lam f a => constant c f ∨ constant c a
  | .letE A a b => constant c A ∨ constant c a ∨ constant c b
  | _ => False
/-- Form Π x : A · B by closing the free name x in B. -/
def all (x : Name) (A B : Term) : Term := .pi A (close x 0 B)
/-- Form λ x : A · e by closing the free name x in e. -/
def lambda (x : Name) (A e : Term) : Term := .lam A (close x 0 e)
/-- Form let x : A := a in e by closing x in the body. -/
def lets (x : Name) (A a e : Term) : Term := .letE A a (close x 0 e)
/-- Form A → B. A locally closed B has no loose indices to shift under the binder. -/
def arrow (A B : Term) : Term := .pi A B

/-- Closing a name that does not occur leaves the term unchanged. -/
theorem close_of_absent (t : Term) (h : ¬ t.occurs x) : close x n t = t := by
  induction t generalizing n with
  | bound | const | sort => rfl
  | free y => simp_all [occurs, close]
  | app f a ihf iha => simp_all [occurs, close]
  | pi A B ihA ihB => simp_all [occurs, close]
  | lam A b ihA ihb => simp_all [occurs, close]
  | letE A a b ihA iha ihb => simp_all [occurs, close]

/-- Opening outside the scope of a locally closed term leaves it unchanged. -/
theorem open_of_locallyClosedAt (t : Term) (h : locallyClosedAt n t) : openAt a n t = t := by
  induction t generalizing n with
  | bound i => simp only [locallyClosedAt] at h; simp [openAt, Nat.ne_of_lt h]
  | free | const | sort => rfl
  | app f b ihf ihb => simp_all [locallyClosedAt, openAt]
  | pi A B ihA ihB => simp_all [locallyClosedAt, openAt]
  | lam A b ihA ihb => simp_all [locallyClosedAt, openAt]
  | letE A v b ihA ihv ihb => simp_all [locallyClosedAt, openAt]

/-- Substitution for a name that does not occur leaves the term unchanged. -/
theorem subst_of_absent (t : Term) (h : ¬ t.occurs x) : subst x a t = t := by
  induction t with
  | bound | const | sort => rfl
  | free y => simp_all [occurs, subst]
  | app f b ihf ihb => simp_all [occurs, subst]
  | pi A B ihA ihB => simp_all [occurs, subst]
  | lam A b ihA ihb => simp_all [occurs, subst]
  | letE A v b ihA ihv ihb => simp_all [occurs, subst]
end Term

/-- A local declaration records a name, its type, an optional definiens and an optional equation
mark. -/
structure Entry where
  name : Name
  type : Term
  value : Option Term := none
  equationFor : Option Name := none
  deriving DecidableEq, Repr, Inhabited
/-- A telescope Γ lists entries in dependency order, oldest first. -/
abbrev Telescope := List Entry
namespace Telescope
/-- List the bound names in telescope order. -/
def names (Γ : Telescope) := Γ.map Entry.name
/-- A name is fresh for Γ when no entry in Γ binds it. -/
def fresh (Γ : Telescope) (x : Name) := x ∉ Γ.names
/-- Extend Γ with the assumption x : A. -/
def bind (Γ : Telescope) (x : Name) (A : Term) : Telescope := Γ ++ [⟨x, A, none, none⟩]
/-- Extend Γ with the local definition x : A := a. -/
def define (Γ : Telescope) (x : Name) (A a : Term) : Telescope := Γ ++ [⟨x, A, some a, none⟩]
/-- Extend Γ with a fact h : A marked as the equation of x. -/
def mark (Γ : Telescope) (h x : Name) (A : Term) : Telescope := Γ ++ [⟨h, A, none, some x⟩]
/-- Substitute a for x in the types and definientia throughout Γ. -/
def subst (x : Name) (a : Term) (Γ : Telescope) : Telescope := Γ.map fun e =>
  { e with type := Term.subst x a e.type, value := e.value.map (Term.subst x a) }
/-- An entry mentions x when x occurs in its type or definiens. -/
def mentions (e : Entry) (x : Name) := e.type.occurs x ∨ ∃ a, e.value = some a ∧ a.occurs x
/-- An entry mentions c when c occurs in its type or definiens. -/
def mentionsConst (e : Entry) (c : Name) := e.type.constant c ∨ ∃ a, e.value = some a ∧ a.constant c
/-- Marks survive subsequences and substitution. On assumptions they do not affect typing or equality. -/
def equation (Γ : Telescope) (x h : Name) := ∃ e ∈ Γ, e.name = h ∧ e.equationFor = some x
end Telescope
/-- A signature declaration records a constant, its universe arity, type, optional body and
declaration unit. -/
structure Declaration where
  name : Name
  universeParams : Nat
  type : Term
  value : Option Term := none
  unit : Name
  deriving DecidableEq, Repr, Inhabited
/-- A signature Σ lists global declarations in dependency order. -/
abbrev Signature := List Declaration
end Arta
