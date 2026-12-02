import Arta.OutlineEmbedding

namespace Arta.OutlineSubterm
open Term OutlineEmbedding

inductive TermStep where
  | appFunction | appArgument | piDomain | piBody | lamDomain | lamBody
  | letType | letValue | letBody
  deriving DecidableEq, Repr

/-- A literal path in the locally nameless syntax tree. -/
def rawAt : Term → List TermStep → Option Term
  | t, [] => some t
  | .app f _, .appFunction :: p => rawAt f p
  | .app _ a, .appArgument :: p => rawAt a p
  | .pi A _, .piDomain :: p => rawAt A p
  | .pi _ B, .piBody :: p => rawAt B p
  | .lam A _, .lamDomain :: p => rawAt A p
  | .lam _ b, .lamBody :: p => rawAt b p
  | .letE A _ _, .letType :: p => rawAt A p
  | .letE _ a _, .letValue :: p => rawAt a p
  | .letE _ _ b, .letBody :: p => rawAt b p
  | _, _ :: _ => none

def depth : List TermStep → Nat
  | [] => 0
  | .piBody :: p | .lamBody :: p | .letBody :: p => depth p + 1
  | _ :: p => depth p

def path : TermContext → List TermStep
  | .hole => []
  | .appLeft C _ => .appFunction :: path C
  | .appRight _ C => .appArgument :: path C
  | .piDomain C _ => .piDomain :: path C
  | .piBody _ _ C => .piBody :: path C
  | .lamDomain C _ => .lamDomain :: path C
  | .lamBody _ _ C => .lamBody :: path C
  | .letType C _ _ => .letType :: path C
  | .letValue _ C _ => .letValue :: path C
  | .letBody _ _ _ C => .letBody :: path C

@[simp] theorem path_compose (C D : TermContext) : path (compose C D) = path C ++ path D := by
  induction C <;> simp_all [compose, path]

def closeNames : List Name → Term → Term
  | [], e => e
  | x :: xs, e => Term.close x xs.length (closeNames xs e)

def openNames : List Name → Term → Term
  | [], e => e
  | x :: xs, e => openNames xs (Term.openAt (.free x) xs.length e)

/-- Closing a binder commutes with following a literal tree path. -/
theorem rawAt_close (t : Term) (p : List TermStep) (x : Name) (n : Nat) :
    rawAt (Term.close x n t) p = (rawAt t p).map (Term.close x (n + depth p)) := by
  induction p generalizing t n with
  | nil => simp [rawAt, depth]
  | cons s p ih =>
    cases t <;> cases s <;>
      simp [rawAt, Term.close, depth, ih, Nat.add_assoc, Nat.add_comm]
    all_goals split <;> rfl

theorem path_depth (C : TermContext) : depth (path C) = C.binders.length := by
  induction C <;> simp_all [depth, path, TermContext.binders]

/-- The raw subterm is the child's named term with precisely the enclosing
names closed. This avoids treating a raw bound index as a free telescope name. -/
theorem rawAt_fill (C : TermContext) (e : Term) :
    rawAt (C.fill e) (path C) = some (closeNames C.binders.names e) := by
  induction C <;>
    simp_all [TermContext.fill, Term.all, Term.lambda, Term.lets, path, rawAt_close,
      rawAt, path_depth, TermContext.binders, Telescope.names, closeNames]

theorem open_close (t : Term) (lc : t.locallyClosedAt n) :
    Term.openAt (.free x) n (Term.close x n t) = t := by
  induction t generalizing n with
  | bound i => simp only [Term.locallyClosedAt] at lc; simp [Term.close, Term.openAt, Nat.ne_of_lt lc]
  | free y => by_cases h : y = x <;> simp [Term.close, Term.openAt, h]
  | const | sort => rfl
  | app f a ihf iha => simp_all [Term.locallyClosedAt, Term.close, Term.openAt]
  | pi A B ihA ihB => simp_all [Term.locallyClosedAt, Term.close, Term.openAt]
  | lam A b ihA ihb => simp_all [Term.locallyClosedAt, Term.close, Term.openAt]
  | letE A a b ihA iha ihb => simp_all [Term.locallyClosedAt, Term.close, Term.openAt]

theorem close_scoped (t : Term) (lc : t.locallyClosedAt n) :
    (Term.close x n t).locallyClosedAt (n + 1) := by
  induction t generalizing n with
  | bound i => exact Nat.lt_trans lc (Nat.lt_succ_self n)
  | free y => by_cases h : y = x <;> simp [Term.close, Term.locallyClosedAt, h]
  | const | sort => trivial
  | app f a ihf iha => exact ⟨ihf lc.1, iha lc.2⟩
  | pi A B ihA ihB => exact ⟨ihA lc.1, ihB lc.2⟩
  | lam A b ihA ihb => exact ⟨ihA lc.1, ihb lc.2⟩
  | letE A a b ihA iha ihb => exact ⟨ihA lc.1, iha lc.2.1, ihb lc.2.2⟩

theorem closeNames_scoped (xs : List Name) (e : Term) (lc : e.locallyClosedAt 0) :
    (closeNames xs e).locallyClosedAt xs.length := by
  induction xs with
  | nil => exact lc
  | cons x xs ih => exact close_scoped _ ih

/-- Naming all enclosing binders recovers exactly the independently typed
premise term, rather than a term merely equivalent to it. -/
theorem openNames_closeNames (xs : List Name) (e : Term) (lc : e.locallyClosedAt 0) :
    openNames xs (closeNames xs e) = e := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [closeNames, openNames, open_close _ (closeNames_scoped xs e lc)]
    exact ih

theorem named_subterm (C : TermContext) (e : Term) (lc : e.locallyClosedAt 0) :
    (rawAt (C.fill e) (path C)).map (openNames C.binders.names) = some e := by
  rw [rawAt_fill]
  simp only [Option.map_some, openNames_closeNames _ _ lc]

end Arta.OutlineSubterm
