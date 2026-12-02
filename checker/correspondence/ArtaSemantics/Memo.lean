import ArtaSemantics.Shared

/-! Certified, traversal-local memoization of a pure operation on a term under a depth.
The address is a hint: a hit checks the actual term, and every stored result carries its
specification. The table is immutable and its lifetime is one top-level traversal. -/

namespace ArtaSemantics.Term

/-- The exact binder operation, with immutable results cached for this traversal. -/
def abstractAtWalk (id : Nat) (depth : Nat) :
    (term : Term) → Squash (Memo.Table (abstractAt id)) → Memo.Result (abstractAt id) depth term
  | term, table => Memo.compute (abstractAt id) depth term table fun seen =>
    match term with
    | .app f a =>
      let wf := abstractAtWalk id depth f seen
      let wa := abstractAtWalk id depth a wf.2
      (⟨.app wf.1.1 wa.1.1, by simp only [abstractAt, wf.1.2, wa.1.2]⟩, wa.2)
    | .lam n type body =>
      let wt := abstractAtWalk id depth type seen
      let wb := abstractAtWalk id (depth + 1) body wt.2
      (⟨.lam n wt.1.1 wb.1.1, by simp only [abstractAt, wt.1.2, wb.1.2]⟩, wb.2)
    | .pi n type body =>
      let wt := abstractAtWalk id depth type seen
      let wb := abstractAtWalk id (depth + 1) body wt.2
      (⟨.pi n wt.1.1 wb.1.1, by simp only [abstractAt, wt.1.2, wb.1.2]⟩, wb.2)
    | .letE n type val body =>
      let wt := abstractAtWalk id depth type seen
      let wv := abstractAtWalk id depth val wt.2
      let wb := abstractAtWalk id (depth + 1) body wv.2
      (⟨.letE n wt.1.1 wv.1.1 wb.1.1,
        by simp only [abstractAt, wt.1.2, wv.1.2, wb.1.2]⟩, wb.2)
    | .proj n index body =>
      let wb := abstractAtWalk id depth body seen
      (⟨.proj n index wb.1.1, by simp only [abstractAt, wb.1.2]⟩, wb.2)
    | .ref reference => (⟨abstractAt id depth (.ref reference), rfl⟩, seen)
    | .bvar index => (⟨abstractAt id depth (.bvar index), rfl⟩, seen)
    | .natLit n => (⟨abstractAt id depth (.natLit n), rfl⟩, seen)
    | .strLit text => (⟨abstractAt id depth (.strLit text), rfl⟩, seen)
    | .sort => (⟨abstractAt id depth (.sort), rfl⟩, seen)

/-- Atomic inputs need no traversal state; compound inputs retain the checked cache. -/
def abstractAtShared (id : Nat) (depth : Nat) (term : Term) : Term :=
  match term with
  | .ref (.fvar index) => if index = id then .bvar depth else term
  | .bvar index => if depth ≤ index then .bvar (index + 1) else term
  | .ref (.const _) | .natLit _ | .strLit _ | .sort => term
  | .app _ _ | .lam _ _ _ | .pi _ _ _ | .letE _ _ _ _ | .proj _ _ _ =>
    (abstractAtWalk id depth term (Squash.mk (Memo.Table.empty (abstractAt id)))).1.1

@[csimp] theorem abstractAt_eq_shared : @abstractAt = @abstractAtShared := by
  funext id depth term
  cases term with
  | ref reference => cases reference <;> rfl
  | bvar | natLit | strLit | sort => rfl
  | _ => exact (abstractAtWalk id depth _
      (Squash.mk (Memo.Table.empty (abstractAt id)))).1.2.symm

/-- The exact binder operation, with immutable results cached for this traversal. -/
def instantiateAtWalk (value : Term) (depth : Nat) :
    (term : Term) → Squash (Memo.Table (instantiateAt value)) → Memo.Result (instantiateAt value) depth term
  | term, table => Memo.compute (instantiateAt value) depth term table fun seen =>
    match term with
    | .app f a =>
      let wf := instantiateAtWalk value depth f seen
      let wa := instantiateAtWalk value depth a wf.2
      (⟨.app wf.1.1 wa.1.1, by simp only [instantiateAt, wf.1.2, wa.1.2]⟩, wa.2)
    | .lam n type body =>
      let wt := instantiateAtWalk value depth type seen
      let wb := instantiateAtWalk value (depth + 1) body wt.2
      (⟨.lam n wt.1.1 wb.1.1, by simp only [instantiateAt, wt.1.2, wb.1.2]⟩, wb.2)
    | .pi n type body =>
      let wt := instantiateAtWalk value depth type seen
      let wb := instantiateAtWalk value (depth + 1) body wt.2
      (⟨.pi n wt.1.1 wb.1.1, by simp only [instantiateAt, wt.1.2, wb.1.2]⟩, wb.2)
    | .letE n type val body =>
      let wt := instantiateAtWalk value depth type seen
      let wv := instantiateAtWalk value depth val wt.2
      let wb := instantiateAtWalk value (depth + 1) body wv.2
      (⟨.letE n wt.1.1 wv.1.1 wb.1.1,
        by simp only [instantiateAt, wt.1.2, wv.1.2, wb.1.2]⟩, wb.2)
    | .proj n index body =>
      let wb := instantiateAtWalk value depth body seen
      (⟨.proj n index wb.1.1, by simp only [instantiateAt, wb.1.2]⟩, wb.2)
    | .ref reference => (⟨instantiateAt value depth (.ref reference), rfl⟩, seen)
    | .bvar index => (⟨instantiateAt value depth (.bvar index), rfl⟩, seen)
    | .natLit n => (⟨instantiateAt value depth (.natLit n), rfl⟩, seen)
    | .strLit text => (⟨instantiateAt value depth (.strLit text), rfl⟩, seen)
    | .sort => (⟨instantiateAt value depth (.sort), rfl⟩, seen)

/-- Atomic inputs need no traversal state; compound inputs retain the checked cache. -/
def instantiateAtShared (value : Term) (depth : Nat) (term : Term) : Term :=
  match term with
  | .bvar index =>
    if index = depth then value else if depth < index then .bvar (index - 1) else term
  | .ref _ | .natLit _ | .strLit _ | .sort => term
  | .app _ _ | .lam _ _ _ | .pi _ _ _ | .letE _ _ _ _ | .proj _ _ _ =>
    (instantiateAtWalk value depth term (Squash.mk (Memo.Table.empty (instantiateAt value)))).1.1

@[csimp] theorem instantiateAt_eq_shared : @instantiateAt = @instantiateAtShared := by
  funext value depth term
  cases term with
  | ref | bvar | natLit | strLit | sort => rfl
  | _ => exact (instantiateAtWalk value depth _
      (Squash.mk (Memo.Table.empty (instantiateAt value)))).1.2.symm

/-- Public wrappers must also dispatch through the cache: their original code was compiled
before these replacement theorems were available. -/
def abstractShared (term : Term) (id : Nat) : Term := abstractAtShared id 0 term

@[csimp] theorem abstract_eq_shared : @abstract = @abstractShared := by
  funext term id
  exact congrFun (congrFun (congrFun abstractAt_eq_shared id) 0) term

def instantiateShared (term value : Term) : Term := instantiateAtShared value 0 term

@[csimp] theorem instantiate_eq_shared : @instantiate = @instantiateShared := by
  funext term value
  exact congrFun (congrFun (congrFun instantiateAt_eq_shared value) 0) term

def instantiateAllShared (term : Term) (values : List Term) : Term :=
  values.foldr (fun value term => instantiateShared term value) term

@[csimp] theorem instantiateAll_eq_shared : @instantiateAll = @instantiateAllShared := by
  funext term values
  simp only [instantiateAll, instantiateAllShared, instantiate_eq_shared]

end ArtaSemantics.Term
