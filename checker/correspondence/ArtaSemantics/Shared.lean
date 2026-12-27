import ArtaSemantics.Model
import Std.Data.HashMap

/-!
# Terms with shared subterms

An erased proof term is a graph: its subterms are shared, and as a tree it can be exponentially
larger. One leaf of F049's paper-faithful transcription is 87 million nodes as a tree and 10,711
objects once hash-consed. The model's functions are defined by
structural recursion, which walks the tree, and the checker runs them compiled: so each one the checker applies to a leaf needs an implementation that
walks the graph, each shared subterm once.

These implementations are needed, and this module gives them, each beside its reference definition and proved
equal to it:
- **equality**, `==` and `DecidableEq`, derived structurally: two pointers to one object are
  equal at once, and a pair of objects found equal is not compared again (`Term.compare`);
- **`Term.refs`**, a list of every occurrence: on the graph, the references each once
  (`Term.refsDistinct`), each shared subterm visited once (`Term.walk`);
- **`uses`**, which searches the list `refs` builds and its closure through the auxiliary lemmas:
  the same search over the distinct references (`usesShared`);
- **authenticated dependency pruning**, retaining argument positions while removing only
  generalized arguments ignored by every genuine minor (`citationPruneShared`).

The checker's own definitions are unchanged, and so are its proofs. `@[csimp]` replaces each
reference definition by its implementation in every definition compiled after this module, by a
theorem proved here, so the checker's compiled code computes what its proofs are about.

**What is trusted.** Nothing of this module's: it has no `unsafe` definition and no
`implemented_by`. Sharing is invisible to the logic, so no safe function can find it by itself:
a safe interning pass that walks a term as a tree takes 2.2 s on the 87M-node leaf. The pointers
are read through Lean's own two interfaces for that, in `Init`, which keep the logic sound:
- `withPtrEq a b k h` is `k ()`, and may return `true` at once when `a` and `b` are one object,
  given a proof `h` that `k ()` is `true` when `a = b`;
- `withPtrAddr a k h` is `k 0`, and may pass `a`'s address instead, given a proof `h` that `k`'s
  result does not depend on its argument.

Both the equality and the walk key a table by addresses, read with `withPtrAddr`: the pairs of
objects found equal, and the objects visited. Their results do not depend on the table, because
each result is determined by its specification (`Cmp` and `Walked` are subsingletons), and the
table is a hint, held as a `Squash`, whose every entry is checked, by `withPtrEq`, to be the very
object it is used for. A hint that misses only costs time. So what this module adds to Lean's
trusted base is nothing: `withPtrEq` and `withPtrAddr` are Lean's, beside `ptrAddrUnsafe`, which
they are implemented with.

**Cost.** The equality is linear in the pairs of objects it compares, so two copies of one graph
built apart are compared at the cost of one; terms hash-consed together, as a certificate is, are
one object when equal and compared at once. The walk is linear in the objects of its term.

The kernel never sees the fast paths: `decide` reduces the reference definitions.
-/

namespace ArtaSemantics

deriving instance DecidableEq for Ref
deriving instance DecidableEq for Term

instance : Hashable Ref where
  hash
    | .const n => mixHash 11 (hash n)
    | .fvar i => mixHash 13 (hash i)

namespace Term

/-! ## Equality

`compare a b` is `a == b`. Two pointers to one object are equal at once, and a pair of objects
found equal is kept in a table keyed by their addresses, so that two graphs alike but for their
sharing are compared each pair of their objects once. The table is a hint (`Squash`), each entry
checked before it is used, and the result is determined (`Cmp`), so the addresses decide only how
long it takes. -/

/-- `a == b`, at once when `a` and `b` are one object (`withPtrEq`), by the derived equality
otherwise. -/
def same (a b : Term) : Bool := withPtrEq a b (fun _ => a == b) (fun h => by simp [h])

theorem same_eq (a b : Term) : same a b = (a == b) := rfl

/-! ## Pure memoization

The common proof-bearing cache lives before the graph traversals so they can share it without
an import cycle. `Memo.lean` adds the binder operations. Every result is immutable, scoped to
one traversal, and checked against the same structural specification. -/

namespace Memo

structure Entry (α : Type) where
  depth : Nat
  term : Term
  value : α

variable {α : Type} (f : Nat → Term → α)

/-- The machine word in the key is only a hint. The entry retains its exact depth. -/
def Table : Type :=
  { entries : Std.HashMap (USize × USize) (Entry α) //
    ∀ (key : USize × USize) (entry : Entry α),
      entries[key]? = some entry → entry.value = f entry.depth entry.term }

def Table.empty : Table f := ⟨∅, by simp⟩

def Table.insert (table : Table f) (address : USize) (depth : Nat) (term : Term)
    (value : α) (correct : value = f depth term) : Table f :=
  ⟨table.1.insert (address, USize.ofNat depth) ⟨depth, term, value⟩,
    fun key entry found => by
      rw [Std.HashMap.getElem?_insert] at found
      split at found
      · cases found; exact correct
      · exact table.2 key entry found⟩

def Table.find (table : Table f) (address : USize) (depth : Nat) (term : Term) :
    Option { value : α // value = f depth term } :=
  match lookup : table.1[(address, USize.ofNat depth)]? with
  | some entry =>
    if depthEqual : entry.depth = depth then
      if equal : Term.same entry.term term then
        have sameTerm : entry.term = term := by simpa [Term.same_eq] using equal
        have correct : entry.value = f depth term := by
          simpa [depthEqual, sameTerm] using
            table.2 (address, USize.ofNat depth) entry lookup
        some ⟨entry.value, correct⟩
      else none
    else none
  | none => none

def Result (depth : Nat) (term : Term) : Type :=
  { value : α // value = f depth term } × Squash (Table f)

instance (depth : Nat) (term : Term) : Subsingleton (Result f depth term) :=
  ⟨fun ⟨a, s⟩ ⟨b, t⟩ => by
    have equal : a = b := Subtype.ext (a.2.trans b.2.symm)
    subst equal
    exact congrArg _ (Subsingleton.elim s t)⟩

def record {depth : Nat} {term : Term} (address : USize) (value : α)
    (correct : value = f depth term) (table : Squash (Table f)) : Result f depth term :=
  (⟨value, correct⟩, table.lift fun entries =>
    Squash.mk (entries.insert f address depth term value correct))

/-- A cached result or the same pure computation, independent of pointer hints. -/
def compute (depth : Nat) (term : Term) (table : Squash (Table f))
    (fresh : Squash (Table f) → Result f depth term) : Result f depth term :=
  withPtrAddr term (fun address => table.lift fun entries =>
    match entries.find f address depth term with
    | some value => (value, Squash.mk entries)
    | none =>
      let result := fresh (Squash.mk entries)
      record f address result.1.1 result.1.2 result.2)
    (fun _ _ => Subsingleton.elim _ _)

end Memo

/-- The pairs of objects the comparison has found equal, keyed by their addresses. -/
def EqTable : Type :=
  {m : Std.HashMap (USize × USize) (Term × Term) //
    ∀ (k : USize × USize) (p : Term × Term), m[k]? = some p → p.1 = p.2}

/-- The empty table. -/
def EqTable.empty : EqTable := ⟨∅, by simp⟩

/-- The table with `a` and `b`, which are equal, at `k`. -/
def EqTable.insert (t : EqTable) (k : USize × USize) (a b : Term) (h : a = b) : EqTable :=
  ⟨t.1.insert k (a, b), fun k' p found => by
    rw [Std.HashMap.getElem?_insert] at found
    split at found
    · cases found; exact h
    · exact t.2 k' p found⟩

/-- Whether the table holds `a` and `b` at `k`, which makes them equal. -/
def EqTable.holds (t : EqTable) (k : USize × USize) (a b : Term) : Option (PLift (a = b)) :=
  match found : t.1[k]? with
  | some p =>
    if h : same p.1 a && same p.2 b then
      have both : same p.1 a = true ∧ same p.2 b = true := by simpa using h
      have ha : p.1 = a := beq_iff_eq.1 ((same_eq _ _) ▸ both.1)
      have hb : p.2 = b := beq_iff_eq.1 ((same_eq _ _) ▸ both.2)
      some ⟨ha ▸ hb ▸ t.2 k p found⟩
    else none
  | none => none

/-- A comparison's result, which is `p`, and its table. -/
def Cmp (p : Bool) : Type := {r : Bool // r = p} × Squash EqTable

instance (p : Bool) : Subsingleton (Cmp p) :=
  ⟨fun ⟨r, s⟩ ⟨q, t⟩ => by
    have : r = q := Subtype.ext (r.2.trans q.2.symm)
    subst this
    exact congrArg _ (Subsingleton.elim s t)⟩

/-- `b`, computed. -/
def Cmp.pure (b : Bool) (seen : Squash EqTable) : Cmp b := (⟨b, rfl⟩, seen)

/-- `p && q`: `q` compared only if `p` holds, from the table `p` left. -/
def Cmp.and {p q : Bool} (c : Cmp p) (k : Squash EqTable → Cmp q) : Cmp (p && q) :=
  if h : c.1.1 then
    let d := k c.2
    (⟨d.1.1, by rw [d.1.2, ← c.1.2, h, Bool.true_and]⟩, d.2)
  else (⟨false, by rw [← c.1.2]; simp [h]⟩, c.2)

/-- A result for `p`, as one for `q`, which is `p`. -/
def Cmp.cast {p q : Bool} (h : p = q) (c : Cmp p) : Cmp q := h ▸ c

/-- The result for `a == b`, with `a` and `b` at `k` in the table if they are equal. -/
def Cmp.record {a b : Term} (k : USize × USize) (c : Cmp (a == b)) : Cmp (a == b) :=
  if h : c.1.1 then
    (c.1, c.2.lift fun t => Squash.mk (t.insert k a b (by simpa [c.1.2] using h)))
  else c

theorem app_beq (f x g y : Term) : (Term.app f x == Term.app g y) = (f == g && x == y) := by
  apply Bool.eq_iff_iff.2; simp

theorem lam_beq (n m : Lean.Name) (t x u y : Term) :
    (Term.lam n t x == Term.lam m u y) = (n == m && (t == u && x == y)) := by
  apply Bool.eq_iff_iff.2; simp

theorem pi_beq (n m : Lean.Name) (t x u y : Term) :
    (Term.pi n t x == Term.pi m u y) = (n == m && (t == u && x == y)) := by
  apply Bool.eq_iff_iff.2; simp

theorem letE_beq (n m : Lean.Name) (t v x u w y : Term) :
    (Term.letE n t v x == Term.letE m u w y) = (n == m && (t == u && (v == w && x == y))) := by
  apply Bool.eq_iff_iff.2; simp

theorem proj_beq (s t : Lean.Name) (i j : Nat) (x y : Term) :
    (Term.proj s i x == Term.proj t j y) = ((s == t && i == j) && x == y) := by
  apply Bool.eq_iff_iff.2; simp [and_assoc]

/-- `a == b`, by the table `seen` and the addresses of `a` and `b`. -/
def compare : (a b : Term) → Squash EqTable → Cmp (a == b)
  | a, b, seen =>
    withPtrAddr a (fun ua => withPtrAddr b (fun ub => seen.lift fun table =>
      if ua == ub then (⟨same a b, same_eq a b⟩, Squash.mk table)
      else match table.holds (ua, ub) a b with
      | some ⟨h⟩ => (⟨true, by simp [h]⟩, Squash.mk table)
      | none =>
        match a, b with
        | .app f x, .app g y =>
          Cmp.record (ua, ub) <| .cast (app_beq f x g y).symm <|
            (compare f g (Squash.mk table)).and fun s => compare x y s
        | .lam n t x, .lam m u y =>
          Cmp.record (ua, ub) <| .cast (lam_beq n m t x u y).symm <|
            (Cmp.pure (n == m) (Squash.mk table)).and fun s =>
              (compare t u s).and fun s => compare x y s
        | .pi n t x, .pi m u y =>
          Cmp.record (ua, ub) <| .cast (pi_beq n m t x u y).symm <|
            (Cmp.pure (n == m) (Squash.mk table)).and fun s =>
              (compare t u s).and fun s => compare x y s
        | .letE n t v x, .letE m u w y =>
          Cmp.record (ua, ub) <| .cast (letE_beq n m t v x u w y).symm <|
            (Cmp.pure (n == m) (Squash.mk table)).and fun s =>
              (compare t u s).and fun s => (compare v w s).and fun s => compare x y s
        | .proj s i x, .proj t j y =>
          Cmp.record (ua, ub) <| .cast (proj_beq s t i j x y).symm <|
            (Cmp.pure (s == t && i == j) (Squash.mk table)).and fun seen => compare x y seen
        | a, b => Cmp.pure (a == b) (Squash.mk table))
      (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)

/-- `a == b`, each pair of objects compared once (`compare`). -/
def beqShared (a b : Term) : Bool := (compare a b (Squash.mk EqTable.empty)).1.1

theorem beqShared_eq (a b : Term) : beqShared a b = (a == b) :=
  (compare a b (Squash.mk EqTable.empty)).1.2

/-- The derived `BEq`, through `beqShared`. -/
@[instance_reducible] def instBEqShared : BEq Term := ⟨beqShared⟩

/-- Compiled code compares terms with `beqShared`. -/
@[csimp] theorem instBEqTerm_eq_shared : @instBEqTerm = @instBEqShared := by
  show (⟨fun a b => a == b⟩ : BEq Term) = ⟨beqShared⟩
  congr; funext a b; exact (beqShared_eq a b).symm

/-- The derived `DecidableEq`, through `beqShared`. -/
def decEqShared (a b : Term) : Decidable (a = b) :=
  decidable_of_iff (beqShared a b = true) (by simp [beqShared_eq])

/-- Compiled code decides equality of terms with `beqShared`. -/
@[csimp] theorem instDecidableEqTerm_eq_shared : @instDecidableEqTerm = @decEqShared := by
  funext a b
  exact Subsingleton.elim _ _

/-- Whether `e` is an equation of a term with itself, `@Eq α a a`, its sides compared each pair
of objects once (`beqShared`): what a computation's branch knows of an equality it tests that
Lean's functional cases principle has substituted away (`PremisesKnown.unified`). -/
def isReflexiveEq : Term → Bool
  | .app (.app (.app (.ref (.const `Eq)) _) a) b => beqShared a b
  | _ => false

/-! ## Loose bound variables -/

/-- The bound variables `e` mentions, counting only the bindings it uses (`mentions`), as a
mask: bit `i` is set when `e` mentions `i`. -/
def looseMask : Term → Nat
  | .bvar j => 2 ^ j
  | .app f a => looseMask f ||| looseMask a
  | .lam _ t b | .pi _ t b => looseMask t ||| (looseMask b >>> 1)
  | .letE _ t v b =>
    if (looseMask b).testBit 0 then looseMask t ||| looseMask v ||| (looseMask b >>> 1)
    else looseMask b >>> 1
  | .proj _ _ e => looseMask e
  | .ref _ | .natLit _ | .strLit _ | .sort => 0

theorem testBit_looseMask : ∀ (e : Term) (i : Nat), (looseMask e).testBit i = e.mentions i
  | .bvar j, i => by
    simp only [looseMask, mentions, Nat.testBit_two_pow]
    by_cases h : j = i <;> simp [h]
  | .app f a, i => by
    simp only [looseMask, mentions, Nat.testBit_or, testBit_looseMask f, testBit_looseMask a]
  | .lam _ t b, i => by
    simp only [looseMask, mentions, Nat.testBit_or, Nat.testBit_shiftRight, testBit_looseMask t,
      testBit_looseMask b, Nat.add_comm 1 i]
  | .pi _ t b, i => by
    simp only [looseMask, mentions, Nat.testBit_or, Nat.testBit_shiftRight, testBit_looseMask t,
      testBit_looseMask b, Nat.add_comm 1 i]
  | .letE _ t v b, i => by
    simp only [looseMask, mentions, testBit_looseMask b 0]
    split <;> simp only [Nat.testBit_or, Nat.testBit_shiftRight, testBit_looseMask t,
      testBit_looseMask v, testBit_looseMask b, Nat.add_comm 1 i]
  | .proj _ _ e, i => by simp only [looseMask, mentions, testBit_looseMask e]
  | .ref _, i | .natLit _, i | .strLit _, i | .sort, i => by simp [looseMask, mentions]

/-! ## The references a term makes, each once -/

/-- `acc` with `r` added in front, unless it is there. -/
def insertRef (acc : List Ref) (r : Ref) : List Ref := if r ∈ acc then acc else r :: acc

/-- The references of `e` added to `acc`, each unless it is there, in the order the walk meets
them: a `let`'s body first, then its type and value if the body uses its variable. -/
def refsInto (acc : List Ref) : Term → List Ref
  | .ref r => insertRef acc r
  | .letE _ t v b =>
    if b.mentions 0 then refsInto (refsInto (refsInto acc b) t) v else refsInto acc b
  | .app f a => refsInto (refsInto acc f) a
  | .lam _ t b | .pi _ t b => refsInto (refsInto acc t) b
  | .proj _ _ e => refsInto acc e
  | .bvar _ | .natLit _ | .strLit _ | .sort => acc

/-- The references `e` makes, each once: `e.refs` without its repetitions. -/
def refsDistinct (e : Term) : List Ref := (refsInto [] e).reverse

theorem mem_insertRef {acc : List Ref} {r x : Ref} : x ∈ insertRef acc r ↔ x ∈ acc ∨ x = r := by
  unfold insertRef
  split
  · constructor
    · exact Or.inl
    · rintro (h | rfl) <;> assumption
  · simp [or_comm]

theorem mem_refsInto : ∀ (e : Term) (acc : List Ref) (x : Ref),
    x ∈ refsInto acc e ↔ x ∈ acc ∨ x ∈ e.refs
  | .ref r, acc, x => by simp [refsInto, refs, mem_insertRef]
  | .letE _ t v b, acc, x => by
    simp only [refsInto, refs]
    split
    · simp only [mem_refsInto v, mem_refsInto t, mem_refsInto b, List.mem_append]
      constructor
      · rintro (((h | h) | h) | h) <;> simp [h]
      · rintro (h | (h | h) | h) <;> simp [h]
    · simp only [mem_refsInto b]
  | .app f a, acc, x => by
    simp only [refsInto, refs, mem_refsInto a, mem_refsInto f, List.mem_append, or_assoc]
  | .lam _ t b, acc, x | .pi _ t b, acc, x => by
    simp only [refsInto, refs, mem_refsInto b, mem_refsInto t, List.mem_append, or_assoc]
  | .proj _ _ e, acc, x => by simp only [refsInto, refs, mem_refsInto e]
  | .bvar _, acc, x | .natLit _, acc, x | .strLit _, acc, x | .sort, acc, x => by
    simp [refsInto, refs]

/-- Adding references that are there already adds nothing. -/
theorem refsInto_of_subset : ∀ (e : Term) (acc : List Ref), (∀ x ∈ e.refs, x ∈ acc) →
    refsInto acc e = acc
  | .ref r, acc, h => by simp [refsInto, insertRef, h r (by simp [refs])]
  | .letE _ t v b, acc, h => by
    simp only [refs] at h
    simp only [refsInto]
    split
    · next hm =>
      simp only [hm, ite_true, List.mem_append] at h
      rw [refsInto_of_subset b acc (fun x m => h x (Or.inr m)),
        refsInto_of_subset t acc (fun x m => h x (Or.inl (Or.inl m))),
        refsInto_of_subset v acc (fun x m => h x (Or.inl (Or.inr m)))]
    · next hm =>
      simp only [hm] at h
      exact refsInto_of_subset b acc (fun x m => h x (by simpa using m))
  | .app f a, acc, h => by
    simp only [refs, List.mem_append] at h
    simp only [refsInto, refsInto_of_subset f acc (fun x m => h x (Or.inl m)),
      refsInto_of_subset a acc (fun x m => h x (Or.inr m))]
  | .lam _ t b, acc, h | .pi _ t b, acc, h => by
    simp only [refs, List.mem_append] at h
    simp only [refsInto, refsInto_of_subset t acc (fun x m => h x (Or.inl m)),
      refsInto_of_subset b acc (fun x m => h x (Or.inr m))]
  | .proj _ _ e, acc, h => by simp only [refs] at h; simp only [refsInto, refsInto_of_subset e acc h]
  | .bvar _, _, _ | .natLit _, _, _ | .strLit _, _, _ | .sort, _, _ => rfl

theorem mem_refsDistinct {e : Term} {r : Ref} : r ∈ e.refsDistinct ↔ r ∈ e.refs := by
  simp [refsDistinct, mem_refsInto]

/-! ## The walk

`walk e acc seen` adds the references of `e` to `acc`, as `refsInto` does, and computes
`looseMask e`, visiting each object of `e` once. The objects it has visited are in a table keyed
by their addresses, each with its mask; every reference of a visited object is in `acc` already.
An object found in the table, and equal to the one there (`beqShared`, at once for one object),
is not visited again. -/

/-- An object the walk has visited, and its mask. -/
structure Seen where
  term : Term
  mask : Nat
  mask_eq : mask = looseMask term

/-- The walk's table, keyed by address: each object in it has its references in `acc`. -/
def Table (acc : List Ref) : Type :=
  {m : Std.HashMap USize Seen // ∀ (k : USize) (s : Seen), m[k]? = some s → ∀ x ∈ s.term.refs, x ∈ acc}

/-- The empty table. -/
def Table.empty : Table [] := ⟨∅, by simp⟩

/-- A table for `acc` is one for any list that has what `acc` has. -/
def Table.mono {acc acc' : List Ref} (h : ∀ x ∈ acc, x ∈ acc') (t : Table acc) : Table acc' :=
  ⟨t.1, fun k s found x m => h x (t.2 k s found x m)⟩

/-- The table with `s` at `u`. -/
def Table.insert {acc : List Ref} (t : Table acc) (u : USize) (s : Seen)
    (h : ∀ x ∈ s.term.refs, x ∈ acc) : Table acc :=
  ⟨t.1.insert u s, fun k s' found => by
    rw [Std.HashMap.getElem?_insert] at found
    split at found
    · cases found; exact h
    · exact t.2 k s' found⟩

/-- What the walk of `e` from `acc` returns: `looseMask e`, `refsInto acc e`, and its table, as a
hint. Both values are determined, and a `Squash` has one element, so it has one element: whatever
the table, and whatever the addresses, the walk's result is the same. -/
def Walked (e : Term) (acc : List Ref) : Type :=
  Σ' (p : {p : Nat × List Ref // p.1 = looseMask e ∧ p.2 = refsInto acc e}), Squash (Table p.1.2)

instance (e : Term) (acc : List Ref) : Subsingleton (Walked e acc) :=
  ⟨fun ⟨p, s⟩ ⟨q, t⟩ => by
    have : p = q := Subtype.ext (Prod.ext (p.2.1.trans q.2.1.symm) (p.2.2.trans q.2.2.symm))
    subst this
    exact congrArg _ (Subsingleton.elim s t)⟩

/-- The walk's result for a visited object: its mask `m` and `acc'`, and the table with it. -/
def Walked.record {e : Term} {acc : List Ref} (u : USize) (m : Nat) (acc' : List Ref)
    (hm : m = looseMask e) (ha : acc' = refsInto acc e) (seen : Squash (Table acc')) :
    Walked e acc :=
  ⟨⟨(m, acc'), hm, ha⟩, seen.lift fun t => Squash.mk (t.insert u ⟨e, m, hm⟩ fun x mem => by
    rw [ha, mem_refsInto]; exact Or.inr mem)⟩

/-- The table, found to hold `e` at `u`: its mask, and that its references are in `acc`. -/
def Table.find {acc : List Ref} (t : Table acc) (u : USize) (e : Term) :
    Option {m : Nat // m = looseMask e ∧ ∀ x ∈ e.refs, x ∈ acc} :=
  match found : t.1[u]? with
  | some s =>
    if h : same s.term e then
      have same : s.term = e := by simpa [same_eq] using h
      some ⟨s.mask, same ▸ s.mask_eq, same ▸ t.2 u s found⟩
    else none
  | none => none

/-- `looseMask e` and `refsInto acc e`, each object of `e` visited once (`Walked`). -/
def walk : (e : Term) → (acc : List Ref) → Squash (Table acc) → Walked e acc
  | e, acc, seen =>
    withPtrAddr e (fun u => seen.lift fun table =>
      match table.find u e with
      | some ⟨m, hm, inAcc⟩ =>
        ⟨⟨(m, acc), hm, (refsInto_of_subset e acc inAcc).symm⟩, Squash.mk table⟩
      | none =>
        match e with
        | .ref r =>
          ⟨⟨(0, insertRef acc r), rfl, rfl⟩,
            Squash.mk (table.mono fun x m => by simp [mem_insertRef, m])⟩
        | .bvar j => ⟨⟨(2 ^ j, acc), rfl, rfl⟩, Squash.mk table⟩
        | .natLit _ => ⟨⟨(0, acc), rfl, rfl⟩, Squash.mk table⟩
        | .strLit _ => ⟨⟨(0, acc), rfl, rfl⟩, Squash.mk table⟩
        | .sort => ⟨⟨(0, acc), rfl, rfl⟩, Squash.mk table⟩
        | .app f a =>
          let wf := walk f acc (Squash.mk table)
          let wa := walk a wf.1.1.2 wf.2
          .record u (wf.1.1.1 ||| wa.1.1.1) wa.1.1.2
            (by rw [wf.1.2.1, wa.1.2.1]; rfl)
            (by rw [wa.1.2.2, wf.1.2.2]; rfl) wa.2
        | .lam n t b =>
          let wt := walk t acc (Squash.mk table)
          let wb := walk b wt.1.1.2 wt.2
          .record u (wt.1.1.1 ||| (wb.1.1.1 >>> 1)) wb.1.1.2
            (by rw [wt.1.2.1, wb.1.2.1]; rfl)
            (by rw [wb.1.2.2, wt.1.2.2]; rfl) wb.2
        | .pi n t b =>
          let wt := walk t acc (Squash.mk table)
          let wb := walk b wt.1.1.2 wt.2
          .record u (wt.1.1.1 ||| (wb.1.1.1 >>> 1)) wb.1.1.2
            (by rw [wt.1.2.1, wb.1.2.1]; rfl)
            (by rw [wb.1.2.2, wt.1.2.2]; rfl) wb.2
        | .letE n t v b =>
          let wb := walk b acc (Squash.mk table)
          if used : wb.1.1.1.testBit 0 then
            let wt := walk t wb.1.1.2 wb.2
            let wv := walk v wt.1.1.2 wt.2
            .record u (wt.1.1.1 ||| wv.1.1.1 ||| (wb.1.1.1 >>> 1)) wv.1.1.2
              (by
                have used' : (looseMask b).testBit 0 = true := wb.1.2.1 ▸ used
                rw [wt.1.2.1, wv.1.2.1, wb.1.2.1]; simp [looseMask, used'])
              (by
                have used' : b.mentions 0 = true := by
                  rw [← testBit_looseMask]; exact wb.1.2.1 ▸ used
                rw [wv.1.2.2, wt.1.2.2, wb.1.2.2]; simp [refsInto, used'])
              wv.2
          else
            .record u (wb.1.1.1 >>> 1) wb.1.1.2
              (by
                have unused : (looseMask b).testBit 0 = false := by
                  simpa [wb.1.2.1] using used
                rw [wb.1.2.1]; simp [looseMask, unused])
              (by
                have unused : b.mentions 0 = false := by
                  rw [← testBit_looseMask]; simpa [wb.1.2.1] using used
                rw [wb.1.2.2]; simp [refsInto, unused])
              wb.2
        | .proj s i x =>
          let wx := walk x acc (Squash.mk table)
          .record u wx.1.1.1 wx.1.1.2 (by rw [wx.1.2.1]; rfl) (by rw [wx.1.2.2]; rfl) wx.2)
      (fun _ _ => Subsingleton.elim _ _)

/-- `refsDistinct`, by the walk. -/
def refsDistinctWalk (e : Term) : List Ref := (walk e [] (Squash.mk Table.empty)).1.1.2.reverse

/-- Compiled code computes `refsDistinct` by the walk. -/
@[csimp] theorem refsDistinct_eq_walk : @refsDistinct = @refsDistinctWalk := by
  funext e
  simp only [refsDistinctWalk, (walk e [] (Squash.mk Table.empty)).1.2.2, refsDistinct]

/-- Whether `e` refers to `r`, anywhere in the bindings it uses (`refs`). -/
@[reducible] def refersTo (e : Term) (r : Ref) : Bool := e.refs.contains r

/-- `refersTo`, over the references of `e` each once. -/
def refersToShared (e : Term) (r : Ref) : Bool := e.refsDistinct.contains r

/-- Compiled code asks whether a term refers to `r` without listing every occurrence. -/
@[csimp] theorem refersTo_eq_shared : @refersTo = @refersToShared := by
  funext e r
  apply Bool.eq_iff_iff.2
  simp only [refersTo, refersToShared, List.contains_iff_mem, mem_refsDistinct]

/-- Query the same dependency mask computed once per shared subterm by the existing walk. -/
def mentionsShared (index : Nat) (term : Term) : Bool :=
  (walk term [] (Squash.mk Table.empty)).1.1.1.testBit index

@[csimp] theorem mentions_eq_shared : @mentions = @mentionsShared := by
  funext index term
  simp only [mentionsShared, (walk term [] (Squash.mk Table.empty)).1.2.1,
    testBit_looseMask]

/-! ## Exact value occurrences

The target is fixed for one traversal. The table memoizes the pure whole-value query for each
shared proof subterm; every hit checks the stored term and carries its specification. -/

def ValueTable (value : Term) : Type :=
  {m : Std.HashMap USize (Term × Bool) //
    ∀ (k : USize) (p : Term × Bool), m[k]? = some p → p.2 = p.1.containsValue value}

def ValueTable.empty (value : Term) : ValueTable value := ⟨∅, by simp⟩

def ValueTable.insert {value : Term} (table : ValueTable value) (key : USize) (proof : Term)
    (found : Bool) (correct : found = proof.containsValue value) : ValueTable value :=
  ⟨table.1.insert key (proof, found), fun key' p lookup => by
    rw [Std.HashMap.getElem?_insert] at lookup
    split at lookup
    · cases lookup; exact correct
    · exact table.2 key' p lookup⟩

def ValueTable.find {value : Term} (table : ValueTable value) (key : USize) (proof : Term) :
    Option {found : Bool // found = proof.containsValue value} :=
  match lookup : table.1[key]? with
  | some (other, found) =>
    if sameProof : same other proof then
      have equal : other = proof := by simpa [same_eq] using sameProof
      some ⟨found, equal ▸ table.2 key (other, found) lookup⟩
    else none
  | none => none

def Valued (proof value : Term) : Type :=
  {found : Bool // found = proof.containsValue value} × Squash (ValueTable value)

instance (proof value : Term) : Subsingleton (Valued proof value) :=
  ⟨fun ⟨a, s⟩ ⟨b, t⟩ => by
    have equal : a = b := Subtype.ext (a.2.trans b.2.symm)
    subst equal
    exact congrArg _ (Subsingleton.elim s t)⟩

def Valued.record {proof value : Term} (key : USize) (found : Bool)
    (correct : found = proof.containsValue value) (table : Squash (ValueTable value)) :
    Valued proof value :=
  (⟨found, correct⟩, table.lift fun t => Squash.mk (t.insert key proof found correct))

/-- Exact occurrence, with one recursive visit per shared object and target. The existing
verified walk supplies a let's used-binder bit without walking its body as a tree. -/
def containsValueWalk (value : Term) : (proof : Term) → Squash (ValueTable value) → Valued proof value
  | proof, table => withPtrAddr proof (fun key => table.lift fun table =>
      match table.find key proof with
      | some result => (result, Squash.mk table)
      | none =>
        match proof with
        | e@(.app f a) =>
          let self := beqShared e value
          let wf := containsValueWalk value f (Squash.mk table)
          let wa := containsValueWalk value a wf.2
          .record key (self || wf.1.1 || wa.1.1)
            (by subst e; simp only [self, beqShared_eq, wf.1.2, wa.1.2, containsValue]) wa.2
        | e@(.lam _ type body) | e@(.pi _ type body) =>
          let self := beqShared e value
          let wt := containsValueWalk value type (Squash.mk table)
          let wb := containsValueWalk value body wt.2
          .record key (self || wt.1.1 || wb.1.1)
            (by subst e; simp only [self, beqShared_eq, wt.1.2, wb.1.2, containsValue]) wb.2
        | e@(.letE _ type val body) =>
          let self := beqShared e value
          let wb := containsValueWalk value body (Squash.mk table)
          let mask := walk body [] (Squash.mk Table.empty)
          if used : mask.1.1.1.testBit 0 then
            let wt := containsValueWalk value type wb.2
            let wv := containsValueWalk value val wt.2
            .record key (self || (wt.1.1 || wv.1.1 || wb.1.1))
              (by
                subst e
                have yes : body.mentions 0 = true := by
                  rw [← testBit_looseMask, ← mask.1.2.1]; exact used
                simp only [self, beqShared_eq, wt.1.2, wv.1.2, wb.1.2, containsValue, yes, ite_true]) wv.2
          else
            .record key (self || wb.1.1)
              (by
                subst e
                have no : body.mentions 0 = false := by
                  rw [← testBit_looseMask, ← mask.1.2.1]; simpa using used
                simp only [self, beqShared_eq, wb.1.2, containsValue, no, Bool.false_eq_true, ite_false]) wb.2
        | e@(.proj _ _ body) =>
          let self := beqShared e value
          let wb := containsValueWalk value body (Squash.mk table)
          .record key (self || wb.1.1)
            (by subst e; simp only [self, beqShared_eq, wb.1.2, containsValue]) wb.2
        | e@(.ref _) | e@(.bvar _) | e@(.natLit _) | e@(.strLit _) | e@.sort =>
          .record key (beqShared e value) (by subst e; simp only [beqShared_eq, containsValue]) (Squash.mk table))
      (fun _ _ => Subsingleton.elim _ _)

def containsValueShared (proof value : Term) : Bool :=
  (containsValueWalk value proof (Squash.mk (ValueTable.empty value))).1.1

/-- The memoized traversal computes the exact occurrence predicate, without adding trust. -/
@[csimp] theorem containsValue_eq_shared : @containsValue = @containsValueShared := by
  funext proof value
  exact (containsValueWalk value proof (Squash.mk (ValueTable.empty value))).1.2.symm

/-- The immutable structural `citationSize` result, once per shared subterm. -/
def citationSizeWalk : (term : Term) → Squash (Memo.Table (fun _ t => citationSize t)) →
    Memo.Result (fun _ t => citationSize t) 0 term
  | term, table => Memo.compute (fun _ t => citationSize t) 0 term table fun seen =>
    match term with
    | .app f a =>
      let wf := citationSizeWalk f seen
      let wa := citationSizeWalk a wf.2
      (⟨1 + wf.1.1 + wa.1.1, by simp only [citationSize, wf.1.2, wa.1.2]⟩, wa.2)
    | .lam _ type body | .pi _ type body =>
      let wt := citationSizeWalk type seen
      let wb := citationSizeWalk body wt.2
      (⟨1 + wt.1.1 + wb.1.1, by simp only [citationSize, wt.1.2, wb.1.2]⟩, wb.2)
    | .letE _ type value body =>
      let wt := citationSizeWalk type seen
      let wv := citationSizeWalk value wt.2
      let wb := citationSizeWalk body wv.2
      (⟨1 + wt.1.1 + wv.1.1 + wb.1.1, by simp only [citationSize, wt.1.2, wv.1.2, wb.1.2]⟩, wb.2)
    | .proj _ _ body =>
      let wb := citationSizeWalk body seen
      (⟨1 + wb.1.1, by simp only [citationSize, wb.1.2]⟩, wb.2)
    | .ref r => (⟨1, rfl⟩, seen)
    | .bvar _ => (⟨1, rfl⟩, seen)
    | .natLit _ => (⟨1, rfl⟩, seen)
    | .strLit _ => (⟨1, rfl⟩, seen)
    | .sort  => (⟨1, rfl⟩, seen)

def citationSizeShared (term : Term) : Nat :=
  (citationSizeWalk term (Squash.mk (Memo.Table.empty _))).1.1

/-- Memoization preserves the structural `citationSize` result. -/
@[csimp] theorem citationSize_eq_shared : @citationSize = @citationSizeShared := by
  funext term
  exact (citationSizeWalk term (Squash.mk (Memo.Table.empty _))).1.2.symm

/-- The immutable structural `citationMaxFVar` result, once per shared subterm. -/
def citationMaxFVarWalk : (term : Term) → Squash (Memo.Table (fun _ t => citationMaxFVar t)) →
    Memo.Result (fun _ t => citationMaxFVar t) 0 term
  | term, table => Memo.compute (fun _ t => citationMaxFVar t) 0 term table fun seen =>
    match term with
    | .app f a =>
      let wf := citationMaxFVarWalk f seen
      let wa := citationMaxFVarWalk a wf.2
      (⟨max wf.1.1 wa.1.1, by simp only [citationMaxFVar, wf.1.2, wa.1.2]⟩, wa.2)
    | .lam _ type body | .pi _ type body =>
      let wt := citationMaxFVarWalk type seen
      let wb := citationMaxFVarWalk body wt.2
      (⟨max wt.1.1 wb.1.1, by simp only [citationMaxFVar, wt.1.2, wb.1.2]⟩, wb.2)
    | .letE _ type value body =>
      let wt := citationMaxFVarWalk type seen
      let wv := citationMaxFVarWalk value wt.2
      let wb := citationMaxFVarWalk body wv.2
      (⟨max wt.1.1 (max wv.1.1 wb.1.1), by simp only [citationMaxFVar, wt.1.2, wv.1.2, wb.1.2]⟩, wb.2)
    | .proj _ _ body =>
      let wb := citationMaxFVarWalk body seen
      (⟨wb.1.1, by simp only [citationMaxFVar, wb.1.2]⟩, wb.2)
    | .ref r => (⟨match r with | .fvar i => i + 1 | .const _ => 0, by cases r <;> rfl⟩, seen)
    | .bvar _ => (⟨0, rfl⟩, seen)
    | .natLit _ => (⟨0, rfl⟩, seen)
    | .strLit _ => (⟨0, rfl⟩, seen)
    | .sort  => (⟨0, rfl⟩, seen)

def citationMaxFVarShared (term : Term) : Nat :=
  (citationMaxFVarWalk term (Squash.mk (Memo.Table.empty _))).1.1

/-- Memoization preserves the structural `citationMaxFVar` result. -/
@[csimp] theorem citationMaxFVar_eq_shared : @citationMaxFVar = @citationMaxFVarShared := by
  funext term
  exact (citationMaxFVarWalk term (Squash.mk (Memo.Table.empty _))).1.2.symm

def liftOpenWalk (amount : Nat) (depth : Nat) :
    (term : Term) → Squash (Memo.Table (liftOpen amount)) → Memo.Result (liftOpen amount) depth term
  | term, table => Memo.compute (liftOpen amount) depth term table fun seen =>
    match term with
    | .app f a =>
      let wf := liftOpenWalk amount depth f seen
      let wa := liftOpenWalk amount depth a wf.2
      (⟨.app wf.1.1 wa.1.1, by simp only [liftOpen, wf.1.2, wa.1.2]⟩, wa.2)
    | .lam n type body =>
      let wt := liftOpenWalk amount depth type seen
      let wb := liftOpenWalk amount (depth + 1) body wt.2
      (⟨.lam n wt.1.1 wb.1.1, by simp only [liftOpen, wt.1.2, wb.1.2]⟩, wb.2)
    | .pi n type body =>
      let wt := liftOpenWalk amount depth type seen
      let wb := liftOpenWalk amount (depth + 1) body wt.2
      (⟨.pi n wt.1.1 wb.1.1, by simp only [liftOpen, wt.1.2, wb.1.2]⟩, wb.2)
    | .letE n type val body =>
      let wt := liftOpenWalk amount depth type seen
      let wv := liftOpenWalk amount depth val wt.2
      let wb := liftOpenWalk amount (depth + 1) body wv.2
      (⟨.letE n wt.1.1 wv.1.1 wb.1.1,
        by simp only [liftOpen, wt.1.2, wv.1.2, wb.1.2]⟩, wb.2)
    | .proj n index body =>
      let wb := liftOpenWalk amount depth body seen
      (⟨.proj n index wb.1.1, by simp only [liftOpen, wb.1.2]⟩, wb.2)
    | .ref reference => (⟨liftOpen amount depth (.ref reference), rfl⟩, seen)
    | .bvar index => (⟨liftOpen amount depth (.bvar index), rfl⟩, seen)
    | .natLit n => (⟨liftOpen amount depth (.natLit n), rfl⟩, seen)
    | .strLit text => (⟨liftOpen amount depth (.strLit text), rfl⟩, seen)
    | .sort => (⟨liftOpen amount depth (.sort), rfl⟩, seen)

def liftOpenShared (amount : Nat) (depth : Nat) (term : Term) : Term :=
  (liftOpenWalk amount depth term (Squash.mk (Memo.Table.empty (liftOpen amount)))).1.1

@[csimp] theorem liftOpen_eq_shared : @liftOpen = @liftOpenShared := by
  funext amount depth term
  exact (liftOpenWalk amount depth term (Squash.mk (Memo.Table.empty (liftOpen amount)))).1.2.symm

/-- Moving a binder preserves shared subterms; the immutable result is cached by term and depth. -/
def moveOpenToFrontWalk (moved : Nat) (depth : Nat) :
    (term : Term) → Squash (Memo.Table (moveOpenToFront moved)) → Memo.Result (moveOpenToFront moved) depth term
  | term, table => Memo.compute (moveOpenToFront moved) depth term table fun seen =>
    match term with
    | .app f a =>
      let wf := moveOpenToFrontWalk moved depth f seen
      let wa := moveOpenToFrontWalk moved depth a wf.2
      (⟨.app wf.1.1 wa.1.1, by simp only [moveOpenToFront, wf.1.2, wa.1.2]⟩, wa.2)
    | .lam n type body =>
      let wt := moveOpenToFrontWalk moved depth type seen
      let wb := moveOpenToFrontWalk moved (depth + 1) body wt.2
      (⟨.lam n wt.1.1 wb.1.1, by simp only [moveOpenToFront, wt.1.2, wb.1.2]⟩, wb.2)
    | .pi n type body =>
      let wt := moveOpenToFrontWalk moved depth type seen
      let wb := moveOpenToFrontWalk moved (depth + 1) body wt.2
      (⟨.pi n wt.1.1 wb.1.1, by simp only [moveOpenToFront, wt.1.2, wb.1.2]⟩, wb.2)
    | .letE n type val body =>
      let wt := moveOpenToFrontWalk moved depth type seen
      let wv := moveOpenToFrontWalk moved depth val wt.2
      let wb := moveOpenToFrontWalk moved (depth + 1) body wv.2
      (⟨.letE n wt.1.1 wv.1.1 wb.1.1,
        by simp only [moveOpenToFront, wt.1.2, wv.1.2, wb.1.2]⟩, wb.2)
    | .proj n index body =>
      let wb := moveOpenToFrontWalk moved depth body seen
      (⟨.proj n index wb.1.1, by simp only [moveOpenToFront, wb.1.2]⟩, wb.2)
    | .ref reference => (⟨moveOpenToFront moved depth (.ref reference), rfl⟩, seen)
    | .bvar index => (⟨moveOpenToFront moved depth (.bvar index), rfl⟩, seen)
    | .natLit n => (⟨moveOpenToFront moved depth (.natLit n), rfl⟩, seen)
    | .strLit text => (⟨moveOpenToFront moved depth (.strLit text), rfl⟩, seen)
    | .sort => (⟨moveOpenToFront moved depth (.sort), rfl⟩, seen)

def moveOpenToFrontShared (moved : Nat) (depth : Nat) (term : Term) : Term :=
  (moveOpenToFrontWalk moved depth term (Squash.mk (Memo.Table.empty (moveOpenToFront moved)))).1.1

@[csimp] theorem moveOpenToFront_eq_shared : @moveOpenToFront = @moveOpenToFrontShared := by
  funext moved depth term
  exact (moveOpenToFrontWalk moved depth term (Squash.mk (Memo.Table.empty (moveOpenToFront moved)))).1.2.symm

def instantiateOpenWalk (value : Term) (depth : Nat) :
    (term : Term) → Squash (Memo.Table (instantiateOpen value)) → Memo.Result (instantiateOpen value) depth term
  | term, table => Memo.compute (instantiateOpen value) depth term table fun seen =>
    match term with
    | .app f a =>
      let wf := instantiateOpenWalk value depth f seen
      let wa := instantiateOpenWalk value depth a wf.2
      (⟨.app wf.1.1 wa.1.1, by simp only [instantiateOpen, wf.1.2, wa.1.2]⟩, wa.2)
    | .lam n type body =>
      let wt := instantiateOpenWalk value depth type seen
      let wb := instantiateOpenWalk value (depth + 1) body wt.2
      (⟨.lam n wt.1.1 wb.1.1, by simp only [instantiateOpen, wt.1.2, wb.1.2]⟩, wb.2)
    | .pi n type body =>
      let wt := instantiateOpenWalk value depth type seen
      let wb := instantiateOpenWalk value (depth + 1) body wt.2
      (⟨.pi n wt.1.1 wb.1.1, by simp only [instantiateOpen, wt.1.2, wb.1.2]⟩, wb.2)
    | .letE n type val body =>
      let wt := instantiateOpenWalk value depth type seen
      let wv := instantiateOpenWalk value depth val wt.2
      let wb := instantiateOpenWalk value (depth + 1) body wv.2
      (⟨.letE n wt.1.1 wv.1.1 wb.1.1,
        by simp only [instantiateOpen, wt.1.2, wv.1.2, wb.1.2]⟩, wb.2)
    | .proj n index body =>
      let wb := instantiateOpenWalk value depth body seen
      (⟨.proj n index wb.1.1, by simp only [instantiateOpen, wb.1.2]⟩, wb.2)
    | .ref reference => (⟨instantiateOpen value depth (.ref reference), rfl⟩, seen)
    | .bvar index => (⟨if index == depth then liftOpen depth 0 value
        else .bvar (if depth < index then index - 1 else index), rfl⟩, seen)
    | .natLit n => (⟨instantiateOpen value depth (.natLit n), rfl⟩, seen)
    | .strLit text => (⟨instantiateOpen value depth (.strLit text), rfl⟩, seen)
    | .sort => (⟨instantiateOpen value depth (.sort), rfl⟩, seen)

def instantiateOpenShared (value : Term) (depth : Nat) (term : Term) : Term :=
  (instantiateOpenWalk value depth term (Squash.mk (Memo.Table.empty (instantiateOpen value)))).1.1

@[csimp] theorem instantiateOpen_eq_shared : @instantiateOpen = @instantiateOpenShared := by
  funext value depth term
  exact (instantiateOpenWalk value depth term (Squash.mk (Memo.Table.empty (instantiateOpen value)))).1.2.symm

/-- Normalization under its explicit fuel, with immutable results cached by term and fuel. -/
def citationNormalWalk : (fuel : Nat) → (term : Term) →
    Squash (Memo.Table citationNormal) → Memo.Result citationNormal fuel term
  | 0, term, table => (⟨none, rfl⟩, table)
  | fuel + 1, term, table => Memo.compute citationNormal (fuel + 1) term table fun seen =>
    match term with
    | .app f a =>
      let wf := citationNormalWalk fuel f seen
      match fn : wf.1.1 with
      | none => (⟨none, by simp [citationNormal, ← wf.1.2, fn]⟩, wf.2)
      | some (.lam _ _ body) =>
        let wb := citationNormalWalk fuel (instantiateOpen a 0 body) wf.2
        (⟨wb.1.1, by simp [citationNormal, ← wf.1.2, fn, wb.1.2]⟩, wb.2)
      | some head@(.app _ _) | some head@(.ref _) | some head@(.bvar _)
      | some head@(.pi _ _ _) | some head@(.letE _ _ _ _) | some head@(.proj _ _ _)
      | some head@(.natLit _) | some head@(.strLit _) | some head@.sort =>
        let wa := citationNormalWalk fuel a wf.2
        let result := do
          let arg ← wa.1.1
          match head with
          | .app (.app (.ref (.const `And.left)) _) _ => some (.proj `And 0 arg)
          | .app (.app (.ref (.const `And.right)) _) _ => some (.proj `And 1 arg)
          | _ => some (.app head arg)
        (⟨result, by
          simp_all [citationNormal, ← wf.1.2, ← wa.1.2, result] <;> rfl
        ⟩, wa.2)
    | .letE _ _ value body =>
      let wb := citationNormalWalk fuel (instantiateOpen value 0 body) seen
      (⟨wb.1.1, by simp only [citationNormal, wb.1.2]⟩, wb.2)
    | .lam n type body =>
      let wt := citationNormalWalk fuel type seen
      let wb := citationNormalWalk fuel body wt.2
      (⟨do return .lam n (← wt.1.1) (← wb.1.1), by
          simp only [citationNormal, wt.1.2, wb.1.2]⟩, wb.2)
    | .pi n type body =>
      let wt := citationNormalWalk fuel type seen
      let wb := citationNormalWalk fuel body wt.2
      (⟨do return .pi n (← wt.1.1) (← wb.1.1), by
          simp only [citationNormal, wt.1.2, wb.1.2]⟩, wb.2)
    | .proj name field body =>
      let wb := citationNormalWalk fuel body seen
      (⟨do return .proj name field (← wb.1.1), by
          simp only [citationNormal, wb.1.2]⟩, wb.2)
    | .ref r => (⟨some (.ref r), rfl⟩, seen)
    | .bvar i => (⟨some (.bvar i), rfl⟩, seen)
    | .natLit n => (⟨some (.natLit n), rfl⟩, seen)
    | .strLit text => (⟨some (.strLit text), rfl⟩, seen)
    | .sort => (⟨some .sort, rfl⟩, seen)

def citationNormalShared (fuel : Nat) (term : Term) : Option Term :=
  (citationNormalWalk fuel term (Squash.mk (Memo.Table.empty _))).1.1

/-- Memoization preserves the same finite normalization and refusal. -/
@[csimp] theorem citationNormal_eq_shared : @citationNormal = @citationNormalShared := by
  funext fuel term
  exact (citationNormalWalk fuel term (Squash.mk (Memo.Table.empty _))).1.2.symm

def citationPruneAtShared (schemas : List (Lean.Name × CitationSchema)) (marker proof : Term) : Term := Id.run do
  let (head, args) := citationSpine proof []
  let .ref (.const name) := head | return proof
  let some schema := schemas.lookup name | return proof
  unless schema.arity < args.length && !schema.minors.isEmpty do return proof
  let extra := args.length - schema.arity
  let some bodies := schema.minors.mapM (fun (position, fields) => do
      minor (fields + extra) (← args[position]?)) | return proof
  -- Every generalized argument asks a different bit of the same minor's dependency mask.
  -- Compute each immutable mask once before visiting those arguments.
  let masks := bodies.map fun body => (walk body [] (Squash.mk Table.empty)).1.1.1
  let args := args.mapIdx fun i arg =>
    if i < schema.arity || masks.any (·.testBit (extra - 1 - (i - schema.arity))) then arg
    else marker
  return args.foldl .app head

where
  /-- Recompile the existing binder preparation through its proved graph operations. -/
  minor : Nat → Term → Option Term
    | 0, body => some body
    | fields + 1, .lam _ _ body => minor fields body
    | fields + 1, .letE name _ value body =>
      (minor (fields + 1) body).map fun body =>
        .letE name .sort (liftOpenShared (fields + 1) 0 value)
          (moveOpenToFrontShared (fields + 1) 0 body)
    | _ + 1, _ => none

@[csimp] theorem citationPruneAt_eq_shared : @citationPruneAt = @citationPruneAtShared := by
  funext schemas marker proof
  have minor : ∀ fields term, citationPruneAtShared.minor fields term = citationMinor fields term := by
    intro fields term
    induction term generalizing fields <;> cases fields <;>
      simp_all [citationPruneAtShared.minor, citationMinor,
        ← liftOpen_eq_shared, ← moveOpenToFront_eq_shared]
  have mask (body : Term) : (walk body [] (Squash.mk Table.empty)).1.1.1 = looseMask body :=
    (walk body [] (Squash.mk Table.empty)).1.2.1
  simp only [citationPruneAt, citationPruneAtShared, List.any_map, Function.comp_def,
    minor, mask, testBit_looseMask]
  rfl

/-- Authenticated dependency pruning, computing each shared subterm once in this traversal. -/
def citationPruneWalk (schemas : List (Lean.Name × CitationSchema)) (marker : Term) :
    (term : Term) → Squash (Memo.Table (fun _ t => citationPrune schemas marker t)) →
      Memo.Result (fun _ t => citationPrune schemas marker t) 0 term
  | term, table => Memo.compute (fun _ t => citationPrune schemas marker t) 0 term table fun seen =>
    match term with
    | .app f a =>
      let wf := citationPruneWalk schemas marker f seen
      let wa := citationPruneWalk schemas marker a wf.2
      (⟨citationPruneAt schemas marker (.app wf.1.1 wa.1.1), by
          simp only [citationPrune, wf.1.2, wa.1.2]⟩, wa.2)
    | .lam n type body =>
      let wt := citationPruneWalk schemas marker type seen
      let wb := citationPruneWalk schemas marker body wt.2
      (⟨.lam n wt.1.1 wb.1.1, by simp only [citationPrune, wt.1.2, wb.1.2]⟩, wb.2)
    | .pi n type body =>
      let wt := citationPruneWalk schemas marker type seen
      let wb := citationPruneWalk schemas marker body wt.2
      (⟨.pi n wt.1.1 wb.1.1, by simp only [citationPrune, wt.1.2, wb.1.2]⟩, wb.2)
    | .letE n type value body =>
      let wt := citationPruneWalk schemas marker type seen
      let wv := citationPruneWalk schemas marker value wt.2
      let wb := citationPruneWalk schemas marker body wv.2
      (⟨.letE n wt.1.1 wv.1.1 wb.1.1, by
          simp only [citationPrune, wt.1.2, wv.1.2, wb.1.2]⟩, wb.2)
    | .proj name field body =>
      let wb := citationPruneWalk schemas marker body seen
      (⟨.proj name field wb.1.1, by simp only [citationPrune, wb.1.2]⟩, wb.2)
    | .ref r => (⟨.ref r, rfl⟩, seen)
    | .bvar i => (⟨.bvar i, rfl⟩, seen)
    | .natLit n => (⟨.natLit n, rfl⟩, seen)
    | .strLit text => (⟨.strLit text, rfl⟩, seen)
    | .sort => (⟨.sort, rfl⟩, seen)

def citationPruneShared (schemas : List (Lean.Name × CitationSchema)) (marker term : Term) : Term :=
  (citationPruneWalk schemas marker term (Squash.mk (Memo.Table.empty _))).1.1

/-- Memoization preserves the exact authenticated dependency view. -/
@[csimp] theorem citationPrune_eq_shared : @citationPrune = @citationPruneShared := by
  funext schemas marker term
  exact (citationPruneWalk schemas marker term (Squash.mk (Memo.Table.empty _))).1.2.symm
def citationViewsAtShared (schemas : List (Lean.Name × CitationSchema)) (proof : Term) : List Term :=
  let (head, args) := citationSpine proof []
  match head with
  | .ref (.const name) => match schemas.lookup name with
    | some schema => if schema.arity < args.length then
        schema.minors.filterMap fun (position, fields) => do
          let body ← citationMinor fields (← args[position]?)
          some ((args.drop schema.arity).foldl
            (fun f a => .app f (liftOpen fields 0 a)) body)
      else []
    | none => []
  | _ => []

@[csimp] theorem citationViewsAt_eq_shared : @citationViewsAt = @citationViewsAtShared := rfl

/-- The same finite views, preserving the list's order, with shared subterms visited once. -/
def citationViewsWalk (schemas : List (Lean.Name × CitationSchema)) :
    (term : Term) → Squash (Memo.Table (fun _ t => citationViews schemas t)) →
      Memo.Result (fun _ t => citationViews schemas t) 0 term
  | term, table => Memo.compute (fun _ t => citationViews schemas t) 0 term table fun seen =>
    match term with
    | proof@(.app f a) =>
      let wf := citationViewsWalk schemas f seen
      let wa := citationViewsWalk schemas a wf.2
      (⟨citationViewsAt schemas proof ++ wf.1.1 ++ wa.1.1, by
          subst proof
          simp only [citationViews, wf.1.2, wa.1.2]⟩, wa.2)
    | proof@(.lam _ type body) | proof@(.pi _ type body) =>
      let wt := citationViewsWalk schemas type seen
      let wb := citationViewsWalk schemas body wt.2
      (⟨citationViewsAt schemas proof ++ wt.1.1 ++ wb.1.1, by
          subst proof
          simp only [citationViews, wt.1.2, wb.1.2]⟩, wb.2)
    | proof@(.letE _ type value body) =>
      let wt := citationViewsWalk schemas type seen
      let wv := citationViewsWalk schemas value wt.2
      let wb := citationViewsWalk schemas body wv.2
      (⟨citationViewsAt schemas proof ++ wt.1.1 ++ wv.1.1 ++ wb.1.1, by
          subst proof
          simp only [citationViews, wt.1.2, wv.1.2, wb.1.2]⟩, wb.2)
    | proof@(.proj _ _ body) =>
      let wb := citationViewsWalk schemas body seen
      (⟨citationViewsAt schemas proof ++ wb.1.1, by subst proof; simp only [citationViews, wb.1.2]⟩, wb.2)
    | proof@(.ref _) | proof@(.bvar _) | proof@(.natLit _) | proof@(.strLit _) | proof@(.sort) =>
      (⟨citationViewsAt schemas proof, by subst proof; rfl⟩, seen)

def citationViewsShared (schemas : List (Lean.Name × CitationSchema)) (term : Term) : List Term :=
  (citationViewsWalk schemas term (Squash.mk (Memo.Table.empty _))).1.1

@[csimp] theorem citationViews_eq_shared : @citationViews = @citationViewsShared := by
  funext schemas term
  exact (citationViewsWalk schemas term (Squash.mk (Memo.Table.empty _))).1.2.symm

def citationContainsViewShared (contains : Term → Term → Bool)
    (schemas : List (Lean.Name × CitationSchema)) : Nat → Term → Term → Bool
  | 0, _, _ => false
  | fuel + 1, proof, value => match citationNormal (citationSize proof + 1) proof with
    | none => false
    | some normal => contains normal value ||
      (citationViews schemas normal).any
        (fun view => citationContainsViewShared contains schemas fuel view value)

@[csimp] theorem citationContainsView_eq_shared : @citationContainsView = @citationContainsViewShared := by
  funext contains schemas fuel proof value
  induction fuel generalizing proof value with
  | zero => rfl
  | succ fuel ih =>
    simp only [citationContainsView, citationContainsViewShared, ih]
    rfl

def containsCitationShared (contains : Term → Term → Bool)
    (schemas : List (Lean.Name × CitationSchema)) (proof value : Term) : Bool :=
  let proof := if schemas.isEmpty then proof else
    let marker := .ref (.fvar (max (citationMaxFVar proof) (citationMaxFVar value)))
    citationPrune schemas marker proof
  contains proof value || match citationNormal (citationSize value + 1) value with
    | none => false
    | some value => citationContainsView contains schemas (citationSize proof + 1) proof value


@[csimp] theorem containsCitation_eq_shared : @containsCitation = @containsCitationShared := rfl

/-- Helper inspection is compiled here so normalization uses the proved graph traversals. -/
def containsAuxiliaryValueShared (contains : Term → Term → Bool) (aux : Auxiliaries) :
    Nat → Term → Term → Bool
  | 0, _, _ => false
  | fuel + 1, proof, value =>
    let marker := .ref (.fvar (max (citationMaxFVar proof) (citationMaxFVar value)))
    let proof := citationPrune aux.citationSchemas marker proof
    match citationNormal (citationSize proof + 1) proof with
    | none => false
    | some normal =>
      containsCitation contains aux.citationSchemas normal value ||
        (helperApplications aux.proofs (citationSize normal + 1) normal ++
          citationViews aux.citationSchemas normal).any
          (fun view => containsAuxiliaryValueShared contains aux fuel view value)

/-- The helper wrapper preserves pruning, normalization, and finite expansion exactly. -/
@[csimp] theorem containsAuxiliaryValue_eq_shared :
    @containsAuxiliaryValue = @containsAuxiliaryValueShared := by
  funext contains aux fuel proof value
  induction fuel generalizing proof value with
  | zero => rfl
  | succ fuel ih =>
    simp only [containsAuxiliaryValue, containsAuxiliaryValueShared, ih]
    rfl

end Term

/-! ## What a proof uses -/

/-- The references one step of `reach` looks for inside the auxiliary lemma `r` names. -/
def reachStep (aux : Auxiliaries) : Ref → List Ref
  | .const c => (aux.lookup c).map (fun body => (body.referenceView aux.citationSchemas).refs) |>.getD []
  | .fvar _ => []

/-- `reachStep`, each reference once. -/
def reachStepShared (aux : Auxiliaries) : Ref → List Ref
  | .const c => (aux.lookup c).map (fun body =>
      let view := if aux.citationSchemas.isEmpty then body else Term.citationPrune aux.citationSchemas .sort body
      view.refsDistinct) |>.getD []
  | .fvar _ => []

/-- One step of `reach`, through `reachStep`. -/
theorem reach_succ (aux : Auxiliaries) (fuel : Nat) (rs : List Ref) :
    reach aux (fuel + 1) rs =
      if (rs.flatMap (reachStep aux)).all (rs.contains ·) then rs
      else reach aux fuel (rs ++ rs.flatMap (reachStep aux)) := rfl

/-- `reach`, over the distinct references of each auxiliary lemma, its list kept free of
repetitions: what it reaches is what `reach` reaches (`mem_reachShared`). -/
def reachShared (aux : Auxiliaries) : Nat → List Ref → List Ref
  | 0, rs => rs
  | fuel + 1, rs =>
    let inner := rs.flatMap (reachStepShared aux)
    if inner.all (rs.contains ·) then rs else reachShared aux fuel (rs ++ inner).eraseDups

/-- `uses`, over the distinct references of the proof and of each auxiliary lemma. -/
def usesShared (aux : Auxiliaries) (e : Term) (r : Ref) : Bool :=
  let view (term : Term) := if aux.citationSchemas.isEmpty then term
    else Term.citationPrune aux.citationSchemas .sort term
  (reachShared aux aux.length (view e).refsDistinct).contains r

/-- The references one step of `reach` adds to `rs`, and of `reachShared` to `rs'`, are the same,
if `rs` and `rs'` are. -/
theorem mem_inner {aux : Auxiliaries} {rs rs' : List Ref} (same : ∀ x, x ∈ rs ↔ x ∈ rs')
    (x : Ref) : x ∈ rs.flatMap (reachStep aux) ↔ x ∈ rs'.flatMap (reachStepShared aux) := by
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨y, mem, inner⟩
    refine ⟨y, (same y).1 mem, ?_⟩
    cases y with
    | const c =>
      cases found : aux.lookup c <;>
        simp_all [reachStep, reachStepShared, Term.referenceView, Term.mem_refsDistinct]
    | fvar _ => simp [reachStep] at inner
  · rintro ⟨y, mem, inner⟩
    refine ⟨y, (same y).2 mem, ?_⟩
    cases y with
    | const c =>
      cases found : aux.lookup c <;>
        simp_all [reachStep, reachStepShared, Term.referenceView, Term.mem_refsDistinct]
    | fvar _ => simp [reachStepShared] at inner

/-- What `reachShared` reaches is what `reach` reaches, from lists of the same references. -/
theorem mem_reachShared (aux : Auxiliaries) :
    ∀ (fuel : Nat) (rs rs' : List Ref), (∀ x, x ∈ rs ↔ x ∈ rs') →
      ∀ x, x ∈ reach aux fuel rs ↔ x ∈ reachShared aux fuel rs'
  | 0, _, _, same, x => same x
  | fuel + 1, rs, rs', same, x => by
    have inner := mem_inner (aux := aux) same
    have closed : ((rs.flatMap (reachStep aux)).all (rs.contains ·)) =
        ((rs'.flatMap (reachStepShared aux)).all (rs'.contains ·)) := by
      apply Bool.eq_iff_iff.2
      simp only [List.all_eq_true, List.contains_iff_mem]
      exact ⟨fun h y mem => (same y).1 (h y ((inner y).2 mem)),
        fun h y mem => (same y).2 (h y ((inner y).1 mem))⟩
    rw [reach_succ, closed]
    simp only [reachShared]
    split
    · exact same x
    · exact mem_reachShared aux fuel _ _ (fun y => by
        simp only [List.mem_append, List.mem_eraseDups, same y, inner y]) x

/-- **`usesShared` is `uses`**, so that compiled code may run it in its place. -/
@[csimp] theorem uses_eq_usesShared : @uses = @usesShared := by
  funext aux e r
  apply Bool.eq_iff_iff.2
  simp only [uses, usesShared, Term.referenceView, List.contains_iff_mem]
  exact mem_reachShared aux aux.length _ _ (fun _ => Term.mem_refsDistinct.symm) r

/-- Exact value use through shared traversals, including the recorded bodies of reached
helpers. The wrapper is needed because the reference predicate is compiled before this module. -/
def usesValueShared (aux : Auxiliaries) (proof value : Term) : Bool :=
  Term.containsCitation Term.containsValueShared aux.citationSchemas proof value ||
    (!aux.proofs.isEmpty && Term.containsAuxiliaryValue Term.containsValueShared aux
      (proof.citationSize + aux.proofs.foldl (fun n entry => n + entry.2.citationSize) 1) proof value)

/-- Compiled citation checks use only the proved sharing-aware traversals. -/
@[csimp] theorem usesValue_eq_shared : @usesValue = @usesValueShared := by
  funext aux proof value
  simp only [usesValue, usesValueWith, usesValueShared, ← Term.containsValue_eq_shared]

end ArtaSemantics
