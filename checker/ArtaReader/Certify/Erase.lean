import Lean
import ArtaSemantics.Shared
import ArtaSemantics.Memo

/-!
# Erasing a kernel term into the term model

The trusted half of the checked extraction: `erase` reads a kernel term into arta-semantics' term model
(`ArtaSemantics.Term`), structurally, and does nothing clever. Its counterpart in the proved
package is `ArtaSemantics.Skeleton.toTermAt`, the term a skeleton denotes; the extraction
(`ArtaReader.Certify.Extract`), which is not trusted, is checked by requiring that the skeleton it
reads denotes exactly what `erase` gives.
-/

namespace Arta.Certify

open Lean hiding Term
open ArtaSemantics (Term Ref)

/-- How the context's variables are numbered: each free variable of the context, by its place
in it, the first 0. -/
abbrev Numbering := Std.HashMap FVarId Nat

/-- The numbering of the variables `xs`, in order. -/
def Numbering.of (xs : Array FVarId) : Numbering :=
  xs.zipIdx.foldl (fun m (x, i) => m.insert x i) {}

/-- The kernel term `e` in the term model, the context's variables numbered by `numbering`.
Structural, one case for each of `Expr`'s constructors, and it drops exactly two things, which
the model does not represent:
- universe levels, of constants and sorts (`Term.sort` is every sort), so that no claim is about
  them: the formulas of a split on a disjunction are compared with the proof's, levels included,
  before this (`Formulas.splitMismatch?`), and those of other sentences by the validator alone;
- metadata (`mdata`), which the kernel ignores.
It keeps everything else as it is: each binder's name, as Lean gives it, hygiene and all, bound variables as the same de Bruijn indices, both of Lean's local definitions as
`letE`, projections, literals, and every rule of ArtaReader, its markers (`Rule.case`,
`Rule.reduced`, …) among them. A variable outside the context, or a metavariable,
which a kernel term has none of, is an error. -/
def erase (numbering : Numbering) : Expr → Except String Term
  | .bvar i => pure (.bvar i)
  | .fvar x => match numbering[x]? with
    | some i => pure (.ref (.fvar i))
    | none => throw s!"the term has a free variable outside the context ({x.name})"
  | .mvar m => throw s!"the term has a metavariable ({m.name})"
  | .sort _ => pure .sort
  | .const c _ => pure (.ref (.const c))
  | .app f a => return .app (← erase numbering f) (← erase numbering a)
  | .lam n t b _ => return .lam n (← erase numbering t) (← erase numbering b)
  | .forallE n t b _ => return .pi n (← erase numbering t) (← erase numbering b)
  | .letE n t v b _ =>
    return .letE n (← erase numbering t) (← erase numbering v) (← erase numbering b)
  | .lit (.natVal n) => pure (.natLit n)
  | .lit (.strVal s) => pure (.strLit s)
  | .mdata _ e => erase numbering e
  | .proj s i e => return .proj s i (← erase numbering e)

/-- `erase numbering e`, computed once for each subterm `e` shares, by pointer: a kernel term is a
graph, which `erase` reads as the tree it denotes, and its tree can be exponentially larger (a
proof by `omega` or `norm_num` repeats its subterms). Its result shares as `e` does. -/
unsafe def eraseSharedImpl (numbering : Numbering) (e : Expr) : Except String Term :=
  (go e).run' (mkPtrMap 1024)
where
  go (e : Expr) : StateT (PtrMap Expr Term) (Except String) Term := do
    if let some t := (← get).find? e then return t
    let t ← match e with
      | .bvar i => pure (.bvar i)
      | .fvar x => match numbering[x]? with
        | some i => pure (.ref (.fvar i))
        | none => throw s!"the term has a free variable outside the context ({x.name})"
      | .mvar m => throw s!"the term has a metavariable ({m.name})"
      | .sort _ => pure .sort
      | .const c _ => pure (.ref (.const c))
      -- Each branch yields its value to the cache insertion below. `return` here
      -- would leave `go` early and expand shared compound expressions as trees.
      | .app f a => pure (.app (← go f) (← go a))
      | .lam n t b _ => pure (.lam n (← go t) (← go b))
      | .forallE n t b _ => pure (.pi n (← go t) (← go b))
      | .letE n t v b _ => pure (.letE n (← go t) (← go v) (← go b))
      | .lit (.natVal n) => pure (.natLit n)
      | .lit (.strVal s) => pure (.strLit s)
      | .mdata _ e => go e
      | .proj s i e => pure (.proj s i (← go e))
    modify (·.insert e t)
    return t

/-- `erase`, its implementation computing each subterm a kernel term shares once
(`eraseSharedImpl`): the same case for each of `Expr`'s constructors, with a cache. -/
@[implemented_by eraseSharedImpl]
def eraseShared (numbering : Numbering) (e : Expr) : Except String Term := erase numbering e

/-- The model's structural equality, `==`, each pair of shared subterms compared once: the proved
package's own fast path (`ArtaSemantics.Term.beqShared`), which compiled code runs for every
`==` and `decide (a = b)` of terms in any case. -/
abbrev Term.beqShared (a b : Term) : Bool := ArtaSemantics.Term.beqShared a b

/-- `t` with every binder's name erased: what the relation reads of a formula, which reads no
binder's name once `Matches.contradicts` compares by the kernel's equality. -/
def eraseBinderNames : ArtaSemantics.Term → ArtaSemantics.Term
  | .app f a => .app (eraseBinderNames f) (eraseBinderNames a)
  | .lam _ t b => .lam .anonymous (eraseBinderNames t) (eraseBinderNames b)
  | .pi _ t b => .pi .anonymous (eraseBinderNames t) (eraseBinderNames b)
  | .letE _ t v b =>
    .letE .anonymous (eraseBinderNames t) (eraseBinderNames v) (eraseBinderNames b)
  | .proj s i e => .proj s i (eraseBinderNames e)
  | .ref r => .ref r
  | .bvar i => .bvar i
  | .natLit n => .natLit n
  | .strLit l => .strLit l
  | .sort => .sort

/-- The same normalization, with immutable results shared for this traversal. -/
def eraseBinderNamesWalk : (term : Term) →
    Squash (Term.Memo.Table (fun _ t => eraseBinderNames t)) →
    Term.Memo.Result (fun _ t => eraseBinderNames t) 0 term
  | term, table => Term.Memo.compute (fun _ t => eraseBinderNames t) 0 term table fun seen =>
    match term with
    | .app f a =>
      let wf := eraseBinderNamesWalk f seen
      let wa := eraseBinderNamesWalk a wf.2
      (⟨.app wf.1.1 wa.1.1, by simp only [eraseBinderNames, wf.1.2, wa.1.2]⟩, wa.2)
    | .lam _ type body =>
      let wt := eraseBinderNamesWalk type seen
      let wb := eraseBinderNamesWalk body wt.2
      (⟨.lam .anonymous wt.1.1 wb.1.1, by simp only [eraseBinderNames, wt.1.2, wb.1.2]⟩, wb.2)
    | .pi _ type body =>
      let wt := eraseBinderNamesWalk type seen
      let wb := eraseBinderNamesWalk body wt.2
      (⟨.pi .anonymous wt.1.1 wb.1.1, by simp only [eraseBinderNames, wt.1.2, wb.1.2]⟩, wb.2)
    | .letE _ type value body =>
      let wt := eraseBinderNamesWalk type seen
      let wv := eraseBinderNamesWalk value wt.2
      let wb := eraseBinderNamesWalk body wv.2
      (⟨.letE .anonymous wt.1.1 wv.1.1 wb.1.1,
        by simp only [eraseBinderNames, wt.1.2, wv.1.2, wb.1.2]⟩, wb.2)
    | .proj name i value =>
      let wv := eraseBinderNamesWalk value seen
      (⟨.proj name i wv.1.1, by simp only [eraseBinderNames, wv.1.2]⟩, wv.2)
    | .ref ref => (⟨.ref ref, rfl⟩, seen)
    | .bvar i => (⟨.bvar i, rfl⟩, seen)
    | .natLit n => (⟨.natLit n, rfl⟩, seen)
    | .strLit value => (⟨.strLit value, rfl⟩, seen)
    | .sort => (⟨.sort, rfl⟩, seen)

def eraseBinderNamesShared (term : Term) : Term :=
  let term := _root_.ShareCommon.shareCommon' term
  (eraseBinderNamesWalk term (Squash.mk (Term.Memo.Table.empty _))).1.1

/-- Compiled normalization computes the reference function exactly. -/
@[csimp] theorem eraseBinderNames_eq_shared : eraseBinderNames = eraseBinderNamesShared := by
  funext term
  exact (eraseBinderNamesWalk term (Squash.mk (Term.Memo.Table.empty _))).1.2.symm

/-- Whether two terms are equal but for their binders' names: the gate's comparison of a slot's
two elaborations (decision 4 of review 2, made once the relation read no binder's name), since a
binder Lean names hygienically, as `(‖·‖)` gives `fun x ↦ ‖x‖`, is named afresh each time. -/
def sameUpToBinderNames (a b : ArtaSemantics.Term) : Bool :=
  eraseBinderNames a == eraseBinderNames b

/-- Canonicalize both graphs before equality; exact equality needs no normalization. -/
def sameUpToBinderNamesShared (a b : Term) : Bool :=
  let (a, b) := _root_.ShareCommon.shareCommon' (a, b)
  if a == b then true else
    let (a, b) := _root_.ShareCommon.shareCommon' (eraseBinderNames a, eraseBinderNames b)
    a == b

@[csimp] theorem sameUpToBinderNames_eq_shared :
    sameUpToBinderNames = sameUpToBinderNamesShared := by
  funext a b
  simp only [sameUpToBinderNames, sameUpToBinderNamesShared, _root_.ShareCommon.shareCommon']
  by_cases equal : (a == b) = true
  · have same : a = b := eq_of_beq equal
    subst b
    simp
  · simp [equal]

end Arta.Certify
