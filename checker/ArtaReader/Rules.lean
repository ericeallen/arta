import Lean

/-!
# The rules of ArtaReader

The logical meaning of each sentence form, as an inference rule proved in Lean. A ArtaReader
proof means the composition of the rules its sentences name, each obligation discharged by
its justification. The rules add no logical strength to Lean, so their proofs are short:
ArtaReader is a way of presenting proofs, not a stronger logic. Their statements are the
specification a reader relies on, and what the reader's
check is to hold each proof term to.

Two things are not rules. What a sentence's word asserts about its justification, such as
"Hence" using a fact of the argument, is a property of the proof term: Lean treats all
proofs of a proposition as equal, so no theorem can say which facts a proof uses. Those
assertions are defined over proof terms in the specification. And `Define x = t` is Lean's
own `let x := t`, which keeps `x` equal to `t` by definition, as no rule stated as a theorem
could.

In each rule the arguments named `j`, `witness`, and `reduction` are the sentence's
obligations, discharged by its justification; `rest` and `body` are the remainder of the
proof, written in further sentences.
-/

namespace Arta.Rule

universe u v w

/-- `Let x : α` (or `Let x ∈ α`, for a type `α`): to prove `∀ x, P x`, prove `P x` for an
arbitrary `x`. -/
theorem «let» {α : Sort u} {P : α → Prop} (body : ∀ x, P x) : ∀ x, P x := body

/-- `Let x ∈ S`, `Let x > t`, and the other binder predicates: to prove `∀ x, R x → P x`,
prove `P x` for an arbitrary `x` with `R x`. -/
theorem letSuch {α : Sort u} {R P : α → Prop} (body : ∀ x, R x → P x) : ∀ x, R x → P x :=
  body

/-- `Let x ∈ S`, `Let x > t`, and the other binder predicates, where the rest of the goal
depends on the hypothesis, as on a proof argument that a statement's terms fill from it, `pred n`
under `n ≠ 0` (arta-2.md §5): to prove `∀ x, ∀ hx : R x, P x hx`, prove `P x hx` for an
arbitrary `x` with `hx : R x`. The dependent twin of `letSuch`, as `supposeDep` is of
`suppose`. -/
theorem letSuchDep {α : Sort u} {R : α → Prop} {P : ∀ x, R x → Prop}
    (body : ∀ x, ∀ hx : R x, P x hx) : ∀ x, ∀ hx : R x, P x hx :=
  body

/-- `Suppose p`: to prove `p → q`, prove `q` from `p`. -/
theorem suppose {p q : Prop} (body : p → q) : p → q := body

/-- `Suppose p` where the rest of the goal depends on the hypothesis, as on an instance
`FiniteDimensional F W` its later terms use: to prove `∀ h : p, q h`, prove
`q h` from `h : p`. -/
theorem supposeDep {p : Prop} {q : p → Prop} (body : ∀ h : p, q h) : ∀ h : p, q h := body

/-- `Suppose for a contradiction that p`, or `Suppose not`, for a goal `¬ p`: derive `False`
from `p`. -/
theorem supposeContrary {p : Prop} (body : p → False) : ¬ p := body

/-- `Suppose for a contradiction that ¬ q`, or `Suppose not`, for any other goal `q`: derive
`False` from `¬ q`. The one classical rule besides `wlog`. -/
theorem byContradiction {q : Prop} (body : ¬ q → False) : q := Classical.byContradiction body

/-- `First suppose p` … `Conversely, suppose q` …: prove each direction of `p ↔ q`. -/
theorem iff {p q : Prop} (forward : p → q) (backward : q → p) : p ↔ q := ⟨forward, backward⟩

/-- `Now suppose p` when the goal is not "if p, then …": the case `p`, the case `¬ p` settled
by what precedes, as "Now suppose n > 1" follows the case n = 1. Obligation: `¬ p → G`. -/
theorem cases (p : Prop) {G : Prop} (other : ¬ p → G) (body : p → G) : G :=
  (Classical.em p).elim body other

/-- `We use strong induction on n`: strong induction, as Axler uses it, the hypothesis being
that the result holds for all smaller values. Obligation: the step. -/
theorem induction {motive : Nat → Prop} (n : Nat)
    (step : ∀ n, (∀ m, m < n → motive m) → motive n) : motive n :=
  Nat.strongRecOn n step

/-- "We do so through the process described below with m steps": an induction over the
steps, the state after step k being `state k`. Obligations: the state after step 1, if there
is a step; the state after step k from the state after step k − 1; and the goal from the
state after the last step. -/
theorem process {G : Prop} (m : Nat) (state : Nat → Prop) (first : 1 ≤ m → state 1)
    (step : ∀ j, 2 ≤ j + 1 → j + 1 ≤ m → state (j + 1 - 1) → state (j + 1))
    (finish : (1 ≤ m → state m) → G) : G := by
  apply finish
  intro hm
  have after : ∀ k, 1 ≤ k → k ≤ m → state k := by
    intro k hk hkm
    induction k with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => exact first hm
      | succ i => exact step (i + 1) (by omega) hkm (ih (by omega) (by omega))
  exact after m hm (Nat.le_refl m)

/-- `We use induction on k, proving P for k = a, …, b`: the stated motive, `P` for each `k` from `a`
to `b`, by induction from `a`, the state at `k` being `state k`. Obligations: the case `a`, if
`a ≤ b`; the case `j + 1` from the case `j`, for `a ≤ j` and `j + 1 ≤ b`; and the goal from the
case `b`, if `a ≤ b`. -/
theorem statedMotive {G : Prop} (a b : Nat) (state : Nat → Prop) (first : a ≤ b → state a)
    (step : ∀ j, a ≤ j → j + 1 ≤ b → state j → state (j + 1))
    (finish : (a ≤ b → state b) → G) : G := by
  apply finish
  intro hab
  have after : ∀ d, a + d ≤ b → state (a + d) := by
    intro d
    induction d with
    | zero => exact first
    | succ d ih => exact fun h => step (a + d) (Nat.le_add_right a d) h (ih (by omega))
  have done := after (b - a) (by omega)
  rwa [Nat.add_sub_of_le hab] at done

/-- Marks where the text continues inside an induction's step: the expression `e` inducted
on, and the step's goal. -/
theorem inductionStep (_e : Nat) {G : Prop} (proof : G) : G := proof

/-- Structural induction on `e`, as `We use induction on e` says: `proof` applies the
eliminator of `e`'s type to `e`, one case for each of its rules. The eliminator, a type's
recursor or one a library declares `@[induction_eliminator]`, is the logic's own; this
marks what the text inducts on. -/
theorem structural {α : Sort u} (_e : α) {G : Prop} (proof : G) : G := proof

/-- Simultaneous induction on `e`, a value of one of mutually inductive types or of a nested
inductive type, as `We prove the following simultaneously, by induction on e` says: `proof`
applies the type's recursor to `e`, its motives the claims the text states, one for each type, a
case for each rule of every type a claim concerns. -/
theorem simultaneous {α : Sort u} (_e : α) {G : Prop} (proof : G) : G := proof

/-- Simultaneous induction proving its claims, the parts of a result, as `We prove the following
simultaneously, by induction on h:` says where `h` is no variable in scope but each claim's value
: `proof` proves the conjunction of the claims, in order, each by its type's
recursor, the recursors of one block of mutually inductive types or of a nested inductive type,
applied to the same motives, the claims, and the same cases. -/
theorem simultaneousParts {G : Prop} (proof : G) : G := proof

/-- Structural induction on `e`, a value of a family at indices that are not variables, as
`v : Vec (n + 1)`: the statement is generalized to every index equal to `e`'s, and each case
unifies its indices with them before the text's proof begins, at `Rule.unified`. -/
theorem structuralAt {α : Sort u} (_e : α) {G : Prop} (proof : G) : G := proof

/-- Where a case of `Rule.structuralAt` continues, its indices unified. -/
theorem unified {G : Prop} (proof : G) : G := proof

/-- A case analysis of `e`, as `We consider the cases of e` says: `proof` applies the cases
eliminator of `e`'s type to `e`, one case for each rule, with no induction hypotheses. -/
theorem casesOf {α : Sort u} (_e : α) {G : Prop} (proof : G) : G := proof

/-- A hypothesis a case restated by a proof, its new statement's proof marked so that the
validator binds it again as the hypothesis it is: Lean's instantiation of the case's term
beta-reduces the restatement away, leaving this application wherever the case uses it. -/
@[reducible] def restated {α : Sort u} (proof : α) : α := proof

/-- Where a case continues once its statements are reduced by a proof, not definitionally: a
case of a proposition, its `if`s on the proposition reduced by the case's supposition; a case
of an expression, its `match h : e with`s reduced by the case's equation. -/
theorem reduced {G : Prop} (proof : G) : G := proof

/-- A case of a case analysis that a hypothesis makes impossible, which the text omits. -/
theorem omitted {G : Prop} (proof : G) : G := proof

/-- `Unfolding f in h, …`: the proof, in which the definitions named are unfolded. -/
theorem unfolding {G : Prop} (proof : G) : G := proof

/-- The goal an unfolding leaves, where its sentence continues. -/
theorem unfolded {G : Prop} (proof : G) : G := proof

/-- An inversion of the derivation `h`, as `We consider how h was derived` says: `proof` is
Lean's case analysis of `h`, with a case for each rule whose conclusion unifies with `h`'s
statement, the others refuted. `h` may be a proof or a value of an inductive family, as a
typing derivation in `Type`. -/
theorem inversion {α : Sort u} (_h : α) {G : Prop} (proof : G) : G := proof

/-- The cases of how the definition applied in `e` computed its value, as `We consider how e was
computed` says: `proof` applies the definition's functional cases principle, Lean's
`f.fun_cases_unfolding`, a case for each branch of its equations, each knowing what the branch's
patterns make the arguments it matches on, the conditions the branch tests, and `e` as the branch
computes it. -/
theorem computation {α : Sort u} (_e : α) {G : Prop} (proof : G) : G := proof

/-- The cases of a disjunction `D`, as `We consider the cases p, q, and r` says, `h` proving it:
`proof` takes `D` apart by `Or.elim`, a case for each disjunct in order, each supposing it as
`this`. -/
theorem disjunctionCases {D : Prop} (_h : D) {G : Prop} (proof : G) : G := proof

/-- Marks the case of an induction for the eliminator's `k`-th rule, counting from 0, after
the rule's fields and induction hypotheses are introduced: `Case <rule> …`. -/
theorem case (_k : Nat) {G : Prop} (proof : G) : G := proof

/-- "The following are equivalent": each condition of the list holds exactly when the next
does, so each holds exactly when any other does (`Equivalent.iff`). -/
def _root_.Arta.Equivalent : List Prop → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => (p ↔ q) ∧ Equivalent (q :: rest)

/-- Each of equivalent conditions holds exactly when the first does. -/
theorem _root_.Arta.Equivalent.iff_head : ∀ {l : List Prop}, Equivalent l → ∀ (i : Nat) (hi : i < l.length)
    (h0 : 0 < l.length), l[i] ↔ l[0]
  | [], _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | [_], _, 0, _, _ => Iff.rfl
  | [_], _, _ + 1, hi, _ => absurd hi (by simp)
  | _ :: _ :: _, _, 0, _, _ => Iff.rfl
  | _ :: q :: rest, ⟨hpq, hrest⟩, i + 1, hi, _ =>
    (Equivalent.iff_head (l := q :: rest) hrest i (by simpa using hi) (by simp)).trans hpq.symm

/-- Any two of equivalent conditions are equivalent, as "the equivalence of (a) and (b) in
7.49" cites them. -/
theorem _root_.Arta.Equivalent.iff {l : List Prop} (h : Equivalent l) {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) : l[i] ↔ l[j] :=
  (h.iff_head i hi (by omega)).trans (h.iff_head j hj (by omega)).symm

/-- Marks the end of an implication from condition `a` of `l`, at condition `b`: "…, proving
that (a) implies (b)". -/
theorem implied (_l : List Prop) (_a _b : Nat) {q : Prop} (proof : q) : q := proof

/-- "The following are equivalent", proved once the implications shown connect every
condition: a chain of "if and only if"s, each built from the implications. -/
theorem equivalent {l : List Prop} (proof : Equivalent l) : Equivalent l := proof

/-- A chain of implications: each condition of the list implies the next, so each implies every
later one (`Implications.imp`). It is what Axler cites in 7.53 as "the chain of implications we
have already proved in this result", applied to another operator once it is proved for every
operator. -/
def _root_.Arta.Implications : List Prop → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => (p → q) ∧ Implications (q :: rest)

/-- Each condition of a chain of implications implies every later one. -/
theorem _root_.Arta.Implications.imp : ∀ {l : List Prop}, Implications l → ∀ (i j : Nat)
    (hij : i ≤ j) (hj : j < l.length), l[i] → l[j]
  | [], _, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | [_], _, 0, 0, _, _, h => h
  | [_], _, _, _ + 1, _, hj, _ => absurd hj (by simp)
  | [_], _, _ + 1, 0, hij, _, _ => absurd hij (by omega)
  | _ :: _ :: _, _, 0, 0, _, _, h => h
  | _ :: _ :: rest, ⟨hpq, hrest⟩, 0, j + 1, _, hj, h =>
    Implications.imp hrest 0 j (Nat.zero_le j) (by simpa using hj) (hpq h)
  | _ :: _ :: _, _, _ + 1, 0, hij, _, _ => absurd hij (by omega)
  | _ :: _ :: rest, ⟨_, hrest⟩, i + 1, j + 1, hij, hj, h =>
    Implications.imp hrest i j (by omega) (by simpa using hj) h

/-- A chain of implications, proved once the implications shown connect each condition to the
next. -/
theorem implications {l : List Prop} (proof : Implications l) : Implications l := proof

/-- `(a)`, `(b)`, …: the parts of a result stated as a conjunction, each proved in turn.
Obligations: the part, and the rest of the result. -/
theorem parts {a b : Prop} (first : a) (rest : a → b) : a ∧ b := ⟨first, rest first⟩

/-- A result stated as a structure of propositions, as `Both p q`, proved as the conjunction of
its fields' statements, `conjunction`, by its parts; `build` makes the structure from it.
Obligation: the conjunction. -/
theorem asConjunction {result conjunction : Prop} (build : conjunction → result)
    (proof : conjunction) : result := build proof

/-- A claim `φ` that is not the goal, whatever its word (`Note φ`, `Hence φ`, `By X, φ`,
`We claim φ` with its block): prove `φ`, then the goal from it. Obligation: `φ`. -/
theorem note {φ G : Prop} (j : φ) (rest : φ → G) : G := rest j

/-- A claim that states the goal closes it. Obligation: the goal. An unmarked claim states
the goal up to reducible unfolding; one ending `, as desired` up to definitional
unfolding. Both are checked by Lean's definitional equality, the kernel's for this rule. -/
theorem closes (φ : Prop) {G : Prop} (same : φ = G) (j : φ) : G := same ▸ j

/-- An equation states the goal either way round: `b = a` closes the goal `a = b`. -/
theorem closesSymm {α : Sort u} {a b : α} (j : b = a) : a = b := j.symm

/-- A claim that is the goal once a reader supplies what the text leaves implicit closes it:
the witness of a goal that something exists, what the goal's letter for it names in the text, as
"ℳ(S, v) and ℳ(T, v) are diagonal, as desired" closes "S and T are simultaneously diagonalizable"
(there is a basis v with respect to which …); and the parts of the goal already known, as "Thus
A = QR, as desired" closes "A = QR and R is upper triangular" once the second is a fact.
`glue` proves the goal from the claim, by `Exists.intro` at each witness, `And.intro`, and the known
facts; a claim that closes a goal this way ends `, as desired`. Obligation: the claim. -/
theorem closesWith (φ : Prop) {G : Prop} (glue : φ → G) (j : φ) : G := glue j

/-- `φ, a contradiction`: a claim that contradicts what is known closes any goal.
Obligations: `φ`, and `φ → False`, which must close by inspection and use `φ`. -/
theorem contradiction {φ G : Prop} (j : φ) (absurd : φ → False) : G := (absurd j).elim

/-- A chain `a r b`, `s c`: its links combine by transitivity, exactly as `calc` combines
them. Each link is an obligation. -/
theorem chain {α : Sort u} {β : Sort v} {γ : Sort w} {r : α → β → Prop} {s : β → γ → Prop}
    {t : outParam (α → γ → Prop)} [Trans r s t] {a : α} {b : β} {c : γ}
    (j₁ : r a b) (j₂ : s b c) : t a c :=
  Trans.trans j₁ j₂

/-- A chain whose last link is a membership, `a = b ∈ S`: `a ∈ S`. (`calc` cannot combine
them, reading `b ∈ S` with `S` on the left.) -/
theorem chainMem {α : Type u} {γ : Type v} [Membership α γ] {a b : α} {S : γ} (j₁ : a = b)
    (j₂ : b ∈ S) : a ∈ S :=
  j₁ ▸ j₂

/-- A chain continuing from a membership by an equation of collections, `x ∈ S = T`:
`x ∈ T`. -/
theorem chainMemEq {α : Type u} {γ : Type v} [Membership α γ] {x : α} {S T : γ} (j₁ : x ∈ S)
    (j₂ : S = T) : x ∈ T :=
  j₂ ▸ j₁

/-- A chain continuing from a membership by a relation of collections that carries their
members, `x ∈ S ⊆ T`, or `≤` of subspaces: `x ∈ T`. `within` is what the relation `r` says of
an element, which it says by its definition where the relation is defined by membership, as
the inclusion of sets and the order of subobjects are. -/
theorem chainMemWithin {α : Type u} {γ : Type v} [Membership α γ] {x : α} {S T : γ}
    {r : γ → γ → Prop} (within : r S T → x ∈ S → x ∈ T) (j₁ : x ∈ S) (j₂ : r S T) : x ∈ T :=
  within j₂ j₁

/-- `Because p, S`, and an operation before `S`: `p` is known, proved by `reason`, and `body` is
the sentence's move `S`, any move with an obligation, with `p` its next fact, which the move's
obligations must use. A sentence-level `have`: it says nothing
of what `S` is, so that a reason with a proof stands before a choice, a reduction, a case, or any
other move as before a claim (`Because p, q`: `S` the claim `q`, whose obligation `p → q`). The text cannot cite
the reason after the move: its elaborator clears it before the move's continuation, though the
term keeps it in scope. -/
theorem because {p G : Prop} (reason : p) (body : p → G) : G := body reason

/-- `We show φ`, `It remains to show φ`: the goal `G` is `φ`, restated. -/
theorem restate (φ : Prop) {G : Prop} (same : φ = G) (body : φ) : G := same ▸ body

/-- `It remains to show q`, the goal `p ∧ q` with `p` already known: `q` is what remains. -/
theorem remainsRight {p q : Prop} (known : p) (rest : q) : p ∧ q := ⟨known, rest⟩

/-- `It remains to show p`, the goal `p ∧ q` with `q` already known. -/
theorem remainsLeft {p q : Prop} (known : q) (rest : p) : p ∧ q := ⟨rest, known⟩

/-- `Similarly, q` (also `Likewise, q`, `By symmetry, q`, `As in (A), q`, `By the argument for 6.3,
q`): an earlier block's sentences, elaborated again where each name the substitution changes is a
`let` bound to its image. `replay` is their proof of `ψ`, the block's conclusion read there; the
claim `q` is `ψ` with the `let`s around it unfolded, and the term records the `let`s around this
rule. It adds nothing to the replay: it marks where the replayed block's proof begins. -/
theorem similarly (ψ : Prop) (replay : ψ) : ψ := replay

/-- `It suffices to show p`: prove that `p` implies the goal, then prove `p`. Obligation:
`p → G`. -/
theorem «suffices» {p G : Prop} (reduction : p → G) (body : p) : G := reduction body

/-- `Substituting e for x`: the proof, in which `x` is replaced by `e` by the equation `h`. -/
theorem substitution {α : Sort u} (_x _e : α) (_h : _x = _e) {G : Prop} (proof : G) : G := proof

/-- The goal a substitution leaves, where its proof continues. -/
theorem substituted {G : Prop} (proof : G) : G := proof

/-- `Choose x such that p x`: prove that a witness exists, then continue with one.
Obligation: `∃ x, p x`. Several witnesses nest. -/
theorem choose {α : Sort u} {p : α → Prop} {G : Prop} (witness : ∃ x, p x)
    (body : ∀ x, p x → G) : G :=
  witness.elim body

/-- The step from a statement for each value to a function, which `For each k, choose x k such
that P` takes: from `∀ k, ∃ y, r k y`, a function `x` with `∀ k, r k (x k)` (`Classical.axiomOfChoice`).
A reserved derived step: the choice's obligation is the statement
for each value, which the text proves, and this is the one step from it to the function's
existence that `Rule.choose` chooses from. -/
theorem eachChoice {α : Sort u} {β : α → Sort v} {r : ∀ k, β k → Prop}
    (pointwise : ∀ k, ∃ y, r k y) : ∃ x : (∀ k, β k), ∀ k, r k (x k) :=
  Classical.axiomOfChoice pointwise

/-- `Take t`: supply `t` as the witness for an existential goal. -/
theorem take {α : Sort u} {P : α → Prop} (t : α) (body : P t) : ∃ x, P x := ⟨t, body⟩

/-- `Take t` for a goal whose existential bounds its variable, "there is x > 0 such that P x",
which Lean writes `∃ x > 0, P x`, that is `∃ x, x > 0 ∧ P x`: `t`, its bound `R t`, and
`P t`. Obligation: the bound. -/
theorem takeBounded {α : Sort u} {R P : α → Prop} (t : α) (bound : R t) (body : P t) :
    ∃ x, R x ∧ P x :=
  ⟨t, bound, body⟩

/-- Unique existence from its independently provable existence and uniqueness parts. -/
theorem uniqueParts {α : Sort u} {p : α → Prop} (existence : ∃ x, p x)
    (uniqueness : ∀ x y, p x → p y → x = y) : ∃ x, p x ∧ ∀ y, p y → y = x :=
  existence.elim fun x hx => ⟨x, hx, fun y hy => uniqueness y x hy hx⟩

/-- The well-definedness obligation of a function on related representatives. -/
theorem wellDefinedParts {α : Sort u} {β : Sort v} {r : α → α → Prop} {f : α → β}
    (wellDefined : ∀ x y, r x y → f x = f y) : ∀ x y, r x y → f x = f y := wellDefined

/-- `Take t` for a goal "there exists a unique x such that P x", which Mathlib's
`ExistsUnique` states as below: `t`, that `P t`, and that it is the only one ("To prove
uniqueness, …"). Obligations: `P t`, then the uniqueness. -/
theorem takeUnique {α : Sort u} {P : α → Prop} (t : α) (existence : P t)
    (uniqueness : ∀ y, P y → y = t) : ∃ x, P x ∧ ∀ y, P y → y = x :=
  ⟨t, existence, uniqueness⟩

/-- `Take t` for a goal "there exists a unique x with R x such that P x", whose property bounds
its variable, as Mathlib writes `∃! x > 0, P x`, that is `∃! x, x > 0 ∧ P x`: `t`, its bound
`R t`, that `P t`, and that it is the only one. Obligation: the bound; then `P t`, and the
uniqueness. -/
theorem takeUniqueBounded {α : Sort u} {R P : α → Prop} (t : α) (bound : R t) (existence : P t)
    (uniqueness : ∀ y, R y ∧ P y → y = t) : ∃ x, (R x ∧ P x) ∧ ∀ y, R y ∧ P y → y = x :=
  ⟨t, ⟨bound, existence⟩, uniqueness⟩

/-- `Let x = t` or `Define x = t`, after Lean's `let x := t`: the definition's equation, `x_def : x =
t` (`same` is `rfl`), a fact that a consequence of the definition uses, as Axler's "Let s denote
the singular values of T. Thus s² is the list of eigenvalues of T*T" does. -/
theorem definedAs {α : Sort u} {x t : α} (same : x = t) {G : Prop} (body : x = t → G) : G :=
  body same

/-- `Define x : τ by x v = e`: `x` is a value of type `τ` with the defining property `spec`
(`∀ v, x v = e`), which `value` has; the rest of the proof knows `x` only by it.
Obligation: whatever building `value` from the formula requires, such as linearity. -/
theorem defineBy {τ : Sort u} {G : Prop} (spec : τ → Prop) (value : τ) (holds : spec value)
    (body : ∀ x, spec x → G) : G :=
  body value holds

/-- Define the unique object satisfying the displayed properties. Uniqueness is
introduced before the property so that the displayed property is the latest fact. -/
theorem defineProperties {τ : Sort u} {G : Prop} (spec : τ → Prop)
    (witness : ∃ x, spec x ∧ ∀ y, spec y → y = x)
    (body : ∀ x, (∀ y, spec y → y = x) → spec x → G) : G :=
  Exists.elim witness (fun x h => body x h.2 h.1)

/-- `Without loss of generality, suppose p` (or `We may assume p`): prove the goal in every
context `c` where `p c` holds, and reduce the other contexts to those. Obligation: the
reduction, `(∀ c, p c → G c) → ¬ p c → G c`. Mathlib's `wlog` generalizes the goal over
the context in the same way. -/
theorem wlog {C : Sort u} {p G : C → Prop}
    (reduction : ∀ c, (∀ c', p c' → G c') → ¬ p c → G c) (body : ∀ c, p c → G c) (c : C) :
    G c :=
  (Classical.em (p c)).elim (body c) (reduction c body)

/-- `Without loss of generality, suppose p` is built by Mathlib's `wlog`, which has the
meaning `Rule.wlog` states: `have this : ∀ c, p c → G c`, proved by the rest of the proof,
then the goal by cases on `p c`, the reduction's justification handling `¬ p c`. This marks
the branch under the supposition, where the rest of the text continues. -/
theorem withoutLoss (_supposition : Prop) {G : Prop} (proof : G) : G := proof

end Arta.Rule
