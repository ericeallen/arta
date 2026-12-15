import ArtaSemantics.Skeleton
import ArtaSemantics.Memo

/-!
# The term a skeleton denotes

The extraction of a skeleton from Lean's kernel term is not trusted; it is checked. ArtaReader's `ArtaReader.Certify` erases the kernel term into the model, structurally
(`erase`: universe levels and metadata dropped, the context's variables numbered in order, and
nothing else changed), extracts a skeleton from it by whatever means it likes (`extract`), and
requires that the skeleton denotes exactly the erased term:

  `(extract e).toTermAt Γ.next frame = some (erase e)`.

`Skeleton.toTermAt` rebuilds each node's `Arta.Rule` application from the node's fields, as
`ArtaReader/Rules.lean` states the rule, so that a bug in the extraction yields a rejected
certificate, never a skeleton that misreads the term. The checker's trust in its skeleton then
rests on this definition, not on the extraction.

## What the skeleton does not record: the frame

A skeleton is what the relation reads, and a kernel term holds more: the implicit arguments the
relation never looks at (a rule's type argument, the goal of a node the relation knows from its
parent, the `Trans` instance of a chain), and the structure Lean's tactics build around a rule's
premises (the eliminator application of an induction with its motive and the hypotheses it
reverts, the casts that restate a case, `subst`'s transport). The extraction supplies these as a
`ProofFrame`, a tree beside the skeleton, which `toTermAt` reads only at fixed places: a datum is
always an argument of a rule application whose head `toTermAt` emits, the glue of a node, or the
name of a binder the skeleton does not name, and every field of the skeleton is emitted by
`toTermAt` itself. The relation reads the skeleton rather than the frame. Redundant dependency evidence is
recomputed from the exact frame path, and every frame remains anchored by the equality with
the erased kernel term; a wrong frame makes the embedding differ from that term.

The glue of a node, the term Lean's tactics put between a rule and its premises, is a term with
holes (`Term.hole`) where `toTermAt` puts the node's parts, every part at least once. Glue may not
mention a rule of ArtaReader (`Term.isGlue`), except `Rule.restated`, which marks a hypothesis's
proof and leaves its statement to the binder that restates it; so no rule application of the
term, no case of an analysis among them, can sit in the glue, unread by the skeleton. A part
plugged into glue may sit under the glue's binders, the ones a tactic introduces for itself, as
`obtain` does; a field of the skeleton never refers to them (it is closed), and frame data may,
by index.

## Redundant fields

Every field of a skeleton is emitted where the term records it, as a rule's argument or a
binder's type; a field the term records only through others is computed again from them and
compared. A statement at a variable must be its motive applied there (`Term.appliedTo`): the
goal a `Let` leaves, a chosen witness's property, a definition's property and uniqueness, and the
instance a `Take t` leaves, whose motive the frame gives, as Lean's instantiation of the rule's
premise reduces it. The statement of a unique witness's uniqueness must be the one
`Rule.takeUnique` states; `closesSymm`'s claim must be its goal turned round; a chain's
statements must be the relations its combinations record; `defineBy`'s obligation must be what
the value's construction contains, its proof at each of the construction's arguments, projected,
as ArtaReader's elaborator builds it (`buildFromFunction`); and `wlog`'s reduction goal's premises
must be the statement its branch proves and the hypothesis the reduction binds.

Rebound routes are recomputed from the original eliminator application and each branch's
bound-variable path. Their stored base arity is additionally checked against the actual kernel
declaration by the certification boundary. A prepared branch's equality-proof list is
recomputed along the exact proof-hole path of its reduction frame; the wrapper is refused
outside that branch. No equality appearing only in a type contributes dependence.

## Names

The model's binders keep Lean's names, so every name a skeleton gives a
binder, `Bind.name`, the names of `restated`, a replay's `let`s, is emitted as the name of the
binder it names, and the check confirms it is the proof's. A binder the skeleton does not name,
a claim's `this`, a chosen witness, `Define x`'s `x`, takes the frame's name: the relation names
those as the text does, and never reads the proof's name for them. A statement the embedding
computes again and compares, a unique witness's uniqueness or `wlog`'s symmetry, binds names of
its own, so it is compared up to names (`Term.alphaEq`): the relation reads such a statement by
`conv`, which is α-equivalence and more.

## What the term model cannot check

The model has no types of types, so these fields of a skeleton are not checked by the
embedding: whether a binder is a fact (`Bind.fact`) or an induction
hypothesis (`Bind.inductionHypothesis`); which variables a split, a substitution, or an unfolding
erases (`erased`), which the term records only through the glue's reverted arguments; the
constructor a branch is for (`Branch.constructor`), a fact of the eliminator's type; the
statement of a definition by formula's obligation when the construction has only one, which the
term records only as the type of the constructor's argument; whether a construction requires
anything at all; the conclusion of `wlog`'s reduction goal; and where the branches of an
eliminator's application begin among its arguments.

At the runtime certification boundary, `Metadata.checkCaseValues` additionally authenticates
ordinary structural branch constructors and their stored values against the actual kernel
eliminator application and its declaration environment. This check is separate from pure
denotation. Other fields above retain their explicitly documented boundary checks.
-/

namespace ArtaSemantics

namespace Term

/-- `f a₁ … aₖ`. -/
def apps (f : Term) (args : List Term) : Term := args.foldl .app f

/-- The constant `c`. -/
def const (c : Lean.Name) : Term := .ref (.const c)

/-- The rule `Arta.Rule.r`, as a constant. -/
def rule (r : String) : Term := const (.str (.str (.str .anonymous "Arta") "Rule") r)

/-- The numeral `k : ℕ` as Lean elaborates it, `@OfNat.ofNat ℕ k (instOfNatNat k)`: the case
number `Rule.case` records. -/
def numeral (k : Nat) : Term :=
  apps (const `OfNat.ofNat) [const `Nat, .natLit k, .app (const `instOfNatNat) (.natLit k)]

/-- `@Eq.refl α a`. -/
def refl (α a : Term) : Term := apps (const `Eq.refl) [α, a]

/-- `@Membership.mem α γ inst S a`: `a ∈ S`. -/
def mem (α γ inst S a : Term) : Term := apps (const `Membership.mem) [α, γ, inst, S, a]

/-- Whether a name is that of a rule of ArtaReader, `Arta.Rule.r`. -/
def isRuleName : Lean.Name → Bool
  | .str (.str (.str .anonymous "Arta") "Rule") _ => true
  | _ => false

/-- The name of a hole in glue. Not a declaration; a kernel term mentions no such constant. -/
def holeName : Lean.Name := `ArtaSemantics.Term.hole

/-- The hole where glue takes a node's `i`-th part. -/
def hole (i : Nat) : Term := .app (const holeName) (.natLit i)

/-- Every constant `e` mentions, whether or not its bindings are used. -/
def constants : Term → List Lean.Name
  | .ref (.const c) => [c]
  | .ref (.fvar _) | .bvar _ | .natLit _ | .strLit _ | .sort => []
  | .app f a => f.constants ++ a.constants
  | .lam _ t b | .pi _ t b => t.constants ++ b.constants
  | .letE _ t v b => t.constants ++ v.constants ++ b.constants
  | .proj _ _ e => e.constants

/-- Whether `e` may be glue: it mentions no rule of ArtaReader but `Rule.restated`, which marks a
hypothesis's proof where a tactic restated it. -/
def isGlue (e : Term) : Bool :=
  e.constants.all fun c =>
    !isRuleName c || c == .str (.str (.str .anonymous "Arta") "Rule") "restated"

/-- The holes `e` has, by number, as often as they occur. -/
def holes : Term → List Nat
  | .app (.ref (.const c)) (.natLit i) => if c == holeName then [i] else []
  | .ref _ | .bvar _ | .natLit _ | .strLit _ | .sort => []
  | .app f a => f.holes ++ a.holes
  | .lam _ t b | .pi _ t b => t.holes ++ b.holes
  | .letE _ t v b => t.holes ++ v.holes ++ b.holes
  | .proj _ _ e => e.holes

/-- `e` with each hole `i` replaced by `parts[i]`, as it is, under whatever binders of `e` the
hole is: a part is placed, not shifted. -/
def plugIn (parts : List Term) : Term → Term
  | e@(.app (.ref (.const c)) (.natLit i)) => if c == holeName then parts[i]?.getD e else e
  | e@(.ref _) | e@(.bvar _) | e@(.natLit _) | e@(.strLit _) | e@.sort => e
  | .app f a => .app (plugIn parts f) (plugIn parts a)
  | .lam n t b => .lam n (plugIn parts t) (plugIn parts b)
  | .pi n t b => .pi n (plugIn parts t) (plugIn parts b)
  | .letE n t v b => .letE n (plugIn parts t) (plugIn parts v) (plugIn parts b)
  | .proj s k e => .proj s k (plugIn parts e)

/-- The glue `glue` with `parts` in its holes: if it is glue (`isGlue`), each of its holes is
one of `parts`, and each of `parts` has a hole, so that no part goes unchecked. -/
def plug (glue : Term) (parts : List Term) : Option Term :=
  let holes := glue.holes
  if glue.isGlue && holes.all (· < parts.length) &&
      (List.range parts.length).all (holes.contains ·) then
    some (glue.plugIn parts)
  else none

/-- Whether `e` has no bound variable that no binder of `e` binds, under `depth` binders. -/
def closedUnder : Nat → Term → Bool
  | d, .bvar i => i < d
  | _, .ref _ | _, .natLit _ | _, .strLit _ | _, .sort => true
  | d, .app f a => closedUnder d f && closedUnder d a
  | d, .lam _ t b | d, .pi _ t b => closedUnder d t && closedUnder (d + 1) b
  | d, .letE _ t v b => closedUnder d t && closedUnder d v && closedUnder (d + 1) b
  | d, .proj _ _ e => closedUnder d e

/-- The closure check with one immutable cache for this traversal. -/
def closedUnderWalk (depth : Nat) : (term : Term) →
    Squash (Memo.Table closedUnder) → Memo.Result closedUnder depth term
  | term, table => Memo.compute closedUnder depth term table fun seen =>
    match term with
    | .app f a =>
      let wf := closedUnderWalk depth f seen
      let wa := closedUnderWalk depth a wf.2
      (⟨wf.1.1 && wa.1.1, by simp only [closedUnder, wf.1.2, wa.1.2]⟩, wa.2)
    | .lam _ type body | .pi _ type body =>
      let wt := closedUnderWalk depth type seen
      let wb := closedUnderWalk (depth + 1) body wt.2
      (⟨wt.1.1 && wb.1.1, by simp only [closedUnder, wt.1.2, wb.1.2]⟩, wb.2)
    | .letE _ type val body =>
      let wt := closedUnderWalk depth type seen
      let wv := closedUnderWalk depth val wt.2
      let wb := closedUnderWalk (depth + 1) body wv.2
      (⟨wt.1.1 && wv.1.1 && wb.1.1,
        by simp only [closedUnder, wt.1.2, wv.1.2, wb.1.2]⟩, wb.2)
    | .proj _ _ body =>
      let wb := closedUnderWalk depth body seen
      (⟨wb.1.1, by simp only [closedUnder, wb.1.2]⟩, wb.2)
    | .ref reference => (⟨closedUnder depth (.ref reference), rfl⟩, seen)
    | .bvar index => (⟨closedUnder depth (.bvar index), rfl⟩, seen)
    | .natLit n => (⟨closedUnder depth (.natLit n), rfl⟩, seen)
    | .strLit text => (⟨closedUnder depth (.strLit text), rfl⟩, seen)
    | .sort => (⟨closedUnder depth (.sort), rfl⟩, seen)

def closedUnderShared (depth : Nat) (term : Term) : Bool :=
  (closedUnderWalk depth term (Squash.mk (Memo.Table.empty closedUnder))).1.1

@[csimp] theorem closedUnder_eq_shared : @closedUnder = @closedUnderShared := by
  funext depth term
  exact (closedUnderWalk depth term (Squash.mk (Memo.Table.empty closedUnder))).1.2.symm

/-- Whether `e` is closed: every bound variable of it bound in it. What a skeleton records is,
since a node binds its variables as the context's next ones. -/
def closed (e : Term) : Bool := closedUnder 0 e

/-- A motive applied to `value`, as a rule's premise states it once the motive is substituted:
a function's body at `value`, as Lean's instantiation of a rule's type beta-reduces it, or, for
an η-reduced motive, as `Membership.mem S` for `fun x => x ∈ S`, the application.
An argument under a constructor binder is lifted beneath the motive's own binders. -/
def appliedTo (motive value : Term) : Term :=
  match motive with
  | .lam _ _ body => Term.instantiateOpen value 0 body
  | m => .app m value

/-- `fun (x₀ : t₀) … (xₖ : tₖ) => body`, each binder named as given, for `body` and the types in
the context where `x₀` is the variable `next`, `x₁` the one after, and so on: each variable made
the bound variable of its binder. -/
def lams : List (Lean.Name × Term) → Nat → Term → Term
  | [], _, body => body
  | (n, t) :: ts, next, body => .lam n t ((lams ts (next + 1) body).abstract next)

/-- Whether `a` and `b` are the same term up to their binders' names, which the relation never
reads: how the embedding compares a statement it computes again, whose binders it names
itself, with the one a node records. -/
def alphaEq : Term → Term → Bool
  | .app f a, .app g b => alphaEq f g && alphaEq a b
  | .lam _ t a, .lam _ u b | .pi _ t a, .pi _ u b => alphaEq t u && alphaEq a b
  | .letE _ t v a, .letE _ u w b => alphaEq t u && alphaEq v w && alphaEq a b
  | .proj s i a, .proj t j b => s == t && i == j && alphaEq a b
  | a, b => a == b

end Term

open Term in
/-- What a branch, a proof under binders, or `wlog`'s branch binds, as Lean binds it: each
variable with `fun` (or, for `lambda := false`, `∀`), and a definition, a binder with a value
(`Bind.value?`), with `let`; each binder named as the skeleton names it, which the check of the
extraction thereby confirms. -/
def Bind.bindAll (lambda : Bool) : List Bind → Nat → Term → Term
  | [], _, body => body
  | b :: bs, next, body =>
    let inner := (Bind.bindAll lambda bs (next + 1) body).abstract next
    match b.value? with
    | some value => .letE b.name b.type value inner
    | none => if lambda then .lam b.name b.type inner else .pi b.name b.type inner

/-- Whether what each of `binds` records is closed. -/
def Bind.allClosed (binds : List Bind) : Bool :=
  binds.all fun b => b.type.closed && b.value?.all Term.closed && b.restated?.all Term.closed

/-- What of a kernel term a skeleton does not record, node by node: the data `Skeleton.toTermAt`
reads at each node, the names of the binders it emits that the skeleton does not name, and a
frame for each of the node's parts, in the order `toTermAt` lists. Built by the extraction, and
never read by the relation. -/
inductive ProofFrame where
  | mk (data : List Term) (names : List Lean.Name) (parts : List ProofFrame)
  deriving Inhabited

namespace ProofFrame

/-- A frame with nothing in it. -/
def empty : ProofFrame := .mk [] [] []

/-- The datum at `i`. -/
def datum? : ProofFrame → Nat → Option Term
  | .mk data _ _, i => data[i]?

/-- The data. -/
def data : ProofFrame → List Term
  | .mk data _ _ => data

/-- The binder name at `i`. -/
def name? : ProofFrame → Nat → Option Lean.Name
  | .mk _ names _, i => names[i]?

/-- The binder named at `name`, of the type at `type`. -/
def binder? (f : ProofFrame) (name type : Nat) : Option (Lean.Name × Term) :=
  return (← f.name? name, ← f.datum? type)

/-- The frame of the part at `i`, or an empty one. -/
def part : ProofFrame → Nat → ProofFrame
  | .mk _ _ parts, i => parts.getD i empty

/-- The frames of the parts. -/
def parts : ProofFrame → List ProofFrame
  | .mk _ _ parts => parts

end ProofFrame


open Term

/-- Each of `terms` closed. -/
def allClosed (terms : List Term) : Bool := terms.all Term.closed

/-- The statements a chain's combination records for its two links, from its rule and implicit
arguments, as `ArtaReader/Rules.lean` states them: `r a b` and `s b c` for `Rule.chain`; `a = b` and
`b ∈ S` for `Rule.chainMem`; `x ∈ S` and `S = T` for `Rule.chainMemEq`; `x ∈ S` and `r S T` for
`Rule.chainMemWithin`. -/
def chainStatements (head : Term) (args : List Term) : Option (Term × Term) :=
  if head == rule "chain" then
    match args with
    | [_, _, _, r, s, _, _, a, b, c] => some (apps r [a, b], apps s [b, c])
    | _ => none
  else if head == rule "chainMem" then
    match args with
    | [α, γ, inst, a, b, S] => some (.eq α a b, mem α γ inst S b)
    | _ => none
  else if head == rule "chainMemEq" then
    match args with
    | [α, γ, inst, x, S, T] => some (mem α γ inst S x, .eq γ S T)
    | _ => none
  else if head == rule "chainMemWithin" then
    match args with
    | [α, γ, inst, x, S, T, r, _] => some (mem α γ inst S x, apps r [S, T])
    | _ => none
  else none

/-- The projections of `proof`, a proof of `φ`, onto the conjuncts `a₁ ∧ (a₂ ∧ … aₖ)` of `φ`, as
ArtaReader's elaborator gives a constructor each of its obligations (`buildFromFunction`):
`@And.left a₁ _ proof`, `@And.left a₂ _ (@And.right a₁ _ proof)`, …, and the last
`@And.right aₖ₋₁ aₖ …`; for an `φ` that is not a conjunction, `proof` itself. -/
def obligationProofs : Term → Term → List Term
  | .app (.app (.ref (.const `And)) a) b, proof =>
    apps (const `And.left) [a, b, proof] :: obligationProofs b (apps (const `And.right) [a, b, proof])
  | _, proof => [proof]

/-- Whether `part` occurs in `e`. -/
def Term.contains (e part : Term) : Bool :=
  e == part || match e with
    | .app f a => f.contains part || a.contains part
    | .lam _ t b | .pi _ t b => t.contains part || b.contains part
    | .letE _ t v b => t.contains part || v.contains part || b.contains part
    | .proj _ _ x => x.contains part
    | .ref _ | .bvar _ | .natLit _ | .strLit _ | .sort => false

/-- A chain's term: its links' proofs combined, from the first, by the combinations `fs`
records, innermost first, each combination's statements for its links the chain's
(`chainStatements`): the first link's the innermost's left, and each later link's the right of
the combination that adds it. -/
def combineLinks (fs : List ProofFrame) (statements proofs : List Term) : Option Term :=
  match statements, proofs with
  | first :: rest, p :: ps => go fs (some first) p rest ps
  | _, _ => none
where
  /-- `acc` the combination so far, and `left?` the statement its left link must have, if it is
  a link. -/
  go : List ProofFrame → Option Term → Term → List Term → List Term → Option Term
    | [], _, acc, [], [] => some acc
    | f :: fs, left?, acc, s :: ss, p :: ps => do
      let head :: args := f.data | none
      let (left, right) ← chainStatements head args
      guard (left?.all (· == left) && s == right)
      go fs none (apps head (args ++ [acc, p])) ss ps
    | _, _, _, _, _ => none

/-- The number of binders a path binds (`Bind.path`). -/
def Bind.pathLength : List Term → Nat
  | [] => 0
  | .natLit m :: path => m + Bind.pathLength path
  | _ :: path => Bind.pathLength path

/-- `inner`, in the context where `binds` are the variables from `next`, bound along `path`: each
`.natLit m` of the path binds the next `m` of `binds` (`Bind.bindAll`), and each other term of it
is glue around the rest, at its one hole; the path binds every one of `binds`. What a branch binds
on its way to its case's mark and on to its text, through the casts and the unification Lean's
case analysis builds between its binders. -/
def Bind.path : List Term → List Bind → Nat → Term → Option Term
  | [], [], _, inner => some inner
  | [], _ :: _, _, _ => none
  | .natLit m :: path, binds, next, inner => do
    guard (0 < m && m ≤ binds.length && (binds.take m).all (·.restated?.isNone))
    let rest ← Bind.path path (binds.drop m) (next + m) inner
    return Bind.bindAll true (binds.take m) next rest
  | marked@(.app (.app (.ref (.const `Arta.Rule.restated)) statement) _) :: path,
      b :: binds, next, inner => do
    -- Native validation binds a marked hypothesis again after its case reduction. The
    -- kernel has already beta-reduced that binder: expand its exact marked value here.
    guard (b.fact && !b.inductionHypothesis && b.value?.isNone &&
      b.type == statement && b.restated? == some marked && marked.closed)
    let rest ← Bind.path path binds (next + 1) inner
    guard (uses [] rest (.fvar next))
    return (rest.abstract next).instantiate marked
  | glue :: path, binds, next, inner => do
    plug glue [← Bind.path path binds next inner]

/-- A structural fold over a proof-hole path, retaining each argument's own already-folded
path. This keeps transport projection kernel-computable without well-founded recursion. -/
structure TransportView where
  head? : Option Lean.Name := none
  args : List (Term × Bool × List Term) := []
  hole : Bool := false
  proofs : List Term := []

/-- The actual equality argument of a recognized transport, together with the proofs
preparing its base. The other arguments are types and do not contribute. -/
def transportAtRoot (head? : Option Lean.Name) (args : List (Term × Bool × List Term)) :
    Option (List Term) :=
  match head?, args with
  | some c, [_, _, (equality, _, _), (_, hole, proofs)] =>
    if c == `Eq.mp || c == `Eq.mpr then some (if hole then equality :: proofs else []) else none
  | some c, [_, _, _, (_, hole, proofs), (middle, _, _), (last, lastHole, lastProofs)] =>
    if c == `Eq.rec || c == `Eq.ndrec then some (if hole then last :: proofs else [])
    else if c == `Eq.recOn || c == `Eq.casesOn then
      some (if lastHole then middle :: lastProofs else [])
    else none
  | _, _ => none

/-- Only paths to the actual proof hole contribute. An equality appearing in a type or
elsewhere off that path gives no preparation evidence. -/
def transportView : Term → TransportView
  | .ref (.const c) => { head? := some c }
  | .app f a =>
    let fv := transportView f
    let av := transportView a
    let args := fv.args ++ [(a, av.hole, av.proofs)]
    let hole := match fv.head?, args with
      | some c, [(.natLit 0, _, _)] => c == Term.holeName
      | _, _ => fv.hole || av.hole
    { head? := fv.head?, args, hole,
      proofs := (transportAtRoot fv.head? args).getD
        ((if fv.hole then fv.proofs else []) ++ (if av.hole then av.proofs else [])) }
  | .lam _ _ b => let bv := transportView b; { hole := bv.hole, proofs := bv.proofs }
  | .letE _ _ v b =>
    let vv := transportView v
    let bv := transportView b
    { hole := vv.hole || bv.hole, proofs := vv.proofs ++ bv.proofs }
  | .proj _ _ e => let ev := transportView e; { hole := ev.hole, proofs := ev.proofs }
  | _ => {}

/-- Equality-proof arguments on the actual transport path to the proof hole. -/
def transportProofs (t : Term) : List Term := (transportView t).proofs

/-- Actual proofs consumed before a branch's written text: transports fixed by its
after-case path, and the kernel proof of `Rule.omitted` when the whole case is omitted.
The latter still carries dependence, even though its source has no case body. -/
def branchPreparations (frame : ProofFrame) (body : Skeleton) : List Term :=
  let transports := match frame.data with
    | [_, mark] => if mark == Term.rule "reduced" then
        (frame.part 2).data.flatMap (fun t => match t with
          | .app (.app (.ref (.const `Arta.Rule.restated)) _) proof => [proof]
          | t => transportProofs t) else []
    | _ => []
  let omitted := match body, (frame.part 0).data with
    | .omitted, [_, proof] => [proof]
    | _, _ => []
  transports ++ omitted

/-- Arguments applied to the exact proof hole, possibly after transporting that proof.
Only the proof argument of the standard equality transports is transparent. An application
elsewhere in a frame, or a hole appearing only in a type, supplies no arguments. -/
def pathArguments : Term → Option (List Term)
  | .app f a =>
    let applied := (pathArguments f).map (· ++ [a])
    match f, a with
    | .ref (.const name), .natLit 0 =>
      if name == Term.holeName then some [] else applied
    | .app (.app (.app (.ref (.const name)) _) _) _, proof =>
      if name == `Eq.mp || name == `Eq.mpr then pathArguments proof else applied
    | .app (.app (.app (.app (.app (.ref (.const name)) _) _) _) proof) _, last =>
      if name == `Eq.rec || name == `Eq.ndrec then pathArguments proof
      else if name == `Eq.recOn || name == `Eq.casesOn then pathArguments last
      else applied
    | _, _ => applied
  | _ => none

/-- Actual arguments bind lambdas in order; local definitions retain their own values and
consume no argument. Only closed sources from an earlier scope can carry a route. -/
def Bind.argumentRoutes (branch : Nat) : Nat → List Bind → List Term →
    List ReboundRoute × List Term
  | _, [], args => ([], args)
  | next, b :: binds, args =>
    let (source?, args) := match b.value? with
      | some value => (some value, args)
      | none => (args.head?, args.tail)
    let (more, remaining) := Bind.argumentRoutes branch (next + 1) binds args
    let own := source?.toList.filterMap fun source =>
      if source.closed && source.holes.isEmpty && source.fvars.all (· < next) then
        some { branch, binder := next, source } else none
    (own ++ more, remaining)

/-- Exact arguments supplying a substitution's restated binders. Only the proof-hole path
through standard equality transports is transparent; unrelated frame terms supply no route. -/
def substitutionRoutes (next : Nat) (glue : Term) (restated : List Bind) : List ReboundRoute :=
  (Bind.argumentRoutes 0 next restated ((pathArguments glue).getD [])).1

/-- Dependency routes along the same binder segments as `Bind.path`. A glue segment may
apply the inner proof to arguments; the following lambda segment consumes those arguments
in order. Unknown glue establishes no incoming argument route. -/
def Bind.pathRoutes (branch : Nat) : List Term → List Bind → Nat → List Term →
    Option (List ReboundRoute)
  | [], [], _, _ => some []
  | [], _ :: _, _, _ => none
  | .natLit m :: path, binds, next, args => do
    guard (0 < m && m ≤ binds.length && (binds.take m).all (·.restated?.isNone))
    let (own, remaining) := Bind.argumentRoutes branch next (binds.take m) args
    let more ← Bind.pathRoutes branch path (binds.drop m) (next + m) remaining
    return own ++ more
  | marked@(.app (.app (.ref (.const `Arta.Rule.restated)) statement) _) :: path,
      b :: binds, next, args => do
    guard (b.fact && !b.inductionHypothesis && b.value?.isNone &&
      b.type == statement && b.restated? == some marked && marked.closed)
    let more ← Bind.pathRoutes branch path binds (next + 1) args
    return (if marked.fvars.all (· < next) then [{ branch, binder := next, source := marked }]
      else []) ++ more
  | glue :: path, binds, next, args =>
    Bind.pathRoutes branch path binds next
      ((pathArguments glue).map (· ++ args) |>.getD [])

/-- `route` inserted into `routes`, which are in order of binder, after every route whose binder is
no later than its own. -/
def ReboundRoute.insertByBinder (route : ReboundRoute) : List ReboundRoute → List ReboundRoute
  | [] => [route]
  | r :: rs => if r.binder ≤ route.binder then r :: route.insertByBinder rs else route :: r :: rs

/-- Routes in order of binder, routes with the same binder kept in their order: what the stable
`mergeSort` gives, but by insertion, which is structural. `List.mergeSort` is defined by well-founded recursion,
which the kernel does not reduce, so a `decide +kernel` reaching `reboundRoutes` would stall on it. -/
def ReboundRoute.sortByBinder (routes : List ReboundRoute) : List ReboundRoute :=
  routes.foldl (fun sorted route => route.insertByBinder sorted) []

/-- The exact branch binders fed by arguments after an eliminator's declared arity, and by
the administrative applications along each branch's actual binder paths.
The arity is checked separately against the kernel declaration. The frame fixes every
argument and the paths fix each binder's position; nothing is inferred from goal formulas. -/
def reboundRoutes (next arity : Nat) (args : List Term) (branches : List Branch)
    (frames : List ProofFrame) : Option (List ReboundRoute) := do
  guard (arity ≤ args.length && branches.length = frames.length)
  let after := args.drop arity
  let indexed : List ((Branch × ProofFrame) × Nat) := (branches.zip frames).zipIdx
  let rows ← indexed.mapM fun item => do
    let branch := item.2
    let frame := item.1.2
    let .mk _ binds _ _ := item.1.1
    let inside := (frame.part 4).data
    let (before, through) : List Term × List Term :=
      match (frame.part 1).data, (frame.part 2).data, inside with
      | [], [], [] => (if binds.isEmpty then [] else [.natLit binds.length], [])
      | before, through, _ => (before, through)
    let bound := Bind.pathLength before
    let internal := Bind.pathLength inside
    guard (bound + internal ≤ binds.length)
    let middle := binds.length - bound - internal
    let incoming := ((binds.take bound).zipIdx.filter fun item => item.1.value?.isNone).map
      (fun item => next + item.2)
    -- A suffix of outer arguments identifies binders only along one uninterrupted
    -- pre-case binder segment. Transport glue can apply later segments to different
    -- arguments, and indexed unification can leave result lambdas after the case mark.
    -- In either case retain exact internal routes without guessing an outer suffix.
    let simpleBefore := before == [.natLit bound]
    let laterLambdas := (binds.drop bound).any fun b => b.value?.isNone && b.restated?.isNone
    let outer := if simpleBefore && !laterLambdas && after.length ≤ incoming.length then
      (incoming.drop (incoming.length - after.length)).zip after |>.map
        (fun (binder, source) => ({ branch, binder, source } : ReboundRoute))
      else []
    let first ← Bind.pathRoutes branch before (binds.take bound) next []
    let second ← Bind.pathRoutes branch through ((binds.drop bound).take middle)
      (next + bound) []
    let third ← Bind.pathRoutes branch inside (binds.drop (bound + middle))
      (next + bound + middle) []
    let routes : List ReboundRoute :=
      ReboundRoute.sortByBinder (outer ++ first ++ second ++ third)
    guard ((routes.map fun (route : ReboundRoute) => route.binder).Nodup)
    return routes
  return rows.flatten

/-- The value of a strong induction before its step generalizes source variables. Expression
induction first obtains its value by eliminating an actual `Exists.intro`; resolve only that
exact administrative wrapper, with the original value read under its two binders. The entire
wrapper still embeds independently as part of the original kernel proof. -/
def strongInductionValue (glue value : Term) : Option Term := do
  let original ← if glue == Term.hole 0 then some value else
    match glue with
    | .app (.app (.app (.app (.app (.ref (.const `Exists.casesOn)) _) _) _) major) minor =>
      match major, minor with
      | .app (.app (.app (.app (.ref (.const `Exists.intro)) _) _) witness) proof,
          .lam _ _ (.lam _ _ body) => do
        guard (body == Term.hole 0 && witness.closed && proof.closed)
        some (value.instantiateAll [witness, proof])
      | _, _ => none
    | _ => none
  guard original.closed
  return original

/-- Strong induction's generalized arguments feed the final binders of its step.
Resolve the same administrative obtain wrapper as its original induction value; the embedding
compares these routes with its actual application frame before they may count as dependence. -/
def strongInductionRoutes (next : Nat) (glue : Term) (post : List Term) (branch : Branch) :
    Option (List ReboundRoute) := do
  let .mk _ binds _ _ := branch
  guard (post.length ≤ binds.length)
  let sources ← post.mapM (strongInductionValue glue)
  return sources.zipIdx.map fun (source, i) =>
    { branch := 0, binder := next + binds.length - post.length + i, source }

/-- The positive and negative branches of Mathlib's `wlog` proof. Lean 4.35 changed
`MVarId.byCases` to apply `Classical.byCases` directly. -/
def wlogBranches {α : Type} : Lean.Name → List α → Option (α × α)
  | ``Or.casesOn, [_, _, _, _, positive, negative]
  | ``Classical.byCases, [_, _, positive, negative] => some (positive, negative)
  | _, _ => none

/-- Arguments that Mathlib's wlog actually supplies to its positive branch. Only the
original context's closed values carry dependence out of that branch; its fresh supposition
cannot. Definitions among the binders retain their values after earlier arguments are read. -/
def wlogRoutes (next : Nat) (glue : Term) (binds : List Bind) : Option (List ReboundRoute) := do
  let (.ref (.const head), args) := glue.citationSpine []
    | none
  let (positive, negative) ← wlogBranches head args
  guard (negative == Term.hole 1)
  let .lam _ _ applied := positive | none
  let (.ref (.const head), .natLit 0 :: args) := applied.citationSpine [] | none
  guard (head == Term.holeName && args.length = binds.countP (·.value?.isNone))
  let mut remaining := args
  let mut routes : List ReboundRoute := []
  for (binder, i) in binds.zipIdx do
    let source ← match binder.value? with
      | some value => pure (routes.reverse.foldl (init := value) fun t route =>
          (t.abstract route.binder).instantiate route.source)
      | none => do
        let some source := remaining.head? | none
        remaining := remaining.tail
        pure source
    if source.closed && source.fvars.all (· < next) then
      routes := routes ++ [{ branch := 0, binder := next + i, source }]
  return routes

/-- `inner` with `binds` bound along `path` (`Bind.path`), or all at once if the path is empty. -/
def Bind.pathOrAll (path : List Term) (binds : List Bind) (next : Nat) (inner : Term) :
    Option Term :=
  if path.isEmpty then some (Bind.bindAll true binds next inner) else Bind.path path binds next inner

/-- `let x₀ : t₀ := v₀; …; body`, each `let` named as given, for `body`, the types, and the values
in the context where `x₀` is the variable `next`: a replay's `let`s. -/
def letsTerm : List (Lean.Name × Term × Term) → Nat → Term → Term
  | [], _, body => body
  | (n, t, v) :: more, next, body => .letE n t v ((letsTerm more (next + 1) body).abstract next)

/-- The `Or.elim`s that take apart the disjunction `statement`, proved by `h`, into its cases'
terms `tails`, in the context where the variable `next` is the next, as ArtaReader splits `p ∨ q ∨ …`
(`splitDisjunction`): its first disjunct and the rest; the rest bound, the binder at `depth` of
each later case, the same in each, and taken apart in turn; its last two cases its last two
disjuncts. -/
def orElims (goal : Term) : Nat → Nat → Term → Term → List Branch → List Term → Option Term
  | _, _, .app (.app (.ref (.const `Or)) a) b, h, [_, _], [left, right] =>
    some (apps (const `Or.elim) [a, b, goal, h, left, right])
  | next, depth, .app (.app (.ref (.const `Or)) a) b, h, _ :: later, left :: tails => do
    let .mk _ binds _ _ :: _ := later | none
    let rest ← binds[depth]?
    guard (rest.value?.isNone && later.all fun | .mk _ bs _ _ => bs[depth]? == some rest)
    let inner ← orElims goal (next + 1) (depth + 1) b (.ref (.fvar next)) later tails
    return apps (const `Or.elim)
      [a, b, goal, h, left, .lam rest.name rest.type (inner.abstract next)]
  | _, _, _, _, _, _ => none

/-- That `t` is the only value of `α` with the bound `bound` and the property `motive`, `∀ y, R y ∧
P y → y = t`, as `Rule.takeUniqueBounded` states its uniqueness, its binders anonymous. -/
def uniqueBoundedAt (α bound motive t : Term) : Term :=
  .pi .anonymous α (.pi .anonymous (.and (bound.appliedTo (.bvar 0)) (motive.appliedTo (.bvar 0)))
    (.eq α (.bvar 1) t))

/-- Whether `head` is the rule a split of `kind` applies: `Rule.structural`, `Rule.structuralAt`,
`Rule.casesOf`, `Rule.inversion`, or `Rule.computation`. -/
def splitRule (kind : SplitKind) (head : Term) : Bool :=
  match kind with
  | .induction => head == rule "structural"
  | .inductionAt => head == rule "structuralAt"
  | .cases => head == rule "casesOf"
  | .inversion => head == rule "inversion"
  | .computation => head == rule "computation"
  | .simultaneous _ => head == rule "simultaneous"
  | .simultaneousParts _ _ => head == rule "simultaneousParts"
  | .disjunction => false

/-- That `t` is the only value of `α` with the property `motive`, `∀ y, motive y → y = t`, as
`Rule.takeUnique` states its uniqueness: what a unique witness's uniqueness is, its binders
anonymous (compared up to names, `Term.alphaEq`). -/
def uniqueAt (α motive t : Term) : Term :=
  .pi .anonymous α (.pi .anonymous (motive.appliedTo (.bvar 0)) (.eq α (.bvar 1) t))

/-- A direction of an equivalence, `hypothesis → conclusion`, whose proof `body` is in the
context with the hypothesis the variable `next`: bound with `fun`, at the type and name its frame
gives, or supposed, `Rule.suppose` then the binder (its frame's data `Rule.suppose` and the
type). -/
def direction (next : Nat) (hypothesis conclusion body : Term) (d : ProofFrame) : Option Term := do
  let name ← d.name? 0
  match d.data with
  | [binder] => return lams [(name, binder)] next body
  | [suppose, binder] =>
    guard (suppose == rule "suppose")
    return apps (rule "suppose") [hypothesis, conclusion, lams [(name, binder)] next body]
  | _ => none

/-- The original goal of a marked case, rather than the goal after a second mark. The
frame is independently embedded; a loose administrative binder cannot become a source goal. -/
def originalCaseGoal? (branch : Branch) (frame : ProofFrame) : Option Term :=
  let .mk _ _ goal _ := branch
  let original? := match frame.data with
    | [] => some goal
    | [original, mark] =>
      if mark == rule "reduced" || mark == rule "unified" then some original else none
    | _ => none
  original?.filter Term.closed

/-- Every branch, including an omitted one, retains its own original goal's position. -/
def originalCaseGoals (branches : List Branch) (frames : List ProofFrame) : List (Option Term) :=
  branches.zipIdx.map fun (branch, i) => originalCaseGoal? branch (frames[i]?.getD .empty)

/-- Absent metadata supports no goal-change witness. Present metadata must match every
original case goal, in order; unsupported split kinds cannot carry it. -/
def caseGoalsValid (kind : SplitKind) (goals : List (Option Term))
    (branches : List Branch) (frames : List ProofFrame) : Bool :=
  goals.isEmpty || ((kind == .cases || kind == .inversion) &&
    goals == originalCaseGoals branches frames && goals.all (fun goal => goal.all Term.closed))

mutual

/-- The term the skeleton `s` denotes, its next variable `next` (the length of its context), with
the frame `f`; or none, if a field the term records twice disagrees with the term, or the frame
does not fit. Each node's rule application is rebuilt from the node's fields as
`ArtaReader/Rules.lean` states the rule, and each variable a node binds, the context's next, made
the bound variable of its binder.

The frame's data and names, by node (and its parts, in order, after the node's own). A variable
a rule's premise binds is bound at the type and with the name the frame gives, as Lean's `intro`
binds it at the type the text states (`fun this : z ∈ S` for the hypothesis `z ∈ {x | 0 < x}`, `Fin 0` for
`Fin [].length`), which the kernel requires to be the premise's up to unfolding; the relation
reads the premise's own statement, the rule's argument, which the node records. A motive (the
`P` of `∀ x, P x`, `∃ x, P x`) is the frame's too, and the statement the node records at a
variable must be it applied there (`Term.appliedTo`).
- a leaf, a closing claim, `It suffices`, a restatement, a proof under binders: none; their
  parts' frames.
- a claim, a contradiction, `Suppose` (of each kind), the case supposed, the parts of a
  conjunction: the type its fact is bound at, and its name.
- `because`: the goal, which the move after the reason proves too, and the type the reason is
  bound at; its name; the move's frame.
- `choose`: the property's motive, then the types the witness and its property are bound at;
  their names.
- `Let`: the goal's motive and the type the variable is bound at; `Let x ∈ S`: the property's
  motive, the goal's, and the types the variable and its property are bound at; their names.
- `define`: the goal; the names of the variable and of its equation. `defineFact`: the fact's
  name.
- `defineBy`: the goal, the proof that the value has its property, and the types the value and its
  property are bound at, and their names; the frames of the body and of the obligation's proof.
  `defineUnique`: the goal, and the types the value, its uniqueness, and its property are bound
  at, and their names.
- `take`: the existential's type and its motive; the frames of the body and of the uniqueness.
  `takeBounded`: the existential's type, its bound's motive, and its property's; the frames of
  the bound's proof, the body, and the uniqueness.
- `iff`: a frame for each direction, whose data are the type its hypothesis is bound at, for a
  direction that binds it with `fun`, or `Rule.suppose` and that type, for one that supposes it,
  and whose name is the hypothesis's. `iffConverse`: the first direction's frame, then the
  converse's.
- `remains`: the rule, `Rule.remainsRight` (the goal the known fact, then the rest) or
  `Rule.remainsLeft`.
- `substitution`: the goal before it and the glue around `Rule.substituted`, its hole the
  restated hypotheses bound around it; the frames of the equation and of the proof.
- `chain`: a frame for each combination, from the innermost, whose data are its rule and the rule's
  implicit arguments; then a frame for each link.
- `split`, by an eliminator: the rule (`Rule.structural`, `Rule.structuralAt`, `Rule.casesOf`,
  `Rule.inversion`, `Rule.computation`, `Rule.simultaneous`), the target's type, the goal, and the
  glue around the eliminator's application; the frame whose data are the eliminator's arguments,
  a hole where each branch is, and, for a simultaneous induction, a hole after them where each of
  its motives is,
  a premise no case of the text takes (one an inversion refutes) among the rest; then a frame
  for each branch (`branchTermAt`).
- `split`, by simultaneous induction proving the goal's parts (`Rule.simultaneousParts`): the rule
  and the glue of the parts' conjunction, its holes the parts, each its recursor applied to the
  arguments of the frame whose data they are, a branch at each hole and a motive at each hole
  after them; then a frame for each branch.
- `split`, by strong induction (`Arta.Rule.induction`): the glue around the rule's application,
  the motive, and the value; the frame of the arguments after the step, as data; the step's,
  whose parts are the body's frame and the path its binders are bound along (`Bind.path`).
- `obtain`, around a split by an eliminator: the split's rule, the target's type, and the goal; the
  frame whose data are the eliminator's arguments, as for a split; the path from the rule to the
  eliminator's application (`Bind.path`), the `obtain` that binds the value and its equation
  among it; then a frame for each branch.
- `disjunction`: the goal; the frames of the proof and of each case (`branchTermAt`). The
  `Or.elim`s are rebuilt from the disjunction (`orElims`).
- `asConjunction`, `implied`, `conditions`: none but `implied`'s goal; their proofs' frames.
- `similarly`: the replay's frame; its `let`s are the node's.
- `statedMotive`: the goal and the name of the hypothesis the rest binds; the frames of the first
  case's proof, the general case's, and the rest's; then the paths the two cases bind along
  (`Bind.path`), as data.
- `unfolding`: the glue around `Rule.unfolded`; the body's frame.
- `omitted`: the goal and the proof.
- `wlog`: the glue Mathlib's `wlog` builds, its hole 0 the branch under the supposition, as a
  function of what it binds, and its hole 1 the reduction given the branch; and the goal under
  the binders, `Rule.withoutLoss`'s. The reduction is a function of the statement the branch
  proves, every variable generalized and the supposition, which must be `reductionGoal`'s first
  premise, its second the hypothesis the reduction binds, as the term binds it; the frames of the
  reduction and of the body. -/
def Skeleton.toTermAt (next : Nat) : Skeleton → ProofFrame → Option Term
  | .prepared .., _ => none
  | .leaf proof, _ => do
    guard proof.closed
    return proof
  | .note claim goal proof rest, f => do
    guard (allClosed [claim, goal])
    let binder ← f.binder? 0 0
    let p ← proof.toTermAt next (f.part 0)
    let r ← rest.toTermAt (next + 1) (f.part 1)
    return apps (rule "note") [claim, goal, p, lams [binder] next r]
  | .closes claim goal proof, f => do
    guard (allClosed [claim, goal])
    let p ← proof.toTermAt next (f.part 0)
    return apps (rule "closes") [claim, goal, refl .sort claim, p]
  | .closesSymm claim goal proof, f => do
    let .app (.app (.app (.ref (.const `Eq)) α) a) b := goal | none
    guard (allClosed [goal] && claim == .eq α b a)
    let p ← proof.toTermAt next (f.part 0)
    return apps (rule "closesSymm") [α, a, b, p]
  | .closesWith claim goal glue proof, f => do
    guard (allClosed [claim, goal, glue])
    let p ← proof.toTermAt next (f.part 0)
    return apps (rule "closesWith") [claim, goal, glue, p]
  | .contradiction claim goal proof absurd, f => do
    guard (allClosed [claim, goal])
    let binder ← f.binder? 0 0
    let p ← proof.toTermAt next (f.part 0)
    let a ← absurd.toTermAt (next + 1) (f.part 1)
    return apps (rule "contradiction") [claim, goal, p, lams [binder] next a]
  | .suffices claim goal reduction body, f => do
    guard (allClosed [claim, goal])
    let red ← reduction.toTermAt next (f.part 0)
    let b ← body.toTermAt next (f.part 1)
    return apps (rule "suffices") [claim, goal, red, b]
  | .choose domain property goal witness rest, f => do
    guard (allClosed [domain, property, goal])
    let motive ← f.datum? 0
    let xBinder ← f.binder? 0 1
    let hBinder ← f.binder? 1 2
    guard (property == motive.appliedTo (.ref (.fvar next)))
    let w ← witness.toTermAt next (f.part 0)
    let r ← rest.toTermAt (next + 2) (f.part 1)
    return apps (rule "choose") [domain, motive, goal, w, lams [xBinder, hBinder] next r]
  | .define type value binder body, f => do
    guard (binder == next)
    guard (allClosed [type, value])
    let goal ← f.datum? 0
    let xName ← f.name? 0
    let equationName ← f.name? 1
    let b ← body.toTermAt (next + 2) (f.part 0)
    let x : Term := .ref (.fvar next)
    let inner := apps (rule "definedAs")
      [type, x, value, refl type x, goal, lams [(equationName, .eq type x value)] (next + 1) b]
    return .letE xName type value (inner.abstract next)
  | .defineFact statement proof binder body, f => do
    guard (binder == next)
    guard (allClosed [statement, proof])
    let name ← f.name? 0
    let b ← body.toTermAt (next + 1) (f.part 0)
    return .letE name statement proof (b.abstract next)
  | .defineBy type spec property value obligation? body, f => do
    guard (allClosed [type, spec, property, value])
    let goal ← f.datum? 0
    let holds ← f.datum? 1
    let xBinder ← f.binder? 0 2
    let hBinder ← f.binder? 1 3
    guard (property == spec.appliedTo (.ref (.fvar next)))
    let b ← body.toTermAt (next + 2) (f.part 0)
    match obligation? with
    | none => pure ()
    | some (φ, proof) =>
      guard φ.closed
      let p ← proof.toTermAt next (f.part 1)
      guard ((obligationProofs φ p).all value.contains)
    return apps (rule "defineBy") [type, goal, spec, value, holds, lams [xBinder, hBinder] next b]
  | .defineUnique type spec uniqueness property witness body, f => do
    guard (allClosed [type, spec, uniqueness, property])
    let goal ← f.datum? 0
    let xBinder ← f.binder? 0 1
    let uBinder ← f.binder? 1 2
    let hBinder ← f.binder? 2 3
    let x : Term := .ref (.fvar next)
    guard (property == spec.appliedTo x && uniqueness.alphaEq (uniqueAt type spec x))
    let w ← witness.toTermAt next (f.part 0)
    let b ← body.toTermAt (next + 3) (f.part 1)
    return apps (rule "defineProperties") [type, goal, spec, w, lams [xBinder, uBinder, hBinder] next b]
  | .take value instantiated body none, f => do
    guard (allClosed [value, instantiated])
    let α ← f.datum? 0
    let motive ← f.datum? 1
    guard (instantiated == motive.appliedTo value)
    let b ← body.toTermAt next (f.part 0)
    return apps (rule "take") [α, motive, value, b]
  | .take value instantiated body (some (uniqueness, uniquenessProof)), f => do
    guard (allClosed [value, instantiated, uniqueness])
    let α ← f.datum? 0
    let motive ← f.datum? 1
    guard (instantiated == motive.appliedTo value)
    guard (uniqueness.alphaEq (uniqueAt α motive value))
    let b ← body.toTermAt next (f.part 0)
    let u ← uniquenessProof.toTermAt next (f.part 1)
    return apps (rule "takeUnique") [α, motive, value, b, u]
  | .let type bodyGoal body, f => do
    guard (allClosed [type, bodyGoal])
    let motive ← f.datum? 0
    let binder ← f.binder? 0 1
    guard (bodyGoal == motive.appliedTo (.ref (.fvar next)))
    let b ← body.toTermAt (next + 1) (f.part 0)
    return apps (rule "let") [type, motive, lams [binder] next b]
  | .letSuch type property bodyGoal body, f => do
    guard (allClosed [type, property, bodyGoal])
    let propertyMotive ← f.datum? 0
    let goalMotive ← f.datum? 1
    let xBinder ← f.binder? 0 2
    let hBinder ← f.binder? 1 3
    let x : Term := .ref (.fvar next)
    guard (property == propertyMotive.appliedTo x && bodyGoal == goalMotive.appliedTo x)
    let b ← body.toTermAt (next + 2) (f.part 0)
    return apps (rule "letSuch") [type, propertyMotive, goalMotive, lams [xBinder, hBinder] next b]
  | .letSuchDep type property bodyGoal body, f => do
    guard (allClosed [type, property, bodyGoal])
    let propertyMotive ← f.datum? 0
    let goalMotive ← f.datum? 1
    let xBinder ← f.binder? 0 2
    let hBinder ← f.binder? 1 3
    let x : Term := .ref (.fvar next)
    let hx : Term := .ref (.fvar (next + 1))
    guard (property == propertyMotive.appliedTo x &&
      bodyGoal == (goalMotive.appliedTo x).appliedTo hx)
    let b ← body.toTermAt (next + 2) (f.part 0)
    return apps (rule "letSuchDep") [type, propertyMotive, goalMotive, lams [xBinder, hBinder] next b]
  | .suppose hypothesis conclusion body, f => do
    guard (allClosed [hypothesis, conclusion])
    let binder ← f.binder? 0 0
    let b ← body.toTermAt (next + 1) (f.part 0)
    return apps (rule "suppose") [hypothesis, conclusion, lams [binder] next b]
  | .supposeDep hypothesis bodyGoal body, f => do
    guard (allClosed [hypothesis, bodyGoal])
    let motive ← f.datum? 0
    let binder ← f.binder? 0 1
    guard (bodyGoal == motive.appliedTo (.ref (.fvar next)))
    let b ← body.toTermAt (next + 1) (f.part 0)
    return apps (rule "supposeDep") [hypothesis, motive, lams [binder] next b]
  | .supposeContrary hypothesis body, f => do
    guard hypothesis.closed
    let binder ← f.binder? 0 0
    let b ← body.toTermAt (next + 1) (f.part 0)
    return apps (rule "supposeContrary") [hypothesis, lams [binder] next b]
  | .byContradiction goal body, f => do
    guard goal.closed
    let binder ← f.binder? 0 0
    let b ← body.toTermAt (next + 1) (f.part 0)
    return apps (rule "byContradiction") [goal, lams [binder] next b]
  | .iff p q forward backward, f => do
    guard (allClosed [p, q])
    let fw ← forward.toTermAt (next + 1) ((f.part 0).part 0)
    let bw ← backward.toTermAt (next + 1) ((f.part 1).part 0)
    return apps (rule "iff")
      [p, q, ← direction next p q fw (f.part 0), ← direction next q p bw (f.part 1)]
  | .casesOf p goal other body, f => do
    guard (allClosed [p, goal])
    let binder ← f.binder? 0 0
    let o ← other.toTermAt next (f.part 0)
    let b ← body.toTermAt (next + 1) (f.part 1)
    return apps (rule "cases") [p, goal, o, lams [binder] next b]
  | .parts first second firstProof rest, f => do
    guard (allClosed [first, second])
    let binder ← f.binder? 0 0
    let p ← firstProof.toTermAt next (f.part 0)
    let r ← rest.toTermAt (next + 1) (f.part 1)
    return apps (rule "parts") [first, second, p, lams [binder] next r]
  | .remains known remaining fact body, f => do
    guard (allClosed [known, remaining, fact])
    let head ← f.datum? 0
    let b ← body.toTermAt next (f.part 0)
    if head == rule "remainsRight" then return apps head [known, remaining, fact, b]
    else if head == rule "remainsLeft" then return apps head [remaining, known, fact, b]
    else none
  | .restate statement goal body, f => do
    guard (allClosed [statement, goal])
    let b ← body.toTermAt next (f.part 0)
    return apps (rule "restate") [statement, goal, refl .sort statement, b]
  | .substitution type x e equation _ restated goal proof routes, f => do
    guard (allClosed [type, x, e, goal] && Bind.allClosed restated)
    let before ← f.datum? 0
    let glue ← f.datum? 1
    guard (routes == substitutionRoutes next glue restated)
    let h ← equation.toTermAt next (f.part 0)
    let p ← proof.toTermAt (next + restated.length) (f.part 1)
    let continued ← plug glue [Bind.bindAll true restated next (apps (rule "substituted") [goal, p])]
    return apps (rule "substitution") [type, x, e, h, before, continued]
  | .chain links, f => do
    guard (links.length ≥ 2)
    let proofs ← linkTermsAt next links (f.parts.drop (links.length - 1))
    let statements := links.map (·.1)
    guard (allClosed statements)
    combineLinks (f.parts.take (links.length - 1)) statements proofs
  | .split kind eliminator target bindings branches, f => do
    guard target.closed
    guard (bindings.caseValues.isEmpty ||
      ((kind == .cases || kind == .induction || kind == .inductionAt) &&
        eliminator != `Arta.Rule.induction && bindings.caseValues.length == branches.length &&
        bindings.caseValues.all (fun value => value.all Term.closed)))
    guard (caseGoalsValid kind bindings.caseGoals branches (f.parts.drop 1))
    guard (eliminator == `Arta.Rule.induction || bindings.inductionValue?.isNone)
    if eliminator == `Arta.Rule.induction then
      -- Strong induction: its one premise, the step, binds the value and the hypothesis.
      let [.mk _ binds goal body] := branches | none
      guard (kind == .induction && goal.closed && Bind.allClosed binds)
      let glue ← f.datum? 0
      let motive ← f.datum? 1
      let value ← f.datum? 2
      let original ← strongInductionValue glue value
      guard (bindings.inductionValue? == some original)
      let routes ← strongInductionRoutes next glue (f.part 0).data (.mk `step binds goal body)
      guard (bindings.routes == routes &&
        bindings.arity? == (if routes.isEmpty then none else some 3))
      let b ← body.toTermAt (next + binds.length) ((f.part 1).part 0)
      let step ← Bind.pathOrAll ((f.part 1).part 1).data binds next
        (apps (rule "inductionStep") [target, goal, b])
      plug glue [Term.apps (apps (rule "induction") [motive, value, step]) (f.part 0).data]
    else if let .simultaneousParts motives eliminators := kind then
      guard (bindings.arity?.isNone && bindings.routes.isEmpty)
      -- Simultaneous induction proving the goal's parts: each part's recursor applied to the
      -- same arguments, a branch at each hole and a motive at each hole after them, the parts in
      -- the glue of their conjunction.
      let head ← f.datum? 0
      guard (head == rule "simultaneousParts" && eliminators.head? == some eliminator)
      let glue ← f.datum? 1
      let bs ← branchTermsAt next 0 branches (f.parts.drop 1)
      guard (allClosed motives)
      let parts ← eliminators.mapM fun e =>
        plug (apps (const e) (f.part 0).data) (bs ++ motives)
      return apps head [target, ← plug glue parts]
    else
      let head ← f.datum? 0
      guard (splitRule kind head)
      let α ← f.datum? 1
      let goal ← f.datum? 2
      let glue ← f.datum? 3
      let bs ← branchTermsAt next 0 branches (f.parts.drop 1)
      -- The eliminator applied to its arguments, a branch at each hole, and, for a
      -- simultaneous induction, a motive at each hole after them.
      let motives := match kind with
        | .simultaneous motives => motives
        | _ => []
      guard (allClosed motives)
      match bindings.arity? with
      | none => guard bindings.routes.isEmpty
      | some arity =>
        let routes ← reboundRoutes next arity (f.part 0).data branches (f.parts.drop 1)
        guard (bindings.routes == routes)
      let application ← plug (apps (const eliminator) (f.part 0).data) (bs ++ motives)
      return apps head [α, target, goal, ← plug glue [application]]
  | .obtain value equation (.split kind eliminator target bindings branches), f => do
    guard (target.closed && Bind.allClosed [value, equation])
    guard (caseGoalsValid kind bindings.caseGoals branches (f.parts.drop 2))
    let head ← f.datum? 0
    guard (splitRule kind head && eliminator != `Arta.Rule.induction)
    let α ← f.datum? 1
    let goal ← f.datum? 2
    let bs ← branchTermsAt (next + 2) 0 branches (f.parts.drop 2)
    match bindings.arity? with
    | none => guard bindings.routes.isEmpty
    | some arity =>
      let routes ← reboundRoutes (next + 2) arity (f.part 0).data branches (f.parts.drop 2)
      guard (bindings.routes == routes)
    let application ← plug (apps (const eliminator) (f.part 0).data) bs
    return apps head
      [α, target, goal, ← Bind.path (f.part 1).data [value, equation] next application]
  | .obtain .., _ => none
  | .disjunction statement proof branches, f => do
    guard statement.closed
    let goal ← f.datum? 0
    let p ← proof.toTermAt next (f.part 0)
    let tails ← disjunctTailsAt next 0 branches.length branches (f.parts.drop 1)
    return apps (rule "disjunctionCases") [statement, p, goal,
      ← orElims goal next 0 statement p branches tails]
  | .unfolding goal unfolded _ restated body, f => do
    guard (allClosed [goal, unfolded] && Bind.allClosed restated)
    let glue ← f.datum? 0
    let b ← body.toTermAt (next + restated.length) (f.part 0)
    return apps (rule "unfolding") [goal, ← plug glue
      [Bind.bindAll true restated next (apps (rule "unfolded") [unfolded, b])]]
  | .under binds body, f => do
    guard (Bind.allClosed binds)
    let b ← body.toTermAt (next + binds.length) (f.part 0)
    return Bind.bindAll true binds next b
  | .omitted, f => do
    let goal ← f.datum? 0
    let proof ← f.datum? 1
    return apps (rule "omitted") [goal, proof]
  | .takeBounded value bound instantiated boundProof body uniqueness?, f => do
    guard (allClosed [value, bound, instantiated])
    let α ← f.datum? 0
    let boundMotive ← f.datum? 1
    let motive ← f.datum? 2
    guard (bound == boundMotive.appliedTo value && instantiated == motive.appliedTo value)
    let bp ← boundProof.toTermAt next (f.part 0)
    let b ← body.toTermAt next (f.part 1)
    match uniqueness? with
    | none => return apps (rule "takeBounded") [α, boundMotive, motive, value, bp, b]
    | some (uniqueness, uniquenessProof) =>
      guard (uniqueness.closed && uniqueness.alphaEq (uniqueBoundedAt α boundMotive motive value))
      let u ← uniquenessProof.toTermAt next (f.part 2)
      return apps (rule "takeUniqueBounded") [α, boundMotive, motive, value, bp, b, u]
  | .iffConverse p q forward backward, f => do
    guard (allClosed [p, q])
    let fw ← forward.toTermAt (next + 1) ((f.part 0).part 0)
    let bw ← backward.toTermAt next (f.part 1)
    return apps (rule "iff") [p, q, ← direction next p q fw (f.part 0), bw]
  | .asConjunction result conjunction build proof, f => do
    guard (allClosed [result, conjunction, build])
    let p ← proof.toTermAt next (f.part 0)
    return apps (rule "asConjunction") [result, conjunction, build, p]
  | .similarly lets target replay, f => do
    guard (target.closed && lets.all fun (_, t, v) => t.closed && v.closed)
    let r ← replay.toTermAt (next + lets.length) (f.part 0)
    return letsTerm lets next (apps (rule "similarly") [target, r])
  | .statedMotive start last state firstBinds firstGoal first stepBinds stepGoal step finishFact
      finish, f => do
    guard (allClosed [start, last, state, firstGoal, stepGoal, finishFact] &&
      Bind.allClosed firstBinds && Bind.allClosed stepBinds)
    let goal ← f.datum? 0
    let finishName ← f.name? 0
    -- The first case proves the statement at the start.
    guard (firstGoal == state.appliedTo start)
    let fst ← first.toTermAt (next + firstBinds.length) (f.part 0)
    let stp ← step.toTermAt (next + stepBinds.length) (f.part 1)
    let fin ← finish.toTermAt (next + 1) (f.part 2)
    return apps (rule "statedMotive") [goal, start, last, state,
      ← Bind.pathOrAll (f.part 3).data firstBinds next fst,
      ← Bind.pathOrAll (f.part 4).data stepBinds next stp,
      lams [(finishName, finishFact)] next fin]
  | .implied list supposed concluded proof, f => do
    guard list.closed
    let goal ← f.datum? 0
    let p ← proof.toTermAt next (f.part 0)
    return apps (rule "implied") [list, numeral supposed, numeral concluded, goal, p]
  | .conditions equivalence list proof, f => do
    guard list.closed
    let p ← proof.toTermAt next (f.part 0)
    return apps (rule (if equivalence then "equivalent" else "implications")) [list, p]
  | .wlog supposition reductionGoal reduction binds body routes, f => do
    guard (allClosed [supposition, reductionGoal] && Bind.allClosed binds)
    let glue ← f.datum? 0
    let goal ← f.datum? 1
    let actualRoutes ← wlogRoutes next glue binds
    guard (routes == actualRoutes)
    let b ← body.toTermAt (next + binds.length) (f.part 1)
    -- The branch under the supposition, a function of what it binds, which Mathlib's `wlog`
    -- applies twice: to the context's variables, and in the reduction, to the others.
    let branch := Bind.bindAll true binds next (apps (rule "withoutLoss") [supposition, goal, b])
    -- The reduction, a proof of `reductionGoal`, given the branch as its first premise.
    let r ← reduction.toTermAt next (f.part 0)
    let .lam _ symmetry reduced := r | none
    let .pi _ symmetry' (.pi _ negated _) := reductionGoal | none
    let .lam _ negated' _ := reduced | none
    guard ((Bind.bindAll false binds next goal).alphaEq symmetry && symmetry'.alphaEq symmetry &&
      negated'.alphaEq negated)
    plug glue [branch, reduced.instantiate branch]
  | .because reason reasonProof body, f => do
    guard (allClosed [reason, reasonProof])
    let goal ← f.datum? 0
    let binder ← f.binder? 0 1
    let b ← body.toTermAt (next + 1) (f.part 0)
    return apps (rule "because") [reason, goal, reasonProof, lams [binder] next b]

/-- The terms of a chain's links' proofs, in order. -/
def linkTermsAt (next : Nat) : List (Term × Skeleton) → List ProofFrame → Option (List Term)
  | [], _ => some []
  | (_, proof) :: more, fs => do
    let p ← proof.toTermAt next (fs.headD .empty)
    return p :: (← linkTermsAt next more fs.tail)

/-- The term of one branch, the eliminator's premise for its case `k`, in the context where the
first `skip` of its binders are bound already, as a disjunction's later cases share the rest of
the disjunction they take apart: what it binds (`Bind.path`) around its case's mark,
`Rule.case k`, and its text's beginning.

Its frame's data say where the text begins: none, at the mark, the branch's goal the mark's; or
the mark's goal and a second mark, `Rule.reduced` or `Rule.unified`, at which the text begins,
the branch's goal the second mark's. Its parts are the body's frame; the path of the binders
before the mark and the one after it (`Bind.path`), both empty for a branch that binds everything
before its mark; and one whose datum is the case's number, as a literal, where it is not its
place among the premises, as an inversion's cases are numbered by the rules whose conclusion
unifies. An optional fifth part retains administrative binders inside the second mark, as
`In each case` defines its target after indexed-case unification. -/
def branchTermAt (next k skip : Nat) : Branch → ProofFrame → Option Term
  | .mk _ binds goal body, f => do
    guard (goal.closed && Bind.allClosed binds && skip ≤ binds.length)
    let k ← match (f.part 3).datum? 0 with
      | none => some k
      | some (.natLit n) => some n
      | some _ => none
    let b ← match body with
      | .prepared proofs inner => do
        guard (proofs == branchPreparations f inner)
        inner.toTermAt (next + binds.length) (f.part 0)
      | body => body.toTermAt (next + binds.length) (f.part 0)
    let own := binds.drop skip
    let inside := (f.part 4).data
    let (before, after) := match (f.part 1).data, (f.part 2).data, inside with
      | [], [], [] => (if own.isEmpty then [] else [.natLit own.length], [])
      | before, after, _ => (before, after)
    let bound := Bind.pathLength before
    let internal := Bind.pathLength inside
    guard (bound + internal ≤ own.length)
    -- The intervening path can also rebind `Rule.restated` markers, which count in
    -- the context but are not physical lambda/let binders counted by `pathLength`.
    let through := own.length - bound - internal
    let start ← Bind.path inside (own.drop (bound + through))
      (next + skip + bound + through) b
    let (caseGoal, start) ← match f.data with
      | [] => do
        guard inside.isEmpty
        some (goal, start)
      | [caseGoal, mark] =>
        if mark == rule "reduced" || mark == rule "unified" then
          some (caseGoal, apps mark [goal, start])
        else none
      | _ => none
    let marked := apps (rule "case")
      [numeral k, caseGoal,
        ← Bind.path after ((own.drop bound).take through) (next + skip + bound) start]
    Bind.path before (own.take bound) (next + skip) marked

/-- The terms of a split's branches, the first the eliminator's `k`-th premise, each marked
`Rule.case` with its number (`branchTermAt`). -/
def branchTermsAt (next : Nat) : Nat → List Branch → List ProofFrame → Option (List Term)
  | _, [], _ => some []
  | k, branch :: more, fs => do
    return (← branchTermAt next k 0 branch (fs.headD .empty)) ::
      (← branchTermsAt next (k + 1) more fs.tail)

/-- The terms of a disjunction's cases, `n` of them, the `k`-th binding the rest of the
disjunction as the cases before it leave it, `min k (n - 2)` binders that the `Or.elim`s around
it bind (`orElims`), then its own. -/
def disjunctTailsAt (next : Nat) : Nat → Nat → List Branch → List ProofFrame → Option (List Term)
  | _, _, [], _ => some []
  | k, n, branch :: more, fs => do
    return (← branchTermAt next k (min k (n - 2)) branch (fs.headD .empty)) ::
      (← disjunctTailsAt next (k + 1) n more fs.tail)

end

end ArtaSemantics

/-! Deferred construction keeps outer abstractions above the rebuilt syntax until they
reach an original leaf. The evaluator is proved equal to the ordinary Term fold;
its replacement is registered before later embedding clients are compiled. -/

namespace ArtaSemantics.Term

structure Abstraction where
  id : Nat
  depth : Nat
  deriving BEq

def Abstraction.under (op : Abstraction) : Abstraction := { op with depth := op.depth + 1 }

/-- A stack of outer-to-inner abstractions, retained until a source leaf is reached. -/
def abstractMany (ops : List Abstraction) (depth : Nat) (term : Term) : Term :=
  ops.foldr (fun op result => abstractAt op.id (op.depth + depth) result) term

theorem abstractMany_nil (depth : Nat) (term : Term) : abstractMany [] depth term = term := rfl

theorem abstractMany_cons (op : Abstraction) (ops : List Abstraction) (depth : Nat) (term : Term) :
    abstractMany (op :: ops) depth term =
      abstractAt op.id (op.depth + depth) (abstractMany ops depth term) := rfl

theorem abstractMany_app (ops : List Abstraction) (depth : Nat) (f a : Term) :
    abstractMany ops depth (.app f a) = .app (abstractMany ops depth f) (abstractMany ops depth a) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [abstractMany_cons, ih, abstractAt]

theorem abstractMany_lam (ops : List Abstraction) (depth : Nat) (name : Lean.Name) (type body : Term) :
    abstractMany ops depth (.lam name type body) =
      .lam name (abstractMany ops depth type) (abstractMany ops (depth + 1) body) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [abstractMany_cons, ih, abstractAt, Nat.add_assoc]

theorem abstractMany_pi (ops : List Abstraction) (depth : Nat) (name : Lean.Name) (type body : Term) :
    abstractMany ops depth (.pi name type body) =
      .pi name (abstractMany ops depth type) (abstractMany ops (depth + 1) body) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [abstractMany_cons, ih, abstractAt, Nat.add_assoc]

theorem abstractMany_letE (ops : List Abstraction) (depth : Nat) (name : Lean.Name) (type val body : Term) :
    abstractMany ops depth (.letE name type val body) =
      .letE name (abstractMany ops depth type) (abstractMany ops depth val) (abstractMany ops (depth + 1) body) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [abstractMany_cons, ih, abstractAt, Nat.add_assoc]

theorem abstractMany_proj (ops : List Abstraction) (depth : Nat) (name : Lean.Name) (index : Nat) (body : Term) :
    abstractMany ops depth (.proj name index body) = .proj name index (abstractMany ops depth body) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [abstractMany_cons, ih, abstractAt]

theorem abstractMany_under (ops : List Abstraction) (depth : Nat) (term : Term) :
    abstractMany (ops.map Abstraction.under) depth term = abstractMany ops (depth + 1) term := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [List.map_cons, abstractMany_cons, ih, Abstraction.under,
      Nat.add_assoc, Nat.add_comm 1 depth]

theorem abstractMany_append (outer inner : List Abstraction) (depth : Nat) (term : Term) :
    abstractMany (outer ++ inner) depth term = abstractMany outer depth (abstractMany inner depth term) := by
  exact List.foldr_append ..

theorem abstractMany_const (ops : List Abstraction) (depth : Nat) (name : Lean.Name) :
    abstractMany ops depth (.ref (.const name)) = (.ref (.const name)) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [abstractMany_cons, ih, abstractAt]

theorem abstractMany_natLit (ops : List Abstraction) (depth : Nat) (n : Nat) :
    abstractMany ops depth (.natLit n) = (.natLit n) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [abstractMany_cons, ih, abstractAt]

theorem abstractMany_strLit (ops : List Abstraction) (depth : Nat) (s : String) :
    abstractMany ops depth (.strLit s) = (.strLit s) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [abstractMany_cons, ih, abstractAt]

theorem abstractMany_sort (ops : List Abstraction) (depth : Nat)  :
    abstractMany ops depth .sort = .sort := by
  induction ops with
  | nil => rfl
  | cons op ops ih => simp only [abstractMany_cons, ih, abstractAt]

/-- One graph traversal for all pending abstractions; atoms alone apply the stack. -/
def abstractManyWalk (ops : List Abstraction) (depth : Nat) :
    (term : Term) → Squash (Memo.Table (abstractMany ops)) → Memo.Result (abstractMany ops) depth term
  | .app f a, table => Memo.compute (abstractMany ops) depth (.app f a) table fun seen =>
    let wf := abstractManyWalk ops depth f seen
    let wa := abstractManyWalk ops depth a wf.2
    (⟨.app wf.1.1 wa.1.1, by simp only [wf.1.2, wa.1.2, abstractMany_app]⟩, wa.2)
  | .lam n type body, table => Memo.compute (abstractMany ops) depth (.lam n type body) table fun seen =>
    let wt := abstractManyWalk ops depth type seen
    let wb := abstractManyWalk ops (depth + 1) body wt.2
    (⟨.lam n wt.1.1 wb.1.1, by simp only [wt.1.2, wb.1.2, abstractMany_lam]⟩, wb.2)
  | .pi n type body, table => Memo.compute (abstractMany ops) depth (.pi n type body) table fun seen =>
    let wt := abstractManyWalk ops depth type seen
    let wb := abstractManyWalk ops (depth + 1) body wt.2
    (⟨.pi n wt.1.1 wb.1.1, by simp only [wt.1.2, wb.1.2, abstractMany_pi]⟩, wb.2)
  | .letE n type val body, table => Memo.compute (abstractMany ops) depth (.letE n type val body) table fun seen =>
    let wt := abstractManyWalk ops depth type seen
    let wv := abstractManyWalk ops depth val wt.2
    let wb := abstractManyWalk ops (depth + 1) body wv.2
    (⟨.letE n wt.1.1 wv.1.1 wb.1.1, by simp only [wt.1.2, wv.1.2, wb.1.2, abstractMany_letE]⟩, wb.2)
  | .proj n index body, table => Memo.compute (abstractMany ops) depth (.proj n index body) table fun seen =>
    let wb := abstractManyWalk ops depth body seen
    (⟨.proj n index wb.1.1, by simp only [wb.1.2, abstractMany_proj]⟩, wb.2)
  | .ref (.const name), table => (⟨.ref (.const name), (abstractMany_const ops depth name).symm⟩, table)
  | .ref (.fvar i), table => (⟨abstractMany ops depth (.ref (.fvar i)), rfl⟩, table)
  | .bvar i, table => (⟨abstractMany ops depth (.bvar i), rfl⟩, table)
  | .natLit n, table => (⟨(.natLit n), (abstractMany_natLit ops depth n).symm⟩, table)
  | .strLit s, table => (⟨(.strLit s), (abstractMany_strLit ops depth s).symm⟩, table)
  | .sort, table => (⟨.sort, (abstractMany_sort ops depth ).symm⟩, table)

def abstractManyShared (ops : List Abstraction) (depth : Nat) (term : Term) : Term :=
  if ops.isEmpty then term
  else (abstractManyWalk ops depth term (Squash.mk (Memo.Table.empty (abstractMany ops)))).1.1

theorem abstractManyShared_eq (ops : List Abstraction) (depth : Nat) (term : Term) :
    abstractManyShared ops depth term = abstractMany ops depth term := by
  cases ops with
  | nil => rfl
  | cons op ops =>
    exact (abstractManyWalk (op :: ops) depth term
      (Squash.mk (Memo.Table.empty (abstractMany (op :: ops))))).1.2

/-- Construction nodes keep abstractions unevaluated until they reach original leaves. -/
inductive Plan where
  | raw : Term → Plan
  | app : Plan → Plan → Plan
  | lam : Lean.Name → Plan → Plan → Plan
  | pi : Lean.Name → Plan → Plan → Plan
  | letE : Lean.Name → Plan → Plan → Plan → Plan
  | proj : Lean.Name → Nat → Plan → Plan
  | abstract : Nat → Plan → Plan

def Plan.eval : Plan → Term
  | .raw term => term
  | .app f a => .app f.eval a.eval
  | .lam n t b => .lam n t.eval b.eval
  | .pi n t b => .pi n t.eval b.eval
  | .letE n t v b => .letE n t.eval v.eval b.eval
  | .proj n i b => .proj n i b.eval
  | .abstract i b => abstractAt i 0 b.eval

def Plan.lower : Plan → List Abstraction → Term
  | .raw term, ops => abstractManyShared ops 0 term
  | .app f a, ops => .app (f.lower ops) (a.lower ops)
  | .lam n t b, ops => .lam n (t.lower ops) (b.lower (ops.map Abstraction.under))
  | .pi n t b, ops => .pi n (t.lower ops) (b.lower (ops.map Abstraction.under))
  | .letE n t v b, ops => .letE n (t.lower ops) (v.lower ops) (b.lower (ops.map Abstraction.under))
  | .proj n i b, ops => .proj n i (b.lower ops)
  | .abstract i b, ops => b.lower (ops ++ [⟨i, 0⟩])

theorem Plan.lower_eq (plan : Plan) (ops : List Abstraction) :
    plan.lower ops = abstractMany ops 0 plan.eval := by
  induction plan generalizing ops with
  | raw term => exact abstractManyShared_eq ops 0 term
  | app f a ihf iha => simp only [Plan.lower, Plan.eval, ihf, iha, abstractMany_app]
  | lam n t b iht ihb => simp only [Plan.lower, Plan.eval, iht, ihb, abstractMany_lam, abstractMany_under]
  | pi n t b iht ihb => simp only [Plan.lower, Plan.eval, iht, ihb, abstractMany_pi, abstractMany_under]
  | letE n t v b iht ihv ihb =>
    simp only [Plan.lower, Plan.eval, iht, ihv, ihb, abstractMany_letE, abstractMany_under]
  | proj n i b ih => simp only [Plan.lower, Plan.eval, ih, abstractMany_proj]
  | abstract i b ih =>
    simp only [Plan.lower, Plan.eval, ih, abstractMany_append, abstractMany_cons, abstractMany_nil, Nat.zero_add]

def Plan.finish (plan : Plan) : Term := plan.lower []

theorem Plan.finish_eq (plan : Plan) : plan.finish = plan.eval := plan.lower_eq []

@[csimp] theorem Plan.eval_eq_finish : @Plan.eval = @Plan.finish := by
  funext plan
  exact (Plan.finish_eq plan).symm

end ArtaSemantics.Term

namespace ArtaSemantics.Term.Plan

instance : Coe Term Plan := ⟨Plan.raw⟩

def apps (head : Plan) (args : List Plan) : Plan := args.foldl Plan.app head

def lams : List (Lean.Name × Term) → Nat → Plan → Plan
  | [], _, body => body
  | (name, type) :: more, next, body =>
    .lam name (.raw type) (.abstract next (lams more (next + 1) body))

def bindAll (lambda : Bool) : List Bind → Nat → Plan → Plan
  | [], _, body => body
  | bind :: more, next, body =>
    let inner := Plan.abstract next (bindAll lambda more (next + 1) body)
    match bind.value? with
    | some value => .letE bind.name (.raw bind.type) (.raw value) inner
    | none => if lambda then .lam bind.name (.raw bind.type) inner else .pi bind.name (.raw bind.type) inner

def letsTerm : List (Lean.Name × Term × Term) → Nat → Plan → Plan
  | [], _, body => body
  | (name, type, val) :: more, next, body =>
    .letE name (.raw type) (.raw val) (.abstract next (letsTerm more (next + 1) body))

def plugIn (parts : List Plan) : Term → Plan
  | e@(.app (.ref (.const name)) (.natLit i)) =>
    if name == holeName then parts[i]?.getD (.raw e) else .raw e
  | e@(.ref _) | e@(.bvar _) | e@(.natLit _) | e@(.strLit _) | e@.sort => .raw e
  | .app f a => .app (plugIn parts f) (plugIn parts a)
  | .lam name type body => .lam name (plugIn parts type) (plugIn parts body)
  | .pi name type body => .pi name (plugIn parts type) (plugIn parts body)
  | .letE name type val body => .letE name (plugIn parts type) (plugIn parts val) (plugIn parts body)
  | .proj name i body => .proj name i (plugIn parts body)

def plug (glue : Term) (parts : List Plan) : Option Plan :=
  let holes := glue.holes
  if glue.isGlue && holes.all (· < parts.length) &&
      (List.range parts.length).all (holes.contains ·) then
    some (plugIn parts glue)
  else none

theorem eval_apps (head : Plan) (args : List Plan) :
    (apps head args).eval = Term.apps head.eval (args.map Plan.eval) := by
  induction args generalizing head with
  | nil => rfl
  | cons arg args ih =>
    simpa only [apps, Term.apps, List.foldl_cons, List.map_cons, Plan.eval] using ih (.app head arg)

theorem eval_lams (binds : List (Lean.Name × Term)) (next : Nat) (body : Plan) :
    (lams binds next body).eval = Term.lams binds next body.eval := by
  induction binds generalizing next with
  | nil => rfl
  | cons bind more ih =>
    rcases bind with ⟨name, type⟩
    simp only [lams, Plan.eval, Term.lams, ih, Term.abstract]

theorem eval_bindAll (lambda : Bool) (binds : List Bind) (next : Nat) (body : Plan) :
    (bindAll lambda binds next body).eval = Bind.bindAll lambda binds next body.eval := by
  induction binds generalizing next with
  | nil => rfl
  | cons bind more ih =>
    cases h : bind.value? <;> cases lambda <;>
      simp only [bindAll, Bind.bindAll, h, Bool.false_eq_true, reduceIte, Plan.eval, ih, Term.abstract]

theorem eval_letsTerm (binds : List (Lean.Name × Term × Term)) (next : Nat) (body : Plan) :
    (letsTerm binds next body).eval = ArtaSemantics.letsTerm binds next body.eval := by
  induction binds generalizing next with
  | nil => rfl
  | cons bind more ih =>
    rcases bind with ⟨name, type, val⟩
    simp only [letsTerm, ArtaSemantics.letsTerm, Plan.eval, ih, Term.abstract]

theorem eval_plugIn (parts : List Plan) (glue : Term) :
    (plugIn parts glue).eval = Term.plugIn (parts.map Plan.eval) glue := by
  induction glue with
  | app f a ihf iha =>
    cases f <;> cases a <;> simp_all [plugIn, Term.plugIn, Plan.eval]
    rename_i reference index
    cases reference <;> simp_all [plugIn, Term.plugIn, Plan.eval]
    split <;> try simp_all only [Plan.eval]
    all_goals cases h : parts[index]? <;> simp_all [Plan.eval]
  | lam n t b iht ihb => simp only [plugIn, Plan.eval, Term.plugIn, iht, ihb]
  | pi n t b iht ihb => simp only [plugIn, Plan.eval, Term.plugIn, iht, ihb]
  | letE n t v b iht ihv ihb => simp only [plugIn, Plan.eval, Term.plugIn, iht, ihv, ihb]
  | proj n i b ih => simp only [plugIn, Plan.eval, Term.plugIn, ih]
  | ref r | bvar i | natLit n | strLit s | sort => rfl

theorem eval_plug (glue : Term) (parts : List Plan) :
    (plug glue parts).map Plan.eval = Term.plug glue (parts.map Plan.eval) := by
  simp only [plug, Term.plug, List.length_map]
  split <;> simp only [Option.map_some, Option.map_none, eval_plugIn]

end ArtaSemantics.Term.Plan

namespace ArtaSemantics.Term.Plan

def combineLinks (fs : List ProofFrame) (statements : List Term) (proofs : List Plan) : Option Plan :=
  match statements, proofs with
  | first :: rest, p :: ps => go fs (some first) p rest ps
  | _, _ => none
where
  /-- `acc` the combination so far, and `left?` the statement its left link must have, if it is
  a link. -/
  go : List ProofFrame → Option Term → Plan → List Term → List Plan → Option Plan
    | [], _, acc, [], [] => some acc
    | f :: fs, left?, acc, s :: ss, p :: ps => do
      let head :: args := f.data | none
      let (left, right) ← chainStatements head args
      guard (left?.all (· == left) && s == right)
      go fs none (apps (.raw head) (args.map Plan.raw ++ [acc, p])) ss ps
    | _, _, _, _, _ => none


def path : List Term → List Bind → Nat → Plan → Option Plan
  | [], [], _, inner => some inner
  | [], _ :: _, _, _ => none
  | .natLit m :: path, binds, next, inner => do
    guard (0 < m && m ≤ binds.length && (binds.take m).all (·.restated?.isNone))
    let rest ← Plan.path path (binds.drop m) (next + m) inner
    return bindAll true (binds.take m) next rest
  | marked@(.app (.app (.ref (.const `Arta.Rule.restated)) statement) _) :: path,
      b :: binds, next, inner => do
    -- Native validation binds a marked hypothesis again after its case reduction. The
    -- kernel has already beta-reduced that binder: expand its exact marked value here.
    guard (b.fact && !b.inductionHypothesis && b.value?.isNone &&
      b.type == statement && b.restated? == some marked && marked.closed)
    let rest ← Plan.path path binds (next + 1) inner
    guard (uses [] rest.eval (.fvar next))
    return .raw ((rest.eval.abstract next).instantiate marked)
  | glue :: path, binds, next, inner => do
    plug glue [← Plan.path path binds next inner]


def pathOrAll (path : List Term) (binds : List Bind) (next : Nat) (inner : Plan) :
    Option Plan :=
  if path.isEmpty then some (bindAll true binds next inner) else Plan.path path binds next inner


def orElims (goal : Term) : Nat → Nat → Term → Plan → List Branch → List Plan → Option Plan
  | _, _, .app (.app (.ref (.const `Or)) a) b, h, [_, _], [left, right] =>
    some (apps (const `Or.elim) [a, b, goal, h, left, right])
  | next, depth, .app (.app (.ref (.const `Or)) a) b, h, _ :: later, left :: tails => do
    let .mk _ binds _ _ :: _ := later | none
    let rest ← binds[depth]?
    guard (rest.value?.isNone && later.all fun | .mk _ bs _ _ => bs[depth]? == some rest)
    let inner ← orElims goal (next + 1) (depth + 1) b (.raw (.ref (.fvar next))) later tails
    return apps (const `Or.elim)
      [a, b, goal, h, left, .lam rest.name (.raw rest.type) (.abstract next inner)]
  | _, _, _, _, _, _ => none


def direction (next : Nat) (hypothesis conclusion : Term) (body : Plan) (d : ProofFrame) : Option Plan := do
  let name ← d.name? 0
  match d.data with
  | [binder] => return lams [(name, binder)] next body
  | [suppose, binder] =>
    guard (suppose == rule "suppose")
    return apps (rule "suppose") [hypothesis, conclusion, lams [(name, binder)] next body]
  | _ => none



end ArtaSemantics.Term.Plan

namespace ArtaSemantics.Term.Plan

theorem eval_path (path : List Term) (binds : List Bind) (next : Nat) (inner : Plan) :
    Bind.path path binds next inner.eval = (Plan.path path binds next inner).map Plan.eval := by
  fun_induction Plan.path path binds next inner <;>
    simp_all [Bind.path, Option.map_bind, Option.bind_map, eval_bindAll,
      eval_plug, Plan.eval, Function.comp_def]


theorem eval_pathOrAll (path : List Term) (binds : List Bind) (next : Nat) (inner : Plan) :
    Bind.pathOrAll path binds next inner.eval = (Plan.pathOrAll path binds next inner).map Plan.eval := by
  simp only [Bind.pathOrAll, Plan.pathOrAll]
  split <;> simp only [Option.map_some, eval_bindAll, eval_path]

theorem eval_direction (next : Nat) (hypothesis conclusion : Term) (body : Plan) (d : ProofFrame) :
    ArtaSemantics.direction next hypothesis conclusion body.eval d =
      (Plan.direction next hypothesis conclusion body d).map Plan.eval := by
  cases hn : d.name? 0 with
  | none => simp [ArtaSemantics.direction, Plan.direction, hn]
  | some name =>
    match hd : d.data with
    | [] => simp [ArtaSemantics.direction, Plan.direction, hn, hd]
    | [binder] => simp [ArtaSemantics.direction, Plan.direction, hn, hd, eval_lams]
    | [suppose, binder] =>
      simp [ArtaSemantics.direction, Plan.direction, hn, hd, Option.map_bind,
        Function.comp_def, eval_apps, eval_lams, Plan.eval]
    | _ :: _ :: _ :: _ => simp [ArtaSemantics.direction, Plan.direction, hn, hd]

theorem eval_combineLinksGo (fs : List ProofFrame) (left : Option Term) (acc : Plan)
    (statements : List Term) (proofs : List Plan) :
    ArtaSemantics.combineLinks.go fs left acc.eval statements (proofs.map Plan.eval) =
      (Plan.combineLinks.go fs left acc statements proofs).map Plan.eval := by
  fun_induction Plan.combineLinks.go fs left acc statements proofs <;>
    simp_all [ArtaSemantics.combineLinks.go, Option.map_bind,
      Function.comp_def, eval_apps, Plan.eval, List.map_map]
  rename_i fs left acc statements proofs hnil hcons
  cases fs <;> cases statements <;> cases proofs <;> simp_all [ArtaSemantics.combineLinks.go]
  grind

theorem eval_combineLinks (fs : List ProofFrame) (statements : List Term) (proofs : List Plan) :
    ArtaSemantics.combineLinks fs statements (proofs.map Plan.eval) =
      (Plan.combineLinks fs statements proofs).map Plan.eval := by
  cases statements <;> cases proofs <;>
    simp only [ArtaSemantics.combineLinks, Plan.combineLinks, List.map_cons, List.map_nil,
      Option.map_none, eval_combineLinksGo]

theorem eval_orElims (goal : Term) (next depth : Nat) (statement : Term) (h : Plan)
    (branches : List Branch) (tails : List Plan) :
    ArtaSemantics.orElims goal next depth statement h.eval branches (tails.map Plan.eval) =
      (Plan.orElims goal next depth statement h branches tails).map Plan.eval := by
  fun_induction Plan.orElims goal next depth statement h branches tails <;>
    simp_all [ArtaSemantics.orElims, Option.map_bind, Option.bind_map,
      Function.comp_def, eval_apps, Plan.eval, Term.abstract]
  unfold ArtaSemantics.orElims
  split <;> simp_all [List.map_eq_cons_iff]
  all_goals grind

end ArtaSemantics.Term.Plan

namespace ArtaSemantics
open Term
mutual

def Skeleton.toPlanAt (next : Nat) : Skeleton → ProofFrame → Option Term.Plan
  | .prepared .., _ => none
  | .leaf proof, _ => do
    guard proof.closed
    return .raw proof
  | .note claim goal proof rest, f => do
    guard (allClosed [claim, goal])
    let binder ← f.binder? 0 0
    let p ← proof.toPlanAt next (f.part 0)
    let r ← rest.toPlanAt (next + 1) (f.part 1)
    return Plan.apps (rule "note") [claim, goal, p, Plan.lams [binder] next r]
  | .closes claim goal proof, f => do
    guard (allClosed [claim, goal])
    let p ← proof.toPlanAt next (f.part 0)
    return Plan.apps (rule "closes") [claim, goal, refl .sort claim, p]
  | .closesSymm claim goal proof, f => do
    let .app (.app (.app (.ref (.const `Eq)) α) a) b := goal | none
    guard (allClosed [goal] && claim == .eq α b a)
    let p ← proof.toPlanAt next (f.part 0)
    return Plan.apps (rule "closesSymm") [α, a, b, p]
  | .closesWith claim goal glue proof, f => do
    guard (allClosed [claim, goal, glue])
    let p ← proof.toPlanAt next (f.part 0)
    return Plan.apps (rule "closesWith") [claim, goal, glue, p]
  | .contradiction claim goal proof absurd, f => do
    guard (allClosed [claim, goal])
    let binder ← f.binder? 0 0
    let p ← proof.toPlanAt next (f.part 0)
    let a ← absurd.toPlanAt (next + 1) (f.part 1)
    return Plan.apps (rule "contradiction") [claim, goal, p, Plan.lams [binder] next a]
  | .suffices claim goal reduction body, f => do
    guard (allClosed [claim, goal])
    let red ← reduction.toPlanAt next (f.part 0)
    let b ← body.toPlanAt next (f.part 1)
    return Plan.apps (rule "suffices") [claim, goal, red, b]
  | .choose domain property goal witness rest, f => do
    guard (allClosed [domain, property, goal])
    let motive ← f.datum? 0
    let xBinder ← f.binder? 0 1
    let hBinder ← f.binder? 1 2
    guard (property == motive.appliedTo (.ref (.fvar next)))
    let w ← witness.toPlanAt next (f.part 0)
    let r ← rest.toPlanAt (next + 2) (f.part 1)
    return Plan.apps (rule "choose") [domain, motive, goal, w, Plan.lams [xBinder, hBinder] next r]
  | .define type value binder body, f => do
    guard (binder == next)
    guard (allClosed [type, value])
    let goal ← f.datum? 0
    let xName ← f.name? 0
    let equationName ← f.name? 1
    let b ← body.toPlanAt (next + 2) (f.part 0)
    let x : Term := .ref (.fvar next)
    let inner := Plan.apps (rule "definedAs")
      [type, x, value, refl type x, goal, Plan.lams [(equationName, .eq type x value)] (next + 1) b]
    return .letE xName (.raw type) (.raw value) (.abstract next inner)
  | .defineFact statement proof binder body, f => do
    guard (binder == next)
    guard (allClosed [statement, proof])
    let name ← f.name? 0
    let b ← body.toPlanAt (next + 1) (f.part 0)
    return .letE name (.raw statement) (.raw proof) (.abstract next b)
  | .defineBy type spec property value obligation? body, f => do
    guard (allClosed [type, spec, property, value])
    let goal ← f.datum? 0
    let holds ← f.datum? 1
    let xBinder ← f.binder? 0 2
    let hBinder ← f.binder? 1 3
    guard (property == spec.appliedTo (.ref (.fvar next)))
    let b ← body.toPlanAt (next + 2) (f.part 0)
    match obligation? with
    | none => pure ()
    | some (φ, proof) =>
      guard φ.closed
      let p ← proof.toPlanAt next (f.part 1)
      guard ((obligationProofs φ p.eval).all value.contains)
    return Plan.apps (rule "defineBy") [type, goal, spec, value, holds, Plan.lams [xBinder, hBinder] next b]
  | .defineUnique type spec uniqueness property witness body, f => do
    guard (allClosed [type, spec, uniqueness, property])
    let goal ← f.datum? 0
    let xBinder ← f.binder? 0 1
    let uBinder ← f.binder? 1 2
    let hBinder ← f.binder? 2 3
    let x : Term := .ref (.fvar next)
    guard (property == spec.appliedTo x && uniqueness.alphaEq (uniqueAt type spec x))
    let w ← witness.toPlanAt next (f.part 0)
    let b ← body.toPlanAt (next + 3) (f.part 1)
    return Plan.apps (rule "defineProperties") [type, goal, spec, w, Plan.lams [xBinder, uBinder, hBinder] next b]
  | .take value instantiated body none, f => do
    guard (allClosed [value, instantiated])
    let α ← f.datum? 0
    let motive ← f.datum? 1
    guard (instantiated == motive.appliedTo value)
    let b ← body.toPlanAt next (f.part 0)
    return Plan.apps (rule "take") [α, motive, value, b]
  | .take value instantiated body (some (uniqueness, uniquenessProof)), f => do
    guard (allClosed [value, instantiated, uniqueness])
    let α ← f.datum? 0
    let motive ← f.datum? 1
    guard (instantiated == motive.appliedTo value)
    guard (uniqueness.alphaEq (uniqueAt α motive value))
    let b ← body.toPlanAt next (f.part 0)
    let u ← uniquenessProof.toPlanAt next (f.part 1)
    return Plan.apps (rule "takeUnique") [α, motive, value, b, u]
  | .let type bodyGoal body, f => do
    guard (allClosed [type, bodyGoal])
    let motive ← f.datum? 0
    let binder ← f.binder? 0 1
    guard (bodyGoal == motive.appliedTo (.ref (.fvar next)))
    let b ← body.toPlanAt (next + 1) (f.part 0)
    return Plan.apps (rule "let") [type, motive, Plan.lams [binder] next b]
  | .letSuch type property bodyGoal body, f => do
    guard (allClosed [type, property, bodyGoal])
    let propertyMotive ← f.datum? 0
    let goalMotive ← f.datum? 1
    let xBinder ← f.binder? 0 2
    let hBinder ← f.binder? 1 3
    let x : Term := .ref (.fvar next)
    guard (property == propertyMotive.appliedTo x && bodyGoal == goalMotive.appliedTo x)
    let b ← body.toPlanAt (next + 2) (f.part 0)
    return Plan.apps (rule "letSuch") [type, propertyMotive, goalMotive, Plan.lams [xBinder, hBinder] next b]
  | .letSuchDep type property bodyGoal body, f => do
    guard (allClosed [type, property, bodyGoal])
    let propertyMotive ← f.datum? 0
    let goalMotive ← f.datum? 1
    let xBinder ← f.binder? 0 2
    let hBinder ← f.binder? 1 3
    let x : Term := .ref (.fvar next)
    let hx : Term := .ref (.fvar (next + 1))
    guard (property == propertyMotive.appliedTo x &&
      bodyGoal == (goalMotive.appliedTo x).appliedTo hx)
    let b ← body.toPlanAt (next + 2) (f.part 0)
    return Plan.apps (rule "letSuchDep") [type, propertyMotive, goalMotive, Plan.lams [xBinder, hBinder] next b]
  | .suppose hypothesis conclusion body, f => do
    guard (allClosed [hypothesis, conclusion])
    let binder ← f.binder? 0 0
    let b ← body.toPlanAt (next + 1) (f.part 0)
    return Plan.apps (rule "suppose") [hypothesis, conclusion, Plan.lams [binder] next b]
  | .supposeDep hypothesis bodyGoal body, f => do
    guard (allClosed [hypothesis, bodyGoal])
    let motive ← f.datum? 0
    let binder ← f.binder? 0 1
    guard (bodyGoal == motive.appliedTo (.ref (.fvar next)))
    let b ← body.toPlanAt (next + 1) (f.part 0)
    return Plan.apps (rule "supposeDep") [hypothesis, motive, Plan.lams [binder] next b]
  | .supposeContrary hypothesis body, f => do
    guard hypothesis.closed
    let binder ← f.binder? 0 0
    let b ← body.toPlanAt (next + 1) (f.part 0)
    return Plan.apps (rule "supposeContrary") [hypothesis, Plan.lams [binder] next b]
  | .byContradiction goal body, f => do
    guard goal.closed
    let binder ← f.binder? 0 0
    let b ← body.toPlanAt (next + 1) (f.part 0)
    return Plan.apps (rule "byContradiction") [goal, Plan.lams [binder] next b]
  | .iff p q forward backward, f => do
    guard (allClosed [p, q])
    let fw ← forward.toPlanAt (next + 1) ((f.part 0).part 0)
    let bw ← backward.toPlanAt (next + 1) ((f.part 1).part 0)
    return Plan.apps (rule "iff")
      [p, q, ← Plan.direction next p q fw (f.part 0), ← Plan.direction next q p bw (f.part 1)]
  | .casesOf p goal other body, f => do
    guard (allClosed [p, goal])
    let binder ← f.binder? 0 0
    let o ← other.toPlanAt next (f.part 0)
    let b ← body.toPlanAt (next + 1) (f.part 1)
    return Plan.apps (rule "cases") [p, goal, o, Plan.lams [binder] next b]
  | .parts first second firstProof rest, f => do
    guard (allClosed [first, second])
    let binder ← f.binder? 0 0
    let p ← firstProof.toPlanAt next (f.part 0)
    let r ← rest.toPlanAt (next + 1) (f.part 1)
    return Plan.apps (rule "parts") [first, second, p, Plan.lams [binder] next r]
  | .remains known remaining fact body, f => do
    guard (allClosed [known, remaining, fact])
    let head ← f.datum? 0
    let b ← body.toPlanAt next (f.part 0)
    if head == rule "remainsRight" then return Plan.apps head [known, remaining, fact, b]
    else if head == rule "remainsLeft" then return Plan.apps head [remaining, known, fact, b]
    else none
  | .restate statement goal body, f => do
    guard (allClosed [statement, goal])
    let b ← body.toPlanAt next (f.part 0)
    return Plan.apps (rule "restate") [statement, goal, refl .sort statement, b]
  | .substitution type x e equation _ restated goal proof routes, f => do
    guard (allClosed [type, x, e, goal] && Bind.allClosed restated)
    let before ← f.datum? 0
    let glue ← f.datum? 1
    guard (routes == substitutionRoutes next glue restated)
    let h ← equation.toPlanAt next (f.part 0)
    let p ← proof.toPlanAt (next + restated.length) (f.part 1)
    let continued ← Plan.plug glue [Plan.bindAll true restated next (Plan.apps (rule "substituted") [goal, p])]
    return Plan.apps (rule "substitution") [type, x, e, h, before, continued]
  | .chain links, f => do
    guard (links.length ≥ 2)
    let proofs ← linkPlansAt next links (f.parts.drop (links.length - 1))
    let statements := links.map (·.1)
    guard (allClosed statements)
    Plan.combineLinks (f.parts.take (links.length - 1)) statements proofs
  | .split kind eliminator target bindings branches, f => do
    guard target.closed
    guard (bindings.caseValues.isEmpty ||
      ((kind == .cases || kind == .induction || kind == .inductionAt) &&
        eliminator != `Arta.Rule.induction && bindings.caseValues.length == branches.length &&
        bindings.caseValues.all (fun value => value.all Term.closed)))
    guard (caseGoalsValid kind bindings.caseGoals branches (f.parts.drop 1))
    guard (eliminator == `Arta.Rule.induction || bindings.inductionValue?.isNone)
    if eliminator == `Arta.Rule.induction then
      -- Strong induction: its one premise, the step, binds the value and the hypothesis.
      let [.mk _ binds goal body] := branches | none
      guard (kind == .induction && goal.closed && Bind.allClosed binds)
      let glue ← f.datum? 0
      let motive ← f.datum? 1
      let value ← f.datum? 2
      let original ← strongInductionValue glue value
      guard (bindings.inductionValue? == some original)
      let routes ← strongInductionRoutes next glue (f.part 0).data (.mk `step binds goal body)
      guard (bindings.routes == routes &&
        bindings.arity? == (if routes.isEmpty then none else some 3))
      let b ← body.toPlanAt (next + binds.length) ((f.part 1).part 0)
      let step ← Plan.pathOrAll ((f.part 1).part 1).data binds next
        (Plan.apps (rule "inductionStep") [target, goal, b])
      Plan.plug glue [Plan.apps (Plan.apps (rule "induction") [motive, value, step]) ((f.part 0).data.map Plan.raw)]
    else if let .simultaneousParts motives eliminators := kind then
      guard (bindings.arity?.isNone && bindings.routes.isEmpty)
      -- Simultaneous induction proving the goal's parts: each part's recursor applied to the
      -- same arguments, a branch at each hole and a motive at each hole after them, the parts in
      -- the glue of their conjunction.
      let head ← f.datum? 0
      guard (head == rule "simultaneousParts" && eliminators.head? == some eliminator)
      let glue ← f.datum? 1
      let bs ← branchPlansAt next 0 branches (f.parts.drop 1)
      guard (allClosed motives)
      let parts ← eliminators.mapM fun e =>
        Plan.plug (Term.apps (const e) (f.part 0).data) (bs ++ motives.map Plan.raw)
      return Plan.apps head [target, ← Plan.plug glue parts]
    else
      let head ← f.datum? 0
      guard (splitRule kind head)
      let α ← f.datum? 1
      let goal ← f.datum? 2
      let glue ← f.datum? 3
      let bs ← branchPlansAt next 0 branches (f.parts.drop 1)
      -- The eliminator applied to its arguments, a branch at each hole, and, for a
      -- simultaneous induction, a motive at each hole after them.
      let motives := match kind with
        | .simultaneous motives => motives
        | _ => []
      guard (allClosed motives)
      match bindings.arity? with
      | none => guard bindings.routes.isEmpty
      | some arity =>
        let routes ← reboundRoutes next arity (f.part 0).data branches (f.parts.drop 1)
        guard (bindings.routes == routes)
      let application ← Plan.plug (Term.apps (const eliminator) (f.part 0).data) (bs ++ motives.map Plan.raw)
      return Plan.apps head [α, target, goal, ← Plan.plug glue [application]]
  | .obtain value equation (.split kind eliminator target bindings branches), f => do
    guard (target.closed && Bind.allClosed [value, equation])
    guard (caseGoalsValid kind bindings.caseGoals branches (f.parts.drop 2))
    let head ← f.datum? 0
    guard (splitRule kind head && eliminator != `Arta.Rule.induction)
    let α ← f.datum? 1
    let goal ← f.datum? 2
    let bs ← branchPlansAt (next + 2) 0 branches (f.parts.drop 2)
    match bindings.arity? with
    | none => guard bindings.routes.isEmpty
    | some arity =>
      let routes ← reboundRoutes (next + 2) arity (f.part 0).data branches (f.parts.drop 2)
      guard (bindings.routes == routes)
    let application ← Plan.plug (Term.apps (const eliminator) (f.part 0).data) bs
    return Plan.apps head
      [α, target, goal, ← Plan.path (f.part 1).data [value, equation] next application]
  | .obtain .., _ => none
  | .disjunction statement proof branches, f => do
    guard statement.closed
    let goal ← f.datum? 0
    let p ← proof.toPlanAt next (f.part 0)
    let tails ← disjunctPlansAt next 0 branches.length branches (f.parts.drop 1)
    return Plan.apps (rule "disjunctionCases") [statement, p, goal,
      ← Plan.orElims goal next 0 statement p branches tails]
  | .unfolding goal unfolded _ restated body, f => do
    guard (allClosed [goal, unfolded] && Bind.allClosed restated)
    let glue ← f.datum? 0
    let b ← body.toPlanAt (next + restated.length) (f.part 0)
    return Plan.apps (rule "unfolding") [goal, ← Plan.plug glue
      [Plan.bindAll true restated next (Plan.apps (rule "unfolded") [unfolded, b])]]
  | .under binds body, f => do
    guard (Bind.allClosed binds)
    let b ← body.toPlanAt (next + binds.length) (f.part 0)
    return Plan.bindAll true binds next b
  | .omitted, f => do
    let goal ← f.datum? 0
    let proof ← f.datum? 1
    return Plan.apps (rule "omitted") [goal, proof]
  | .takeBounded value bound instantiated boundProof body uniqueness?, f => do
    guard (allClosed [value, bound, instantiated])
    let α ← f.datum? 0
    let boundMotive ← f.datum? 1
    let motive ← f.datum? 2
    guard (bound == boundMotive.appliedTo value && instantiated == motive.appliedTo value)
    let bp ← boundProof.toPlanAt next (f.part 0)
    let b ← body.toPlanAt next (f.part 1)
    match uniqueness? with
    | none => return Plan.apps (rule "takeBounded") [α, boundMotive, motive, value, bp, b]
    | some (uniqueness, uniquenessProof) =>
      guard (uniqueness.closed && uniqueness.alphaEq (uniqueBoundedAt α boundMotive motive value))
      let u ← uniquenessProof.toPlanAt next (f.part 2)
      return Plan.apps (rule "takeUniqueBounded") [α, boundMotive, motive, value, bp, b, u]
  | .iffConverse p q forward backward, f => do
    guard (allClosed [p, q])
    let fw ← forward.toPlanAt (next + 1) ((f.part 0).part 0)
    let bw ← backward.toPlanAt next (f.part 1)
    return Plan.apps (rule "iff") [p, q, ← Plan.direction next p q fw (f.part 0), bw]
  | .asConjunction result conjunction build proof, f => do
    guard (allClosed [result, conjunction, build])
    let p ← proof.toPlanAt next (f.part 0)
    return Plan.apps (rule "asConjunction") [result, conjunction, build, p]
  | .similarly lets target replay, f => do
    guard (target.closed && lets.all fun (_, t, v) => t.closed && v.closed)
    let r ← replay.toPlanAt (next + lets.length) (f.part 0)
    return Plan.letsTerm lets next (Plan.apps (rule "similarly") [target, r])
  | .statedMotive start last state firstBinds firstGoal first stepBinds stepGoal step finishFact
      finish, f => do
    guard (allClosed [start, last, state, firstGoal, stepGoal, finishFact] &&
      Bind.allClosed firstBinds && Bind.allClosed stepBinds)
    let goal ← f.datum? 0
    let finishName ← f.name? 0
    -- The first case proves the statement at the start.
    guard (firstGoal == state.appliedTo start)
    let fst ← first.toPlanAt (next + firstBinds.length) (f.part 0)
    let stp ← step.toPlanAt (next + stepBinds.length) (f.part 1)
    let fin ← finish.toPlanAt (next + 1) (f.part 2)
    return Plan.apps (rule "statedMotive") [goal, start, last, state,
      ← Plan.pathOrAll (f.part 3).data firstBinds next fst,
      ← Plan.pathOrAll (f.part 4).data stepBinds next stp,
      Plan.lams [(finishName, finishFact)] next fin]
  | .implied list supposed concluded proof, f => do
    guard list.closed
    let goal ← f.datum? 0
    let p ← proof.toPlanAt next (f.part 0)
    return Plan.apps (rule "implied") [list, numeral supposed, numeral concluded, goal, p]
  | .conditions equivalence list proof, f => do
    guard list.closed
    let p ← proof.toPlanAt next (f.part 0)
    return Plan.apps (rule (if equivalence then "equivalent" else "implications")) [list, p]
  | .wlog supposition reductionGoal reduction binds body routes, f => do
    guard (allClosed [supposition, reductionGoal] && Bind.allClosed binds)
    let glue ← f.datum? 0
    let goal ← f.datum? 1
    let actualRoutes ← wlogRoutes next glue binds
    guard (routes == actualRoutes)
    let b ← body.toPlanAt (next + binds.length) (f.part 1)
    -- The branch under the supposition, a function of what it binds, which Mathlib's `wlog`
    -- applies twice: to the context's variables, and in the reduction, to the others.
    let branch := Plan.bindAll true binds next (Plan.apps (rule "withoutLoss") [supposition, goal, b])
    -- The reduction, a proof of `reductionGoal`, given the branch as its first premise.
    let r ← reduction.toPlanAt next (f.part 0)
    let .lam _ symmetry reduced := r.eval | none
    let .pi _ symmetry' (.pi _ negated _) := reductionGoal | none
    let .lam _ negated' _ := reduced | none
    guard ((Bind.bindAll false binds next goal).alphaEq symmetry && symmetry'.alphaEq symmetry &&
      negated'.alphaEq negated)
    Plan.plug glue [branch, .raw (reduced.instantiate branch.eval)]
  | .because reason reasonProof body, f => do
    guard (allClosed [reason, reasonProof])
    let goal ← f.datum? 0
    let binder ← f.binder? 0 1
    let b ← body.toPlanAt (next + 1) (f.part 0)
    return Plan.apps (rule "because") [reason, goal, reasonProof, Plan.lams [binder] next b]

/-- The terms of a chain's links' proofs, in order. -/
def linkPlansAt (next : Nat) : List (Term × Skeleton) → List ProofFrame → Option (List Term.Plan)
  | [], _ => some []
  | (_, proof) :: more, fs => do
    let p ← proof.toPlanAt next (fs.headD .empty)
    return p :: (← linkPlansAt next more fs.tail)

/-- The term of one branch, the eliminator's premise for its case `k`, in the context where the
first `skip` of its binders are bound already, as a disjunction's later cases share the rest of
the disjunction they take apart: what it binds (`Bind.path`) around its case's mark,
`Rule.case k`, and its text's beginning.

Its frame's data say where the text begins: none, at the mark, the branch's goal the mark's; or
the mark's goal and a second mark, `Rule.reduced` or `Rule.unified`, at which the text begins,
the branch's goal the second mark's. Its parts are the body's frame; the path of the binders
before the mark and the one after it (`Bind.path`), both empty for a branch that binds everything
before its mark; and one whose datum is the case's number, as a literal, where it is not its
place among the premises, as an inversion's cases are numbered by the rules whose conclusion
unifies. An optional fifth part retains administrative binders inside the second mark, as
`In each case` defines its target after indexed-case unification. -/
def branchPlanAt (next k skip : Nat) : Branch → ProofFrame → Option Term.Plan
  | .mk _ binds goal body, f => do
    guard (goal.closed && Bind.allClosed binds && skip ≤ binds.length)
    let k ← match (f.part 3).datum? 0 with
      | none => some k
      | some (.natLit n) => some n
      | some _ => none
    let b ← match body with
      | .prepared proofs inner => do
        guard (proofs == branchPreparations f inner)
        inner.toPlanAt (next + binds.length) (f.part 0)
      | body => body.toPlanAt (next + binds.length) (f.part 0)
    let own := binds.drop skip
    let inside := (f.part 4).data
    let (before, after) := match (f.part 1).data, (f.part 2).data, inside with
      | [], [], [] => (if own.isEmpty then [] else [.natLit own.length], [])
      | before, after, _ => (before, after)
    let bound := Bind.pathLength before
    let internal := Bind.pathLength inside
    guard (bound + internal ≤ own.length)
    -- The intervening path can also rebind `Rule.restated` markers, which count in
    -- the context but are not physical lambda/let binders counted by `pathLength`.
    let through := own.length - bound - internal
    let start ← Plan.path inside (own.drop (bound + through))
      (next + skip + bound + through) b
    let (caseGoal, start) ← match f.data with
      | [] => do
        guard inside.isEmpty
        some (goal, start)
      | [caseGoal, mark] =>
        if mark == rule "reduced" || mark == rule "unified" then
          some (caseGoal, Plan.apps mark [goal, start])
        else none
      | _ => none
    let marked := Plan.apps (rule "case")
      [numeral k, caseGoal,
        ← Plan.path after ((own.drop bound).take through) (next + skip + bound) start]
    Plan.path before (own.take bound) (next + skip) marked

/-- The terms of a split's branches, the first the eliminator's `k`-th premise, each marked
`Rule.case` with its number (`branchPlanAt`). -/
def branchPlansAt (next : Nat) : Nat → List Branch → List ProofFrame → Option (List Term.Plan)
  | _, [], _ => some []
  | k, branch :: more, fs => do
    return (← branchPlanAt next k 0 branch (fs.headD .empty)) ::
      (← branchPlansAt next (k + 1) more fs.tail)

/-- The terms of a disjunction's cases, `n` of them, the `k`-th binding the rest of the
disjunction as the cases before it leave it, `min k (n - 2)` binders that the `Or.elim`s around
it bind (`orElims`), then its own. -/
def disjunctPlansAt (next : Nat) : Nat → Nat → List Branch → List ProofFrame → Option (List Term.Plan)
  | _, _, [], _ => some []
  | k, n, branch :: more, fs => do
    return (← branchPlanAt next k (min k (n - 2)) branch (fs.headD .empty)) ::
      (← disjunctPlansAt next (k + 1) n more fs.tail)


end
end ArtaSemantics

namespace ArtaSemantics
open Term

def branchTermCore (next k skip : Nat) (own : List Bind) (inside before after : List Term)
    (goal : Term) (data : List Term) (b : Term) : Option Term := do
  let bound := Bind.pathLength before
  let internal := Bind.pathLength inside
  guard (bound + internal ≤ own.length)
  -- The intervening path can also rebind `Rule.restated` markers, which count in
  -- the context but are not physical lambda/let binders counted by `pathLength`.
  let through := own.length - bound - internal
  let start ← Bind.path inside (own.drop (bound + through))
    (next + skip + bound + through) b
  let (caseGoal, start) ← match data with
    | [] => do
      guard inside.isEmpty
      some (goal, start)
    | [caseGoal, mark] =>
      if mark == rule "reduced" || mark == rule "unified" then
        some (caseGoal, apps mark [goal, start])
      else none
    | _ => none
  let marked := apps (rule "case")
    [numeral k, caseGoal,
      ← Bind.path after ((own.drop bound).take through) (next + skip + bound) start]
  Bind.path before (own.take bound) (next + skip) marked


def branchTermTail (next k skip : Nat) (binds : List Bind) (goal : Term) (f : ProofFrame) (b : Term) : Option Term := do
  let own := binds.drop skip
  let inside := (f.part 4).data
  let (before, after) := match (f.part 1).data, (f.part 2).data, inside with
    | [], [], [] => (if own.isEmpty then [] else [.natLit own.length], [])
    | before, after, _ => (before, after)
  branchTermCore next k skip own inside before after goal f.data b

def branchPlanCore (next k skip : Nat) (own : List Bind) (inside before after : List Term)
    (goal : Term) (data : List Term) (b : Plan) : Option Plan := do
  let bound := Bind.pathLength before
  let internal := Bind.pathLength inside
  guard (bound + internal ≤ own.length)
  -- The intervening path can also rebind `Rule.restated` markers, which count in
  -- the context but are not physical lambda/let binders counted by `pathLength`.
  let through := own.length - bound - internal
  let start ← Plan.path inside (own.drop (bound + through))
    (next + skip + bound + through) b
  let (caseGoal, start) ← match data with
    | [] => do
      guard inside.isEmpty
      some (goal, start)
    | [caseGoal, mark] =>
      if mark == rule "reduced" || mark == rule "unified" then
        some (caseGoal, Plan.apps mark [goal, start])
      else none
    | _ => none
  let marked := Plan.apps (rule "case")
    [numeral k, caseGoal,
      ← Plan.path after ((own.drop bound).take through) (next + skip + bound) start]
  Plan.path before (own.take bound) (next + skip) marked




def branchPlanTail (next k skip : Nat) (binds : List Bind) (goal : Term) (f : ProofFrame) (b : Plan) : Option Plan := do
  let own := binds.drop skip
  let inside := (f.part 4).data
  let (before, after) := match (f.part 1).data, (f.part 2).data, inside with
    | [], [], [] => (if own.isEmpty then [] else [.natLit own.length], [])
    | before, after, _ => (before, after)
  branchPlanCore next k skip own inside before after goal f.data b

theorem branchTermAt_core (next k skip : Nat) (constructor : Lean.Name) (binds : List Bind) (goal : Term) (body : Skeleton) (f : ProofFrame) :
    branchTermAt next k skip (.mk constructor binds goal body) f = (do
  guard (goal.closed && Bind.allClosed binds && skip ≤ binds.length)
  let k ← match (f.part 3).datum? 0 with
    | none => some k
    | some (.natLit n) => some n
    | some _ => none
  let b ← match body with
    | .prepared proofs inner => do
      guard (proofs == branchPreparations f inner)
      inner.toTermAt (next + binds.length) (f.part 0)
    | body => body.toTermAt (next + binds.length) (f.part 0)
  branchTermTail next k skip binds goal f b) := by
  rw [branchTermAt]
  rfl

theorem branchPlanAt_core (next k skip : Nat) (constructor : Lean.Name) (binds : List Bind) (goal : Term) (body : Skeleton) (f : ProofFrame) :
    branchPlanAt next k skip (.mk constructor binds goal body) f = (do
  guard (goal.closed && Bind.allClosed binds && skip ≤ binds.length)
  let k ← match (f.part 3).datum? 0 with
    | none => some k
    | some (.natLit n) => some n
    | some _ => none
  let b ← match body with
    | .prepared proofs inner => do
      guard (proofs == branchPreparations f inner)
      inner.toPlanAt (next + binds.length) (f.part 0)
    | body => body.toPlanAt (next + binds.length) (f.part 0)
  branchPlanTail next k skip binds goal f b) := by
  rw [branchPlanAt]
  rfl

end ArtaSemantics

namespace ArtaSemantics
open Term

theorem branchCore_eval (next k skip : Nat) (own : List Bind) (inside before after : List Term)
    (goal : Term) (data : List Term) (b : Plan) :
    branchTermCore next k skip own inside before after goal data b.eval =
      (branchPlanCore next k skip own inside before after goal data b).map Plan.eval := by
  match data with
  | [] =>
    simp [branchTermCore, branchPlanCore, Plan.eval_path, Option.map_bind, Option.bind_map,
      Function.comp_def]
    simp only [← Plan.eval_path, Plan.eval_apps, List.map_cons, List.map_nil, Plan.eval]
  | [first] => simp [branchTermCore, branchPlanCore]
  | [first, mark] =>
    simp [branchTermCore, branchPlanCore, Plan.eval_path, Option.map_bind, Option.bind_map,
      Function.comp_def, apply_ite]
    congr 1
    funext checked
    congr 1
    funext inner
    split <;> try rfl
    have afterEq := Plan.eval_path after
      ((own.drop (Bind.pathLength before)).take
        (own.length - Bind.pathLength before - Bind.pathLength inside))
      (next + skip + Bind.pathLength before) (Plan.apps (.raw mark) [.raw goal, inner])
    simp only [Plan.eval_apps, List.map_cons, List.map_nil, Plan.eval] at afterEq
    rw [afterEq]
    simp only [Option.bind_map, Function.comp_def]
    simp only [← Plan.eval_path, Plan.eval_apps, List.map_cons, List.map_nil, Plan.eval]
  | _ :: _ :: _ :: _ => simp [branchTermCore, branchPlanCore]

theorem branchTail_eval (next k skip : Nat) (binds : List Bind) (goal : Term) (f : ProofFrame) (b : Plan) :
    branchTermTail next k skip binds goal f b.eval =
      (branchPlanTail next k skip binds goal f b).map Plan.eval := by
  simp only [branchTermTail, branchPlanTail, branchCore_eval]


end ArtaSemantics

namespace ArtaSemantics
open Term

theorem branchPlanAt_eval (next k skip : Nat) (constructor : Lean.Name) (binds : List Bind)
    (goal : Term) (body : Skeleton) (f : ProofFrame)
    (tailLaw : ∀ (k : Nat) (b : Plan), branchTermTail next k skip binds goal f b.eval =
      (branchPlanTail next k skip binds goal f b).map Plan.eval)
    (ih : match body with
      | .prepared _ inner => inner.toTermAt (next + binds.length) (f.part 0) =
          (inner.toPlanAt (next + binds.length) (f.part 0)).map Plan.eval
      | body => body.toTermAt (next + binds.length) (f.part 0) =
          (body.toPlanAt (next + binds.length) (f.part 0)).map Plan.eval) :
    branchTermAt next k skip (.mk constructor binds goal body) f =
      (branchPlanAt next k skip (.mk constructor binds goal body) f).map Plan.eval := by
  rw [branchTermAt_core, branchPlanAt_core]
  cases hk : (f.part 3).datum? 0 with
  | none =>
    split at ih <;>
      simp_all [Option.map_bind, Option.bind_map, Function.comp_def]
  | some term =>
    cases term <;> split at ih <;>
      simp_all [Option.map_bind, Option.bind_map, Function.comp_def]

end ArtaSemantics

namespace ArtaSemantics.Term.Plan

theorem eval_plugBoundRule (glue head goal : Term) (binds : List Bind) (next : Nat) (body : Plan) :
    Term.plug glue [Bind.bindAll true binds next (Term.apps head [goal, body.eval])] =
      (Plan.plug glue [Plan.bindAll true binds next (Plan.apps (.raw head) [.raw goal, body])]).map Plan.eval := by
  rw [eval_plug]
  simp only [List.map_cons, List.map_nil, eval_bindAll, eval_apps, Plan.eval]

end ArtaSemantics.Term.Plan

namespace ArtaSemantics
open Term

theorem Skeleton.toTermAt_wlog_eq_plan
    (next : Nat) (supposition reductionGoal : Term) (reduction : Skeleton)
    (binds : List Bind) (body : Skeleton) (routes : List ReboundRoute) (frame : ProofFrame)
    (ihbody : body.toTermAt (next + binds.length) (frame.part 1) =
      (body.toPlanAt (next + binds.length) (frame.part 1)).map Plan.eval)
    (ihreduction : reduction.toTermAt next (frame.part 0) =
      (reduction.toPlanAt next (frame.part 0)).map Plan.eval) :
    Skeleton.toTermAt next (.wlog supposition reductionGoal reduction binds body routes) frame =
      (Skeleton.toPlanAt next (.wlog supposition reductionGoal reduction binds body routes) frame).map
        Plan.eval := by
  cases closed : (allClosed [supposition, reductionGoal] && Bind.allClosed binds) with
  | false => simp [guard, failure, Skeleton.toTermAt, Skeleton.toPlanAt, closed]
  | true =>
    cases hg : frame.datum? 0 with
    | none => simp [guard, failure, Skeleton.toTermAt, Skeleton.toPlanAt, closed, hg]
    | some glue =>
      cases hgoal : frame.datum? 1 with
      | none => simp [guard, failure, Skeleton.toTermAt, Skeleton.toPlanAt, closed, hg, hgoal]
      | some goal =>
        cases hroutes : wlogRoutes next glue binds with
        | none => simp [guard, failure, Skeleton.toTermAt, Skeleton.toPlanAt, closed, hg, hgoal, hroutes]
        | some actualRoutes =>
          cases same : (routes == actualRoutes) with
          | false => simp [guard, failure, Skeleton.toTermAt, Skeleton.toPlanAt, closed, hg, hgoal, hroutes, same]
          | true =>
            simp [guard, failure, Skeleton.toTermAt, Skeleton.toPlanAt, closed, hg, hgoal, hroutes, same,
              ihbody, ihreduction, Option.map_bind, Option.bind_map, Function.comp_def,
              Plan.eval_bindAll, Plan.eval_apps, Plan.eval]
            congr 1
            funext b
            congr 1
            funext r
            cases he : r.eval with
            | lam name symmetry reduced =>
              cases reductionGoal with
              | pi name' symmetry' tail =>
                cases tail with
                | pi name'' negated goal' =>
                  cases reduced with
                  | lam name''' negated' proof =>
                    simp [Option.map_bind, Function.comp_def, Plan.eval_plug, Plan.eval_bindAll,
                      Plan.eval_apps, Plan.eval]
                  | _ => rfl
                | _ => rfl
              | _ => rfl
            | _ => rfl

end ArtaSemantics

namespace ArtaSemantics
open Term

theorem bind_map_congr {α β γ : Type} (x : Option α) (f : β → γ)
    (l : α → Option γ) (r : α → Option β)
    (same : ∀ a, l a = (r a).map f) : x.bind l = (x.bind r).map f := by
  cases x <;> simp_all

theorem bind_mapped_congr {α β γ δ : Type} (x : Option α)
    (f : α → β) (g : γ → δ) (l : β → Option δ) (r : α → Option γ)
    (same : ∀ a, l (f a) = (r a).map g) :
    (x.map f).bind l = (x.bind r).map g := by
  cases x <;> simp_all

theorem plug_eval (glue : Term) (bs : List Plan) (motives : List Term) :
    glue.plug (bs.map Plan.eval ++ motives) =
      (Plan.plug glue (bs ++ motives.map Plan.raw)).map Plan.eval := by
  simpa [List.map_append, List.map_map, Function.comp_def, Plan.eval] using
    (Plan.eval_plug glue (bs ++ motives.map Plan.raw)).symm

theorem mapM_eval {α : Type} (xs : List α) (f : α → Option Plan) :
    (xs.mapM fun x => (f x).map Plan.eval) = (xs.mapM f).map (List.map Plan.eval) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.mapM_cons, Option.map_bind, Option.bind_map, Function.comp_def, ih]

theorem application_eval (head α target goal glue application : Term)
    (bs : List Plan) (motives : List Term) :
    (do
      let app ← application.plug (bs.map Plan.eval ++ motives)
      let result ← glue.plug [app]
      pure (Term.apps head [α, target, goal, result])) =
    (do
      let app ← Plan.plug application (bs ++ motives.map Plan.raw)
      let result ← Plan.plug glue [app]
      pure (Plan.apps (Plan.raw head) [Plan.raw α, Plan.raw target, Plan.raw goal, result])).map
        Plan.eval := by
  rw [plug_eval]
  apply bind_mapped_congr
  intro app
  have hp := Plan.eval_plug glue [app]
  simp only [List.map_cons, List.map_nil] at hp
  rw [← hp]
  apply bind_mapped_congr
  intro result
  simp [Plan.eval_apps, Plan.eval]

theorem Skeleton.toTermAt_split_eq_plan
    (next : Nat) (kind : SplitKind) (eliminator : Lean.Name) (target : Term)
    (bindings : SplitBindings) (branches : List Branch) (frame : ProofFrame)
    (ihbody : match branches with
      | [.mk _ binds _ body] => body.toTermAt (next + binds.length) ((frame.part 1).part 0) =
          (body.toPlanAt (next + binds.length) ((frame.part 1).part 0)).map Plan.eval
      | _ => True)
    (ihbranches : branchTermsAt next 0 branches (frame.parts.drop 1) =
      (branchPlansAt next 0 branches (frame.parts.drop 1)).map (List.map Plan.eval)) :
    Skeleton.toTermAt next (.split kind eliminator target bindings branches) frame =
      (Skeleton.toPlanAt next (.split kind eliminator target bindings branches) frame).map
        Plan.eval := by
  unfold Skeleton.toTermAt Skeleton.toPlanAt
  apply bind_map_congr
  intro _
  apply bind_map_congr
  intro _
  apply bind_map_congr
  intro _
  apply bind_map_congr
  intro _
  split
  · cases branches with
    | nil => rfl
    | cons branch more =>
      cases more with
      | cons _ _ => cases branch <;> rfl
      | nil =>
        cases branch with
        | mk constructor binds goal body =>
          simp only [] at ihbody ⊢
          apply bind_map_congr
          intro _
          apply bind_map_congr
          intro glue
          apply bind_map_congr
          intro motive
          apply bind_map_congr
          intro value
          apply bind_map_congr
          intro original
          apply bind_map_congr
          intro _
          apply bind_map_congr
          intro routes
          apply bind_map_congr
          intro _
          rw [ihbody]
          apply bind_mapped_congr
          intro b
          have hp := Plan.eval_pathOrAll ((frame.part 1).part 1).data binds next
            (Plan.apps (Plan.raw (rule "inductionStep")) [Plan.raw target, Plan.raw goal, b])
          simp only [Plan.eval_apps, List.map_cons, List.map_nil, Plan.eval] at hp
          rw [hp]
          apply bind_mapped_congr
          intro step
          simpa [Plan.eval_apps, List.map_map, Function.comp_def, Plan.eval] using
            (Plan.eval_plug glue [Plan.apps
              (Plan.apps (Plan.raw (rule "induction")) [Plan.raw motive, Plan.raw value, step])
              ((frame.part 0).data.map Plan.raw)]).symm
  · split
    · rename_i ignored motives eliminators
      apply bind_map_congr
      intro _
      apply bind_map_congr
      intro head
      apply bind_map_congr
      intro _
      apply bind_map_congr
      intro glue
      rw [ihbranches]
      apply bind_mapped_congr
      intro bs
      apply bind_map_congr
      intro _
      simp only [plug_eval]
      rw [mapM_eval]
      apply bind_mapped_congr
      intro parts
      rw [← Plan.eval_plug]
      apply bind_mapped_congr
      intro result
      simp [Plan.eval_apps, Plan.eval]
    · rename_i ignored notParts
      cases kind <;> try exact False.elim (notParts _ _ rfl)
      all_goals
        apply bind_map_congr
        intro head
        apply bind_map_congr
        intro _
        apply bind_map_congr
        intro α
        apply bind_map_congr
        intro goal
        apply bind_map_congr
        intro glue
        rw [ihbranches]
        apply bind_mapped_congr
        intro bs
        apply bind_map_congr
        intro _
        cases h : bindings.arity? with
        | none =>
          apply bind_map_congr
          intro _
          exact application_eval _ _ _ _ _ _ _ _
        | some arity =>
          apply bind_map_congr
          intro routes
          apply bind_map_congr
          intro _
          exact application_eval _ _ _ _ _ _ _ _

end ArtaSemantics

namespace ArtaSemantics
open Term

theorem Skeleton.toTermAt_eq_plan
    (tailLaw : ∀ next k skip binds goal frame b, branchTermTail next k skip binds goal frame b.eval =
      (branchPlanTail next k skip binds goal frame b).map Plan.eval)
    (splitLaw : ∀ next kind eliminator target bindings branches frame,
      (match branches with
        | [.mk _ binds _ body] => body.toTermAt (next + binds.length) ((frame.part 1).part 0) =
            (body.toPlanAt (next + binds.length) ((frame.part 1).part 0)).map Plan.eval
        | _ => True) →
      branchTermsAt next 0 branches (frame.parts.drop 1) =
        (branchPlansAt next 0 branches (frame.parts.drop 1)).map (List.map Plan.eval) →
      Skeleton.toTermAt next (.split kind eliminator target bindings branches) frame =
        (Skeleton.toPlanAt next (.split kind eliminator target bindings branches) frame).map Plan.eval)
    (next : Nat) (s : Skeleton) (f : ProofFrame) :
    s.toTermAt next f = (s.toPlanAt next f).map Plan.eval := by
  apply Skeleton.toTermAt.induct
    (motive_1 := fun next s f => s.toTermAt next f = (s.toPlanAt next f).map Plan.eval)
    (motive_2 := fun next k n bs fs => disjunctTailsAt next k n bs fs =
      (disjunctPlansAt next k n bs fs).map (List.map Plan.eval))
    (motive_3 := fun next k skip b f => branchTermAt next k skip b f =
      (branchPlanAt next k skip b f).map Plan.eval)
    (motive_4 := fun next k bs fs => branchTermsAt next k bs fs =
      (branchPlansAt next k bs fs).map (List.map Plan.eval))
    (motive_5 := fun next links fs => linkTermsAt next links fs =
      (linkPlansAt next links fs).map (List.map Plan.eval))
  all_goals intros
  case case1 =>
    rename_i n k skip constructor binds goal body frame ih
    exact branchPlanAt_eval n k skip constructor binds goal body frame (tailLaw n · skip binds goal frame) ih
  case case32 =>
    rename_i n kind eliminator target bindings branches frame ihStrong ihBranches
    exact splitLaw n kind eliminator target bindings branches frame ihStrong ihBranches
  case case46 =>
    rename_i n supposition reductionGoal reduction binds body routes frame ihBody ihReduction
    exact Skeleton.toTermAt_wlog_eq_plan n supposition reductionGoal reduction binds body routes frame ihBody ihReduction
  all_goals clear tailLaw splitLaw
  case case28 =>
    rename_i n known remaining fact body frame ih
    cases h : frame.datum? 0 with
    | none => simp [Skeleton.toTermAt, Skeleton.toPlanAt, h]
    | some head =>
      by_cases hr : head = rule "remainsRight" <;>
        by_cases hl : head = rule "remainsLeft" <;>
        simp_all [Skeleton.toTermAt, Skeleton.toPlanAt, Option.map_bind,
          Option.bind_map, Function.comp_def, Plan.eval_apps, Plan.eval]
  all_goals simp_all [Skeleton.toTermAt, Skeleton.toPlanAt,
    branchTermsAt, branchPlansAt, disjunctTailsAt, disjunctPlansAt, linkTermsAt, linkPlansAt,
    Option.map_bind, Option.bind_map, Function.comp_def, Plan.eval,
    Plan.eval_apps, Plan.eval_lams, Plan.eval_bindAll, Plan.eval_letsTerm,
    Plan.eval_path, Plan.eval_pathOrAll, Plan.eval_direction, Plan.eval_orElims,
    Plan.eval_combineLinks, ← Plan.eval_plug, Plan.eval_plugBoundRule, Term.abstract, apply_ite]

  case case14 =>
    rename_i n type spec property value obligation body frame ihbody ih
    cases obligation with
    | none => simp [Plan.eval_apps, Plan.eval_lams, Plan.eval]
    | some pair =>
      cases pair
      simp_all [Option.map_bind, Option.bind_map, Function.comp_def, Plan.eval_apps, Plan.eval_lams, Plan.eval]
  case case33 =>
    rename_i n value equation kind eliminator target bindings branches frame ih
    cases h : bindings.arity? <;> simp [Option.map_bind, Function.comp_def, Plan.eval_apps, Plan.eval]
  case case39 =>
    rename_i n value bound instantiated boundProof body uniqueness frame ihbp ihbody ih
    cases uniqueness with
    | none => simp [Plan.eval_apps, Plan.eval]
    | some pair =>
      cases pair
      simp_all [Option.map_bind, Option.bind_map, Function.comp_def, Plan.eval_apps, Plan.eval]

end ArtaSemantics

namespace ArtaSemantics

def Skeleton.toTermDeferred (next : Nat) (s : Skeleton) (f : ProofFrame) : Option Term :=
  (s.toPlanAt next f).map Term.Plan.finish

@[csimp] theorem Skeleton.toTermAt_eq_deferred :
    @Skeleton.toTermAt = @Skeleton.toTermDeferred := by
  funext next s frame
  rw [Skeleton.toTermAt_eq_plan branchTail_eval Skeleton.toTermAt_split_eq_plan]
  unfold Skeleton.toTermDeferred
  rw [← Term.Plan.eval_eq_finish]

end ArtaSemantics

namespace ArtaSemantics

/-- Whether the skeleton `s`, with the frame `f`, denotes the term `t` in a context of `next`
variables: what checks an extraction (`ArtaReader.Certify`), `t` the kernel term erased. -/
def Skeleton.denotes (next : Nat) (s : Skeleton) (f : ProofFrame) (t : Term) : Bool :=
  s.toTermAt next f == some t

end ArtaSemantics
