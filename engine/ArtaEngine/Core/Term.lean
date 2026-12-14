module
public import ArtaEngine.Core.Types

/-!
# Terms of the sealed core

This file defines how the engine represents a Lean term, and the operations that the proof rules
use on terms: substitution, reduction, comparison, and the contexts that terms are checked in.
Every proof the engine checks becomes a term built here, so this is a good file to read first.

## Three design decisions

**A term's type says what it may refer to.** A term has type `Tm I u s`.
- `I` is the *interface*: the fixed set of global declarations (definitions, theorems, inductive
  types) that the term may name.
- `u` is the number of universe parameters in scope.
- `s` is the *scope*: the binders the term sits under, innermost first.

A variable is not a number but a position, `At x s`: evidence that binder `x` occurs in `s`. So a
term that mentions a variable out of scope, or a global outside its interface, cannot be built at
all, and that mistake is a type error in the engine rather than a bug found by testing. This is the
*intrinsically scoped* representation of terms. Lean's own `Expr` uses plain numbers for bound
variables, and checks that they are in scope as it runs.

**Every step costs fuel.** The operations here return `Work α` (see `Types.lean`): a computation
that runs on a fixed allowance and either succeeds, refuses its input with a reason, or stops
because the allowance ran out. Building a node and taking one apart each spend one unit. The
constructors of `Tm` are private, so no code outside this file can build or take apart a term
without paying for each node it touches. The derived `SizeOf`
instance is turned off for the same reason: it would be a way to recurse over a term for free.

**Clients see one layer at a time.** `Layer` describes a single node of a term with its children
left abstract. Clients take a term apart with `Tm.view`, which returns its top layer, and build one
with `Tm.build`, which takes a layer. A traversal such as `Tm.fold` is written once, over layers,
and the client supplies the step for one node. (In the vocabulary of recursion schemes, `Layer` is
the term's pattern functor.) Going through layers lets this file hide two things: the binder hints,
names and visibility kept only for printing, which no rule may depend on; and the constructors.

## The eight kinds of node

| Node    | Meaning                                         | In Lean's `Expr`      |
|---------|-------------------------------------------------|-----------------------|
| `var`   | a bound variable                                | `bvar`                |
| `const` | a global declaration, at universe levels        | `const`               |
| `sort`  | a universe, `Sort l`                            | `sort`                |
| `lit`   | a natural-number or string literal              | `lit`                 |
| `app`   | an application `f a`                            | `app`                 |
| `proj`  | field `i` of a value of a structure type        | `proj`                |
| `bind`  | `∀ x : A, B` (`pi`) or `fun x : A => b` (`lam`) | `forallE`, `lam`      |
| `letE`  | `let x : A := v; b`                             | `letE`                |

Lean's metavariables, free variables and metadata have no counterpart: the core works only with
fully elaborated terms whose free variables are positions in a scope.

## The parts of this file

1. Terms and layers: `Layer`, `Tm`, `Tm.build`, `Tm.view` and the folds.
2. Moving a term to another scope: renaming (`Tm.thin`, `Tm.weaken`), substitution (`Tm.subst`,
   `Tm.instantiate`) and universe levels (`Tm.instantiateLevels`).
3. Moving a term to another interface: `Rebase`.
4. What a term refers to: `Tm.references`.
5. Comparing terms: `Tm.same`.
6. Reduction to weak head normal form: `Tm.whnf`.
7. Goals: a term together with where in the author's text it came from, so that a message can
   point at the words the author wrote.
8. Contexts: the assumptions and definitions that a proof step is checked under.

## Lean notation used here

- An argument in braces, such as `{s : Scope}`, is implicit: Lean infers it from the others.
- A `private` name is visible only in this file. Privacy is how the file keeps its invariants.
- A `partial def` is a function whose termination Lean does not prove. Here each recursive step
  spends fuel, so the allowance bounds it.
- Inside `do`, `← e` runs the computation `e` and uses its result.
- `refuse "…"` ends the computation by refusing the input, with that reason.
-/

public section
namespace ArtaEngine.Core

/-! ## Terms and layers -/

/-- How a binder's argument is supplied, as Lean prints it: `(x)`, `{x}`, `⦃x⦄` or `[x]`.
Kept for printing only. -/
inductive Visibility where | explicit | implicit | strictImplicit | instImplicit
  deriving BEq, Inhabited, Hashable

/-- What a binder carries for printing: its name and visibility. No rule may depend on it. -/
structure Hint where
  name : Lean.Name := .anonymous
  visibility : Visibility := .explicit
  deriving BEq, Inhabited, Hashable

/-- The two binders: a dependent function type `∀ x : A, B`, or a function `fun x : A => b`. -/
inductive Binding where | pi | lam
  deriving BEq, Hashable

/-- A literal value. -/
inductive Literal where | nat (value : Nat) | str (value : String)
  deriving BEq, Hashable

/-- One node of a term, with its children of type `child`. Its two parameters say what a client
sees at binders (`H`, the hint, or `Unit` when hints are hidden) and at children (`child`, which is
`Tm` for one step of inspection, or a client's result type for a fold).

A node under a binder, the body of `bind` and `letE`, is at the scope extended by that binder,
`id :: s`. That is how the scope index tracks which variables each subterm may mention. -/
inductive Layer (I : Frozen) (u : Nat) (H : Type) (child : Scope → Type) : Scope → Type where
  | var {s : Scope} {b : BinderId} (pos : At b s) : Layer I u H child s
  | const {s : Scope} (g : Global I) (levels : Vector (Level u) g.header.arity) : Layer I u H child s
  | sort {s : Scope} (level : Level u) : Layer I u H child s
  | lit {s : Scope} (value : Literal) : Layer I u H child s
  | app {s : Scope} (fn arg : child s) : Layer I u H child s
  | proj {s : Scope} (g : Global I) (field : Fin (g.header.fields.getD 0)) (base : child s) : Layer I u H child s
  | bind {s : Scope} (kind : Binding) (id : BinderId) (hint : H) (domain : child s) (body : child (id :: s)) : Layer I u H child s
  | letE {s : Scope} (id : BinderId) (hint : H) (nondep : Bool) (type value : child s) (body : child (id :: s)) : Layer I u H child s

variable {I : Frozen} {u : Nat} {s t : Scope}

private def Layer.mapM {m : Type → Type} [Monad m] {H H' : Type} {C D : Scope → Type}
    (hint : H → H') (child : ∀ {w}, C w → m (D w)) :
    Layer I u H C s → m (Layer I u H' D s)
  | .var pos => return .var pos
  | .const g us => return .const g us
  | .sort l => return .sort l
  | .lit v => return .lit v
  | .app f a => return .app (← child f) (← child a)
  | .proj g i e => return .proj g i (← child e)
  | .bind k b h d e => return .bind k b (hint h) (← child d) (← child e)
  | .letE b h n d v e => return .letE b (hint h) n (← child d) (← child v) (← child e)

-- The generated SizeOf instance would give clients a second, unmetered fold.
set_option genSizeOf false in
/-- A term. Its constructors mirror `Layer`'s and are private: code outside this file builds a
term with `Tm.build` and inspects one with `Tm.view`, and both are metered. -/
inductive Tm (I : Frozen) (u : Nat) : Scope → Type where
  | private ofVar {s : Scope} {b : BinderId} (pos : At b s) : Tm I u s
  | private ofConst {s : Scope} (g : Global I) (levels : Vector (Level u) g.header.arity) : Tm I u s
  | private ofSort {s : Scope} (level : Level u) : Tm I u s
  | private ofLit {s : Scope} (value : Literal) : Tm I u s
  | private ofApp {s : Scope} (fn arg : Tm I u s) : Tm I u s
  | private ofProj {s : Scope} (g : Global I) (field : Fin (g.header.fields.getD 0)) (base : Tm I u s) : Tm I u s
  | private ofBind {s : Scope} (kind : Binding) (id : BinderId) (hint : Hint) (domain : Tm I u s) (body : Tm I u (id :: s)) : Tm I u s
  | private ofLetE {s : Scope} (id : BinderId) (hint : Hint) (nondep : Bool) (type value : Tm I u s) (body : Tm I u (id :: s)) : Tm I u s

/-- Build one node from a layer, for one unit of fuel. The layer's type already guarantees that
every variable, universe argument, field index and binder body is in range, so there is nothing
left to check here. A `let` keeps only its binder's name, since a let has no visibility. -/
def Tm.build (layer : Layer I u Hint (Tm I u) s) : Work (Tm I u s) := do
  Work.spend
  return match layer with
    | .var i => .ofVar i
    | .const g us => .ofConst g us
    | .sort l => .ofSort l
    | .lit v => .ofLit v
    | .app f x => .ofApp f x
    | .proj g i e => .ofProj g i e
    | .bind k b h d e => .ofBind k b h d e
    | .letE b h n d v e => .ofLetE b {name := h.name} n d v e

/-- Take one node apart, for one unit of fuel, presenting its binder hints through `hint`. -/
private def Tm.unpack {H : Type} (hint : Hint → H) (term : Tm I u s) :
    Work (Layer I u H (Tm I u) s) := do
  Work.spend
  return match term with
    | .ofVar i => .var i
    | .ofConst g us => .const g us
    | .ofSort l => .sort l
    | .ofLit v => .lit v
    | .ofApp f x => .app f x
    | .ofProj g i e => .proj g i e
    | .ofBind k b h d e => .bind k b (hint h) d e
    | .ofLetE b h n d v e => .letE b (hint h) n d v e

/-- The top layer with its hints, for the code in Core that installs declarations. -/
def Tm.installLayer (e : Tm I u s) := e.unpack id

/-- The top layer with its hints hidden. This is how rules inspect a term. -/
def Tm.view (e : Tm I u s) := e.unpack (fun _ => ())

/-- The algebra receives the results for the children. No term or attached hint is exposed. -/
partial def Tm.fold {C : Scope → Type} (algebra : ∀ {w}, Layer I u Unit C w → Work (C w))
    {s : Scope} (e : Tm I u s) : Work (C s) := do
  let n ← e.view
  algebra (← n.mapM id (fun child => child.fold algebra))

/-- The adapter preserves binder information when it proposes a native declaration. Other
clients fold over the same children with the binder hints hidden. -/
partial def Tm.foldHints {C : Scope → Type} (algebra : ∀ {w}, Layer I u Hint C w → Work (C w))
    {s : Scope} (e : Tm I u s) : Work (C s) := do
  let n ← e.unpack id
  algebra (← n.mapM id (fun child => child.foldHints algebra))

/-- Apply the client step to each rebuilt node after its children, retaining its binder hint. -/
def Tm.rewrite (step : ∀ {w : Scope}, Tm I u w → Work (Tm I u w)) (e : Tm I u s) : Work (Tm I u s) :=
  e.foldHints fun layer => do step (← Tm.build layer)

/-- The same term with every hint cleared. -/
def Tm.stripHints (e : Tm I u s) : Work (Tm I u s) :=
  e.fold fun layer => Tm.build (Id.run (layer.mapM (fun _ => {}) pure))

/-- The global named `name` at the given universe levels. Refuses an unknown name or the wrong
number of levels. -/
def Tm.global (name : Lean.Name) (levels : Array (Level u)) : Work (Tm I u s) := do
  let g ← I.resolve name
  if h : levels.size = g.header.arity then Tm.build (.const g ⟨levels, h⟩)
  else refuse "wrong number of universe arguments"

/-! ## Moving a term to another scope

A *renaming* maps each variable of scope `s` to a variable of scope `t`. A *substitution* maps
each variable of `s` to a whole term at `t`. Both are total functions on positions, so a
substitution cannot leave a variable unmapped. Both are carried under binders by extending them
with the new binder, which maps to itself. -/

abbrev Renaming (s t : Scope) := ∀ {x : BinderId}, At x s → Work (At x t)
abbrev Substitution (I : Frozen) (u : Nat) (s t : Scope) :=
  ∀ {x : BinderId}, At x s → Work (Tm I u t)

/-- The one traversal behind renaming and substitution: rebuild every node, map each variable
with `onVar`, and extend the map with `under` when passing a binder. -/
private partial def Tm.transport {M : Scope → Scope → Type}
    (onVar : ∀ {a b}, M a b → Substitution I u a b)
    (under : ∀ {a b}, M a b → (x : BinderId) → M (x :: a) (x :: b))
    {s t : Scope} (m : M s t) (e : Tm I u s) : Work (Tm I u t) := do
  let again := fun child => Tm.transport onVar under m child
  match ← e.unpack id with
  | .var i => onVar m i
  | .sort l => Tm.build (.sort l)
  | .const g us => Tm.build (.const g us)
  | .lit v => Tm.build (.lit v)
  | .app f a => Tm.build (.app (← again f) (← again a))
  | .proj g i b => Tm.build (.proj g i (← again b))
  | .bind k x h d b => Tm.build (.bind k x h (← again d) (← Tm.transport onVar under (under m x) b))
  | .letE x h n d v b =>
    Tm.build (.letE x h n (← again d) (← again v) (← Tm.transport onVar under (under m x) b))

private def underRenaming (r : Renaming s t) (b : BinderId) : Renaming (b :: s) (b :: t)
  | _, .here => do Work.spend; return .here
  | _, .there p => do Work.spend; return .there (← r p)

/-- Rename the variables of a term. -/
def Tm.thin (r : Renaming s t) (e : Tm I u s) : Work (Tm I u t) :=
  e.transport (M := Renaming) (fun {_ _} r {_} i => do Tm.build (.var (← r i))) underRenaming (@r)

/-- The same term, valid under one more binder `b`. -/
def Tm.weaken (b : BinderId) (e : Tm I u s) : Work (Tm I u (b :: s)) :=
  e.thin fun i => pure (.there i)

private def underSubstitution (sub : Substitution I u s t) (b : BinderId) :
    Substitution I u (b :: s) (b :: t)
  | _, .here => Tm.build (.var .here)
  | _, .there p => do Work.spend; (← sub p).weaken b

/-- Replace every variable of a term by a term. -/
def Tm.subst (sub : Substitution I u s t) (e : Tm I u s) : Work (Tm I u t) :=
  e.transport (M := Substitution I u) (fun {_ _} r {_} i => r i) underSubstitution (@sub)

/-- Substitute `arg` for a body's innermost bound variable: from the body `b` of `fun x => b`
and an argument `a`, the term `b[x := a]`. -/
def Tm.instantiate {b : BinderId} (body : Tm I u (b :: s)) (arg : Tm I u s) : Work (Tm I u s) :=
  body.subst replace
where
  replace : Substitution I u (b :: s) s
    | _, .here => pure arg
    | _, .there i => Tm.build (.var i)

/-- Replace each universe parameter by its level in `σ`. One unit for each level node. -/
def Level.instantiate {v : Nat} (σ : Vector (Level v) u) : Level u → Work (Level v)
  | .zero => do Work.spend; return .zero
  | .param i => do Work.spend; return σ[i]
  | .succ l => do Work.spend; return .succ (← l.instantiate σ)
  | .max l r => do Work.spend; return .max (← l.instantiate σ) (← r.instantiate σ)
  | .imax l r => do Work.spend; return .imax (← l.instantiate σ) (← r.instantiate σ)

/-- A term at the levels `σ` of its universe parameters. Hints are kept, one unit for each node. -/
private partial def Tm.substituteLevels {v : Nat} {s : Scope} (σ : Vector (Level v) u) (e : Tm I u s) :
    Work (Tm I v s) := do
  Work.spend
  match e with
  | .ofVar i => return .ofVar i
  | .ofConst g us => return .ofConst g (← us.mapM (·.instantiate σ))
  | .ofSort l => return .ofSort (← l.instantiate σ)
  | .ofLit v => return .ofLit v
  | .ofApp f a => return .ofApp (← f.substituteLevels σ) (← a.substituteLevels σ)
  | .ofProj g i b => return .ofProj g i (← b.substituteLevels σ)
  | .ofBind k x h d b => return .ofBind k x h (← d.substituteLevels σ) (← b.substituteLevels σ)
  | .ofLetE x h n d v b =>
    return .ofLetE x h n (← d.substituteLevels σ) (← v.substituteLevels σ) (← b.substituteLevels σ)

/-- Specializing at the declaration's own parameters preserves every node, binder and hint. -/
def Tm.instantiateLevels {v : Nat} {s : Scope} (σ : Vector (Level v) u) (e : Tm I u s) :
    Work (Tm I v s) := do
  if h : u = v then
    Work.spend
    let unchanged ← Work.forRange u true fun i _ => do
      Work.spend
      if let .param j := σ[i] then
        if i.val == j.val then return .yield true
      return .done false
    if unchanged then return h ▸ e
  e.substituteLevels σ

/-! ## Moving a term to another interface

As a book is checked, its interface grows declaration by declaration. A term formed against an
earlier interface is carried into a later one by mapping each global it mentions. `Tm.rebase` also
renames the term's variables into a target scope; `Inclusion.term`, which carries a term into the
grown interface, keeps its scope. -/

/-- How a term moves from interface `I` to interface `J` at a target scope `t`. Each constant,
at its levels, becomes a term of `J` at `t`, and each projection owner becomes a global of `J`
with the same field count. -/
structure Rebase (I J : Frozen) (u : Nat) (t : Scope) where
  const : (g : Global I) → Vector (Level u) g.header.arity → Work (Tm J u t)
  owner : (g : Global I) → Work {h : Global J // h.header.fields.getD 0 = g.header.fields.getD 0}

/-- The client supplies its images in the outer target. Compose the weakenings under
nested binders and traverse the image just once when it contains local references. -/
private inductive AddedBinders (t : Scope) : Scope → Type where
  | none : AddedBinders t t
  | cons {w : Scope} (before : AddedBinders t w) (binder : BinderId) : AddedBinders t (binder :: w)

private def AddedBinders.position {t : Scope} {b : BinderId} (pos : At b t) :
    {w : Scope} → AddedBinders t w → Work (At b w)
  | _, .none => pure pos
  | _, .cons old _ => do Work.spend; return .there (← position pos old)

private def AddedBinders.lift {I : Frozen} {u : Nat} {t : Scope} (e : Tm I u t) :
    {w : Scope} → AddedBinders t w → Work (Tm I u w)
  | _, .none => pure e
  | _, a@(.cons ..) =>
    match e with
    | .ofConst g us => pure (.ofConst g us)
    | .ofSort l => pure (.ofSort l)
    | .ofLit v => pure (.ofLit v)
    | _ => e.thin (fun i => position i a)

private partial def Tm.rebaseUnder {J : Frozen} {s t w : Scope} (r : Rebase I J u t)
    (application? : Option (∀ {src : Scope}, Tm I u src → Work (Option (Tm J u t))))
    (added : AddedBinders t w) (vars : Renaming s w) (e : Tm I u s) : Work (Tm J u w) := do
  Work.spend
  match e with
  | .ofVar i => return .ofVar (← vars i)
  | .ofConst g us => AddedBinders.lift (← r.const g us) added
  | .ofSort l => return .ofSort l
  | .ofLit v => return .ofLit v
  | .ofApp f a =>
    if let some matchApplication := application? then
      if let some image ← matchApplication e then return ← AddedBinders.lift image added
    return .ofApp (← f.rebaseUnder r application? added vars) (← a.rebaseUnder r application? added vars)
  | .ofProj g i b =>
    let ⟨h, same⟩ ← r.owner g
    return .ofProj h ⟨i.val, by have := i.isLt; omega⟩ (← b.rebaseUnder r application? added vars)
  | .ofBind k x h d b =>
    return .ofBind k x h (← d.rebaseUnder r application? added vars)
      (← b.rebaseUnder r application? (.cons added x) (underRenaming (fun i => vars i) x))
  | .ofLetE x h n d v b =>
    return .ofLetE x h n (← d.rebaseUnder r application? added vars) (← v.rebaseUnder r application? added vars)
      (← b.rebaseUnder r application? (.cons added x) (underRenaming (fun i => vars i) x))

/-- Carry a term from one interface to another. Hints are kept. Each node costs one unit, and the
client's images are weakened under the binders they are placed beneath. The variables of `s` are
renamed into the target scope `t`. -/
def Tm.rebase {J : Frozen} {t : Scope} (r : Rebase I J u t) (vars : Renaming s t) (e : Tm I u s) :
    Work (Tm J u t) :=
  e.rebaseUnder r none .none vars

/-- Replace a prescribed application before visiting its head or arguments. Like
a constant image, the replacement is weakened under the binders that enclose it. -/
def Tm.rebaseSpines {J : Frozen} {t : Scope} (r : Rebase I J u t) (vars : Renaming s t)
    (image : ∀ {src : Scope}, Tm I u src → Work (Option (Tm J u t))) (e : Tm I u s) :
    Work (Tm J u t) :=
  e.rebaseUnder r (some image) .none vars

/-- A term over a sub-interface rebases into the whole: each global resolves in `I` by name
and must have the same header there. -/
def Rebase.inclusion (J I : Frozen) {u : Nat} {t : Scope} : Rebase J I u t where
  const g us := do
    let h ← I.resolve g.header.name
    unless h.header == g.header do refuse s!"global differs in the containing interface: {g.header.name}"
    if same : h.header.arity = g.header.arity then Tm.build (.const h (us.cast same.symm))
    else refuse s!"global differs in the containing interface: {g.header.name}"
  owner g := do
    let h ← I.resolve g.header.name
    unless h.header == g.header do refuse s!"global differs in the containing interface: {g.header.name}"
    if same : h.header.fields.getD 0 = g.header.fields.getD 0 then return ⟨h, same⟩
    else refuse s!"global differs in the containing interface: {g.header.name}"

/-! ## What a term refers to -/

/-- What a term refers to, as plain data: its free variables, as offsets into its scope with the
innermost binder at 0, ascending; and its globals, distinct, in first-occurrence order. -/
structure References where
  locals : Array Nat
  globals : Array Lean.Name
  deriving BEq, Repr

private structure Collected where
  locals : Std.HashSet Nat := {}
  seen : Std.HashSet Lean.Name := {}
  globals : Array Lean.Name := #[]

private def Collected.global (c : Collected) (n : Lean.Name) : Collected :=
  if c.seen.contains n then c else {c with seen := c.seen.insert n, globals := c.globals.push n}

private partial def Tm.collect {s : Scope} (depth : Nat) (e : Tm I u s) (acc : Collected) : Work Collected := do
  Work.spend
  match e with
  | .ofVar i =>
    let k ← i.offset
    return if k < depth then acc else {acc with locals := acc.locals.insert (k - depth)}
  | .ofConst g _ => return acc.global g.header.name
  | .ofSort _ | .ofLit _ => return acc
  | .ofApp f a => a.collect depth (← f.collect depth acc)
  | .ofProj g _ b => b.collect depth (acc.global g.header.name)
  | .ofBind _ _ _ d b => b.collect (depth + 1) (← d.collect depth acc)
  | .ofLetE _ _ _ d v b => b.collect (depth + 1) (← v.collect depth (← d.collect depth acc))

private def Collected.finish (c : Collected) : Work References := do
  let locals := c.locals.toArray
  Work.spend locals.size
  return ⟨locals.qsort (· < ·), c.globals⟩

/-- Free variables and globals, visiting each node once. A projection's owner counts as a global. -/
def Tm.references (e : Tm I u s) : Work References := do
  (← e.collect 0 {}).finish


/-! ## Comparing terms -/

/-- Two notions of equality. `kernel` ignores binder hints, as Lean's kernel does. `exact` also
requires the same hints, for records that must reproduce what the author wrote. Neither
unfolds anything: terms that are equal only after reduction are not `same`. -/
inductive Equality where | kernel | exact
  deriving BEq

private def sameLevels {m n : Nat} (l : Vector (Level u) m) (r : Vector (Level u) n) : Work Bool := do
  if h : m = n then
    for i in [:m] do
      if hi : i < m then
        unless ← l[i].same (r[i]'(h ▸ hi)) do return false
    return true
  return false

/-- Kernel-record equality is structural modulo bound names and visibility. Both modes
compare variables and universes by position, including under different binder identities. -/
partial def Tm.same (mode : Equality) {s t : Scope} (a : Tm I u s) (b : Tm I u t) : Work Bool := do
  match ← a.unpack id, ← b.unpack id with
  | .var x, .var y => return (← x.offset) == (← y.offset)
  | .const g us, .const h vs => if g.header.name == h.header.name then sameLevels us vs else return false
  | .sort l, .sort r => l.same r
  | .lit v, .lit w => return v == w
  | .app f a, .app g b => if ← f.same mode g then a.same mode b else return false
  | .proj g i e, .proj h j f =>
    if g.header.name == h.header.name && i.val == j.val then e.same mode f else return false
  | .bind k _ h d e, .bind j _ h' d' e' =>
    if k == j && (mode == .kernel || h == h') && (← d.same mode d') then e.same mode e' else return false
  | .letE _ h n d v e, .letE _ h' n' d' v' e' =>
    if n == n' && (mode == .kernel || h == h') && (← d.same mode d') && (← v.same mode v') then
      e.same mode e'
    else return false
  | _, _ => return false

/-- Equality available to rules compares the kernel fields and ignores wire hints. -/
def Tm.sameKernel {s t : Scope} (a : Tm I u s) (b : Tm I u t) : Work Bool :=
  a.same .kernel b

/-! ## Reduction

Reduction rewrites a term into a simpler one with the same meaning. The engine uses five kinds of
step, named as in the type theory literature:
- β: a function applied to an argument, `(fun x => b) a`, steps to `b[x := a]`;
- ζ: `let x := v; b` steps to `b[x := v]`;
- δ: a transparent global steps to its definition;
- ι: a recursor applied to a constructor steps by the matching rule, as `Nat.rec z s 0` steps to
  `z`;
- projection: field `i` of a constructor application steps to that constructor's `i`th field.

β, ζ and projection need nothing but the term. δ and ι need the bodies of definitions and
recursor rules, which a `Reduction` supplies. -/

/-- A shaped environment supplies the checked bodies at these universe arguments: the
transparent definitions (δ) and each recursor's rules (ι), by rule position.
The pilot can also work over an opaque interface. -/
structure Reduction (I : Frozen) (u : Nat) (s : Scope) where
  private mk ::
  private delta : (g : Global I) → Vector (Level u) g.header.arity → Work (Option (Tm I u s))
  private iota : (g : Global I) → Vector (Level u) g.header.arity → Nat → Work (Option (Tm I u s)) :=
    fun _ _ _ => pure none

/-- An environment that unfolds nothing, so that only β, ζ and projection steps apply. -/
def Reduction.opaqueOnly : Reduction I u s := ⟨fun _ _ => pure none, fun _ _ _ => pure none⟩

/-- The specialized closed body available for δ-credit at this global. -/
def Reduction.definition (defs : Reduction I u []) (g : Global I)
    (us : Vector (Level u) g.header.arity) : Work (Option (Tm I u [])) := do
  if g.header.transparent then defs.delta g us else return none

/-- The specialized closed ι rule at this position in the header's recursor table. -/
def Reduction.rule (defs : Reduction I u []) (g : Global I)
    (us : Vector (Level u) g.header.arity) (j : Nat) : Work (Option (Tm I u [])) := do
  if g.header.recursor.any (fun r => j < r.rules.size) then defs.iota g us j else return none

/-- The adapter checks generated rule bodies against the export. -/
def Reduction.installRule (r : Reduction I u s) (g : Global I)
    (us : Vector (Level u) g.header.arity) (j : Nat) := r.iota g us j

private partial def Tm.spineAux (e : Tm I u s) (args : List (Tm I u s)) :
    Work (Tm I u s × List (Tm I u s)) := do
  match ← e.view with
  | .app f a => f.spineAux (a :: args)
  | _ => return (e, args)

/-- The application head and its arguments, from first to last. Each visited node costs one unit. -/
def Tm.spine (e : Tm I u s) : Work (Tm I u s × List (Tm I u s)) := e.spineAux []

/-- ι: a recursor applied up to its major premise, whose head is one of its rules' constructors
with that constructor's parameters and fields, steps to the rule's body applied to the
parameters, motives and minor premises, then the constructor's fields, then the remaining
arguments. The caller supplies the major premise in weak head normal form. -/
private def Tm.iota (defs : Reduction I u s) (head : Tm I u s) (args : List (Tm I u s))
    (whnf : Tm I u s → Work (Tm I u s)) : Work (Option (Tm I u s)) := do
  let .const g us ← head.view | return none
  let some r := g.header.recursor | return none
  let before := r.params + r.motives + r.minors
  let some major := args[before + r.indices]? | return none
  let (ctorHead, ctorArgs) ← (← whnf major).spine
  let .const c _ ← ctorHead.view | return none
  let some info := c.header.constructor | return none
  let some j := r.rules.findIdx? (·.1 == c.header.name) | return none
  let some (_, fields) := r.rules[j]? | return none
  unless ctorArgs.length == info.parameters + fields do return none
  let some rhs ← defs.iota g us j | return none
  let rest := args.take before ++ ctorArgs.drop info.parameters ++ args.drop (before + r.indices + 1)
  return some (← rest.foldlM (fun f x => Tm.build (.app f x)) rhs)

/-- Reduce a term to weak head normal form: take reduction steps at the head of the term until
none applies. Only the head is reduced. In `(fun x => x) (f ((fun y => y) a))` the outer
application steps to `f ((fun y => y) a)`, which is in weak head normal form, though its argument
could still step. This is the reduction a rule needs to see what kind of term it has.

Weak head reduction shares the caller's balance with substitution, approved
delta bodies, recursor rules and projection spines. Closer credit has a separate semantic domain. -/
partial def Tm.whnf (e : Tm I u s) (defs : Reduction I u s := .opaqueOnly) : Work (Tm I u s) := do
  match ← e.view with
  | .letE _ _ _ _ v body => (← body.instantiate v).whnf defs
  | .app f a =>
    let head ← f.whnf defs
    match ← head.view with
    | .bind .lam _ _ _ body => (← body.instantiate a).whnf defs
    | _ =>
      let stuck ← Tm.build (.app head a)
      let (h, args) ← stuck.spine
      match ← Tm.iota defs h args (·.whnf defs) with
      | some next => next.whnf defs
      | none => return stuck
  | .const g us =>
    if g.header.transparent then
      if let some body ← defs.delta g us then return ← body.whnf defs
    return e
  | .proj g field base =>
    let base ← base.whnf defs
    let (head, args) ← base.spine
    if let .const ctor _ ← head.view then
      if let some info := ctor.header.constructor then
        let fields := g.header.fields.getD 0
        if info.owner == g.header.name && args.length == info.parameters + fields then
          if let some value := args[info.parameters + field.val]? then return ← value.whnf defs
    Tm.build (.proj g field base)
  | _ => return e

/-! ## Goals

A *goal* is a claim to be proved, together with its origin: where in the author's text the claim
came from. The origin lets a message point at the words the author wrote, and lets the engine
tell a formula the author wrote from one the engine produced. Each operation on goals keeps
the origin in step with the claim. -/

set_option genSizeOf false in
/-- The rule receives the goal and its unreduced origin together. The reader supplies
the written tree and elaborates with the identity selected from that tree. -/
structure Goal (I : Frozen) (u : Nat) (s : Scope) where
  private mk ::
  claim : Tm I u s
  origin : FormulaOrigin

/-- A goal the author wrote, at its origin in the text. -/
def Goal.written (origin : FormulaOrigin) (claim : Tm I u s) : Work (Goal I u s) := do
  Work.spend
  return ⟨claim, origin⟩

/-- A goal the engine generated at a binder of a sentence. -/
def Goal.generated (id : BinderId) (claim : Tm I u s) : Work (Goal I u s) := do
  Work.spend
  return ⟨claim, .generated id⟩

/-- An engine-supplied term has no written binder. -/
def Goal.supplied (claim : Tm I u s) : Goal I u s := ⟨claim, .supplied⟩

/-- The same goal, valid under one more binder. -/
def Goal.weaken (goal : Goal I u s) (x : BinderId) : Work (Goal I u (x :: s)) := do
  return ⟨← goal.claim.weaken x, goal.origin⟩

/-- Substitution preserves the source of the surrounding formula. A replaced variable
is supplied by the rule and cannot donate a spelling to that occurrence. -/
def Goal.subst (goal : Goal I u s) (sub : Substitution I u s t) : Work (Goal I u t) := do
  let origin := if let .ofVar _ := goal.claim then .supplied else goal.origin
  return ⟨← goal.claim.subst @sub, origin⟩

/-- Substitute `value` for the goal's innermost bound variable, the head of its scope. -/
def Goal.instantiate {x : BinderId} (goal : Goal I u (x :: s)) (value : Tm I u s) : Work (Goal I u s) :=
  goal.subst fun {_} pos => match pos with
    | .here => pure value
    | .there p => Tm.build (.var p)

/-- Open a bound position under the name introduced by the sentence. -/
def Goal.openAs {old : BinderId} (goal : Goal I u (old :: s)) (fresh : BinderId) : Work (Goal I u (fresh :: s)) :=
  goal.subst fun {_} pos => match pos with
    | .here => Tm.build (.var .here)
    | .there p => Tm.build (.var (.there p))

/-- A product obtained only by reduction has no written product at this position. -/
def Goal.product? (goal : Goal I u s) (defs : Option (Reduction I u s) := none) :
    Work (Option ((x : BinderId) × Goal I u s × Goal I u (x :: s))) := do
  let claim ← match defs with | none => pure goal.claim | some r => goal.claim.whnf r
  let .bind .pi x _ dom body ← claim.view | return none
  let origins := match goal.claim with
    | .ofBind .pi .. => goal.origin.productParts x
    | _ => (.supplied, .supplied)
  return some ⟨x, ⟨dom, origins.1⟩, ⟨body, origins.2⟩⟩

/-- The bridge of Suffices has a generated arrow and the two original operands. -/
def Goal.implies (site : BinderId) (premise conclusion : Goal I u s) : Work (Goal I u s) := do
  return ⟨← Tm.build (.bind .pi site {} premise.claim (← conclusion.claim.weaken site)),
    .product premise.origin conclusion.origin⟩

/-- Choose builds both the existential and its source from the same sentence binder. -/
def Goal.existsOf (x : BinderId) (name : Option Ident) (level : Level u) (domain : Tm I u s)
    (property : Goal I u (x :: s)) : Work (Tm I u s × Goal I u s) := do
  let hint : Hint := {name := name.elim .anonymous (fun token => .mkSimple token.spelling)}
  let pred ← Tm.build (.bind .lam x hint domain property.claim)
  let family ← Tm.build (.app (← Tm.global `Exists #[level]) domain)
  return (pred, ⟨← Tm.build (.app family pred), .choice x name property.origin⟩)

/-- Expose a structure application. Only arguments of the source head can carry its
operand origins. An application introduced by unfolding has generated operands. -/
def Goal.spine (goal : Goal I u s) (defs : Reduction I u s) :
    Work (Tm I u s × Tm I u s × Array (Goal I u s)) := do
  let exposed ← goal.claim.whnf defs
  let (head, args) ← exposed.spine
  let (original, _) ← goal.claim.spine
  let origins := match original, head with
    | .ofConst g _, .ofConst h _ =>
      if g.header.name == h.header.name && !g.header.transparent && g.header.recursor.isNone
      then goal.origin else .supplied
    | _, _ => .supplied
  let args := args.toArray
  let sources ← origins.arguments args.size
  return (exposed, head, args.zipWith (fun arg origin => ⟨arg, origin⟩) sources)

/-- Specializing a constructor's field telescope substitutes whole operands. A formal
can be reused, omitted, or nested in a generated field type (as in either direction of Iff). -/
partial def Goal.specialize {s t : Scope} (e : Tm I u s)
    (sub : ∀ {b}, At b s → Work (Goal I u t)) : Work (Goal I u t) := do
  let under (x : BinderId) : ∀ {b}, At b (x :: s) → Work (Goal I u (x :: t)) := fun {_} pos =>
    match pos with
    | .here => return .supplied (← Tm.build (.var .here))
    | .there p => do (← sub p).weaken x
  match ← e.unpack id with
  | .var p => sub p
  | .app f a =>
    let fn ← Goal.specialize f @sub
    let arg ← Goal.specialize a @sub
    return ⟨← Tm.build (.app fn.claim arg.claim), .app fn.origin arg.origin⟩
  | .bind kind x hint d b =>
    let dom ← Goal.specialize d @sub
    let body ← Goal.specialize b (@under x)
    return ⟨← Tm.build (.bind kind x hint dom.claim body.claim), .product dom.origin body.origin⟩
  | .sort l => return .supplied (← Tm.build (.sort l))
  | .lit l => return .supplied (← Tm.build (.lit l))
  | .const g ls => return .supplied (← Tm.build (.const g ls))
  | .proj g i base => return .supplied (← Tm.build (.proj g i (← Goal.specialize base @sub).claim))
  | .letE x h n d v b =>
    return .supplied (← Tm.build (.letE x h n (← Goal.specialize d @sub).claim
      (← Goal.specialize v @sub).claim (← Goal.specialize b (@under x)).claim))

/-- Open each constructor parameter before specializing its fields, so origin and term
substitutions follow exactly the same bound position. -/
def Goal.constructorFields (type : Tm I u s) (args : List (Goal I u s))
    (check : Tm I u s → Tm I u s → Work Unit) : Work (Goal I u s) :=
  go type (fun p => do return .supplied (← Tm.build (.var p))) args
where
  go {w : Scope} (type : Tm I u w) (sub : ∀ {b}, At b w → Work (Goal I u s)) :
      List (Goal I u s) → Work (Goal I u s)
    | [] => Goal.specialize type @sub
    | a :: rest => do
      let .bind .pi _ _ domain body ← type.view | refuse "missing constructor parameter"
      check a.claim (← domain.subst (fun p => (·.claim) <$> sub p))
      go body (fun {_} pos => match pos with | .here => pure a | .there p => sub p) rest

/-- Core's named Take transition exposes a predicate once and retains the source of
its body in the bound scope. Both clients instantiate that same goal. -/
structure TakeView (I : Frozen) (u : Nat) (s : Scope) where
  levels : Array (Level u)
  domain : Tm I u s
  predicate : Tm I u s
  binder : BinderId
  body : Goal I u (binder :: s)

/-- The printed Take premise (R-1 §3 Take; G6-3, FA-33): the predicate of the exposed existential
is a lambda. Its own weak head form may drop a let or a β-redex around that lambda, but it unfolds
no definition: a transparent constant such as IsZero in the predicate position stays a constant. -/
private def Tm.existentialPredicate (pred : Tm I u s) : Work (Tm I u s) := pred.whnf .opaqueOnly

private def writtenExistential? (claim : Tm I u s) : Work (Option (BinderId × Bool)) := do
  let .app family pred ← claim.view | return none
  let .app head _ ← family.view | return none
  let .const g _ ← head.view | return none
  let unique := g.header.name == `ExistsUnique
  unless unique || g.header.name == `Exists do return none
  let .bind .lam x _ _ _ ← (← pred.existentialPredicate).view | return none
  return some (x, unique)

def checkTake.expose (goal : Goal I u s) (name : Option Ident) (defs : Reduction I u s) :
    Work (TakeView I u s) := do
  let source ← writtenExistential? goal.claim
  goal.origin.resolveTake name (match source with
    | some (id, _) => pure id
    | none => refuse "written goal has no root existential binder")
  let .app family pred ← (← goal.claim.whnf defs).view | refuse "Take requires an existential"
  let .app head domain ← family.view | refuse "missing existential domain"
  let .const ex levels ← head.view | refuse "expected Exists"
  unless ex.header.name == `Exists do refuse "expected Exists"
  let exposed ← pred.existentialPredicate
  let .bind .lam bound _ _ body ← exposed.view | refuse "expected an existential predicate"
  let origin := match source with
    | none => .supplied
    | some (id, unique) =>
      let rest := goal.origin.witnessBody id
      -- ∃! expands to existence of a conjunction. Only its first conjunct is the written property.
      if unique then .app (.app .supplied rest) .supplied else rest
  return ⟨levels.toArray, domain, exposed, bound, ⟨body, origin⟩⟩

/-! ## Contexts

A *context* is the list of assumptions and local definitions that a proof step is checked under,
outermost first, such as `V : Type`, `v : V` and `h : v ≠ 0`. Type theory calls such a list a
*telescope*, because each entry's type may mention the entries before it. A context's index is
its scope, so a term at scope `s` is exactly a term that may mention the context's entries. -/

/-- Whether a local is a proof of a proposition (a fact) or a value of a type (data). The reader
proposes the exact sort of a data domain, at the original universe parameters. -/
inductive Class (u : Nat) where
  | proposition
  | data (sort : Level u)

def Class.role : Class u → Role
  | .proposition => .fact
  | .data _ => .dataVar

/-- One entry of a context: an assumption `x : A`, or a definition `x : A := v`. -/
private inductive Entry (I : Frozen) (u : Nat) (s : Scope) where
  | assume (cls : Class u) (hint : Hint) (domain : Tm I u s)
  | define (cls : Class u) (name : Lean.Name) (nondep : Bool) (type value : Tm I u s)

/-- A telescope of entries, indexed by the scope its entries form. -/
private inductive Tel (I : Frozen) (u : Nat) : Scope → Type where
  | empty : Tel I u []
  | push {s : Scope} (tail : Tel I u s) (id : BinderId) (entry : Entry I u s) : Tel I u (id :: s)

set_option genSizeOf false in
/-- A context. It is built only by `Ctx.assume` and `Ctx.define`, which require the kernel to
confirm each new entry, and it refuses two entries with the same binder. -/
structure Ctx (I : Frozen) (u : Nat) (s : Scope) where
  private mk ::
  private tel : Tel I u s
  private ids : Std.HashSet BinderId

/-- The context with no entries. -/
def Ctx.empty : Work (Ctx I u []) := do Work.spend; return ⟨.empty, {}⟩

private def Ctx.extend (ctx : Ctx I u s) (b : BinderId) (entry : Entry I u s) : Work (Ctx I u (b :: s)) := do
  Work.spend
  if ctx.ids.contains b then refuse "duplicate binder identity"
  return ⟨.push ctx.tel b entry, ctx.ids.insert b⟩

private structure Retained (I : Frozen) (u : Nat) (full kept : Scope) where
  ctx : Ctx I u kept
  lower : Renaming full kept

private def skipRenaming {id : BinderId} (lower : Renaming s t) : Renaming (id :: s) t
  | _, .here => Work.engineFault "a retained declaration refers to an omitted binder"
  | _, .there p => do Work.spend; lower p

private def Tel.retain : {full : Scope} → Tel I u full → (kept : Scope) → Work (Retained I u full kept)
  | _, .empty, [] => do return ⟨← Ctx.empty, fun i => nomatch i⟩
  | _, .empty, _ :: _ => Work.engineFault "the requested telescope is not a subsequence"
  | _, .push tail _ _, [] => do
    Work.spend
    let r ← tail.retain []
    return ⟨r.ctx, skipRenaming r.lower⟩
  | _, .push tail b entry, x :: rest => do
    Work.spend
    if same : b = x then
      let r ← tail.retain rest
      let entry ← match entry with
        | .assume cls hint d => pure (.assume cls hint (← d.thin r.lower))
        | .define cls name flag d v => pure (.define cls name flag (← d.thin r.lower) (← v.thin r.lower))
      let selected : Retained I u _ (b :: rest) := ⟨← r.ctx.extend b entry, underRenaming r.lower b⟩
      return cast (congrArg (fun z => Retained I u _ (z :: rest)) same) selected
    else
      let r ← tail.retain (x :: rest)
      return ⟨r.ctx, skipRenaming r.lower⟩

/-- Keep a dependency-closed subsequence of a formed context. Each retained
domain, definition value and the open goal must lower to that same subsequence. -/
def Ctx.restrict (ctx : Ctx I u s) (kept : Scope) (goal : Tm I u s) : Work (Ctx I u kept × Tm I u kept) := do
  Work.spend s.length
  if same : s = kept then return (same ▸ ctx, same ▸ goal)
  let r ← ctx.tel.retain kept
  return (r.ctx, ← goal.thin r.lower)

/-- Carry the same term across fresh global insertions, preserving its binders and hints.
Every global reached in the term must retain its complete header. -/
def Inclusion.term {J : Frozen} (_ : Inclusion I J) (e : Tm I u s) : Work (Tm J u s) :=
  Work.ofEngine <| e.rebase (Rebase.inclusion I J) (fun pos => pure pos)

private def Inclusion.telescope {J : Frozen} (inc : Inclusion I J) : {s : Scope} → Tel I u s → Work (Tel J u s)
  | _, .empty => do Work.spend; return .empty
  | _, .push tail b entry => do
    Work.spend
    let earlier ← inc.telescope tail
    match entry with
    | .assume cls hint d => return .push earlier b (.assume cls hint (← inc.term d))
    | .define cls name nondep d v =>
      return .push earlier b (.define cls name nondep (← inc.term d) (← inc.term v))

/-- The original kernel has confirmed each entry. Fresh global declarations preserve its
classification, type and optional value at the same telescope position. -/
def Inclusion.context {J : Frozen} (inc : Inclusion I J) (ctx : Ctx I u s) : Work (Ctx J u s) := do
  return ⟨← inc.telescope ctx.tel, ctx.ids⟩

/-- The native declaration adapter inside Core supplies both formation judgments at
this context prefix. It is the sole production builder. -/
structure Formation (ctx : Ctx I u s) where
  private mk ::
  private confirm : Tm I u s → Class u → Option (Tm I u s) → Work Unit

/-- Add the assumption `b : domain`, once the kernel confirms that `domain` is a type of
class `cls`. -/
def Ctx.assume (ctx : Ctx I u s) (formation : Formation ctx) (b : BinderId) (h : Hint)
    (domain : Tm I u s) (cls : Class u) : Work (Ctx I u (b :: s)) := do
  formation.confirm domain cls none
  ctx.extend b (.assume cls h domain)

/-- Add the definition `b : type := value`, once the kernel confirms it. -/
def Ctx.define (ctx : Ctx I u s) (formation : Formation ctx) (b : BinderId) (name : Lean.Name)
    (nondep : Bool) (type value : Tm I u s) (cls : Class u) : Work (Ctx I u (b :: s)) := do
  formation.confirm type cls (some value)
  ctx.extend b (.define cls name nondep type value)

/-- A lookup returns the entry's actual type and value in the requesting scope. Its
role is determined by the telescope constructor, even for a proof-valued definition. -/
inductive Local (I : Frozen) (u : Nat) (s : Scope) (id : BinderId) where
  | assumption (cls : Class u) (type : Tm I u s)
  | definition (cls : Class u) (type value : Tm I u s)

def Local.classification {id : BinderId} : Local I u s id → Class u
  | .assumption cls _ | .definition cls _ _ => cls

def Local.slot {id : BinderId} : Local I u s id → Slot
  | .assumption cls _ => ⟨id, cls.role⟩
  | .definition .. => ⟨id, .definition⟩

private def Tel.lookup : {w : Scope} → Tel I u w → {x : BinderId} → At x w →
    Renaming w t → Work (Local I u t x)
  | _, .push _ _ entry, _, .here, r => do
    Work.spend
    let embed : Renaming _ t := fun i => r (.there i)
    match entry with
    | .assume cls _ d => return .assumption cls (← d.thin embed)
    | .define cls _ _ d v => return .definition cls (← d.thin embed) (← v.thin embed)
  | _, .push tail _ _, _, .there pos, r => do
    Work.spend
    tail.lookup pos (fun i => do Work.spend; r (.there i))

/-- The entry at a position, with its type and value moved into the context's own scope. -/
def Ctx.lookup {x : BinderId} (ctx : Ctx I u s) (pos : At x s) : Work (Local I u s x) :=
  ctx.tel.lookup pos (fun i => pure i)

/-- Whether closing a context makes a type (`∀` over its assumptions) or a value (`fun`). -/
inductive Close where | type | value

private def Tel.close (kind : Close) : {w : Scope} → Tel I u w → Tm I u w → Work (Tm I u [])
  | _, .empty, e => do Work.spend; return e
  | _, .push tail b entry, e => do
    let layer := match entry with
      | .assume _ h d => Layer.bind (match kind with | .type => .pi | .value => .lam) b h d e
      | .define _ n flag d v => Layer.letE b {name := n} flag d v e
    tail.close kind (← Tm.build layer)

/-- Close a term over the whole context: from `x : A ⊢ b`, the term `∀ x : A, b` or
`fun x : A => b`. Definitions become `let`s. -/
def Ctx.close (ctx : Ctx I u s) (kind : Close) (e : Tm I u s) := ctx.tel.close kind e

/-- Read the presented telescope once and reuse its binder domains, hints and let values. -/
private def Tm.abstractUnder {V : Frozen} (finish : ∀ {w}, Tm V u w → Work (Tm V u w)) :
    Nat → {w : Scope} → Tm V u w → Work (Tm V u w)
  | 0, _, body => finish body
  | n+1, _, term => do
    match ← term.unpack id with
    | .bind .pi b h d e => Tm.build (.bind .lam b h d (← e.abstractUnder finish n))
    | .letE b h flag t v e => Tm.build (.letE b h flag t v (← e.abstractUnder finish n))
    | _ => Work.engineFault "presented claim does not bind the formed context"

/-- Abstract the witness in the view. Presentation can refresh binder identities, so
the handoff at the open goal uses the same introduction positions in the two telescopes. -/
def Ctx.abstractClaim {V : Frozen} (_ctx : Ctx I u s) (claim : Tm V u [])
    (witness : Tm V u s → Work (Tm V u s)) : Work (Tm V u []) := do
  Work.spend s.length
  claim.abstractUnder (fun {w} body => do
    -- Already-formed targets keep the reader's binder identities.
    if same : w = s then
      return same.symm ▸ (← witness (same ▸ body))
    let goal ← body.subst (atPosition w s)
    (← witness goal).subst (atPosition s w)) s.length
where
  atPosition (src dest : Scope) : Substitution V u src dest := fun {_} pos => do
    let ⟨_, next⟩ ← At.lookup dest (← pos.offset)
    Tm.build (.var next)

/-- One entry of a context, as plain data: its role, and what its type and, for a definition, its
value refer to. Local references are positions in the context, the outermost entry at 0. -/
structure Dependency where
  role : Role
  type : References
  value : Option References

private def References.positions (r : References) (here : Nat) : References :=
  {r with locals := (r.locals.map fun k => here - 1 - k).qsort (· < ·)}

private def Tel.dependencies : {w : Scope} → Tel I u w → Work (Array Dependency)
  | _, .empty => do Work.spend; return #[]
  | _, .push tail _ entry => do
    let before ← tail.dependencies
    let here := before.size
    let refs := fun (e : Tm I u _) => do return (← e.references).positions here
    let dep : Dependency ← match entry with
      | .assume cls _ d => Dependency.mk cls.role <$> refs d <*> pure none
      | .define _ _ _ d v => Dependency.mk .definition <$> refs d <*> (some <$> refs v)
    return before.push dep

/-- For each entry, outermost first: its role, and what its type and value refer to. -/
def Ctx.dependencies (ctx : Ctx I u s) : Work (Array Dependency) := ctx.tel.dependencies

/-- Opening reuses the body at the extended index. Formation checks only the
domain and, for a definition, the value at the original prefix. -/
def Ctx.openBinder {α : Type} (ctx : Ctx I u s) (formation : Formation ctx) (e : Tm I u s) (cls : Class u)
    (next : (b : BinderId) → Ctx I u (b :: s) → Tm I u (b :: s) → Work α) : Work α := do
  match ← e.unpack id with
  | .bind _ b h d body =>
    next b (← ctx.assume formation b h d cls) body
  | .letE b h n d v body => next b (← ctx.define formation b h.name n d v cls) body
  | _ => refuse "expected a binder"

end ArtaEngine.Core
