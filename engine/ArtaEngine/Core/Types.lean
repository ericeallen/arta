module
public import ArtaEngine.GeneratedName

/-!
# Core verdicts, scopes, interfaces and origins

This file defines the base types that `Term.lean` and the rest of Core build on: three-way
verdicts (`Result`), fuel-metered computations (`Work`), typed variable positions (`At`),
universe levels (`Level`), immutable declaration tables (`Frozen`) and provenance cursors
(`FormulaOrigin`).

## Design decisions

**Three outcomes, not two.** Every check returns `Result α`: `ok`, `refused` (the input is wrong)
or `unavailable` (the engine could not decide, due to fuel, I/O, a subprocess or an engine fault).
This split keeps an engine limit from looking like a false proof. `Result.ofEngine` is the sole
bridge from `refused` to `unavailable`.

**Explicit fuel monad.** `Work α` threads a `Nat` balance, halting with `Limit.exhausted` if a
charge exceeds it. Only `Work.run` supplies fuel, restricted by the ownership audit to
`Source.drive`. Pure code before `Work.spend` is not metered by `Work` itself.

**Typed positions and erased proofs.** A bound variable is `At x s`, a typed de Bruijn index (0
for the innermost binder) naming the binder `x` at that position. `Global I` pairs a `Header`
with an erased proof of membership in `I`, and `Inclusion I J` is an erased proof that `J`
extends `I` by fresh names only.

**Provenance separate from terms.** `FormulaOrigin` tracks a cursor into the author's written
binder tree (`AuthorNode`), independent of the elaborated term, so rules such as `Take` can check
written witness names even after reduction.

## The parts of this file

1. Verdicts and metered work: `Refusal`, `Limit`, `Result`, `Work` and `CandidateSource`.
2. Binders, scopes, positions and levels: `BinderId`, `Scope`, `At` and `Level`.
3. Frozen interfaces and headers: `Header`, `Frozen`, `Global` and `Inclusion`.
4. Identifiers and formula origins: `Ident`, `AuthorNode` and `FormulaOrigin`.

## Lean notation used here

See `Term.lean` for `{x}`, `private`, `partial def`, `←` and `refuse`.
- `module` and `public section` control exports; `private mk ::` hides a structure constructor.
- `structure` defines a record, `inductive` a tagged union, `abbrev` a transparent type alias.
- `Prop` holds erased logical propositions; `PLift P` wraps a `Prop` in `Type`.
- `Fin n` is a natural number below `n`; `{x : A // P x}` is a subtype; `(x : A) × B x` is a
  dependent pair.
- `@[no_expose]` hides a typeclass instance's body outside this file.
-/

public section
namespace ArtaEngine.Core

/-! ## Verdicts and metered work

Checks yield `ok`, `refused` (bad input) or `unavailable` (operational limit), running inside the
`Work` state-and-error monad. For example, `Work.spend 3` deducts three units or stops with
`Limit.exhausted`. -/

/-- What is wrong with an input. A refusal never denotes a limit of the engine. -/
structure Refusal where
  message : String
  deriving BEq, Repr

/-- Why the engine cannot say. -/
inductive Limit where
  /-- The allowance ran out. -/
  | exhausted
  /-- A file or a stream could not be read. -/
  | source (message : String)
  /-- An external process did not finish cleanly. -/
  | process (message : String)
  /-- An input the engine itself produced was refused. -/
  | engine (message : String)
  deriving BEq, Repr

/-- The three-way verdict of any core check. -/
inductive Result (α : Type) where
  | ok (value : α)
  | refused (why : Refusal)
  | unavailable (why : Limit)
  deriving Repr

/-- The refusal of an input that the engine itself produced is no verdict, with the same reason.
This is the only function from the refused side to the unavailable side. -/
def Result.ofEngine {α : Type} : Result α → Result α
  | .refused r => .unavailable (.engine r.message)
  | r => r

/-- Only the outer driver supplies fuel. Bind passes the unspent balance to the next operation. -/
structure Work (α : Type) where
  private mk ::
  private step : Nat → Result (α × Nat)

@[no_expose] instance : Monad Work where
  pure a := ⟨fun n => .ok (a, n)⟩
  bind act next := ⟨fun n => match act.step n with
    | .ok (a, left) => (next a).step left
    | .refused why => .refused why
    | .unavailable why => .unavailable why⟩

@[no_expose] instance {α : Type} : Inhabited (Work α) := ⟨⟨fun _ => .unavailable .exhausted⟩⟩

/-- Execute a metered computation on an initial fuel allowance, returning the value and the
unspent balance on success. Restricted by the ownership audit to `Source.drive`. -/
def Work.run {α : Type} (fuel : Nat) (act : Work α) : Result (α × Nat) := act.step fuel

/-- Deduct `cost` units of fuel (default 1), failing with `Limit.exhausted` if insufficient. -/
def Work.spend (cost : Nat := 1) : Work Unit := ⟨fun n =>
  if cost ≤ n then .ok ((), n - cost) else .unavailable .exhausted⟩

-- Run the body before taking the back edge. No bind continuation survives an iteration.
private def runRange {β : Type} (stop : Nat) (visit : Fin stop → β → Work (ForInStep β))
    (i : Nat) (state : β) (fuel : Nat) : Result (β × Nat) :=
  if h : i < stop then
    match (visit ⟨i, h⟩ state).step fuel with
    | .ok (.yield next, left) => runRange stop visit (i + 1) next left
    | .ok (.done final, left) => .ok (final, left)
    | .refused why => .refused why
    | .unavailable why => .unavailable why
  else .ok (state, fuel)
termination_by stop - i

/-- Iterate in ascending order on the caller's balance. The body owns its charges. -/
def Work.forRange {β : Type} (stop : Nat) (initial : β) (visit : Fin stop → β → Work (ForInStep β)) :
    Work β := ⟨runRange stop visit 0 initial⟩

/-- Iterate over an array's elements in index order on the caller's balance. -/
def Work.forArray {α β : Type} (xs : Array α) (initial : β) (visit : α → β → Work (ForInStep β)) :
    Work β := Work.forRange xs.size initial fun i => visit xs[i]

@[no_expose] instance instForInWorkArray {α : Type} : ForIn Work (Array α) α where
  forIn := Work.forArray

@[no_expose] instance instForInWorkRange : ForIn Work Std.Legacy.Range Nat where
  forIn r initial visit := Work.forRange r.size initial fun i => visit (r.start + i.val * r.step)

/-- Pop pending items in order, spending one unit per pop. The visitor supplies the next
worklist and accumulator. Even a visitor that repeatedly puts its item back runs out of fuel. -/
def Work.forWorklist {α β : Type} (roots : List α) (initial : β)
    (visit : α → List α → β → Work (List α × β)) : Work β := do
  let walk : Work (List α × β) := ⟨fun fuel =>
    -- At most fuel pops can succeed. One final iteration observes an empty list or exhausts.
    runRange (fuel + 1) (fun _ (pending, state) => do
      let item :: rest := pending | return .done ([], state)
      Work.spend
      return .yield (← visit item rest state)) 0 (roots, initial) fuel⟩
  return (← walk).2

/-- A preflight before allocating. The traversal itself debits the same balance. -/
def Work.require (cost : Nat) : Work Unit := ⟨fun n =>
  if cost ≤ n then .ok ((), n) else .unavailable .exhausted⟩

/-- End the computation immediately as out of fuel. -/
def Work.exhausted {α : Type} : Work α := ⟨fun _ => .unavailable .exhausted⟩

/-- End the computation with no verdict. -/
def Work.unavailable {α : Type} (why : Limit) : Work α := ⟨fun _ => .unavailable why⟩

/-- An engine precondition failed. The caller's input cannot receive a verdict. -/
def Work.engineFault {α : Type} (why : String) : Work α := Work.unavailable (.engine why)

/-- `Result.ofEngine` lifted to a computation over the engine's own input: a refusal there is
no verdict, with the same reason. The balance is unchanged. -/
def Work.ofEngine {α : Type} (act : Work α) : Work α := ⟨fun n => (act.step n).ofEngine⟩

/-- End the computation by refusing the input with `why`. -/
def refuse {α : Type} (why : String) : Work α := ⟨fun _ => .refused ⟨why⟩⟩

/-- Charge one unit and convert an `Except` parsing error into a `Work` refusal. -/
def Work.parse {α : Type} (read : Except String α) : Work α := do
  Work.spend
  match read with
  | .ok a => return a
  | .error e => refuse e

/-- Who supplied a closer candidate. The same distinction applies to its auxiliary theorems. -/
inductive CandidateSource where | live | submitted

/-- Route a refusal according to who supplied the candidate: a refusal on a live closer's output
becomes an engine fault (`unavailable`), while a refusal on a submitted proof stays a refusal. -/
def CandidateSource.judge {α : Type} (source : CandidateSource) (act : Work α) : Work α :=
  match source with
  | .live => Work.ofEngine act
  | .submitted => act

/-! ## Binders, scopes, positions and universe levels

Every bound variable has a `BinderId`, a `Scope` lists active binders innermost first, and `At x s`
is a typed de Bruijn index placing `x` in `s`. For example, in `[y, x]`, `y` is `.here` (offset 0)
and `x` is `.there .here` (offset 1). -/

/-- Paths are stored leaf first. Descending through a term adds one list cell. -/
inductive Path where
  | written (revSteps : List Nat)
  | made (rule : Lean.Name) (revSteps : List Nat)
  deriving BEq, Hashable, DecidableEq

/-- Unique identity of a binder: the declaration that owns it, its path (written or rule-made)
and its zero-based ordinal within a multi-binder group. -/
structure BinderId where
  private mk ::
  owner : Lean.Name
  path : Path
  ordinal : Nat
  deriving BEq, Hashable, DecidableEq

/-- Construct the identity of a rule-synthesized binder. -/
def BinderId.made (owner rule : Lean.Name) (revSteps : List Nat) (ordinal := 0) : BinderId :=
  ⟨owner, .made rule revSteps, ordinal⟩

/-- The active binders in scope, innermost first. -/
abbrev Scope := List BinderId

/-- What kind of entry a local binder represents in a proof context. -/
inductive Role where | dataVar | fact | definition | bound
  deriving BEq

/-- A binder paired with its context role. -/
structure Slot where
  id : BinderId
  role : Role

/-- A position retains its binder even when transported into a larger telescope. -/
inductive At (x : BinderId) : Scope → Type where
  | here {s : Scope} : At x (x :: s)
  | there {s : Scope} {y : BinderId} : At x s → At x (y :: s)

/-- The zero-based de Bruijn offset of a position (0 for `.here`), spending one unit per step. -/
def At.offset {x : BinderId} {s : Scope} : At x s → Work Nat
  | .here => do Work.spend; return 0
  | .there i => do Work.spend; return (← i.offset) + 1

/-- Resolve a zero-based de Bruijn offset in `s` to its binder and typed position, refusing any
out-of-range offset as a loose variable. -/
def At.lookup : (s : Scope) → Nat → Work ((x : BinderId) × At x s)
  | [], _ => do Work.spend; refuse "loose variable"
  | b :: _, 0 => do Work.spend; return ⟨b, .here⟩
  | _ :: s, i+1 => do
    Work.spend
    let ⟨b, pos⟩ ← At.lookup s i
    return ⟨b, .there pos⟩

/-- A Lean universe level with at most `u` universe parameters (`param` is bounded by `Fin u`).
`imax l r` evaluates to 0 when `r` is 0 and `max l r` otherwise, modeling Lean's impredicative
`Prop` (`Sort 0`). -/
inductive Level (u : Nat) where
  | zero
  | param (i : Fin u)
  | succ (l : Level u)
  | max (l r : Level u)
  | imax (l r : Level u)
  deriving Inhabited

/-- Structural equality on universe level trees, spending one unit per node. Equivalent levels
with different syntax (such as `max 0 u` and `u`) are not `same`. -/
def Level.same {u : Nat} (l r : Level u) : Work Bool := do
  Work.spend
  match l, r with
  | .zero, .zero => return true
  | .param a, .param b => return a == b
  | .succ a, .succ b => a.same b
  | .max a b, .max c d | .imax a b, .imax c d => if ← a.same c then b.same d else return false
  | _, _ => return false

/-! ## Frozen interfaces and global headers

`Frozen` is a read-only table of global `Header` metadata. Extensions copy only one tree path and
produce an erased `Inclusion` proof so earlier terms rebase safely without mutating prior tables. -/

/-- What a name declares. An admitted postulate is one whose record equals the pinned
foundation's. An auxiliary of a closer slot carries its ordinal. -/
inductive Kind where
  | postulate (admitted : Bool)
  | definition
  | theorem
  | opaque
  | quotient
  | inductive
  | constructor
  | recursor
  | auxiliary (ordinal : Nat)
  deriving BEq, Repr

/-- Where a name comes from in the pinned host, book, real equation table or closer slot. -/
inductive Origin where
  | host
  | book (book chapter declaration : Nat)
  | equation (book chapter declaration ordinal : Nat)
  | slot
  deriving BEq, Repr

/-- Metadata for an inductive constructor: its owning inductive type, parameter count and field
count. -/
structure Constructor where
  owner : Lean.Name
  parameters : Nat
  fields : Nat := 0
  deriving BEq

/-- A recursor's shape: its argument counts and, for each rule, the constructor and its field
count. The rule bodies stay on the arena. -/
structure RecursorShape where
  params : Nat
  indices : Nat
  motives : Nat
  minors : Nat
  rules : Array (Lean.Name × Nat)
  deriving BEq

/-- Summary metadata of one global declaration in an interface, without its type or body. -/
structure Header where
  name : Lean.Name
  arity : Nat
  /-- Present only for a structure with its unique constructor's field count. -/
  fields : Option Nat := none
  transparent : Bool := false
  constructor : Option Constructor := none
  kind : Kind := .opaque
  origin : Origin := .host
  recursor : Option RecursorShape := none
  /-- For each parameter of the type's Π telescope, whether it forms a type or a proposition.
  Every parameter, when the constant itself forms a type or a proposition. -/
  formers : Array Bool := #[]
  deriving BEq

/-- A path-copying table lets an extension share every unaffected header with its prefix. -/
private abbrev HeaderTable := Std.TreeMap Lean.Name Header Lean.Name.quickCmp

private def HeaderTable.ofList (entries : List (Lean.Name × Header)) : HeaderTable :=
  Std.TreeMap.ofList entries Lean.Name.quickCmp

set_option genSizeOf false in
/-- An immutable global interface: a map from names to headers, plus an optional closer slot when
temporary slot auxiliaries are mounted. -/
structure Frozen where
  private mk ::
  private entries : HeaderTable
  private slot : Option BinderId := none

/-- A handle to a declaration proven to exist in `I` with exactly this `header`. -/
structure Global (I : Frozen) where
  private mk ::
  header : Header
  private member : I.entries[header.name]? = some header

/-- Look up `n` in `I`, returning `none` if absent or refusing if the stored header's name
disagrees with its key. -/
def Frozen.find? (I : Frozen) (n : Lean.Name) : Work (Option (Global I)) := do
  Work.spend
  match h : I.entries[n]? with
  | none => return none
  | some d =>
    if hn : d.name = n then return some ⟨d, hn ▸ h⟩
    else refuse "inconsistent frozen header"

/-- Look up `n` in `I`, refusing if absent. -/
def Frozen.resolve (I : Frozen) (n : Lean.Name) : Work (Global I) := do
  let some g ← I.find? n | refuse s!"global outside frozen interface: {n}"
  return g

/-- This name is absent from this exact interface. -/
def Frozen.Fresh (I : Frozen) (name : Lean.Name) : Prop := I.entries[name]? = none

/-- Check the one namespace shared by installed declarations and generated members. -/
def Frozen.reserve (I : Frozen) (name : Lean.Name) (onCollision : String) : Work (PLift (I.Fresh name)) := do
  Work.spend
  if h : I.entries[name]? = none then return ⟨h⟩
  else refuse onCollision

private def Frozen.addFresh (I : Frozen) (header : Header) (_ : I.Fresh header.name) : Frozen :=
  {I with entries := I.entries.insert header.name header}

private inductive FreshInsertions : Frozen → Frozen → Prop where
  | empty (I : Frozen) : FreshInsertions I I
  | next {I J : Frozen} (earlier : FreshInsertions I J) (h : Header) (fresh : J.Fresh h.name) :
      FreshInsertions I (J.addFresh h fresh)

/-- The second interface is the first followed by zero or more insertions of fresh names.
The evidence is erased. Each tree insertion shares the rest of the previous interface. -/
structure Inclusion (I J : Frozen) : Prop where
  private mk ::
  private insertions : FreshInsertions I J

/-- Every interface is a prefix of itself. -/
theorem Inclusion.identity (I : Frozen) : Inclusion I I := ⟨.empty I⟩

/-- Preserve the prefix evidence when adding a previously reserved header. -/
def Inclusion.adjoin {I J : Frozen} (earlier : Inclusion I J) (h : Header) (fresh : J.Fresh h.name) :
    {next : Frozen // Inclusion I next} := ⟨J.addFresh h fresh, ⟨.next earlier.insertions h fresh⟩⟩

/-- Extend the engine's base interface with one closer slot's auxiliaries. Auxiliary `i` is the
global `_arta_aux.i`, of kind `auxiliary i` and origin `slot`, so its ordinal is its position. -/
def Frozen.withSlotAux {α : Type} (I : Frozen) (slot : BinderId) (arities : Array Nat)
    (use : (J : Frozen) → Work α) : Work α := do
  Work.spend
  if I.slot.isSome then Work.engineFault "nested auxiliary table"
  let mut J := {I with slot := some slot}
  for h : i in [:arities.size] do
    let name := (GeneratedName.auxiliary .standalone i).spelling
    let fresh ← Work.ofEngine (J.reserve name "auxiliary shadows an interface entry")
    J := J.addFresh {name, arity := arities[i], kind := .auxiliary i, origin := .slot} fresh.down
  use J

/-- The sub-interface of the listed names, with their headers. A name outside `I` is refused. -/
def Frozen.restrict (I : Frozen) (keep : Array Lean.Name) : Work Frozen := do
  Work.spend
  let mut entries : HeaderTable := {}
  for n in keep do
    Work.spend
    let some h := I.entries[n]? | refuse s!"restriction names a global outside the interface: {n}"
    entries := entries.insert n h
  return ⟨entries, I.slot⟩

/-- Give a slot just its host and the checked book headers in its selected wire
units. A path-copy insertion shares the rest of the installed host. -/
def Frozen.withViewNames (host chapter : Frozen) (names : Array Lean.Name) : Work Frozen := do
  let entries ← Work.forArray names host.entries fun n entries => do
    let g ← chapter.resolve n
    unless (g.header.origin matches .book ..) && !entries.contains n do
      Work.engineFault s!"invalid cached book header at {n}"
    return .yield (entries.insert n g.header)
  return ⟨entries, host.slot⟩

/-! ## Identifiers and formula origins

`AuthorNode` keeps the binder tree the author wrote, and `FormulaOrigin` holds a cursor into it.
For example, in `∃ x y, P x y`, `witnessBody` steps from ordinal 0 (`x`) to ordinal 1 (`y`) at the
same node before descending into `P x y`. -/

/-- One canonical name component. The reader's spelling check is its only external producer. -/
structure Ident where
  private mk ::
  spelling : String
  deriving BEq, Hashable

/-- Construct a checked identifier; restricted by the ownership audit to `ArtaReader.Lexicon`. -/
def Ident.checked (spelling : String) : Ident := ⟨spelling⟩

/-- Qualify one checked spelling in the namespace at its written occurrence. -/
def Ident.inNamespace (id : Ident) (ns : Lean.Name) : Lean.Name := ns.str id.spelling

/-- The binder-bearing part of the author's tree. Every node retains its children, and a binder
group retains its tokens in written order. The kernel term cannot supply this view. -/
inductive AuthorNode where
  | node (children : Array AuthorNode)
  | binders (tokens : Array Ident) (children : Array AuthorNode)
  | existentialBinders (tokens : Array Ident) (children : Array AuthorNode)

/-- A source cursor keeps the original (leaf-first) path when a group is opened. The
other constructors describe rule-built terms containing surviving source subtrees. -/
private inductive FormulaSite where
  | source (owner : Lean.Name) (tree : AuthorNode) (revPath : List Nat) (ordinal : Nat)
  | supplied
  | app (fn arg : FormulaSite)
  | product (domain body : FormulaSite)
  | choice (binder : BinderId) (token : Option Ident) (body : FormulaSite)

set_option genSizeOf false in
/-- Sealed provenance cursor carried by a `Goal`. -/
structure FormulaOrigin where
  private mk ::
  private site : FormulaSite

private def tokenAt (tree : AuthorNode) (path : List Nat) (ordinal : Nat) : Work Ident := do
  Work.spend
  match path with
  | [] =>
    match tree with
    | .binders tokens _ | .existentialBinders tokens _ =>
      let some token := tokens[ordinal]? | refuse "absent written binder"
      return token
    | .node _ => refuse "path does not address a written binder"
  | i :: rest =>
    let children := match tree with
      | .node cs | .binders _ cs | .existentialBinders _ cs => cs
    let some child := children[i]? | refuse "absent written path"
    tokenAt child rest ordinal

/-- Open the author's tree once. Each binder in it subsequently has its own path and ordinal. -/
def FormulaOrigin.open (owner : Lean.Name) (tree : AuthorNode) : FormulaOrigin :=
  ⟨.source owner tree [] 0⟩

/-- Construct the `BinderId` for the written binder at `path` and `ordinal`, verifying that the
author's tree actually has a binder token at that location. -/
def FormulaOrigin.binder (origin : FormulaOrigin) (path : List Nat) (ordinal : Nat) : Work BinderId := do
  let .source owner tree revPath _ := origin.site | refuse "absent written binder"
  discard <| tokenAt tree path ordinal
  Work.spend path.length
  return ⟨owner, .written (path.reverseAux revPath), ordinal⟩

/-- An origin for a term supplied by the engine rather than written by the author. -/
def FormulaOrigin.supplied : FormulaOrigin := ⟨.supplied⟩

/-- An origin for a generated binder; collapses to `supplied` since no written token exists. -/
def FormulaOrigin.generated (_id : BinderId) : FormulaOrigin := .supplied

private def FormulaOrigin.witness (origin : FormulaOrigin) : Option (BinderId × Ident) :=
  match origin.site with
  | .source owner (.existentialBinders tokens _) path ordinal =>
    tokens[ordinal]?.map (⟨owner, .written path, ordinal⟩, ·)
  | .choice id name _ => name.map (id, ·)
  | .source _ (.binders ..) .. | .source _ (.node _) .. | .supplied | .app .. | .product .. => none

/-- Check the token at the current source position, then the binder of the unreduced claim.
A bare Take does not have a spelling premise. -/
def FormulaOrigin.resolveTake (origin : FormulaOrigin) (name : Option Ident) (root : Work BinderId) : Work Unit := do
  Work.spend
  let some token := name | return ()
  let some (id, written) := origin.witness | refuse "Take names a binder absent from the written goal"
  unless token == written do refuse s!"Take name differs from the written witness binder {written.spelling}"
  unless (← root) == id do refuse "written witness differs from the claim's root binder"

private def sourceChild (owner : Lean.Name) (path : List Nat) (children : Array AuthorNode)
    (i : Nat) : FormulaSite :=
  match children[i]? with
  | some child => .source owner child (i :: path) 0
  | none => .supplied

/-- Children preceding a binder group's body describe its written domain or bound. The
last child is its body. All names in the group share that child and their original path. -/
private def groupBody (owner : Lean.Name) (tree : AuthorNode) (path : List Nat) (ordinal : Nat)
    (tokens : Array Ident) (children : Array AuthorNode) (bound : BinderId) : FormulaSite :=
  if ordinal < tokens.size && bound == ⟨owner, .written path, ordinal⟩ then
    if ordinal + 1 < tokens.size then .source owner tree path (ordinal + 1)
    else sourceChild owner path children (children.size - 1)
  else .supplied

/-- Advance past an existential witness binder `bound` to the origin of its body. -/
def FormulaOrigin.witnessBody (origin : FormulaOrigin) (bound : BinderId) : FormulaOrigin :=
  ⟨match origin.site with
   | .source owner (tree@(.existentialBinders tokens cs)) path n => groupBody owner tree path n tokens cs bound
   | .choice id _ body => if id == bound then body else .supplied
   | .source _ (.binders ..) .. | .source _ (.node _) .. | .supplied | .app .. | .product .. => .supplied⟩

/-- Split a product's origin into the origins of its domain and its body under `bound`. -/
def FormulaOrigin.productParts (origin : FormulaOrigin) (bound : BinderId) : FormulaOrigin × FormulaOrigin :=
  match origin.site with
  | .source owner (tree@(.binders tokens cs)) path n =>
    (⟨if cs.size > 1 then sourceChild owner path cs 0 else .supplied⟩, ⟨groupBody owner tree path n tokens cs bound⟩)
  | .source owner (.node cs) path _ =>
    -- A binary arrow `A → B` has two children and a rule-made (unwritten) binder.
    if cs.size == 2 && (bound.path matches .made ..) then
      (⟨sourceChild owner path cs 0⟩, ⟨sourceChild owner path cs 1⟩)
    else (.supplied, .supplied)
  | .product dom body => (⟨dom⟩, ⟨body⟩)
  | .source _ (.existentialBinders ..) .. | .choice .. | .supplied | .app .. => (.supplied, .supplied)

/-- Record a rule-built product (`A → B` or `∀ x : A, B`) preserving both operand origins. -/
def FormulaOrigin.product (dom body : FormulaOrigin) : FormulaOrigin :=
  ⟨.product dom.site body.site⟩

/-- Record an existential introduced by `Choose`, keeping `name` only when `bound` is written. -/
def FormulaOrigin.choice (bound : BinderId) (name : Option Ident) (body : FormulaOrigin) : FormulaOrigin :=
  let token := match bound.path with | .written _ => name | .made .. => none
  ⟨.choice bound token body.site⟩

/-- Record a rule-built application preserving function and argument origins. -/
def FormulaOrigin.app (fn arg : FormulaOrigin) : FormulaOrigin := ⟨.app fn.site arg.site⟩

/-- The reader's application node lists its operands in spine order, including empty
nodes for inserted operands. A generated application retains its actual argument origins. -/
def FormulaOrigin.arguments (origin : FormulaOrigin) (count : Nat) : Work (Array FormulaOrigin) := do
  Work.spend count
  if let .source owner (.node cs) path _ := origin.site then
    if cs.size == count then return Array.ofFn fun (i : Fin count) => ⟨sourceChild owner path cs i⟩
  let mut args := #[]
  let mut head := origin.site
  for _ in [:count] do
    match head with
    | .app fn arg => args := args.push ⟨arg⟩; head := fn
    | .source .. | .supplied | .product .. | .choice .. => args := args.push .supplied
  return args.reverse

end ArtaEngine.Core
