module
public import ArtaEngine.InputLimits
public import ArtaEngine.Core.Arena
public import ArtaEngine.Core.Digest
public import ArtaEngine.Closer.Wire.Premises
import ArtaEngine.HelperNames
import all ArtaEngine.Core.Arena
import all ArtaEngine.Core.Term

/-!
# Term and record codec

This file bridges the NDJSON DAG arena (`Arena.lean`) and typed `Tm` values (`Term.lean`). It
decodes export declarations and closer witnesses into terms, encodes terms and worker records back
into hash-consed NDJSON rows, builds `Reduction` environments backed by arenas, computes canonical
interface hashes, and frames closer requests.

## Design decisions

**Materialize under size, depth and sharing bounds.** Before decoding any root cell, `checkRoot`
checks its precomputed expanded tree weight against the arena's cap and its depth against
`Codec.depthLimit` (to bound native call stack use). Declaration streams pre-require the full tree
weight; witness streams memoize binder-free subtrees per scope (charging on every lookup) while
leaving binder-containing cells unshared so each occurrence keeps a distinct `BinderId`.

**Witness restrictions at decode time.** While decoding a `.witness` arena, `Arena.globalAt`
refuses names with `.slot` origin or in `AuxiliaryOwner.standalone.family` unless their header kind
is `.auxiliary _` (which only `Frozen.withSlotAux` inserts for the active slot), and refuses
unadmitted host postulates (any host `.postulate false`).

**Hash-consed wire encoding, hint-free interface hashing.** Encoding deduplicates identical names,
levels and term cells into one `Writer` table, preserving binder hints for the worker.
`Codec.interfaceHash` instead strips all hints, renames universe parameters to `u.0`, `u.1`, ...,
and hashes length-prefixed rows together with any separately supplied calling convention.

**Cached worker units for closer requests.** `Codec.ViewEntries` retains the exact wire bytes of
each installed chapter unit along with its dependency index. `encodeRequest` borrows those byte
blocks directly, deduplicates repeated rows across a slot's operands, and rejects any frame whose
total byte length (including borrowed blocks) exceeds `Frame.requestLimit`.

## The parts of this file

1. Decoding arenas into terms and auxiliary call lists: `Arena.foldCells`, `Codec.depthLimit`,
   `Arena.witnessCalls`, `Arena.declaration` and `Arena.witness`.
2. Encoding terms to wire rows and computing `Codec.interfaceHash`.
3. Arena-backed reduction environments: `Reduction.ofDeclarations`, `Reduction.ofArena` and
   `Reduction.ofView`.
4. Worker declaration records, cached view units and closer request framing: `Record`,
   `Codec.viewEntryArena`, `Codec.ViewEntries`, `Codec.Encoded` and `Codec.encodeRequest`.

## Lean notation used here

See `Term.lean`, `Types.lean` and `Arena.lean` for earlier notation.
- `import all M` exposes private declarations of `M`; the build audits restrict it to registered
  friends (`Codec` is a friend of `Arena` and `Term`).
- `StateT σ Work` layers mutable state `σ` over `Work`; `liftM` runs an underlying `Work` action,
  `modify`/`modifyGet` update the state, and `.run`/`.run'` execute from an initial state.
- `r#"…"#` is a raw string literal in which quotes and backslashes need no escaping.
-/

public section
namespace ArtaEngine.Core
open Lean (Name Json toJson)

/-! ## Decoding arenas into terms

Arena cells reference earlier names, levels and terms by index. Decoding resolves each global
against a `Frozen` interface, checks universe arities and field bounds, and constructs either a
`Tm` (via `Tm.build`) or any client fold result `C scope`. -/

variable {k : StreamKind} {I : Frozen} {u : Nat} {s : Scope}

private def checkWireParameters (names : Array Name) : Work Unit := do
  Work.spend names.size
  Work.parse (checkParameters names)

private def parameter (ps : Array Name) (n : Name) : Work (Fin ps.size) := do
  for h : i in [:ps.size] do
    Work.spend
    if ps[i] == n then return ⟨i, h.upper⟩
  refuse s!"undeclared universe parameter {n}"

private partial def Arena.decodeLevel (a : Arena k) (ps : Array Name) (i : Nat) :
    Work (Level ps.size) := do
  match (← Work.parse (get a.levels i)).cell with
  | .zero => return .zero
  | .param n => return .param (← parameter ps (← a.nameAt n))
  | .succ b => return .succ (← a.decodeLevel ps b)
  | .max l r => return .max (← a.decodeLevel ps l) (← a.decodeLevel ps r)
  | .imax l r => return .imax (← a.decodeLevel ps l) (← a.decodeLevel ps r)

private abbrev Decode (C : Scope → Type) (s : Scope) := StateT (Std.HashMap Nat (C s)) Work

/-- Declaration records describe the installed prefix. A witness may cite a book
symbol, an admitted host declaration, or an ordinal in its own auxiliary table. -/
private def Arena.globalAt (a : Arena k) (I : Frozen) (index : Nat) : Work (Global I) := do
  let g ← I.resolve (← a.nameAt index)
  if k == .witness then
    let h := g.header
    if (h.origin == .slot || AuxiliaryOwner.standalone.family.isPrefixOf h.name) &&
        !(h.kind matches .auxiliary _) then refuse "reserved auxiliary name"
    if h.origin == .host && h.kind == .postulate false then
      refuse s!"axiom outside the admitted three: {h.name}"
  return g

/-- In one telescope, a cell containing no binder has the same interpretation
at every occurrence. Binders retain occurrence-derived identities. Descending
under a binder starts a cache at the new, statically indexed scope. -/
private partial def Arena.foldCells {C : Scope → Type} (a : Arena k) (I : Frozen) (ps : Array Name)
    (node : ∀ {s : Scope}, Layer I ps.size Hint C s → Work (C s)) (owner maker : Name)
    (scope : Scope) (path : List Nat) (i : Nat) : Decode C scope (C scope × Bool) := do
  if k == .witness then
    liftM <| Work.spend
    if let some term := (← getThe (Std.HashMap Nat (C scope)))[i]? then return (term, true)
  let sub := fun child edge => a.foldCells I ps node owner maker scope (edge :: path) child
  let id := BinderId.made owner maker path
  let (term, reusable) ← match (← liftM <| Work.parse (get a.terms i)).cell with
    | .var n => do
      let ⟨_, pos⟩ ← liftM (At.lookup scope n)
      pure (← liftM (node (.var pos)), true)
    | .sort n => do
      let l ← liftM (a.decodeLevel ps n)
      pure (← liftM (node (.sort l)), true)
    | .const n us => do
      let g ← liftM (a.globalAt I n)
      let ls ← liftM (us.mapM (a.decodeLevel ps))
      if h : ls.size = g.header.arity then pure (← liftM (node (.const g ⟨ls,h⟩)), true)
      else liftM (refuse "wrong number of universe arguments")
    | .lit v => do pure (← liftM (node (.lit v)), true)
    | .app f x => do
      let (f, shareF) ← sub f 0
      let (x, shareX) ← sub x 1
      pure (← liftM (node (.app f x)), shareF && shareX)
    | .proj n field base => do
      let g ← liftM (a.globalAt I n)
      if h : field < g.header.fields.getD 0 then
        let (b, share) ← sub base 0
        pure (← liftM (node (.proj g ⟨field,h⟩ b)), share)
      else liftM (refuse "projection outside the frozen structure")
    | .bind kind name visibility d body => do
      let hint : Hint := ⟨← liftM (a.nameAt name), visibility⟩
      let (domain, _) ← sub d 0
      let (body, _) ← liftM <| (a.foldCells I ps node owner maker (id :: scope) (1 :: path) body).run' {}
      pure (← liftM (node (.bind kind id hint domain body)), false)
    | .letE n nondep t v b => do
      let hint : Hint := {name := ← liftM (a.nameAt n)}
      let (type, _) ← sub t 0
      let (value, _) ← sub v 1
      let (body, _) ← liftM <| (a.foldCells I ps node owner maker (id :: scope) (2 :: path) b).run' {}
      pure (← liftM (node (.letE id hint nondep type value body)), false)
  if k == .witness && reusable then modify (fun cache => cache.insert i term)
  return (term, reusable)

/-- Maximum combined term and universe depth admitted by the native materializer. Of Ch6A's
20,435 installation roots, the deepest is the value of `LinearEquiv.noConfusion` at 312.
The limit is 3.28 times that depth.

On arm64 macOS, `ProfileTm` measured the following approximate bytes of native stack per
additional input level across application, binder, let, projection and universe chains.

| Traversal | Bytes/level |
| --- | ---: |
| Arena decode (term / universe) | 720 / 96 |
| Fold, hint-preserving rewrite, interface hash | 464 |
| Thin, weaken, closed identity substitution, weak-head reduction of closed let chains | 672 |
| Level instantiation in a term, reference collection | 144 |
| Kernel and exact equality, adapter family application | 192 |
| Spine | 0 |
| Encoding | 288 |
| Native conversion and comparison | 608 |
| Inclusion rebase under binders | 960 |
| Rebase a constant to a depth-L replacement | 1,168 |
| Open instantiate in beta reduction with a depth-L argument | 1,344 |

At L = 1,024 the last two traversals peaked at 1,196,032 and 1,376,256 bytes, rounded
up to a page. They used 14.29% and 16.44% of the smallest native term stack tested,
8,372,224 bytes. The quarter-stack budget is 2,093,056 bytes. -/
def Codec.depthLimit : Nat := InputLimits.termDepth

private def Arena.checkRoot (a : Arena k) (i : Nat) : Work Unit := do
  let root ← Work.parse (get a.terms i)
  if root.size.weight > a.cap || root.size.depth > Codec.depthLimit then Work.exhausted
  -- Declaration decoding allocates the expanded tree. Witness decoding charges each
  -- visited cell, universe and cache lookup before allocating in its actual scope.
  if k == .declarations then Work.require root.size.weight

private def Arena.foldRoot {C : Scope → Type} (a : Arena k) (I : Frozen) (ps : Array Name)
    (node : ∀ {s : Scope}, Layer I ps.size Hint C s → Work (C s))
    (owner maker : Name) (scope : Scope) (i : Nat) : Work (C scope) := do
  a.checkRoot i
  return (← (a.foldCells I ps node owner maker scope [] i).run' {}).1

/-- Read the auxiliary calls reachable from this root at their actual universe
arguments. Interpret references in the same interface as witness materialization. -/
def Arena.witnessCalls (a : Arena .witness) (I : Frozen) (ps : Array Name)
    (root : Fin a.termCount) (before : Nat) : Work (Array (Nat × Array (Level ps.size))) := do
  a.checkRoot root
  checkWireParameters ps
  a.foldGlobals [root.val] #[] fun calls n us => do
    let g ← a.globalAt I n
    let .auxiliary i := g.header.kind | return calls
    unless i < before do refuse "auxiliary reference is not to an earlier ordinal"
    let some args := us | refuse "projection outside the frozen structure"
    unless args.size == g.header.arity do refuse "wrong number of universe arguments"
    return calls.push (i, ← args.mapM (a.decodeLevel ps))

private def Arena.decodeRoot (a : Arena k) (I : Frozen) (ps : Array Name)
    (owner maker : Name) (scope : Scope) (i : Nat) : Work (Tm I ps.size scope) :=
  a.foldRoot I ps Tm.build owner maker scope i

/-- Which term of a declaration record to materialize: its type or its transparent value. -/
inductive DeclPart where | type | transparentValue
/-- Whether a witness stream comes from a structural proof rule or a closer reply. -/
inductive WitnessKind where | rule | closer

/-- Fold over a witness arena root with a client algebra after checking universe parameter names. -/
def Arena.foldWitness {C : Scope → Type} (a : Arena .witness) (I : Frozen) (ps : Array Name)
    (owner : Name) (kind : WitnessKind) (scope : Scope) (root : Nat)
    (node : ∀ {s : Scope}, Layer I ps.size Hint C s → Work (C s)) : Work (C scope) := do
  checkWireParameters ps
  a.foldRoot I ps node owner (match kind with | .rule => `ruleWitness | .closer => `closerWitness) scope root

/-- These are the only export roots that may become trees. A theorem never supplies a value root. -/
def Arena.declaration (a : Arena .declarations) (I : Frozen) (owner : Name) (part : DeclPart) :
    Work ((u : Nat) × Tm I u []) := do
  Work.spend
  let some d := a.decls[owner]? | refuse "unknown declaration"
  let (root, maker) ← match part with
    | .type => pure (d.type, `exportType)
    | .transparentValue => do
      unless d.kind == .defn do refuse "value is not a transparent definition"
      unless (← I.resolve owner).header.transparent do refuse "definition is not transparent in this interface"
      let some v := d.value | refuse "missing definition body"
      pure (v, `exportValue)
  return ⟨d.params.size, ← a.decodeRoot I d.params owner maker [] root⟩

/-- Materialize a witness arena root as a scoped `Tm` using `Tm.build`. -/
def Arena.witness (a : Arena .witness) (I : Frozen) (ps : Array Name) (owner : Name)
    (kind : WitnessKind) (scope : Scope) (root : Nat) : Work (Tm I ps.size scope) :=
  a.foldWitness I ps owner kind scope root Tm.build

/-! ## Encoding terms and interface hashes

Encoding turns a `Tm` back into hash-consed NDJSON rows (deduplicating identical names, levels and
expression cells within a single `Writer`). For example, an expression using `Nat.add` twice emits
only one `in` row for `Nat.add` and one `ie` row for the constant. -/

private structure Writer where
  names : Std.HashMap Name Nat := .ofList [(.anonymous, 0)]
  levels : Std.HashMap UCell Nat := .ofList [(.zero, 0)]
  terms : Std.HashMap Cell Nat := {}
  rows : Array Row := #[]

private abbrev Write := StateT Writer Work

/-- Find the longest emitted prefix, then number its missing components in wire order.
Both walks use a worklist so an overlong proposed name cannot consume the native stack. -/
private def emitName (name : Name) : Write Nat := fun w => do
  if let some i := w.names[name]? then
    Work.spend
    return (i, w)
  let (root, suffix) ← Work.forWorklist [name] (0, []) fun n _ (_, suffix) => do
    if let some i := w.names[n]? then return ([], i, suffix)
    match n with
    | .anonymous => refuse "missing implicit anonymous name"
    | .str p _ | .num p _ => return ([p], 0, n :: suffix)
  Work.forWorklist suffix (root, w) fun n rest (parent, w) => do
    let row ← match n with
      | .str _ s => pure (NameCell.str parent s)
      | .num _ v => pure (NameCell.num parent v)
      | .anonymous => refuse "anonymous name component"
    let i := w.names.size
    return (rest, i, {w with names := w.names.insert n i, rows := w.rows.push (.name i row)})

private def descend : Option Nat → Write (Option Nat)
  | none => pure none
  | some 0 => liftM Work.exhausted
  | some (room + 1) => pure (some room)

private def emitLevel (ps : Vector Name u) (depth : Option Nat) (l : Level u) : Write Nat := do
  let room ← descend depth
  liftM (Work.spend)
  let cell ← match l with
    | .zero => pure UCell.zero
    | .param p => do pure (.param (← emitName ps[p]))
    | .succ a => do pure (.succ (← emitLevel ps room a))
    | .max a b => do pure (.max (← emitLevel ps room a) (← emitLevel ps room b))
    | .imax a b => do pure (.imax (← emitLevel ps room a) (← emitLevel ps room b))
  modifyGet fun w =>
    match w.levels[cell]? with
    | some i => (i, w)
    | none =>
      let i := w.levels.size
      (i, {w with levels := w.levels.insert cell i, rows := w.rows.push (.level i cell)})

private partial def emitTerm (ps : Vector Name u) {s : Scope} (e : Tm I u s)
    (depth : Option Nat := none) : Write Nat := do
  let room ← descend depth
  let cell ← match ← liftM (e.unpack id) with
    | .var pos => do pure (Cell.var (← liftM pos.offset))
    | .sort l => do pure (.sort (← emitLevel ps room l))
    | .const g us => do pure (.const (← emitName g.header.name) (← us.toArray.mapM (emitLevel ps room)))
    | .lit v => pure (.lit v)
    | .app f a => do pure (.app (← emitTerm ps f room) (← emitTerm ps a room))
    | .proj g i b => do pure (.proj (← emitName g.header.name) i.val (← emitTerm ps b room))
    | .bind k _ h d b => do pure (.bind k (← emitName h.name) h.visibility (← emitTerm ps d room) (← emitTerm ps b room))
    | .letE _ h n d v b => do pure (.letE (← emitName h.name) n (← emitTerm ps d room) (← emitTerm ps v room) (← emitTerm ps b room))
  modifyGet fun w =>
    match w.terms[cell]? with
    | some i => (i, w)
    | none =>
      let i := w.terms.size
      (i, {w with terms := w.terms.insert cell i, rows := w.rows.push (.term i cell)})

private structure TermRows where
  root : Nat
  lines : Array String

/-- Each independently decodable term starts its own numbering. -/
private def termCells (ps : Vector Name u) (e : Tm I u s) : Work (Nat × Writer) := do
  checkWireParameters ps.toArray
  (emitTerm ps e).run {}

private def Codec.encode (ps : Vector Name u) (e : Tm I u s) : Work TermRows := do
  let (root, w) ← termCells ps e
  let lines ← w.rows.mapM fun r => do
    let line := r.json.compress
    Work.spend (line.utf8ByteSize + 1)
    pure line
  return ⟨root, lines⟩

/-- Term contribution to an interface. The optional calling convention is a separate
reader input. Export annotations never become an authoritative Arta convention. The term is
closed: the cells of an open term do not say how many binders surround it. -/
def Codec.interfaceHash (e : Tm I u []) (convention : Option (Array Hint) := none) : Work Digest := do
  Work.spend (1 + u)
  let ps := Vector.ofFn (n := u) fun i => Name.num `u i.val
  let canonical ← Codec.encode ps (← e.stripHints)
  let frame := fun (b : ByteArray) (str : String) =>
    let bytes := str.toUTF8
    b ++ (toString bytes.size ++ ":").toUTF8 ++ bytes
  let mut bytes := frame "Arta.core.interface.term.v1".toUTF8 (toString u)
  bytes := frame bytes (toString canonical.lines.size)
  for line in canonical.lines do bytes := frame bytes line
  bytes := frame bytes (toString canonical.root)
  match convention with
  | none => bytes := frame bytes "no convention"
  | some params =>
    bytes := frame (frame bytes "convention") (toString params.size)
    for p in params do
      -- A structured name uses the same numeric/string components as the export.
      let (_, w) ← (emitName p.name).run {}
      bytes := frame bytes (toString w.rows.size)
      for row in w.rows do bytes := frame bytes row.json.compress
      bytes := frame bytes p.visibility.wire
  Digest.compute bytes

/-! ## Arena-backed reduction environments

These constructors wire `Tm.whnf`'s δ and ι callbacks to decoded arena bodies, instantiating
universe parameters and weakening the closed body into the caller's scope. -/

private def Renaming.fromEmpty {t : Scope} : Renaming [] t := fun i => by cases i

/-- δ reads a transparent body from the installed declarations. ι reads a recursor rule
from the original arena. Both instantiate the body's universes and move it into the caller's
scope on the caller's balance. -/
def Reduction.ofDeclarations (a : Arena .declarations) (I : Frozen)
    (declaration : Name → DeclPart → Work ((v : Nat) × Tm I v [])) {u : Nat} {s : Scope} : Reduction I u s :=
  ⟨fun g us => do
    unless g.header.transparent do return none
    let ⟨v, body⟩ ← declaration g.header.name .transparentValue
    if h : v = g.header.arity then
      return some (← (← body.instantiateLevels (h ▸ us)).thin Renaming.fromEmpty)
    else refuse s!"definition arity differs from its header: {g.header.name}",
   fun g us j => do
    Work.spend
    let some d := a.decls[g.header.name]? | return none
    let some root := d.rules[j]? | return none
    if h : d.params.size = g.header.arity then
      let rhs ← a.decodeRoot I d.params g.header.name `exportRule [] root
      return some (← (← rhs.instantiateLevels (h ▸ us)).thin Renaming.fromEmpty)
    else refuse s!"recursor arity differs from its header: {g.header.name}"⟩

/-- Use the types, transparent values and recursor rules from the original export. -/
def Reduction.ofArena (a : Arena .declarations) (I : Frozen) {u : Nat} {s : Scope} : Reduction I u s :=
  .ofDeclarations a I (a.declaration I)

/-- A projected recursor keeps the checked arena of its own family. Definitions still
come from the host arena, and all rule lookups use the selected interface. -/
def Reduction.ofView (base : Arena .declarations) (J : Frozen)
    (recursors : Lean.NameMap (Arena .declarations)) {u : Nat} : Reduction J u [] :=
  let host : Reduction J u [] := .ofArena base J
  ⟨host.definition, fun g levels index => do
    Work.spend
    let some a := recursors.find? g.header.name | return ← host.rule g levels index
    let family : Reduction J u [] := .ofArena a J
    family.rule g levels index⟩

/-! ## Worker records, view units and closer request framing

When the engine prepares a chapter for the external closer worker, it serializes each visible
declaration as a `Record`, caches its wire bytes in `ViewEntries`, and assembles each slot's
request frame (`Codec.Encoded`) from the header, borrowed unit blocks and slot-local term rows. -/

/-- A constant to write: its name, universe parameters and type. -/
structure Constant (I : Frozen) where
  name : Name
  u : Nat
  levels : Vector Name u
  type : Tm I u []

/-- One constructor of an inductive record, with its field count. -/
structure Ctor (I : Frozen) where
  constant : Constant I
  fields : Nat

/-- One inductive type in a mutual inductive record. -/
structure InductiveType (I : Frozen) where
  constant : Constant I
  params : Nat
  indices : Nat
  ctors : Array (Ctor I)
  isRec : Bool
  isReflexive : Bool
  nested : Nat := 0

/-- One ι-reduction rule of a recursor record: the matched constructor, its field count and RHS. -/
structure RecursorRule (I : Frozen) (u : Nat) where
  ctor : Name
  fields : Nat
  rhs : Tm I u []

/-- A recursor in an inductive record, carrying its parameter counts, K-reduction flag and rules. -/
structure Recursor (I : Frozen) where
  constant : Constant I
  params : Nat
  indices : Nat
  motives : Nat
  minors : Nat
  k : Bool
  rules : Array (RecursorRule I constant.u)

/-- A record the engine writes: what a worker installs or a request carries. -/
inductive Record (I : Frozen) where
  | postulate (constant : Constant I)
  | theorem (constant : Constant I) (value : Tm I constant.u [])
  | inductive (types : Array (InductiveType I)) (recursors : Array (Recursor I))

private def emitNames (ns : Array Name) : Write Json := do
  return Json.arr (← ns.mapM fun n => do return toJson (← emitName n))

private def emitConstant (c : Constant I) (depth : Option Nat) : Write (List (String × Json)) := do
  liftM (checkWireParameters c.levels.toArray)
  return [("name", toJson (← emitName c.name)), ("levelParams", ← emitNames c.levels.toArray),
    ("type", toJson (← emitTerm c.levels c.type depth))]

private def emitRecord (depth : Option Nat) : Record I → Write Json
  | .postulate c => do
    return Json.mkObj [("axiom", Json.mkObj ((← emitConstant c depth) ++ [("isUnsafe", toJson false)]))]
  | .theorem c v => do
    let head ← emitConstant c depth
    return Json.mkObj [("thm", Json.mkObj (head ++
      [("value", toJson (← emitTerm c.levels v depth)), ("all", ← emitNames #[c.name])]))]
  | .inductive types recs => do
    let all := types.map (·.constant.name)
    let typeRows ← types.mapM fun t => do
      return Json.mkObj ((← emitConstant t.constant depth) ++ [("all", ← emitNames all),
        ("ctors", ← emitNames (t.ctors.map (·.constant.name))), ("isRec", toJson t.isRec),
        ("isReflexive", toJson t.isReflexive), ("isUnsafe", toJson false), ("numIndices", toJson t.indices),
        ("numNested", toJson t.nested), ("numParams", toJson t.params)])
    let ctorRows ← types.flatMapM fun t => t.ctors.mapIdxM fun i c => do
      return Json.mkObj ((← emitConstant c.constant depth) ++ [("cidx", toJson i),
        ("induct", toJson (← emitName t.constant.name)), ("isUnsafe", toJson false),
        ("numFields", toJson c.fields), ("numParams", toJson t.params)])
    let recRows ← recs.mapM fun r => do
      let rules ← r.rules.mapM fun rule => do
        return Json.mkObj [("ctor", toJson (← emitName rule.ctor)), ("nfields", toJson rule.fields),
          ("rhs", toJson (← emitTerm r.constant.levels rule.rhs depth))]
      return Json.mkObj ((← emitConstant r.constant depth) ++ [("all", ← emitNames all),
        ("isUnsafe", toJson false), ("k", toJson r.k), ("numIndices", toJson r.indices),
        ("numMinors", toJson r.minors), ("numMotives", toJson r.motives), ("numParams", toJson r.params),
        ("rules", Json.arr rules)])
    return Json.mkObj [("inductive", Json.mkObj [("types", Json.arr typeRows), ("ctors", Json.arr ctorRows),
      ("recs", Json.arr recRows)])]

/-- Write a record as export rows: its names, levels and term cells, numbered afresh, then the
declaration row. The arena reads the result back. -/
private def Codec.encodeRecord (record : Record I) : Work (Array String) := do
  let (decl, w) ← (emitRecord none record).run {}
  let mut lines : Array String := #[]
  for r in w.rows do
    let line := r.json.compress
    Work.spend (line.utf8ByteSize + 1)
    lines := lines.push line
  let line := decl.compress
  Work.spend (line.utf8ByteSize + 1)
  return lines.push line

/-- Materialize one worker entry for the adapter. Feed the writer's numbered cells straight
to the arena so the interface and kernel insertion see the same declaration as the wire. -/
def Codec.viewEntryArena (entry : Record I) (treeLimit : Nat) : Work (Arena .declarations) := do
  let (decl, w) ← (emitRecord (some Codec.depthLimit) entry).run {}
  let rows := w.rows.push (← Work.parse (Row.read decl))
  let mut a ← Arena.start .declarations treeLimit r#"{"meta":{"format":{"version":"3.1.0"}}}"#.toSlice
  for row in rows do a ← a.insertCell row
  return {a with rows}

namespace Codec
open ArtaEngine.Closer

private structure CachedUnit where
  block : Frame.UnitBlock
  bytes : ByteArray

private structure IndexedUnits where
  units : Array CachedUnit := #[]
  index : Restriction.UnitIndex := .empty

private def IndexedUnits.add (table : IndexedUnits) (unit : CachedUnit) : Work IndexedUnits := do
  Work.spend (1 + unit.block.header.names.size)
  return ⟨table.units.push unit, ← Work.parse (table.index.add unit.block.header)⟩

set_option genSizeOf false in
/-- The installed worker units for this interface, indexed by each member's
name. Selecting a slot shares its checked wire bytes and preserves dependency order. -/
structure ViewEntries (V : Frozen) where
  private mk ::
  private table : IndexedUnits

private def ViewEntries.units {V : Frozen} (entries : ViewEntries V) := entries.table.units

/-- An empty table of cached worker units for interface `V`. -/
def ViewEntries.empty (V : Frozen) : ViewEntries V := ⟨{}⟩

/-- Membership of a book name in the units encoded for this request. -/
def ViewEntries.contains {V : Frozen} (entries : ViewEntries V) (name : Name) : Bool :=
  entries.table.index.contains name

/-- Return the dependency closure of `seeds` in installation order, failing with an engine fault
if any requested seed is missing from `entries`. -/
def ViewEntries.select {V : Frozen} (entries : ViewEntries V) (seeds : Array Name) :
    Work (ViewEntries V) := Work.ofEngine do
  let order ← Work.parse (← (entries.table.index.order entries.units (·.block.header) seeds (fun n => Work.spend n)).run)
  let selected ← Work.forArray order ({} : IndexedUnits) fun i table => do
    return .yield (← table.add entries.units[i])
  for n in seeds do
    Work.spend
    unless selected.index.contains n do Work.engineFault s!"missing installed view unit {n}"
  return ⟨selected⟩

/-- The same selected units supply the wire blocks and the only book names a
reply can resolve. Their byte arrays remain shared with the chapter. -/
def ViewEntries.selectSlot {V : Frozen} (entries : ViewEntries V) (host : Frozen) (seeds : Array Name) :
    Work ((J : Frozen) × ViewEntries J) := do
  let selected ← entries.select seeds
  let names ← Work.forArray selected.units #[] fun unit names => do
    Work.spend unit.block.header.names.size
    return .yield (names ++ unit.block.header.names)
  return ⟨← host.withViewNames V names, ⟨selected.table⟩⟩

set_option genSizeOf false in
/-- One closer request. The header and the slot's terms surround references to the installed
unit bytes. The pipe writes these pieces in order. -/
structure Encoded where
  private mk ::
  private chunks : Array ByteArray

/-- Independent operand blocks often contain the same numbered cells of the closed
telescope. Share each cell's wire bytes for the lifetime of this request. -/
private structure SlotRows where
  rendered : Std.HashMap Row ByteArray := {}
  chunks : Array ByteArray := #[]
  bytes : Nat := 0

private def SlotRows.append (s : SlotRows) (row : Row) : Work SlotRows := do
  -- Hashing and comparing the variable-length parts of the key costs work even on a hit.
  match row with
  | .name _ (.str _ text) | .term _ (.lit (.str text)) => Work.spend (1 + text.utf8ByteSize)
  | .name _ (.num _ n) | .term _ (.lit (.nat n)) => Work.spend (1 + n.log2 / 8)
  | .term _ (.const _ us) => Work.spend (1 + us.size)
  | .decl _ => Work.engineFault "declaration row in a slot term"
  | _ => Work.spend
  let (chunk, rendered) ← match s.rendered[row]? with
    | some bytes => pure (bytes, s.rendered)
    | none => do
      let line := row.json.compress
      Work.spend (2 * (line.utf8ByteSize + 1))
      let bytes := line.toUTF8.push 10
      pure (bytes, s.rendered.insert row bytes)
  return ⟨rendered, s.chunks.push chunk, s.bytes + chunk.size⟩

private abbrev Write := StateT SlotRows Work

private def term {V : Frozen} {u : Nat} (ps : Vector Name u) (t : Tm V u []) : Write Frame.Root :=
  fun s => do
    let (root, w) ← termCells ps t
    return (⟨w.rows.size, root⟩, ← w.rows.foldlM SlotRows.append s)

private def unitHeader {V : Frozen} : Record V → Work Restriction.UnitHeader
  | .postulate c => do
    let mut deps := (← c.type.references).globals
    -- A projected book definition also pulls in its separate bodyless worker equation symbol.
    if let some (origin, idx) := HelperInterface.Origin.fromWorkerName? `Arta.Book c.name then
      deps := deps.push (origin.equationSymbol idx)
    return ⟨#[c.name], deps⟩
  | .inductive types recs => do
    let mut names := #[]
    let mut deps := #[]
    for t in types do
      names := names.push t.constant.name
      deps := deps ++ (← t.constant.type.references).globals
      for c in t.ctors do
        names := names.push c.constant.name
        deps := deps ++ (← c.constant.type.references).globals
    for r in recs do
      names := names.push r.constant.name
      deps := deps ++ (← r.constant.type.references).globals
      for rule in r.rules do
        deps := (deps.push rule.ctor) ++ (← rule.rhs.references).globals
    return ⟨names, deps⟩
  | .theorem .. => refuse "a helper interface may not contain a theorem body"

/-- Cache the very rows the adapter just installed. Each row is already a distinct arena
cell or the unit's declaration record. The chapter also pays for collecting its dependencies. -/
def ViewEntries.extend {J : Frozen} (previous : ViewEntries J) (V : Frozen)
    (entry : Record I) (arena : Arena .declarations) : Work (ViewEntries V) := do
  let header ← unitHeader entry
  let mut bytes := ByteArray.empty
  for row in [1:arena.lineCount] do
    let line ← arena.writeLine row
    Work.spend (line.utf8ByteSize + 1)
    bytes := (bytes ++ line.toUTF8).push 10
  return ⟨← previous.table.add ⟨⟨header, arena.lineCount - 1⟩, bytes⟩⟩

/-- Write the closed claim and premises on the slot balance. Installed units contribute
references to immutable, independently numbered wire blocks. The payload bound counts all
bytes, including borrowed blocks, before the pipe can see the request. -/
def encodeRequest {V : Frozen} {u : Nat} (ps : Vector Name u) (locals : Array Frame.Local)
    (goal : References) (entries : ViewEntries V)
    (claim : Tm V u []) (call : Wire.Premises V u) (dictionaries : Array (Tm V u []) := #[]) :
    Work (Frame.Request × Encoded) := Work.ofEngine do
  let write : Write (Frame.Root × Frame.Call × Array Frame.Root) := do
    let g ← term ps claim
    let premises ← match call with
      | .brackets tag ts => Frame.Call.brackets tag <$> ts.mapM (term ps)
      | .evident h phi => pure (.evident h phi)
    return (g, premises, ← dictionaries.mapM (term ps))
  let ((g, premises, dictionaries), rows) ← write.run {}
  let mut blocks := #[]
  let mut shared := 0
  for unit in entries.units do
    Work.spend
    blocks := blocks.push unit.block
    shared := shared + unit.bytes.size
  let header : Frame.Request := ⟨ps.toArray, locals, goal.locals, goal.globals, blocks, g, premises, dictionaries⟩
  let line := header.encode
  let own := line.utf8ByteSize + 1
  if own + shared + rows.bytes > Frame.requestLimit then Work.unavailable (.engine "oversized closer request")
  Work.spend (own + entries.units.size + rows.chunks.size)
  let mut chunks := #[line.toUTF8.push 10]
  for unit in entries.units do chunks := chunks.push unit.bytes
  return (header, ⟨chunks ++ rows.chunks⟩)

end Codec
end ArtaEngine.Core
