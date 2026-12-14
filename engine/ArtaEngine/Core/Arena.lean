module
public import ArtaEngine.InputName
public import ArtaEngine.Core.Term
import ArtaEngine.InputLimits
public import Lean.Data.Json.FromToJson
import Lean.Data.Json.Parser

/-!
# Export arenas

This file reads and writes Lean's NDJSON export format (version `3.1.0`) as an in-memory directed
acyclic graph (DAG) of shared names, universe levels, expression cells and declaration records.
`Codec.lean` materializes typed `Tm` terms from an `Arena`, and `Compare.lean` compares records
directly on arena cells without expanding shared subterms.

## Design decisions

**DAG sharing with precomputed tree sizes.** Export streams share repeated subexpressions by
referring to earlier table indices (`in` for names, `il` for levels, `ie` for expressions).
Indices must appear in ascending order and every reference must point backward, so cycles cannot
form. Because a small DAG can still unfold into an exponentially large tree, `insertCell` records
each cell's expanded `weight` (clamped at `cap + 1`) and `depth` as rows arrive; `Codec.lean`
checks those bounds before materializing any term.

**Canonical JSON and pre-parse resource bounds.** `parseLine` enforces the line byte ceiling
(`InputLimits.lineBytes`), runs `readJson` to bound container nesting (16), decimal digits (256)
and exponent magnitude (256) before `Json.parse` builds any numbers, and rejects any row whose
bytes differ from `j.compress` of its parse. That rejects ambiguous JSON formatting and stops
bignum or deep-nesting inputs before the parser allocates.

**Unit-checked declarations.** `addHeader` requires exact JSON keys and valid backward references
for each declaration kind. For an `inductive` unit, `checkUnit` verifies that the unit's types,
constructors and recursors agree before the record closes, preventing a later record from
supplying a missing member.

**Sealed cell tables.** `Arena`'s constructor and cell arrays are private. Outside callers read
counts, `RecordView` summaries and re-encoded lines (`writeLine`); friend modules in Core decode
and compare the internal cells.

## The parts of this file

1. Public record metadata: `StreamKind`, `Hints`, `Safety`, `QuotKind`, `RecordKind` and
   `RecordView`.
2. Wire cells and canonical JSON parsing: `NameCell`, `UCell`, `Cell`, `Row`, `readJson` and
   `parseLine`.
3. Arena construction and validation: `TreeSize`, `SizedName`, `Arena`, `checkParameters`,
   `addHeader`, `checkUnit`, `Arena.read` and query/export helpers.

## Lean notation used here

See `Term.lean` and `Types.lean` for earlier notation.
- `·` builds a short anonymous function: `(·.view)` means `fun x => x.view`.
- `A ⊕ B` is a disjoint union with constructors `.inl` and `.inr`.
- `s!"… {x} …"` is an interpolated string; `«partial»` escapes a Lean keyword used as a name.
-/

public section
namespace ArtaEngine.Core
open Lean (Json Name toJson)

/-! ## Public record metadata

These types expose the non-term metadata of each exported declaration (reducibility hints, safety,
quotient kind and inductive/recursor shapes) while its type and value terms remain indexed inside
the arena. -/

/-- An export keeps theorem values on the arena. A witness stream has no declarations. -/
inductive StreamKind where | declarations | witness
  deriving BEq

/-- Lean's unfolding preference for a definition: never unfold, unfold eagerly or by height. -/
inductive Hints where | opaque | abbrev | regular (height : Nat)
  deriving BEq, Repr

/-- Lean's safety classification for a definition. -/
inductive Safety where | safe | unsafeCode | «partial»
  deriving BEq, Repr

/-- Which of the four built-in quotient primitives a quotient declaration names. -/
inductive QuotKind where | type | ctor | lift | ind
  deriving BEq, Repr

/-- A declaration record's fields other than its terms, which stay on the arena. -/
inductive RecordKind where
  | postulate (isUnsafe : Bool)
  | definition (hints : Hints) (safety : Safety) (all : Array Name)
  | theorem (all : Array Name)
  | opaque (isUnsafe : Bool) (all : Array Name)
  | quotient (kind : QuotKind)
  | inductive (params indices nested : Nat) (all ctors : Array Name) (isRec isReflexive isUnsafe : Bool)
  | constructor (induct : Name) (index params fields : Nat) (isUnsafe : Bool)
  /-- Each rule: its constructor and its field count. -/
  | recursor (all : Array Name) (params indices motives minors : Nat) (k isUnsafe : Bool)
      (rules : Array (Name × Nat))
  deriving BEq, Repr

/-- The typed view of one declaration record. -/
structure RecordView where
  name : Name
  levelParams : Array Name
  kind : RecordKind
  deriving BEq, Repr

/-! ## Wire cells and canonical JSON parsing

Each NDJSON line encodes either a table cell (`in` name, `il` level, `ie` expression) referencing
earlier table indices or a declaration record. For example, `{"ie":2,"app":{"arg":1,"fn":0}}`
defines expression cell 2 as the application of cell 0 to cell 1. -/

private inductive NameCell where
  | str (parent : Nat) (text : String)
  | num (parent index : Nat)
  deriving BEq, Hashable

private inductive UCell where
  | zero | param (name : Nat) | succ (a : Nat) | max (a b : Nat) | imax (a b : Nat)
  deriving BEq, Hashable

private inductive Cell where
  | var (offset : Nat)
  | sort (level : Nat)
  | const (name : Nat) (levels : Array Nat)
  | lit (value : Literal)
  | app (fn arg : Nat)
  | proj (owner field base : Nat)
  | bind (k : Binding) (name : Nat) (visibility : Visibility) (domain body : Nat)
  | letE (name : Nat) (nondep : Bool) (type value body : Nat)
  deriving BEq, Hashable

private inductive DeclKind where | ax | defn | opaqueDecl | thm | quot | inductiveUnit
  deriving BEq, Hashable

private structure Declaration where
  kind : DeclKind
  fields : Json
  deriving BEq, Hashable

private inductive Row where
  | name (i : Nat) (n : NameCell)
  | level (i : Nat) (l : UCell)
  | term (i : Nat) (e : Cell)
  | decl (d : Declaration)
  deriving BEq, Hashable

private abbrev Parse := Except String
private abbrev field := Json.getObjVal?
private def nat (j : Json) (k : String) := field j k >>= Json.getNat?
private def nats (j : Json) (k : String) : Parse (Array Nat) := do
  (← (← field j k).getArr?).mapM Json.getNat?

private def fields (j : Json) (keys : List String) : Parse Unit := do
  let obj ← j.getObj?
  unless obj.size == keys.length && keys.all obj.contains do throw s!"expected fields {keys}"

private def vis : String → Parse Visibility
  | "default" => return .explicit
  | "implicit" => return .implicit
  | "strictImplicit" => return .strictImplicit
  | "instImplicit" => return .instImplicit
  | _ => throw "unknown export binderInfo"

private def Visibility.wire : Visibility → String
  | .explicit => "default" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit"

private def levelPair (j : Json) : Parse (Nat × Nat) := do
  let #[a,b] ← j.getArr? | throw "expected two level references"
  return (← a.getNat?, ← b.getNat?)

private def UCell.read (tag : String) (j : Json) : Parse UCell := do
  match tag with
  | "param" => return .param (← j.getNat?)
  | "succ" => return .succ (← j.getNat?)
  | "max" | "imax" =>
    let (a,b) ← levelPair j
    return if tag == "max" then .max a b else .imax a b
  | _ => throw "unknown export level"

private def Cell.read (tag : String) (j : Json) : Parse Cell := do
  match tag with
  | "bvar" => return .var (← j.getNat?)
  | "sort" => return .sort (← j.getNat?)
  | "const" => fields j ["name","us"]; return .const (← nat j "name") (← nats j "us")
  | "natVal" =>
    let text ← j.getStr?
    let some n := text.toNat? | throw "invalid natural literal"
    -- Reject leading zeros or alternate spellings so natural literals round-trip byte-for-byte.
    unless toString n == text do throw "noncanonical natural literal"
    return .lit (.nat n)
  | "strVal" => return .lit (.str (← j.getStr?))
  | "app" => fields j ["fn","arg"]; return .app (← nat j "fn") (← nat j "arg")
  | "proj" =>
    fields j ["typeName","idx","struct"]
    return .proj (← nat j "typeName") (← nat j "idx") (← nat j "struct")
  | "lam" | "forallE" =>
    fields j ["name","binderInfo","type","body"]
    return .bind (if tag == "lam" then .lam else .pi) (← nat j "name")
      (← vis (← (← field j "binderInfo").getStr?)) (← nat j "type") (← nat j "body")
  | "letE" =>
    fields j ["name","nondep","type","value","body"]
    return .letE (← nat j "name") (← (← field j "nondep").getBool?)
      (← nat j "type") (← nat j "value") (← nat j "body")
  | _ => throw s!"unknown export cell ie.{tag}"

private def DeclKind.wire : DeclKind → String
  | .ax => "axiom" | .defn => "def" | .opaqueDecl => "opaque"
  | .thm => "thm" | .quot => "quot" | .inductiveUnit => "inductive"

/-- Bound decimal conversion before the JSON parser accumulates a bignum. A JSON number
may have up to 256 written digits and an exponent of magnitude at most 256. The same
digit limit applies to the exporter's quoted natural literals after JSON unescaping. -/
private def numeralLimit := 256

/-- Bound nesting and numeral conversion before parsing an export row or a heading list. -/
def readJson (line : String.Slice) (context : String) : Work Json := do
  Work.spend (1 + line.utf8ByteSize)
  let mut quoted := false
  let mut escaped := false
  let mut nesting := 0
  let mut digits := 0
  let mut exponent : Option Nat := none
  for c in line do
    if quoted then
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then quoted := false
    else if c.isDigit then
      digits := digits + 1
      if digits > numeralLimit then return ← Work.exhausted
      if let some n := exponent then
        let n := n * 10 + (c.toNat - '0'.toNat)
        if n > numeralLimit then return ← Work.exhausted
        exponent := some n
    else if digits != 0 && (c == 'e' || c == 'E') then exponent := some 0
    else if !(digits != 0 && (c == '.' || c == '+' || c == '-')) then
      digits := 0
      exponent := none
      quoted := c == '"'
      -- Wait until a non-number delimiter before updating nesting, so digits stay grouped.
      if c == '[' || c == '{' then
        nesting := nesting + 1
        if nesting > 16 then return ← Work.exhausted
      else if c == ']' || c == '}' then nesting := nesting - 1
  Work.parse ((Json.parse line.copy).mapError (context ++ ·))

/-- One row of an export. An export is a record, so its bytes are its identity: a row is admitted
only if it is the exporter's own writing of what it says, `Json.compress` of its parse. That is
one spelling of each key, number and string, in sorted key order, with no white space. A second
reader of the same bytes then reads the same row or none. It cannot fail where this one
succeeded, whatever JSON dialect it reads. -/
private def parseLine (line : String.Slice) (context := "") : Work Json := do
  if line.utf8ByteSize > InputLimits.lineBytes then Work.exhausted
  let j ← readJson line context
  if let .ok (.str value) := field j "natVal" then
    if value.utf8ByteSize > numeralLimit then Work.exhausted
  unless j.compress == line.copy do refuse s!"{context}row is not in the exporter's form"
  return j

private def Row.read (j : Json) : Parse Row := do
  let obj ← j.getObj?
  match obj.toList with
  | [(tag, v)] =>
    let some k := [DeclKind.ax,.defn,.opaqueDecl,.thm,.quot,.inductiveUnit].find? (·.wire == tag)
      | throw s!"unknown export record {tag}"
    return .decl ⟨k, v⟩
  | [a,b] =>
    let (index, entry) := if ["ie","in","il"].contains a.1 then (a,b) else (b,a)
    let i ← index.2.getNat?
    let (tag, v) := entry
    match index.1 with
    | "ie" => return .term i (← Cell.read tag v)
    | "il" => return .level i (← UCell.read tag v)
    | "in" =>
      match tag with
      | "str" =>
        fields v ["pre","str"]
        return .name i (.str (← nat v "pre") (← (← field v "str").getStr?))
      | "num" => fields v ["pre","i"]; return .name i (.num (← nat v "pre") (← nat v "i"))
      | _ => throw "unknown export name"
    | _ => throw "missing arena index"
  | _ => throw "expected one tagged export record"

private def indexRow (table : String) (i : Nat) (tag : String) (v : Json) : Json :=
  Json.mkObj [(table, toJson i), (tag, v)]

private def Row.json : Row → Json
  | .name i (.str p s) => indexRow "in" i "str" (Json.mkObj [("pre",p),("str",s)])
  | .name i (.num p n) => indexRow "in" i "num" (Json.mkObj [("pre",p),("i",n)])
  | .level i l => match l with
    | .zero => Json.null -- level zero is implicit and never has a row
    | .param n => indexRow "il" i "param" n
    | .succ n => indexRow "il" i "succ" n
    | .max a b => indexRow "il" i "max" (.arr #[a,b])
    | .imax a b => indexRow "il" i "imax" (.arr #[a,b])
  | .term i e => match e with
    | .var n => indexRow "ie" i "bvar" n
    | .sort l => indexRow "ie" i "sort" l
    | .const n us => indexRow "ie" i "const" (Json.mkObj [("name",n),("us",toJson us)])
    | .lit (.nat n) => indexRow "ie" i "natVal" (toString n)
    | .lit (.str v) => indexRow "ie" i "strVal" v
    | .app f a => indexRow "ie" i "app" (Json.mkObj [("fn",f),("arg",a)])
    | .proj n idx b => indexRow "ie" i "proj" (Json.mkObj [("typeName",n),("idx",idx),("struct",b)])
    | .bind k n v d b => indexRow "ie" i (if k == .lam then "lam" else "forallE")
        (Json.mkObj [("name",n),("binderInfo",v.wire),("type",d),("body",b)])
    | .letE n flag t v b => indexRow "ie" i "letE"
        (Json.mkObj [("name",n),("nondep",toJson flag),("type",t),("value",v),("body",b)])
  | .decl d => Json.mkObj [(d.kind.wire,d.fields)]

/-! ## Arena construction and queries

As rows stream in, the arena validates sequential indices, backward references, name sizes and
inductive unit consistency, recording each cell's expanded `TreeSize` (`weight` and `depth`). -/

private structure TreeSize where
  weight : Nat := 1
  depth : Nat := 1

/-- Count each incoming edge for materialization, including edges from a term to a level. -/
private def TreeSize.addChild (parent child : TreeSize) (cap : Nat) : TreeSize :=
  ⟨min (cap + 1) (parent.weight + child.weight), max parent.depth (child.depth + 1)⟩

private structure Sized (α : Type) where
  cell : α
  size : TreeSize

set_option genSizeOf false in
/-- Arena readers propagate the shared wire-name bound as resource exhaustion. -/
abbrev SizedName := InputName

/-- The root anonymous name of size zero. -/
abbrev SizedName.anonymous : SizedName := InputName.empty
/-- Extract the underlying `Lean.Name` from a size-bounded name. -/
abbrev SizedName.name (n : SizedName) := InputName.name n

/-- Append a string or numeric component, exhausting fuel if the wire-name bound is exceeded. -/
def SizedName.append (parent : SizedName) (part : String ⊕ Nat) : Work SizedName :=
  match parent.append? part with
  | some next => pure next
  | none => Work.exhausted

private structure Roots where
  type : Nat
  params : Array Name
  value : Option Nat
  kind : DeclKind
  view : RecordView
  /-- A recursor's rule bodies, in the order of its rules. -/
  rules : Array Nat := #[]

set_option genSizeOf false in
/-- A validated NDJSON export stream held as indexed DAG tables and declaration headers. -/
structure Arena (kind : StreamKind) where
  private mk ::
  private metadata : Json
  private cap : Nat
  -- Index 0 in the name and level tables is implicitly anonymous / level zero.
  private names : Array SizedName := #[.anonymous]
  private levels : Array (Sized UCell) := #[⟨.zero,{}⟩]
  private terms : Array (Sized Cell) := #[]
  private decls : Std.HashMap Name Roots := {}
  /-- Declaration names in stream order. -/
  private order : Array Name := #[]
  /-- Declaration records read, an inductive unit counting once. -/
  private records : Nat := 0
  private rows : Array Row := #[]

variable {k : StreamKind}

private def Arena.start (k : StreamKind) (treeLimit : Nat) (header : String.Slice) : Work (Arena k) := do
  let j ← parseLine header "export header: "
  let check : Parse Unit := do
    fields j ["meta"]
    let metadata ← field j "meta"
    let obj ← metadata.getObj?
    unless obj.keys.all (["format", "lean", "exporter"].contains ·) do throw "unknown export header fields"
    let format ← field metadata "format"
    fields format ["version"]
    let version ← (← field format "version").getStr?
    unless version == "3.1.0" do throw s!"unsupported export format {version}"
    for (key, keys) in [("lean", ["version", "githash"]), ("exporter", ["name", "version"])] do
      if let some value := obj[key]? then
        fields value keys
        for key in keys do discard <| (← field value key).getStr?
  Work.parse (check.mapError ("export header: " ++ ·))
  return {metadata := j, cap := treeLimit}

private def get {α : Type} (xs : Array α) (i : Nat) : Parse α :=
  match xs[i]? with
  | some x => pure x
  | none => throw s!"invalid backward reference {i}, table size {xs.size}"

private def Arena.nameAt (a : Arena k) (i : Nat) : Work Name := do
  return (← Work.parse (get a.names i)).name

/-- Universe parameters are named and distinct wherever they are bound: in an export record,
a wire block or a generated declaration. -/
def checkParameters (names : Array Name) : Except String Unit := do
  if names.any (·.isAnonymous) then throw "anonymous universe parameter"
  unless (Std.HashSet.ofArray names).size == names.size do throw "duplicate universe parameter"

private def flag (j : Json) (k : String) : Parse Bool := field j k >>= Json.getBool?

private def readHints (j : Json) : Parse Hints := do
  match ← field j "hints" with
  | .str "abbrev" => return .abbrev
  | .str "opaque" => return .opaque
  | h@(.obj _) =>
    fields h ["regular"]
    let height ← nat h "regular"
    unless height < UInt32.size do throw "regular height is outside the wire range"
    return .regular height
  | _ => throw "unknown reducibility hints"

private def readSafety (j : Json) : Parse Safety := do
  match ← (← field j "safety").getStr? with
  | "safe" => return .safe | "unsafe" => return .unsafeCode | "partial" => return .partial
  | _ => throw "unknown definition safety"

private def readQuot (j : Json) : Parse QuotKind := do
  match ← (← field j "kind").getStr? with
  | "type" => return .type | "ctor" => return .ctor | "lift" => return .lift | "ind" => return .ind
  | _ => throw "unknown quotient kind"

/-- One record or inductive member: exact keys, typed fields, and every reference backward. -/
private def addHeader (nameTable : Array SizedName) (terms : Array (Sized Cell)) (dk : DeclKind) (part : String) (j : Json)
    (acc : Std.HashMap Name Roots × Array Name) : Parse (Std.HashMap Name Roots × Array Name) := do
  let (ds, order) := acc
  let common := ["name", "type", "levelParams"]
  let keys := match dk, part with
    | .ax, _ => "isUnsafe" :: common
    | .defn, _ => common ++ ["value", "hints", "safety", "all"]
    | .thm, _ => common ++ ["value", "all"]
    | .opaqueDecl, _ => common ++ ["value", "all", "isUnsafe"]
    | .quot, _ => "kind" :: common
    | .inductiveUnit, "types" =>
      common ++ ["all", "ctors", "isRec", "isReflexive", "isUnsafe", "numIndices", "numNested", "numParams"]
    | .inductiveUnit, "ctors" => common ++ ["cidx", "induct", "isUnsafe", "numFields", "numParams"]
    | .inductiveUnit, _ =>
      common ++ ["all", "isUnsafe", "k", "numIndices", "numMinors", "numMotives", "numParams", "rules"]
  fields j keys
  let nameAt := fun i => SizedName.name <$> get nameTable i
  let names (key : String) : Parse (Array Name) := do (← nats j key).mapM nameAt
  let name ← nameAt (← nat j "name")
  if ds.contains name then throw s!"duplicate declaration {name}"
  let ps ← names "levelParams"
  checkParameters ps
  let root ← nat j "type"
  let _ ← get terms root
  let value ← match dk with
    | .thm | .defn | .opaqueDecl =>
      let v ← nat j "value"
      let _ ← get terms v
      pure (some v)
    | .ax | .quot | .inductiveUnit => pure none
  let mut rules : Array Nat := #[]
  let kind ← match dk, part with
    | .ax, _ => pure (RecordKind.postulate (← flag j "isUnsafe"))
    | .defn, _ => pure (.definition (← readHints j) (← readSafety j) (← names "all"))
    | .thm, _ => pure (.theorem (← names "all"))
    | .opaqueDecl, _ => pure (.opaque (← flag j "isUnsafe") (← names "all"))
    | .quot, _ => pure (.quotient (← readQuot j))
    | .inductiveUnit, "types" =>
      pure (.inductive (← nat j "numParams") (← nat j "numIndices") (← nat j "numNested") (← names "all")
        (← names "ctors") (← flag j "isRec") (← flag j "isReflexive") (← flag j "isUnsafe"))
    | .inductiveUnit, "ctors" =>
      pure (.constructor (← nameAt (← nat j "induct")) (← nat j "cidx") (← nat j "numParams")
        (← nat j "numFields") (← flag j "isUnsafe"))
    | .inductiveUnit, _ => do
      let mut shape : Array (Name × Nat) := #[]
      for rule in ← (← field j "rules").getArr? do
        fields rule ["ctor", "nfields", "rhs"]
        let rhs ← nat rule "rhs"
        let _ ← get terms rhs
        shape := shape.push (← nameAt (← nat rule "ctor"), ← nat rule "nfields")
        rules := rules.push rhs
      pure (.recursor (← names "all") (← nat j "numParams") (← nat j "numIndices") (← nat j "numMotives")
        (← nat j "numMinors") (← flag j "k") (← flag j "isUnsafe") shape)
  return (ds.insert name ⟨root, ps, value, dk, ⟨name, ps, kind⟩, rules⟩, order.push name)

/-- Check membership while the physical record boundary is still known. Members of a
second record cannot supply a missing constructor or recursor of the first. -/
private def checkUnit (decls : Std.HashMap Name Roots) (members : Subarray Name) : Parse Unit := do
  let mut types : Array Name := #[]
  let mut constructors : Std.HashMap Name (Array Name) := {}
  let mut recursors : Std.HashSet Name := {}
  for n in members do
    let some d := decls[n]? | throw s!"missing inductive member {n}"
    match d.view.kind with
    | .inductive .. => types := types.push n
    | .constructor owner .. => constructors := constructors.alter owner fun xs => some ((xs.getD #[]).push n)
    | .recursor .. => recursors := recursors.insert n
    | _ => throw s!"unexpected inductive member {n}"
  let why := fun () => s!"inconsistent inductive declaration unit {types.toList}"
  if types.isEmpty then throw (why ())
  for n in types do
    let some d := decls[n]? | throw (why ())
    let .inductive _ _ _ all ctors .. := d.view.kind | throw (why ())
    unless all == types && ctors == constructors.getD n #[] && recursors.contains (n.str "rec") do throw (why ())
    constructors := constructors.erase n
  unless constructors.isEmpty do throw (why ())
  for n in recursors do
    let some d := decls[n]? | throw (why ())
    let .recursor all .. := d.view.kind | throw (why ())
    unless all == types do throw (why ())

private def Arena.record (a : Arena k) (d : Declaration) : Parse (Arena k) := do
  if k == .witness then throw "a witness stream cannot contain declaration records"
  -- Transfer both growing tables before inserting. Only the names and terms are read by addHeader.
  let ⟨metadata, cap, names, levels, terms, decls, order, records, rows⟩ := a
  let start := order.size
  let mut acc := (decls, order)
  match d.kind with
  | .inductiveUnit =>
    fields d.fields ["types", "ctors", "recs"]
    for key in ["types","ctors","recs"] do
      for part in ← (← field d.fields key).getArr? do
        acc ← addHeader names terms d.kind key part acc
    checkUnit acc.1 (acc.2.toSubarray start)
  | _ => acc ← addHeader names terms d.kind "" d.fields acc
  return ⟨metadata, cap, names, levels, terms, acc.1, acc.2, records + 1, rows⟩

private def Arena.insertCell (a : Arena k) (row : Row) : Work (Arena k) := do
  let name := get a.names
  let child := fun (size : TreeSize) (sub : TreeSize) => size.addChild sub a.cap
  let leaf : TreeSize := {}
  let level := fun i => (·.size) <$> get a.levels i
  let term := fun i => (·.size) <$> get a.terms i
  match row with
  | .name i n =>
    let (p, part) : Nat × (String ⊕ Nat) := match n with
      | .str p s => (p, .inl s)
      | .num p v => (p, .inr v)
    let parent ← Work.parse do
      unless i == a.names.size do throw "out-of-order name index"
      name p
    return {a with names := a.names.push (← parent.append part)}
  | .level i l => Work.parse do
    unless i == a.levels.size do throw "out-of-order level index"
    let size ← match l with
      | .zero => throw "level zero is implicit"
      | .param n => do let _ ← name n; pure leaf
      | .succ p => do pure (child leaf (← level p))
      | .max p q | .imax p q => do pure (child (child leaf (← level p)) (← level q))
    return {a with levels := a.levels.push ⟨l, size⟩}
  | .term i e => Work.parse do
    unless i == a.terms.size do throw "out-of-order expression index"
    let size ← match e with
      | .var _ | .lit _ => pure leaf
      | .sort l => do pure (child leaf (← level l))
      | .const n us => do
        let _ ← name n
        us.foldlM (fun size l => do pure (child size (← level l))) leaf
      | .app f x => do pure (child (child leaf (← term f)) (← term x))
      | .proj n _ b => do let _ ← name n; pure (child leaf (← term b))
      | .bind _ n _ d b => do let _ ← name n; pure (child (child leaf (← term d)) (← term b))
      | .letE n _ t v b => do
        let _ ← name n
        pure (child (child (child leaf (← term t)) (← term v)) (← term b))
    return {a with terms := a.terms.push ⟨e, size⟩}
  | .decl d => Work.parse (a.record d)

private def Arena.readLine (a : Arena k) (line : String.Slice) : Work (Arena k) := do
  let row ← Work.parse (Row.read (← parseLine line))
  let next ← a.insertCell row
  return {next with rows := next.rows.push row}

/-- Read a complete export. Only this loop owns the growing arena. Clients may share
the completed value freely. Line slices refer to the same input throughout the read.
Only a newline ends a row. A carriage return before it stays in the row, which is then not in
the exporter's form. -/
def Arena.read (k : StreamKind) (treeLimit : Nat) (input : String) : Work (Arena k) := do
  Work.require input.utf8ByteSize
  let newline := input.find '\n'
  let mut a ← Arena.start k treeLimit (input.sliceTo newline)
  for row in ((input.sliceFrom newline).dropPrefix '\n').splitInclusive '\n' do
    a ← a.readLine ((row.dropSuffix? '\n').getD row)
  return a

/-- Total lines in the stream, including the leading metadata header line. -/
def Arena.lineCount (a : Arena k) := a.rows.size + 1
/-- Number of expression cells in the arena. -/
def Arena.termCount (a : Arena k) := a.terms.size

/-- Visit each referenced cell once, in first-occurrence order. A projection
names its owner without supplying universe arguments. -/
private def Arena.foldGlobals {α : Type} (a : Arena k) (roots : List Nat) (initial : α)
    (visit : α → Nat → Option (Array Nat) → Work α) : Work α := do
  let (_, result) ← Work.forWorklist roots (({} : Std.HashSet Nat), initial) fun i rest (seen, acc) => do
    if seen.contains i then return (rest, seen, acc)
    let seen := seen.insert i
    match (← Work.parse (get a.terms i)).cell with
    | .const n us => return (rest, seen, ← visit acc n (some us))
    | .proj n _ b => return (b :: rest, seen, ← visit acc n none)
    | .app f x => return (f :: x :: rest, seen, acc)
    | .bind _ _ _ d b => return (d :: b :: rest, seen, acc)
    | .letE _ _ t v b => return (t :: v :: b :: rest, seen, acc)
    | .var _ | .sort _ | .lit _ => return (rest, seen, acc)
  return result

/-- Declaration records in the stream, an inductive unit counting once. -/
def Arena.declarationCount (a : Arena k) := a.records
/-- Declaration names, in stream order. -/
def Arena.declarations (a : Arena k) : Array Name := a.order

/-- Look up a declaration's `RecordView` by name, returning `none` if absent. -/
def Arena.findRecord? (a : Arena k) (n : Name) : Work (Option RecordView) := do
  Work.spend
  return a.decls[n]?.map (·.view)

/-- Look up a declaration's `RecordView` by name, refusing if absent. -/
def Arena.recordView (a : Arena k) (n : Name) : Work RecordView := do
  let some d ← a.findRecord? n | refuse s!"unknown declaration {n}"
  return d

/-- Every output line is generated from parsed fields. No input line is retained. -/
def Arena.writeLine (a : Arena k) (i : Nat) : Work String := do
  Work.spend
  let j ← match i with
    | 0 => pure a.metadata
    | n+1 => do pure (← Work.parse (get a.rows n)).json
  let line := j.compress
  Work.spend line.utf8ByteSize
  return line

end ArtaEngine.Core
