module
import ArtaEngine.InputName
public import Lean.Data.Json.FromToJson
public import Lean.Data.Json.Parser
public import ArtaEngine.Closer.Restriction
public import ArtaEngine.Closer.Choices
public import ArtaEngine.Closer.FrameLimits

/-! # Closer wire framing (`ARTA-Q2` / `ARTA-R2`)

Define the closer tag and refusal enumerations, the `ARTA-Q2` request and `ARTA-R2` reply headers,
and the framed line-block wire codec used between the engine and isolated closer workers.

**Pre-scanned shallow headers.** Before passing a header line to `Json.parse`, `Header.scan` walks
every character in one pass, restricting headers to arrays, strings, and non-negative integers with
nesting depth at most 12, and charging `1 + 2 + … + n` for each `n`-digit numeral so big-integer
decimal conversion is billed before allocation. Every decoded `Lean.Name` passes through `InputName`
bounds.

**Independent row blocks.** After the header line, a frame carries consecutive blocks of Lean
export rows (one block per unit, claim, bracket operand, dictionary, or auxiliary term), stepped
through strictly with `Cursor.take` and `Cursor.finish`. `exportText` prepends the version `3.1.0`
meta line to each block so the Lean export reader parses each block with reset indices.

**Parts.** `Tag` and `Reason` enumerate closers and refusal codes; `Frame.Request`, `Frame.Reply`,
and their restriction helpers define the header structures; `Header.scan`, `split`, `join`,
`exportText`, `Cursor`, `Request.{encode,read}`, and `Reply.{encode,read}` handle wire framing.
-/
public section
namespace ArtaEngine.Closer
open Lean (Name Json toJson)

/-- The ten closer tags. -/
inductive Tag where
  | rw | simpOnly | ring | linarith | nlinarith | omega | normNumOnly | trans | absurd | evident
  deriving DecidableEq, Repr, Inhabited

/-- All ten closer tags in wire-code order (`0..9`). -/
def Tag.all : Array Tag :=
  #[.rw, .simpOnly, .ring, .linarith, .nlinarith, .omega, .normNumOnly, .trans, .absurd, .evident]

/-- Parse a closer's surface keyword into its `Tag`. -/
def Tag.ofString? : String → Option Tag
  | "rw" => some .rw | "simp only" => some .simpOnly | "ring" => some .ring
  | "linarith" => some .linarith | "nlinarith" => some .nlinarith | "omega" => some .omega
  | "norm_num" => some .normNumOnly | "trans" => some .trans | "absurd" => some .absurd
  | "evident" => some .evident | _ => none

/-- Wire byte code (`0..9`) for each closer tag. -/
def Tag.code : Tag → UInt8
  | .rw => 0 | .simpOnly => 1 | .ring => 2 | .linarith => 3 | .nlinarith => 4 | .omega => 5
  | .normNumOnly => 6 | .trans => 7 | .absurd => 8 | .evident => 9

/-- Decode a wire byte code (`0..9`) back into its `Tag`. -/
def Tag.ofCode? : UInt8 → Option Tag
  | 0 => some .rw | 1 => some .simpOnly | 2 => some .ring | 3 => some .linarith
  | 4 => some .nlinarith | 5 => some .omega | 6 => some .normNumOnly | 7 => some .trans
  | 8 => some .absurd | 9 => some .evident | _ => none

/-- The fixed reason codes of a `noWitness` frame. -/
inductive Reason where
  | searchFailed | unsupportedForm | auxiliaryNotATheorem | elaborationError
  deriving DecidableEq, Repr, Inhabited

/-- Wire byte code (`0..3`) for each `noWitness` reason. -/
def Reason.code : Reason → UInt8
  | .searchFailed => 0 | .unsupportedForm => 1 | .auxiliaryNotATheorem => 2 | .elaborationError => 3

/-- Decode a wire byte code (`0..3`) back into its `Reason`. -/
def Reason.ofCode? : UInt8 → Option Reason
  | 0 => some .searchFailed | 1 => some .unsupportedForm | 2 => some .auxiliaryNotATheorem
  | 3 => some .elaborationError | _ => none

/-! ## Frame headers and restriction wrappers -/

namespace Frame

/-- The codec restarts its three indices for each encoded term or declaration. -/
structure Root where
  rows : Nat
  index : Nat
  deriving BEq, Repr

/-- Role of one binder in the local telescope (`dataVar`, `fact`, or local `definition`). -/
inductive BinderRole where | dataVar | fact | definition
  deriving BEq, Repr

/-- One local binder's role and dependency lists (earlier local indices and global names). -/
structure Local where
  role : BinderRole
  locals : Array Nat
  globals : Array Name
  deriving BEq

/-- One projected interface unit's dependency header and export-row block count. -/
structure UnitBlock where
  header : Restriction.UnitHeader
  rows : Nat
  deriving BEq

/-- Wire form of the closer call: either a non-evident bracketed call with premise term blocks, or
an `evident` inspection call with target hypothesis index `h` and catalog indices `phi`. -/
inductive Call where
  | brackets (tag : {t : Tag // t ≠ .evident}) (roots : Array Root)
  | evident (h : Nat) (phi : Array Nat)
  deriving BEq

/-- Complete `ARTA-Q2` request header describing the goal, local telescope, units, call, and
elected dictionaries whose export-row blocks follow the header line. -/
structure Request where
  levels : Array Name
  locals : Array Local
  goalLocals : Array Nat
  goalGlobals : Array Name
  units : Array UnitBlock
  claim : Root
  call : Call
  /-- Closed dictionaries elected by the canonical row lookup, in election order. -/
  dictionaries : Array Root := #[]
  deriving BEq

private def Request.localHeaders (q : Request) : Array Restriction.Local :=
  q.locals.map fun l => ⟨l.role == .fact, l.locals⟩

/-- The local frame selected by these facts and the request's goal. -/
def Request.localPositions (q : Request) (facts : Array Nat) : Except String (Array (Option Nat)) :=
  Restriction.positions q.localHeaders q.goalLocals facts

def Request.localWork (q : Request) (facts : Array Nat) : Nat :=
  Restriction.localWork q.localHeaders q.goalLocals facts

/-- The inspection subset from the trusted dependency lists carried by this request. -/
def Request.restriction (q : Request) (facts : Array Nat) : Except String (Array (Option Nat) × Lean.NameSet) := do
  let pos ← q.localPositions facts
  let mut seeds := q.goalGlobals
  for h : i in [:q.locals.size] do
    if pos[i]?.join.isSome then seeds := seeds ++ q.locals[i].globals
  return (pos, ← Restriction.symbols (q.units.map (·.header)) seeds)

/-- An upper bound for both closures, including all globals of locals that might be kept. -/
def Request.restrictionWork (q : Request) (facts : Array Nat) : Nat :=
  let globals := q.locals.foldl (fun n l => n + l.globals.size) q.goalGlobals.size
  q.localWork facts +
    Restriction.interfaceWork (q.units.map (·.header)) #[] + globals + q.locals.size + q.units.size

/-- The position in the array is the auxiliary ordinal. Owner universes are fixed by the slot
and precede the extra parameters here. -/
structure Auxiliary where
  levels : Array Name
  type : Root
  value : Root
  deriving BEq

/-- Wire `ARTA-R2` reply header: a witness, an evident inspection witness with premise choices
`κ`, or a typed `noWitness` refusal. -/
inductive Reply (κ : Type) where
  | witness (aux : Array Auxiliary) (leaf : Root)
  | evident (choices : κ) (aux : Array Auxiliary) (leaf : Root)
  | noWitness (reason : Reason)
  deriving BEq

/-! ## JSON header codecs and line-block framing -/

private abbrev Read := Except String

private def nameJSON (n : Name) : Json :=
  .arr (n.components.toArray.map fun
    | .str _ s => toJson s | .num _ i => toJson i | .anonymous => .arr #[])

private def readName (j : Json) : Read Name := do
  let mut n := InputName.empty
  for c in ← j.getArr? do
    let part ← match c with
      | .str s => pure (.inl s)
      | .num _ => pure (.inr (← c.getNat?))
      | _ => throw "expected a string or numeric name component"
    let some next := n.append? part | throw "closer header name exceeds the input name bound"
    n := next
  return n.name

private def names (ns : Array Name) : Json := .arr (ns.map nameJSON)
private def readNames (j : Json) : Read (Array Name) := do (← j.getArr?).mapM readName

private def Root.json (r : Root) : Json := .arr #[toJson r.rows, toJson r.index]
private def readRoot (j : Json) : Read Root := do
  let #[n, i] ← j.getArr? | throw "expected a term block and its root"
  return ⟨← n.getNat?, ← i.getNat?⟩

private def Local.json (l : Local) : Json :=
  .arr #[toJson (match l.role with | .dataVar => 0 | .fact => 1 | .definition => 2),
    toJson l.locals, names l.globals]

private def readLocal (j : Json) : Read Local := do
  let #[r, ls, ns] ← j.getArr? | throw "expected a local and its dependencies"
  let r ← match ← r.getNat? with
    | 0 => pure BinderRole.dataVar | 1 => pure .fact | 2 => pure .definition
    | _ => throw "unknown local role"
  return ⟨r, ← (← ls.getArr?).mapM Json.getNat?, ← readNames ns⟩

private def UnitBlock.json (u : UnitBlock) : Json :=
  .arr #[toJson u.rows, names u.header.names, names u.header.dependencies]

private def readUnit (j : Json) : Read UnitBlock := do
  let #[len, ns, deps] ← j.getArr? | throw "expected an interface unit and its dependencies"
  return ⟨⟨← readNames ns, ← readNames deps⟩, ← len.getNat?⟩

private def Auxiliary.json (a : Auxiliary) : Json := .arr #[names a.levels, a.type.json, a.value.json]
private def readAux (j : Json) : Read Auxiliary := do
  let #[ps, t, v] ← j.getArr? | throw "expected an auxiliary's levels, type and value"
  return ⟨← readNames ps, ← readRoot t, ← readRoot v⟩

private def Call.json : Call → Json
  | .brackets tag roots => .arr #[toJson tag.val.code.toNat, .arr (roots.map Root.json)]
  | .evident h phi => .arr #[toJson Tag.evident.code.toNat, toJson h, toJson phi]

private def readCall (j : Json) : Read Call := do
  match ← j.getArr? with
  | #[k, bs] =>
    let some tag := Tag.all[← k.getNat?]? | throw "unknown closer tag"
    if h : tag = .evident then throw "evident needs a fact and a catalog"
    else return .brackets ⟨tag, h⟩ (← (← bs.getArr?).mapM readRoot)
  | #[k, h, ps] =>
    unless (← k.getNat?) == Tag.evident.code.toNat do throw "unexpected fact catalog"
    return .evident (← h.getNat?) (← (← ps.getArr?).mapM Json.getNat?)
  | _ => throw "unknown call form"

/-- Header JSON is shallow by grammar. The wire pays for decimal conversion before parsing
any integer. A run of n digits adds 1 + 2 + … + n to the cost. -/
structure Header where
  private mk ::
  private text : String
  cost : Nat

/-- Pre-scan header characters, quoting, and bracket nesting (depth ≤ 12), and compute parsing
cost; `Json.parse` validates JSON syntax afterwards. -/
def Header.scan (line : String) : Except String Header := do
  let mut cost := 1 + line.utf8ByteSize
  let mut depth := 0
  let mut quoted := false
  let mut escaped := false
  let mut digits := 0
  for c in line.toSlice do
    if quoted then
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then quoted := false
    else if c.isDigit then
      digits := digits + 1
      cost := cost + digits
    else
      digits := 0
      match c with
      | '"' => quoted := true
      | '[' => depth := depth + 1
               if depth > 12 then throw "invalid header nesting"
      | ']' => if depth == 0 then throw "unexpected end of header array"
               depth := depth - 1
      | ',' | ' ' | '\t' => pure ()
      | _ => throw "invalid header character"
  unless depth == 0 && !quoted do throw "unfinished header"
  return ⟨line, cost⟩

/-- Each line, including the last, ends in LF. -/
private def terminatedLines (header : String) (rows : Array String) : String :=
  String.join ((header :: rows.toList).map (· ++ "\n"))

/-- Encode a header line and its following export rows as LF-terminated UTF-8 bytes. -/
def join (header : String) (rows : Array String) : ByteArray :=
  (terminatedLines header rows).toUTF8

/-- Each block is a complete, independently numbered export. Preserve every row, even
a final empty row, so both readers see exactly the block declared by the frame. -/
def exportText (rows : Array String) : String :=
  terminatedLines r#"{"meta":{"format":{"version":"3.1.0"}}}"# rows

/-- The header and rows of a frame's payload. `limit` is the bound of the frame's direction,
`requestLimit` or `replyLimit`, which the launchers enforce from outside. -/
def split (limit : Nat) (bytes : ByteArray) : Except String (Header × Array String) := do
  unless bytes.size ≤ limit do throw "oversized closer frame"
  let some text := String.fromUTF8? bytes | throw "invalid UTF-8 in closer frame"
  let header :: rest := text.splitOn "\n" | throw "missing closer header"
  let rows := rest.toArray
  unless rows.back? == some "" do throw "unterminated closer frame"
  return (← Header.scan header, rows.pop)

/-- The next block is exactly the number of rows in its header. Each block restarts the
export's numbering. Taking a block never pads a truncated payload. -/
structure Cursor where
  rows : Array String
  next : Nat := 0

/-- Consume the next `n` rows from `c`, failing if fewer than `n` remain. -/
def Cursor.take (c : Cursor) (n : Nat) : Except String (Array String × Cursor) := do
  let stop := c.next + n
  unless stop ≤ c.rows.size do throw "truncated closer row block"
  return (c.rows.extract c.next stop, { c with next := stop })

/-- Verify that every row in the frame was consumed with no trailing data. -/
def Cursor.finish (c : Cursor) : Except String Unit := do
  unless c.next == c.rows.size do throw "extra closer rows"

/-- Serialize an `ARTA-Q2` request header as a compact single-line JSON array. -/
def Request.encode (r : Request) : String :=
  (Json.arr (#[.str "ARTA-Q2", names r.levels, .arr (r.locals.map Local.json), toJson r.goalLocals,
    names r.goalGlobals, .arr (r.units.map UnitBlock.json), r.claim.json, r.call.json] ++ r.dictionaries.map Root.json)).compress

/-- Parse a pre-scanned `Header` as an `ARTA-Q2` request header. -/
def Request.read (line : Header) : Except String Request := do
  let fields ← (← Json.parse line.text).getArr?
  let #[.str "ARTA-Q2", ps, ls, ks, ns, ds, g, c] := fields.extract 0 8 | throw "invalid request header"
  return ⟨← readNames ps, ← (← ls.getArr?).mapM readLocal, ← (← ks.getArr?).mapM Json.getNat?,
    ← readNames ns, ← (← ds.getArr?).mapM readUnit, ← readRoot g, ← readCall c, ← (fields.extract 8 fields.size).mapM readRoot⟩

/-- Serialize an `ARTA-R2` reply header as a compact single-line JSON array. -/
def Reply.encode (r : Reply (Array Nat)) : String :=
  (Json.arr (match r with
    | .witness aux leaf => #[.str "ARTA-R2", toJson 0, .arr (aux.map Auxiliary.json), leaf.json]
    | .evident ks aux leaf => #[.str "ARTA-R2", toJson 1, toJson ks, .arr (aux.map Auxiliary.json), leaf.json]
    | .noWitness why => #[.str "ARTA-R2", toJson 2, toJson why.code.toNat])).compress

/-- The reader deposits the uninterpreted ordinals in the wire's choice wrapper. The slot
opens that wrapper only after it has read the whole payload. -/
def Reply.read (line : Header) : Except String (Reply WireChoices) := do
  match ← (← Json.parse line.text).getArr? with
  | #[.str "ARTA-R2", k, ds, w] =>
    unless (← k.getNat?) == 0 do throw "invalid witness form"
    return .witness (← (← ds.getArr?).mapM readAux) (← readRoot w)
  | #[.str "ARTA-R2", k, ps, ds, w] =>
    unless (← k.getNat?) == 1 do throw "invalid inspection form"
    return .evident (.indices (← (← ps.getArr?).mapM Json.getNat?)) (← (← ds.getArr?).mapM readAux) (← readRoot w)
  | #[.str "ARTA-R2", k, why] =>
    unless (← k.getNat?) == 2 do throw "invalid refusal form"
    let i ← why.getNat?
    let some reason := #[Reason.searchFailed, .unsupportedForm, .auxiliaryNotATheorem, .elaborationError][i]?
      | throw "unknown no-witness reason"
    return .noWitness reason
  | _ => throw "invalid reply header"

end Frame
end ArtaEngine.Closer
