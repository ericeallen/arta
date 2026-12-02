import Lean

/-! Source-preserving syntax exchanged with the declaring module’s heading reader. -/
namespace ArtaCore.Input
open Lean

/-- Printed names do not round-trip through Lean's default JSON codec when a
component contains a period, a quotation mark, or a hygienic counter. -/
def headingNameJson (name : Name) : Json :=
  .arr <| name.components.toArray.map fun
    | .str _ s => .str s
    | .num _ n => toJson n
    | .anonymous => .null

def headingNameFromJson (json : Json) : Except String Name := do
  (← json.getArr?).foldlM (init := .anonymous) fun name part =>
    match part with
    | .str word => pure (.str name word)
    | other => .num name <$> other.getNat?

namespace HeadingWire
scoped instance : ToJson Name := ⟨headingNameJson⟩
scoped instance : FromJson Name := ⟨headingNameFromJson⟩

end HeadingWire

section
open scoped HeadingWire

/-- The names from a verified heading can cross the chapter worker's boundary.
Its free variables and universe parameters belong to that worker. -/
structure HeadingBinders where
  parameters : Array Name
  conclusion : Array Name
  deriving ToJson, FromJson

/-- Most substrings point into the command the caller already holds. A parser
can also produce an identifier or a token from its own spelling buffer. -/
private structure TextSlice where
  buffer : Option String
  first : Nat
  last : Nat
  deriving FromJson, ToJson

private def TextSlice.ofRaw (source : String) (s : Substring.Raw) : TextSlice :=
  ⟨if s.str == source then none else some s.str, s.startPos.byteIdx, s.stopPos.byteIdx⟩

private def TextSlice.toRaw (source : String) (s : TextSlice) : Except String Substring.Raw := do
  let buffer := s.buffer.getD source
  let first : String.Pos.Raw := ⟨s.first⟩
  let last : String.Pos.Raw := ⟨s.last⟩
  unless first ≤ last && first.isValid buffer && last.isValid buffer do
    throw "invalid byte range in the parsed heading"
  return ⟨buffer, first, last⟩

private inductive Location where
  | original (leading : TextSlice) (first : Nat) (trailing : TextSlice) (last : Nat)
  | synthetic (first last : Nat) (canonical : Bool)
  | absent
  deriving FromJson, ToJson

private def Location.ofSource (source : String) : SourceInfo → Location
  | .original leading pos trailing stop =>
    .original (.ofRaw source leading) pos.byteIdx (.ofRaw source trailing) stop.byteIdx
  | .synthetic pos stop canonical => .synthetic pos.byteIdx stop.byteIdx canonical
  | .none => .absent

private def Location.toSource (source : String) : Location → Except String SourceInfo
  | .original leading pos trailing stop => do
    return .original (← leading.toRaw source) ⟨pos⟩ (← trailing.toRaw source) ⟨stop⟩
  | .synthetic pos stop canonical => pure (.synthetic ⟨pos⟩ ⟨stop⟩ canonical)
  | .absent => pure .none

private inductive Resolution where
  | scope (ns : Name)
  | declaration (name : Name) (fields : List String)
  deriving FromJson, ToJson

private def Resolution.ofLean : Syntax.Preresolved → Resolution
  | .namespace n => .scope n
  | .decl n fields => .declaration n fields

private def Resolution.toLean : Resolution → Syntax.Preresolved
  | .scope n => .namespace n
  | .declaration n fields => .decl n fields

private inductive ParsedSyntax where
  | missing
  | node (location : Location) (kind : Name) (children : Array ParsedSyntax)
  | atom (location : Location) (value : String)
  | ident (location : Location) (raw : TextSlice) (name : Name) (resolution : List Resolution)
  deriving Inhabited, FromJson, ToJson

private partial def ParsedSyntax.ofLean (source : String) : Syntax → ParsedSyntax
  | .missing => .missing
  | .node i k children => .node (.ofSource source i) k (children.map (ofLean source))
  | .atom i s => .atom (.ofSource source i) s
  | .ident i raw n r => .ident (.ofSource source i) (.ofRaw source raw) n (r.map Resolution.ofLean)

private partial def ParsedSyntax.toLean (source : String) : ParsedSyntax → Except String Syntax
  | .missing => pure .missing
  | .node i k children => do return .node (← i.toSource source) k (← children.mapM (toLean source))
  | .atom i s => do return .atom (← i.toSource source) s
  | .ident i raw n r => do return .ident (← i.toSource source) (← raw.toRaw source) n (r.map Resolution.toLean)

/-- Preserve the token ranges, hygiene and original-source evidence of the
chapter's parse. The proof reader can then continue in its own grammar. -/
def headingSyntaxJson (source : String) (tree : Syntax) : Json :=
  toJson (ParsedSyntax.ofLean source tree)

def headingSyntaxFromJson (source : String) (json : Json) : Except String Syntax := do
  let tree : ParsedSyntax ← fromJson? json
  tree.toLean source

end
end ArtaCore.Input
