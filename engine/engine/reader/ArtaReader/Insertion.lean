module
public import ArtaReader.Notation

public section
namespace ArtaReader
open Lean

namespace Insertion

/-- Each inserted byte maps to the boundary where it was inserted. Every
original byte, including a space or line break, is copied in order. -/
structure Spelling where
  text : String
  origins : Array Nat

def Spelling.original (s : Spelling) (i : Nat) : Read Nat :=
  s.origins[i]?.elim (throw "source offset outside grouped spelling") pure

def insert (text : String) (pairs : List (OperandSpan × Nat)) : Read Spelling := do
  let bytes := text.toUTF8
  let mut opens := Array.replicate (bytes.size+1) 0
  let mut closes := opens
  for (i, n) in pairs do
    unless i.startByte < i.endByte && i.endByte ≤ bytes.size do throw "invalid written operand interval"
    opens := opens.modify i.startByte (· + n)
    closes := closes.modify i.endByte (· + n)
  let mut result := ByteArray.empty
  let mut origins := #[0]
  for i in [:bytes.size+1] do
    for _ in [:closes[i]!] do
      result := result.push ')'.toNat.toUInt8
      origins := origins.push i
    for _ in [:opens[i]!] do
      result := result.push '('.toNat.toUInt8
      origins := origins.push i
    if h : i < bytes.size then
      result := result.push bytes[i]
      origins := origins.push (i+1)
  let some rendered := String.fromUTF8? result | throw "group inserted inside a UTF-8 scalar"
  return ⟨rendered, origins⟩

/-- Test each spelling obtained by inserting pairs at the given intervals. Further stacked pairs
at one interval have only the grouping view of a single round-delimited field. -/
def every (text : String) (intervals : List OperandSpan) (check : Spelling → Search Unit) : Search Unit :=
  visit intervals []
where
  visit (remaining : List OperandSpan) (marks : List (OperandSpan × Nat)) : Search Unit := do
    Search.step
    match remaining with
    | [] => unless marks.isEmpty do check (← insert text marks)
    | i :: rest =>
      visit rest marks
      visit rest ((i,1) :: marks)
      visit rest ((i,2) :: marks)

private inductive Skeleton where
  | infixRun (literals : List String) | enclosure (opener closer : String) | generator (symbol : String)

private def commaFields : List Piece → Bool
  | [.field _] => true
  | .field _ :: .literal "," .separator :: rest => commaFields rest
  | _ => false

/-- A separated shape has one indivisible operator or a private delimiter
pair. No free field or writable identifier interrupts its operator. -/
private def skeleton : Pattern → Option Skeleton
  | .big symbol _ => some (.generator symbol)
  | .pieces (.literal opener .opening :: rest) => do
    let .literal closer .closing ← rest.getLast? | none
    guard (delimiterPairs.lookup opener == some closer && !["(", "[", "{", "⟨", "‹"].contains opener)
    guard (commaFields rest.dropLast)
    return .enclosure opener closer
  | .pieces (.field _ :: rest) => do
    let .field _ ← rest.getLast? | none
    match rest.dropLast with
    | [.literal s .binary] =>
      guard (!fixedSymbols.contains s)
      return .infixRun [s]
    | ps => do
      guard (!ps.isEmpty)
      let words ← ps.mapM fun
        | .literal s .word => do
          guard (s != "a" && !s.contains '-' && !(Lexicon.check .binder s).isOk)
          return s
        | _ => none
      return .infixRun words
  | _ => none

private def disjoint : Skeleton → Skeleton → Bool
  | .infixRun a, .infixRun b => !a.isPrefixOf b && !b.isPrefixOf a
  | .enclosure a b, .enclosure c d => a != c && b != d
  | .generator s, .generator t => s != t
  | .generator s, .infixRun ts | .infixRun ts, .generator s => !ts.contains s
  | .enclosure .., .infixRun _ | .infixRun _, .enclosure .. |
    .enclosure .., .generator _ | .generator _, .enclosure .. => true

private def occurs (tokens : List Token) : Pattern → Bool
  | .big s _ => tokens.any (·.text == s)
  | .pieces ps => ps.all fun
    | .field _ => true
    | .literal s _ => tokens.any (·.text == s)

/-- Adding round pairs cannot introduce a missing book literal. In this
fragment each remaining word run is prefix-free and has no atom reading.
The parentheses proof for separated productions is in the reader evidence. -/
def separated (table : BookTable) (tokens : List Token) : Bool := Id.run do
  let rows := table.rows.filter fun r => occurs tokens r.pattern
  let some shapes := rows.mapM (skeleton ·.pattern) | return false
  return decide (shapes.Pairwise fun a b => disjoint a b = true)

end Insertion
end ArtaReader
