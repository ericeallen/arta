module
public import ArtaReader.Tokens

public section
namespace ArtaReader
open Lean

/-!
# Book Notation Patterns

Data representation for the surface shape of a book-declared notation row, shared between grammar
admission (`Admission.lean`), the parser (`Parser.lean`), and notation elaboration
(`Notation.lean`). A `Pattern` is either a list of literals and typed expression holes (`.pieces`),
or a binding big-operator generator (`.big symbol domain`) over a finite collection or an integer
interval.
-/

/-- Expected grammatical category of one expression hole in a book-row pattern. -/
inductive Category where | term | proposition | type
  deriving BEq, DecidableEq, Repr

/-- One item in an ordinary book-row pattern: either an expression hole (`field`) or a fixed
surface token with its required lexical `TokenRole` (`literal`). -/
inductive Piece where
  | field (category : Category)
  | literal (text : String) (role : TokenRole)
  deriving BEq, DecidableEq, Repr

namespace Piece

def category? : Piece → Option Category | .field k => some k | .literal .. => none

def isField : Piece → Bool | .field _ => true | .literal .. => false

def sameShape : Piece → Piece → Bool
  | .field _, .field _ => true
  | .literal a r, .literal b s => a == b && r == s
  | _, _ => false

def endsOperand : Piece → Bool
  | .field _ => true
  | .literal s r => r == .closing || r == .trailing || r == .superscript || (r == .word && !Lexicon.reserved s)

end Piece

/-- Only the generator production has a binder. The written fields of an
ordinary row all belong to the use site's telescope. -/
inductive DomainForm where | collection | interval
  deriving BEq, DecidableEq, Repr

abbrev DomainForm.count : DomainForm → Nat | .collection => 1 | .interval => 2

/-- Surface pattern of one book row: either a list of `Piece` items or a big-operator generator
(`symbol[x ← source] body` or `symbol[x ← lo:hi] body`). -/
inductive Pattern where
  | pieces (items : List Piece)
  | big (symbol : String) (domain : DomainForm)
  deriving BEq, DecidableEq, Repr

/-- Number of expression operands in `p` (for `.big`, the domain operands plus the body). -/
@[expose] def Pattern.arity : Pattern → Nat
  | .pieces ps => (ps.filterMap Piece.category?).length
  | .big _ k => k.count+1

def Pattern.category : (p : Pattern) → Fin p.arity → Category
  | .pieces ps, i => (ps.filterMap Piece.category?).get i
  | .big .., _ => .term

def Pattern.ordinary : Pattern → Bool | .pieces _ => true | .big .. => false

def Pattern.sameShape : Pattern → Pattern → Bool
  | .pieces a, .pieces b => a.length == b.length && (a.zip b).all fun (p,q) => p.sameShape q
  | .big a x, .big b y => a == b && x == y
  | _, _ => false

/-- Append the pattern and its operands to a single output buffer. Only a written pair of
opening and closing delimiters supplies its own outer parentheses. -/
def Pattern.renderInto (pattern : Pattern) (out : String)
    (field : Fin pattern.arity → String → String) (binder : String := "") : String := Id.run do
  match pattern, field with
  | .big symbol .collection, field =>
    return field (1 : Fin 2) (field (0 : Fin 2) (out ++ "(" ++ symbol ++ "[" ++ binder ++ " ← ") ++ "] ") ++ ")"
  | .big symbol .interval, field =>
    let out := field (0 : Fin 3) (out ++ "(" ++ symbol ++ "[" ++ binder ++ " ← ")
    return field (2 : Fin 3) (field (1 : Fin 3) (out ++ ":") ++ "] ") ++ ")"
  | .pieces ps, field =>
    let enclosed := ps.head?.any (fun | .literal _ .opening => true | _ => false) &&
      ps.getLast?.any (fun | .literal _ .closing => true | _ => false)
    let mut out := if enclosed then out else out ++ "("
    let start := out.utf8ByteSize
    let arity := (Pattern.pieces ps).arity
    let mut ordinal := 0
    let mut previous := TokenRole.word
    for piece in ps do
      let role := match piece with | .literal _ role => role | .field _ => .word
      if out.utf8ByteSize > start && previous != .opening && role != .closing && role != .separator &&
          role != .trailing && role != .superscript then out := out ++ " "
      match piece with
      | .literal text _ => out := out ++ text
      | .field _ =>
        if h : ordinal < arity then out := field ⟨ordinal, h⟩ out
        ordinal := ordinal + 1
      previous := role
    return if enclosed then out else out ++ ")"

def Pattern.render (pattern : Pattern) (f : Fin pattern.arity → String) (binder : String := "") : String :=
  pattern.renderInto "" (fun i out => out ++ f i) binder

end ArtaReader
