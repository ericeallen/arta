module
public import ArtaReader.Tokens

public section
namespace ArtaReader
open Lean

/-! The written pattern of a book row: its pieces, before admission or the reader sees it. -/

inductive Category where | term | proposition | type
  deriving BEq, DecidableEq, Repr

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

inductive Pattern where
  | pieces (items : List Piece)
  | big (symbol : String) (domain : DomainForm)
  deriving BEq, DecidableEq, Repr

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

def Pattern.render (pattern : Pattern) (f : Fin pattern.arity → String) (binder : String := "") : String := Id.run do
  let args := (List.finRange pattern.arity).map f
  match pattern with
  | .big symbol .collection => return s!"({symbol}[{binder} ← {args[0]!}] {args[1]!})"
  | .big symbol .interval => return s!"({symbol}[{binder} ← {args[0]!}:{args[1]!}] {args[2]!})"
  | .pieces ps =>
    let mut text := ""
    let mut ordinal := 0
    let mut previous := TokenRole.word
    for p in ps do
      let (s, role) := match p with
        | .field _ => (args[ordinal]?.getD "", TokenRole.word)
        | .literal s r => (s, r)
      if !text.isEmpty && previous != .opening && role != .closing && role != .separator &&
          role != .trailing && role != .superscript then text := text ++ " "
      text := text ++ s
      if p.isField then ordinal := ordinal+1
      previous := role
    if ps.head?.any (fun | .literal _ .opening => true | _ => false) && previous == .closing then return text
    return "(" ++ text ++ ")"

end ArtaReader
