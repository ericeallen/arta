import Lean

/-!
# Reading a sentence to its heading's end

A formula of a statement sentence is read up to its sentence's end (`Preamble.sentenceBound`):
from the position a sentence saves, its first line and every later line indented more deeply. A
structure's defining sentence (`ArtaReader.Structures`) is written as Axler writes it, its `such that`
at the sentence's own indentation:

    A vector space over F is a set V together with
      …
    such that
      (commutativity) …

so it saves the start of its first line, column 0 (`withLineStart`), and is read to the end of its
heading: up to the next line at the margin, or the next documentation comment. It cannot use the
heading's own saved position, which is the line of a documentation comment above the heading when
there is one.

A combinator used in a `syntax` declaration is a parser alias, which takes effect in the modules
that import the one registering it, so it is a module of its own.
-/

namespace Arta

open Lean Parser

/-- The byte position at column 0 of the line containing `pos`. -/
def lineStartOf (c : ParserContext) (pos : String.Pos.Raw) : String.Pos.Raw :=
  c.fileMap.lineStart (c.fileMap.toPosition pos).line

/-- `f`, with the start of `s.pos`'s line as its saved position. -/
def withLineStartFn (f : ParserFn) : ParserFn := fun c s =>
  adaptCacheableContextFn ({ · with savedPos? := some (lineStartOf c s.pos) }) f c s

/-- `p`, with the start of the current line as its saved position. -/
def withLineStart : Parser → Parser := withFn withLineStartFn

/-- `withLineStart p` prints as `p` does. -/
@[combinator_formatter withLineStart] def withLineStart.formatter
    (p : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := p

/-- `withLineStart p` parenthesizes as `p` does. -/
@[combinator_parenthesizer withLineStart] def withLineStart.parenthesizer
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

/-- `f`, saving `s.pos` only when no outer layout bound (`c.savedPos?`) is already active. -/
def withPositionIfUnsetFn (f : ParserFn) : ParserFn := fun c s =>
  if c.savedPos?.isSome then f c s
  else adaptCacheableContextFn ({ · with savedPos? := some s.pos }) f c s

/-- `p`, saving `s.pos` only when no outer layout bound (`c.savedPos?`) is already active. -/
def withPositionIfUnset : Parser → Parser := withFn withPositionIfUnsetFn

/-- `withPositionIfUnset p` prints as `p` does. -/
@[combinator_formatter withPositionIfUnset] def withPositionIfUnset.formatter
    (p : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := p

/-- `withPositionIfUnset p` parenthesizes as `p` does. -/
@[combinator_parenthesizer withPositionIfUnset] def withPositionIfUnset.parenthesizer
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

initialize
  register_parser_alias withLineStart { stackSz? := none }
  register_parser_alias withPositionIfUnset { stackSz? := none }

end Arta
