import Lean

/-!
# Indexing a library operation's grammar

An operation starts with either a library gerund (an identifier) or a logical verb such as
`Taking`. Indexing the same sentence parser under both `ident` and `Taking` makes the sentence
chooser visit it twice. This combinator leaves the operand grammar visible to the vocabulary
and clash checks, while asking the chooser to try the operation form once, without an index.
Parser aliases take effect in importing modules, hence this small separate module.
-/
namespace Arta
open Lean Parser

/-- Read `p` once as an unindexed sentence production, preserving its syntax and grammar. -/
def unindexedOperation (p : Parser) : Parser :=
  { p with info := { p.info with firstTokens := .unknown } }

@[combinator_formatter unindexedOperation] def unindexedOperation.formatter
    (p : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := p

@[combinator_parenthesizer unindexedOperation] def unindexedOperation.parenthesizer
    (p : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := p

initialize register_parser_alias unindexedOperation { stackSz? := none }
end Arta
