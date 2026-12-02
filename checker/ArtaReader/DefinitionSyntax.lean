import ArtaReader.AsWritten

/-! Shared readers for local and heading definitions. -/
namespace Arta.Definitions
open Lean Parser
open AsWritten

/-- The left side of `Define … = e` and of `Define … to be the unique …`; it never contains `by`,
which a recursion's `Define U and V by …` places after its names. -/
def defineLeft : Parser :=
  textUntil [{ text := "=" }, { text := "to" }, { text := "by" }] false
    "the left side of a definition"

/-- A left side prints as its atom does. -/
@[combinator_formatter defineLeft] def defineLeft.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous
/-- A left side parenthesizes as an atom does. -/
@[combinator_parenthesizer defineLeft] def defineLeft.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken
attribute [run_parser_attribute_hooks] defineLeft

/-- A unique-value specification binds the object being characterized, just as a statement
binds it. Both local and heading definitions use this grammar. -/
syntax uniqueBinding := &"to" &"be" &"the" &"unique" Arta.Preamble.binding &"such" &"that"

end Arta.Definitions
