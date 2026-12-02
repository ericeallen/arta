import ArtaReader.PremiseNames
import ArtaReader.IdentSlot

/-! A premise descriptor is read from library metadata, longest phrase first. -/
namespace Arta
open Lean Parser

/-- Read words declared by `@[premise_name]`, with their ordinary word boundaries. -/
def premiseName : Parser where
  fn := fun c s =>
    let candidates := (PremiseNames.extension.getState c.env).toList.map (·.words)
    let read (words : List String) : Option ParserState :=
      let rec go (words : List String) (state : ParserState) : Option ParserState :=
        match words with
        | [] => some state
        | word :: rest =>
          match IdentSlot.labelWordAt c state state.pos with
          | some (actual, _, next) => if actual == word then go rest next else none
          | none => none
      go words s
    let best := candidates.foldl (init := (none : Option ParserState)) fun best words =>
      match read words, best with
      | some next, some old => if next.pos > old.pos then some next else some old
      | some next, none => some next
      | none, old => old
    -- Retain unknown descriptors too, so the elaborator can explain which declaration is
    -- missing instead of leaving a generic parser error at the first word.
    let rec wordsUntilComma (state : ParserState) (remaining : Nat) : ParserState :=
      match remaining with
      | 0 => state
      | n + 1 => match IdentSlot.labelWordAt c state state.pos with
        | some (_, _, next) => wordsUntilComma next n
        | none => state
    let fallback := wordsUntilComma s (c.endPos.byteIdx - s.pos.byteIdx)
    let next := match best with
      | some next => if fallback.pos > next.pos then fallback else next
      | none => fallback
    if next.pos == s.pos then s.mkError "a premise name"
    else next.mkNode `Arta.premiseName s.stackSize

@[combinator_formatter premiseName] def premiseName.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitArgs (PrettyPrinter.Formatter.visitAtom Name.anonymous)

@[combinator_parenthesizer premiseName] def premiseName.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

attribute [run_parser_attribute_hooks] premiseName
end Arta
