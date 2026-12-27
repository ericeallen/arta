import ArtaReader.StandingTable
import ArtaReader.Numbering

/-!
# One reader in Lean's identifier slot

Lean files every term parser that begins with an identifier under the key `ident`, and at every
identifier of every term, arguments included, runs all of them in a longest match (b4.md, §1).
Each parser there costs about 5 % of parsing, whatever it does (b10-1.md, "Cost"): the price is its
place in the slot, not its work. So ArtaReader has one parser there, `reader`, which looks the
identifier up in its clients' tables and reads what the first that knows it reads:

- **word formulas** (`ArtaReader.WordFormulas`): `there exists …`, `the desired result …`, and their
  capitalized forms, where a term binds no tighter than `∀`; the forms led by the tokens `for` and
  `if` are read by `tokenReader`, under those keys, which no identifier pays for;
- **fixed names** (`ArtaReader.Standing`): a name standing for a definition made under standing
  variables, at the precedence of an identifier;
- **word labels** (`ArtaReader.Numbering`, "Word labels Lean cannot read as a term"): a declared label
  of several words, one of which Lean reserves, as `distributivity over scalars`, read as one
  label. A label Lean can read as an application is left to Lean.

Each client's table is an environment extension that its own module declares: a parser cannot read
an extension declared in its own module ("cannot evaluate `[init]` declaration … in the same
module", b4.md). The tables are consulted in that order, and the reading is what the separate
readers gave: a word formula that fails having read past the identifier is that failure, as the
longest match made it before.
-/

namespace Arta.IdentSlot

open Lean Parser PrettyPrinter

/-- The identifier of a fixed name, read by `reader` alone. -/
def fixedNameBody : Parser where
  fn := fun _ s => s.mkError "a fixed name"
  info := { firstTokens := .tokens ["ident"] }

/-- A fixed name's identifier prints as an identifier does. -/
@[combinator_formatter fixedNameBody] def fixedNameBody.formatter : Formatter :=
  Formatter.identNoAntiquot.formatter

/-- A fixed name's identifier parenthesizes as an identifier does. -/
@[combinator_parenthesizer fixedNameBody] def fixedNameBody.parenthesizer : Parenthesizer :=
  Parenthesizer.identNoAntiquot.parenthesizer

/-- The nodes `reader` builds, a category of their own that no parser reads, so that their kinds
are declared, for their elaborators and formatters. -/
declare_syntax_cat arta_ident_slot

/-- The node of a fixed name (`ArtaReader.Standing`), which `reader` builds: the identifier, at an
identifier's precedence. -/
syntax (name := fixedName) fixedNameBody : arta_ident_slot

/-- A word of a word label, an atom, read by `reader` alone. -/
def labelWordAtom : Parser where
  fn := fun _ s => s.mkError "a word of a label"
  info := { firstTokens := .tokens ["ident"] }

/-- A word of a label prints as its atom does. -/
@[combinator_formatter labelWordAtom] def labelWordAtom.formatter : Formatter :=
  Formatter.visitAtom Name.anonymous

/-- A word of a label parenthesizes as an atom does. -/
@[combinator_parenthesizer labelWordAtom] def labelWordAtom.parenthesizer : Parenthesizer :=
  Parenthesizer.visitToken

/-- The node of a word label (`Numbering.addWordLabel`), which `reader` builds: its words. -/
syntax (name := wordLabel) labelWordAtom+ : arta_ident_slot

/-- The node kind of a fixed name, which `Arta.Standing.elabFixedName` elaborates. -/
def fixedNameKind : SyntaxNodeKind := `Arta.IdentSlot.fixedName

/-- The node kind of a word label, which `Arta.Labels` elaborates. -/
def wordLabelKind : SyntaxNodeKind := `Arta.IdentSlot.wordLabel

/-- The precedence at which a word formula stands, `∀`'s (`leadPrec`). -/
def wordFormulaPrec : Nat := leadPrec

/-- The node kind of `the list a, …, b`, which `Arta.Ellipsis` declares. -/
def listFormKind : SyntaxNodeKind := `Arta.Ellipsis.family

/-- Read a word formula at `s.pos`, as a term: `none` unless the token there begins a form of
`arta_word_formula` and a term binding no tighter than `∀` may stand here. A list then reads as
a name does, so that a phrase may say something of it: its last item has ended before the phrase
(`StopSlot.listItem`), and what follows it can be no argument of the last item. -/
def wordFormulaFn? (c : ParserContext) (s : ParserState) : Option ParserState :=
  if c.prec > wordFormulaPrec then none else
  match getCategory (parserExtension.getState c.env).categories `arta_word_formula with
  | none => none
  | some category =>
    let (s', forms) := indexed category.tables.leadingTable c s category.behavior
    if s'.hasError || forms.isEmpty then none else
    let s := (withoutForbidden (categoryParser `arta_word_formula 0)).fn c s'
    some <| if s.hasError then s
      else setLhsPrecFn (if s.stxStack.back.isOfKind listFormKind then maxPrec else wordFormulaPrec) c s

/-- Read a fixed name in force at `s.pos`: the identifier, as a node of its own at an identifier's
precedence; `none` if the identifier there is no fixed name. -/
def fixedNameFn? (c : ParserContext) (s : ParserState) : Option ParserState :=
  let table := Standing.fixedIn c.env
  if table.isEmpty then none else
  let iniSz := s.stackSize
  let s := identFn c s
  if s.hasError then none else
  match s.stxStack.back with
  | .ident _ _ name _ =>
    if table.contains name then some (setLhsPrecFn maxPrec c (s.mkNode fixedNameKind iniSz))
    else none
  | _ => none

/-- The word at `pos`, read as a label's word is (letters, digits, `_`, `'`, `-`), and the position
after it and the whitespace after it. -/
def labelWordAt (c : ParserContext) (s : ParserState) (pos : String.Pos.Raw) :
    Option (String × String.Pos.Raw × ParserState) :=
  let r := (rawFn (takeWhile1Fn (fun ch => isIdFirst ch || isIdRest ch || ch == '-') "a word")
    (trailingWs := true)) c (s.setPos pos)
  if r.hasError then none else
  match r.stxStack.back with
  | .atom _ word => some (word, r.pos, r)
  | _ => none

/-- Read a declared word label Lean cannot read as a term at `s.pos` (`Numbering.addWordLabel`):
the longest whose words are written there, as a node of its words; `none` if none is. -/
def wordLabelFn? (c : ParserContext) (s : ParserState) : Option ParserState :=
  if !Numbering.wordLabelsDeclared c.env then none else
  let iniSz := s.stackSize
  match labelWordAt c s s.pos with
  | none => none
  | some (first, _, _) =>
    let candidates := Numbering.wordLabelsBeginning c.env first
    if candidates.isEmpty then none else
    -- Each candidate read word by word from the start; the longest read whole wins.
    let read (words : List String) : Option ParserState :=
      let rec go (ws : List String) (st : ParserState) : Option ParserState :=
        match ws with
        | [] => some st
        | w :: rest => match labelWordAt c st st.pos with
          | some (word, _, st') => if word == w then go rest st' else none
          | none => none
      go words s
    let best := candidates.foldl (init := (none : Option ParserState)) fun best words =>
      match read words, best with
      | some r, some b => if r.pos > b.pos then some r else some b
      | some r, none => some r
      | none, b => b
    best.map fun r =>
      setLhsPrecFn maxPrec c ((r.mkNode nullKind iniSz).mkNode wordLabelKind iniSz)

/-- The identifier slot's reader (see the module's description): a word formula, a fixed name, or
a word label, by the first client whose table knows the identifier at `s.pos`; otherwise a
failure that has read nothing, leaving the identifier to Lean. -/
def readerFn : ParserFn := fun c s =>
  match wordFormulaFn? c s with
  | some r =>
    -- A word formula read, or one that failed past the identifier: as the longest match made it.
    if !r.hasError || r.pos > s.pos then r else
    (fixedNameFn? c s <|> wordLabelFn? c s).getD (s.mkError "an ArtaReader reading of a name")
  | none => (fixedNameFn? c s <|> wordLabelFn? c s).getD (s.mkError "an ArtaReader reading of a name")

/-- The identifier slot's reader (`readerFn`), filed under `ident`. -/
def reader : Parser where
  fn := readerFn
  info := { firstTokens := .tokens ["ident"] }

/-- The word formulas led by a token, `for all …` and `if p, then q`, filed under those tokens. -/
def tokenReaderFn : ParserFn := fun c s =>
  (wordFormulaFn? c s).getD (s.mkError "a word formula")

/-- The word formulas led by `for` and `if` (`tokenReaderFn`). -/
def tokenReader : Parser where
  fn := tokenReaderFn
  info := { firstTokens := .tokens ["for", "if"] }

open Syntax.MonadTraverser in
/-- What the reader read prints as its node does. -/
@[combinator_formatter reader] def reader.formatter : Formatter := do
  Formatter.formatterForKind (← getCur).getKind

open Syntax.MonadTraverser in
/-- What the reader read parenthesizes as its node does. -/
@[combinator_parenthesizer reader] def reader.parenthesizer : Parenthesizer := do
  Parenthesizer.parenthesizerForKind (← getCur).getKind

/-- A word formula led by a token prints as its form does. -/
@[combinator_formatter tokenReader] def tokenReader.formatter : Formatter :=
  Formatter.categoryParser.formatter `arta_word_formula

/-- A word formula led by a token parenthesizes as its form does. -/
@[combinator_parenthesizer tokenReader] def tokenReader.parenthesizer : Parenthesizer :=
  Parenthesizer.categoryParser.parenthesizer `arta_word_formula 0

attribute [term_parser high] reader
attribute [term_parser] tokenReader

end Arta.IdentSlot
