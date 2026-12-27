import ArtaReader.Theorems
import ArtaReader.Labels
import ArtaReader.AsWritten

/-!
# Labelled lists (G4)

A labelled list states several conditions, each with the source's own label
(the specification §4 G4, §5(b)):

    Then U is a subspace of V iff (a) 0 ∈ U, (b) for all u, w ∈ U, u + w ∈ U, and (c) ….
    Then the following are equivalent: (a) T is diagonalizable; (b) …; (c) ….

One production, wherever a statement or a claim has several conditions:

- **as a statement's conclusion** (`labelledConclusion`): the list alone, the conjunction of its
  items, in order (also after `the following hold:`); after `the following are equivalent:`,
  `Arta.Equivalent [p, q, …]`; after `P iff`, `P ↔ p ∧ q ∧ …`. The labels are recorded as
  metadata of the declaration (`Numbering.LabelledStatement`), so that the proof and later
  citations resolve them (`Arta.Labels`): the kind of a label is its declaration's.
- **as a definition's or a structure's list** (`labelledList`, brief B6's, lifted here unchanged):
  inductive clauses and structure axioms, `(base) …; (step) …`, whose items name what does not
  exist yet when the command is parsed, so they are read as written and parsed by their user.

The two differ only in how an item is read: a statement's item is a formula, read up to the next
separator that a label follows; a definition's is raw text up to `;`. Their labels are the same
words (`Arta.labelWord`).
-/

namespace Arta.LabelledLists

open Lean Parser PrettyPrinter
open AsWritten

/-! ## A definition's labelled list (brief B6's)

A list of labelled items, `(base) …; (step) …`, as inductive definitions and structures write
their clauses and axioms (`ArtaReader.Definitions`, `ArtaReader.Structures`). Each item's text is read
raw up to `;` and parsed by its user. -/

/-- The text of a labelled item, up to `;` or the end of its sentence (`labelledList`). -/
def itemText : Parser :=
  textUntil [{ text := ";", spaced := false }] true "a labelled item"

/-- An item prints as its atom does. -/
@[combinator_formatter itemText] def itemText.formatter : Formatter :=
  Formatter.visitAtom Name.anonymous
/-- An item parenthesizes as an atom does. -/
@[combinator_parenthesizer itemText] def itemText.parenthesizer : Parenthesizer :=
  Parenthesizer.visitToken

attribute [run_parser_attribute_hooks] itemText

/-- An item's label, `(base)`, `(closed under addition)`: its words, joined by `_`, name what the
item becomes (resolution 7). -/
syntax itemLabel := "(" Arta.labelWord+ ")"

/-- A labelled item: its label, then its text up to `;` or the end of its sentence, read as
written (`itemText`) and parsed by its user. -/
syntax labelledItem := itemLabel itemText

/-- What separates the items of a labelled list: `;`, or `; and`. -/
syntax labelledSep := ";" (&"and")?

/-- A labelled list: labelled items separated by `;`. -/
syntax labelledList := sepBy1(labelledItem, "; ", labelledSep)

/-- The name a label gives, its words joined by `_`. -/
def itemLabelName (label : Syntax) : Name :=
  Numbering.labelName (itemLabelWords label)

/-- The `(label, itemText)` pair of a `labelledItem` node (`(base) ...`). -/
def labelledItemParts? (item : Syntax) : Option (Syntax × Syntax) :=
  if item.isOfKind ``labelledItem && item.getNumArgs ≥ 2 then some (item[0], item[1]) else none

/-- The labelled items of a `labelledList`, each paired with its optional trailing separator. -/
def labelledItemsWithSep (list : Syntax) : Array (Syntax × Option Syntax) := Id.run do
  if list.getNumArgs == 0 then return #[]
  let args := list[0].getArgs
  let mut out : Array (Syntax × Option Syntax) := #[]
  let mut idx := 0
  while idx < args.size do
    let sep? := if idx + 1 < args.size then some args[idx + 1]! else none
    out := out.push (args[idx]!, sep?)
    idx := idx + 2
  return out

/-- The labelled items of a labelled list. -/
def labelledItems (list : Syntax) : Array Syntax :=
  (labelledItemsWithSep list).map (·.1)

/-! ## A statement's labelled list -/

/-- The end of the label `(words)` written at `pos`, after whitespace, if one is. -/
def labelEnd? (input : String) (pos bound : String.Pos.Raw) : Option String.Pos.Raw := Id.run do
  let get (p : String.Pos.Raw) : Char := String.Pos.Raw.get input p
  let next (p : String.Pos.Raw) : String.Pos.Raw := String.Pos.Raw.next input p
  let mut p := pos
  while p < bound && (get p).isWhitespace do p := next p
  unless p < bound && get p == '(' do return none
  p := next p
  let mut words := 0
  let mut fuel := 200
  while fuel > 0 && p < bound do
    fuel := fuel - 1
    while p < bound && get p == ' ' do p := next p
    unless p < bound do return none
    if get p == ')' then break
    unless isLabelChar (get p) do return none
    while p < bound && isLabelChar (get p) do p := next p
    words := words + 1
  if words == 0 || !(p < bound) || get p != ')' then return none
  return some (next p)

/-- Whether the word `word` is written at `pos`, standing alone. -/
def wordAt (input : String) (pos bound : String.Pos.Raw) (word : String) : Bool :=
  stopsAt input pos bound { text := word }

/-- The places a statement item's text may end, from `start` to `bound`, outside brackets: each
`;` or `,` that a label follows, perhaps after `and`, in order. -/
partial def itemStops (input : String) (start bound : String.Pos.Raw) : Array String.Pos.Raw :=
  go start 0 #[]
where
  /-- From `pos`, at bracket depth `depth`, the stops found so far `found`. -/
  go (pos : String.Pos.Raw) (depth : Nat) (found : Array String.Pos.Raw) : Array String.Pos.Raw :=
    if pos ≥ bound then found else
    let c := String.Pos.Raw.get input pos
    let next := String.Pos.Raw.next input pos
    let found := if depth == 0 && (c == ';' || c == ',') then
        -- The separator, then `and` if written, then a label.
        let afterAnd := Id.run do
          let mut p := next
          while p < bound && (String.Pos.Raw.get input p).isWhitespace do
            p := String.Pos.Raw.next input p
          if wordAt input p bound "and" then return ⟨p.byteIdx + 3⟩ else return next
        if (labelEnd? input afterAnd bound).isSome || (labelEnd? input next bound).isSome then
          found.push pos else found
      else found
    let depth := if opening.contains c then depth + 1
      else if closing.contains c then depth - 1 else depth
    go next depth found

/-- The places the left side of `P iff (a) …` may end: each `iff` outside brackets that a label
follows. -/
partial def iffStops (input : String) (start bound : String.Pos.Raw) : Array String.Pos.Raw :=
  go start 0 #[] true
where
  /-- From `pos`, at bracket depth `depth`, after whitespace if `spaced`. -/
  go (pos : String.Pos.Raw) (depth : Nat) (found : Array String.Pos.Raw) (spaced : Bool) :
      Array String.Pos.Raw :=
    if pos ≥ bound then found else
    let c := String.Pos.Raw.get input pos
    let found := if depth == 0 && spaced && wordAt input pos bound "iff" &&
        (labelEnd? input ⟨pos.byteIdx + 3⟩ bound).isSome then found.push pos else found
    let depth := if opening.contains c then depth + 1
      else if closing.contains c then depth - 1 else depth
    go (String.Pos.Raw.next input pos) depth found c.isWhitespace

/-- `p` read within its statement sentence, ending at one of the places `stops` finds or at the
sentence's end: the first at which `p` reads all the code before it. Resets the parser cache at
every changed `setEndPos` bound and consumes trailing whitespace/comments after the item. -/
def endingAtFn (stops : String → String.Pos.Raw → String.Pos.Raw → Array String.Pos.Raw)
    (toEnd : Bool) (p : ParserFn) : ParserFn := fun c s =>
  let start := s.pos
  let boundRes : Except String String.Pos.Raw :=
    if c.quotDepth > 0 then .ok c.endPos else Preamble.sentenceBoundChecked c s start
  match boundRes with
  | .error msg => s.mkUnexpectedErrorAt msg start
  | .ok bound =>
    let candidates := stops c.inputString start bound
    let candidates := if toEnd then candidates.push bound else candidates
    let attempt (stop : String.Pos.Raw) : Option ParserState :=
      if h : stop ≤ c.inputString.rawEndPos then
        let r := withResetCacheFn p (c.setEndPos stop h) s
        let codeEnd := (Layout.lastTokenEndChecked c s start stop).toOption.join.getD
          (trimmedEnd c.inputString start stop)
        if !r.hasError && r.pos ≥ codeEnd then
          let resumed := whitespace c r
          let trailing := c.substring (startPos := r.pos) (stopPos := resumed.pos)
          some (if r.stxStack.size > s.stxStack.size then
              resumed.popSyntax.pushSyntax (r.stxStack.back.addTrailing trailing)
            else resumed)
        else none
      else none
    match candidates.findSome? attempt with
    | some r => r
    | none => match candidates[0]? with
      | some stop =>
        if h : stop ≤ c.inputString.rawEndPos then withResetCacheFn p (c.setEndPos stop h) s
        else s.mkError "a condition"
      | none => s.mkError "a condition"

/-- The formula of a statement's item: a term ending before the next item's separator and label,
or at the sentence's end (`itemStops`). -/
def itemFormula : Parser :=
  { fn := endingAtFn itemStops true (termParser 0).fn }

/-- The left side of `P iff (a) …`: a term ending before the `iff` a label follows. -/
def iffLeftFormula : Parser :=
  { fn := endingAtFn iffStops false (termParser 0).fn }

/-- A statement item's formula prints as a term. -/
@[combinator_formatter itemFormula] def itemFormula.formatter : Formatter :=
  Formatter.categoryParser.formatter `term
/-- A statement item's formula parenthesizes as a term. -/
@[combinator_parenthesizer itemFormula] def itemFormula.parenthesizer : Parenthesizer :=
  Parenthesizer.categoryParser.parenthesizer `term 0
/-- The left side of `iff` prints as a term. -/
@[combinator_formatter iffLeftFormula] def iffLeftFormula.formatter : Formatter :=
  Formatter.categoryParser.formatter `term
/-- The left side of `iff` parenthesizes as a term. -/
@[combinator_parenthesizer iffLeftFormula] def iffLeftFormula.parenthesizer : Parenthesizer :=
  Parenthesizer.categoryParser.parenthesizer `term 0

attribute [run_parser_attribute_hooks] itemFormula iffLeftFormula

/-- An item of a statement's list: its label and its formula, `(a) 0 ∈ U`. -/
syntax statementItem := itemLabel itemFormula

/-- What separates the items of a statement's list: `,` or `;`, perhaps with `and`. -/
syntax statementSep := (", " <|> "; ") (&"and")?

/-- A statement's labelled list: items separated by `,` or `;`, the last perhaps after `and`. -/
syntax statementList := sepBy1(statementItem, "; ", statementSep)

/-- What introduces a list of conditions, if anything: `the following are equivalent:` or `the
following hold:`. -/
syntax listHead := &"the" &"following" ((&"are" &"equivalent") <|> &"hold") ":"

/-- `P iff`, before a list: the list is the right side of an equivalence. -/
syntax iffLeft := iffLeftFormula &"iff"

/-- A conclusion that is a labelled list: `(a) p, and (b) q`, `the following hold: …`, `the
following are equivalent: …`, `P iff (a) p, and (b) q`. -/
syntax labelledBody := (atomic(iffLeft) <|> listHead)? statementList

/-- `Then <labelled list>`: a statement's conclusion that states a labelled list. Its priority is
low: a conclusion an ordinary formula also reads, as `Then (range n).card = n`, whose `(range n)`
looks like a label, is that formula. -/
syntax (name := labelledConclusion) (priority := low)
  statementBoundary((&"Then" labelledBody) <|> labelledBody) :
  arta_conclusion

/-! ## What a labelled conclusion states -/

/-- The proposition a labelled conclusion states: its items' conjunction, right-nested, in order;
their equivalence, `Arta.Equivalent [p, …]`; or the equivalence of its left side with their
conjunction. -/
@[term_elab Arta.LabelledLists.labelledBody] def elabLabelledBody : Elab.Term.TermElab := fun stx expected? => do
  let items := (itemsOf stx).map fun (_, p) => (⟨p⟩ : Term)
  let some last := items.back? | throwErrorAt stx "a list states at least one condition"
  let conjunction ← items.pop.foldrM (init := last) fun p rest => `($p ∧ $rest)
  let prop ← match siteOf stx with
    | .equivalent => `(Arta.Equivalent [$items,*])
    | .iffRight => `($(⟨(iffLeftFormula? stx[0][0]).getD stx[0][0][0]⟩) ↔ $conjunction)
    | .conjunction => pure conjunction
  Elab.Term.withMacroExpansion stx prop <| Elab.Term.elabTerm prop expected?

/-! ## Declaring the labels -/

open Elab Command in
/-- Record a heading's labelled conclusion independently of how the heading declares its
theorem, so cited headings and proved headings give their items the same labels. -/
def recordLabels (h : Theorems.Heading) (parameters : Nat) (body : Syntax) : CommandElabM Unit := do
  let items := itemsOf body
  let labels := items.map fun (label, _) => itemLabelWords label
  for ((label, _), i) in items.zipIdx do
    if (labels.extract 0 i).contains (itemLabelWords label) then
      throwErrorAt label m!"{Numbering.labelSpelling (itemLabelWords label)} labels two items; \
        each item's label is its own"
  let site := siteOf body
  if site == .equivalent && items.size < 2 then
    throwErrorAt body "the following are equivalent: a list of at least two conditions"
  let decl := DeclarationNames.qualify (← getCurrNamespace) h.name.getId
  let (proofStart, proofStop) := match h.proof? with
    | some proof =>
      ((proof.getPos?.map (·.byteIdx)).getD 0, (proof.getTailPos?.map (·.byteIdx)).getD 0)
    | none => (0, 0)
  Numbering.addLabelledStatement
    { decl, labels, site, parameters, proofStart, proofStop }
  for ws in labels do Numbering.addWordLabel ws

open Elab Command in
/-- Record a statement's labelled conclusion, then declare the statement. -/
@[conclusion_hook Arta.LabelledLists.labelledBody] def declareLabelled : Theorems.ConclusionHook := fun s => do
  recordLabels s.heading s.parameters.size (Preamble.conclusionBody s.heading.body[1])
  Theorems.declareStatement s

end Arta.LabelledLists
