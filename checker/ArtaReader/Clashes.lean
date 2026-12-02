import ArtaReader.Sentence

/-!
# Clashes with ArtaReader's words

ArtaReader reads a sentence's words as text and leaves its formulas to Lean's term grammar, which
ends a formula where it cannot continue: at a closing bracket, at a comma it cannot read, at a
keyword, or, in a slot with a stop phrase such as the `D` of `Choose x ∈ D such that p`, before
the phrase (`Arta.StopSlot`).
Two things a book's environment could add would break that, and Lean cannot remove a notation
once it is imported:

- a term notation that continues a term with a word that some sentence form places right after a
  formula, as an infix `such` would read `V such that p` as one term (a word that only ever
  follows another word, as `is` in "there is", is no clash, so that a book may write a phrase
  `T is injective`);
- a tactic that begins with a sentence's first word, or with any identifier, which Lean's
  tactic parser would weigh against the sentence.

So ArtaReader looks for both wherever its sentences are read (`clashLinter`), in the environment
each was read in, with the scoped syntax of an `open … in` around it, and reports each as an
error naming the declaration. The words, and which of them follow a formula, are read from the
sentence forms' own declarations (`sentenceWords`, `followingWords`), so that a new form's words
are covered with it. Lean and Mathlib have neither.
-/

namespace Arta

open Lean Parser Elab Command

/-- The description a `syntax … := …` declaration `n` names, which a form that uses it by name
reads; none if `n` is a parser written in Lean, or a parser alias as `ident`. -/
def namedDescr? (env : Environment) (n : Name) : Option ParserDescr :=
  match env.find? n with
  | some info =>
    if info.type.isConstOf ``ParserDescr || info.type.isConstOf ``TrailingParserDescr then
      (unsafe env.evalConst ParserDescr {} n : Except String ParserDescr).toOption
    else none
  | none => none

/-- The words of a parser description, following the syntax it names. -/
partial def descrWords (env : Environment) : ParserDescr → StateM NameSet (List String)
  | .const n | .parser n => do
    if (← get).contains n then return []
    modify (·.insert n)
    match namedDescr? env n with
    | some descr => descrWords env descr
    | none => return []
  | .unary _ p => descrWords env p
  | .binary _ p q => return (← descrWords env p) ++ (← descrWords env q)
  | .node _ _ p | .trailingNode _ _ _ p | .nodeWithAntiquot _ _ p => descrWords env p
  | .sepBy p _ q _ | .sepBy1 p _ q _ => return (← descrWords env p) ++ (← descrWords env q)
  | .nonReservedSymbol w _ => return [w]
  | .symbol w => return [w.trimAscii.toString]
  | .unicodeSymbol a b _ => return [a.trimAscii.toString, b.trimAscii.toString]
  | .cat .. => return []

/-- The sentence forms of `env`: the `arta_sentence` category. -/
def sentenceCategory? (env : Environment) : Option ParserCategory :=
  (parserExtension.getState env).categories.find? `arta_sentence

/-- The categories of a sentence's parts, read by the general sentence (`Arta.generalSentence`):
its leads, its reasons, its moves, and what reasons cite. Their words are a sentence's words too. -/
def sentencePartCategories : List Name := [`arta_lead, `arta_reason, `arta_move,
  `arta_cited] ++ sentenceModeCategories

/-- The declarations of ArtaReader's sentence forms and of the general sentence's parts. -/
def sentenceDescrs (env : Environment) : List ParserDescr :=
  let categories := (parserExtension.getState env).categories
  (`arta_sentence :: sentencePartCategories).flatMap fun name =>
    match categories.find? name with
    | none => []
    | some category => category.kinds.toList.filterMap fun (kind, _) => namedDescr? env kind

/-- The categories whose forms place words after formulas: ArtaReader's sentences, and the words in
formulas (`ArtaReader/WordFormulas.lean`), whose forms are read inside a formula, so that a notation
continuing a term with one of their words would read it too. -/
def formulaFormCategories : List Name :=
  `arta_sentence :: sentencePartCategories ++ [`arta_word_formula]

/-- The kinds of the forms of `formulaFormCategories` in `env`, in order. -/
def formulaFormKinds (env : Environment) : Array Name :=
  let categories := (parserExtension.getState env).categories
  (formulaFormCategories.flatMap fun name => match categories.find? name with
    | some category => category.kinds.toList.map (·.1)
    | none => []).toArray.qsort Name.lt

/-- Whether a token is a word: letters only, as `such`, not `∈` or `:=`, nor the name Lean's first
tokens give a kind of token, as `ident` for any identifier. -/
def isWord (token : String) : Bool :=
  !token.isEmpty && token.all Char.isAlpha &&
    ![identKind, numLitKind, strLitKind, charLitKind, scientificLitKind, nameLitKind,
      fieldIdxKind].any (·.toString == token)

/-- The words of ArtaReader's sentence forms, read from their declarations. -/
def sentenceWords (env : Environment) : List String :=
  let words := (sentenceDescrs env).flatMap fun descr => Id.run ((descrWords env descr).run' {})
  (words.filter isWord).eraseDups

/-! ## Which words follow a formula

A formula slot is read by Lean's term grammar, which goes on reading wherever a notation can
continue it. A word in the sentence after the slot is therefore read as part of the formula if a
term notation continues a term with that word; a word that never comes right after a slot is never
offered to a formula, whatever notation the environment has. Which words come right after a slot
is computed from the forms' parser descriptions, as a grammar's follow sets are: for each part,
the words it can begin with, whether it can read nothing, whether it can end with a formula, and
the words that follow a formula inside it. -/

/-- What a part of a sentence form reads, as far as formulas and the words after them go. -/
structure Adjacency where
  /-- The words the part can begin with. -/
  first : List String := []
  /-- Whether the part can read nothing. -/
  nullable : Bool := false
  /-- Whether the part can end with a formula, perhaps followed by parts that read nothing. -/
  endsWithFormula : Bool := false
  /-- The words that come right after a formula inside the part. -/
  following : List String := []

namespace Adjacency

/-- `p` then `q`. -/
def seq (p q : Adjacency) : Adjacency where
  first := p.first ++ (if p.nullable then q.first else [])
  nullable := p.nullable && q.nullable
  endsWithFormula := q.endsWithFormula || (q.nullable && p.endsWithFormula)
  following := p.following ++ q.following ++ (if p.endsWithFormula then q.first else [])

/-- `p` or `q`. -/
def alt (p q : Adjacency) : Adjacency where
  first := p.first ++ q.first
  nullable := p.nullable || q.nullable
  endsWithFormula := p.endsWithFormula || q.endsWithFormula
  following := p.following ++ q.following

/-- `p` read once or more, or with `nullable`, any number of times: a formula at the end of one
reading is followed by the start of the next. -/
def repeated (p : Adjacency) (nullable : Bool) : Adjacency :=
  { p with
    nullable := nullable || p.nullable
    following := p.following ++ (if p.endsWithFormula then p.first else []) }

/-- A part that reads one of `tokens`, or with `nullable`, perhaps nothing. -/
def ofTokens (tokens : List String) (nullable : Bool) : Adjacency :=
  { first := tokens.map (·.trimAscii.toString), nullable }

/-- A part Lean describes only by its first tokens (`FirstTokens`), with `formula` if it may end
with a formula. A part whose first tokens Lean does not know is taken to read nothing or a
token, which is the reading under which most words would follow it. -/
def ofFirstTokens (tokens : FirstTokens) (formula : Bool) (unknownNullable : Bool) :
    Adjacency :=
  let part := match tokens with
    | .epsilon => ofTokens [] true
    | .tokens tks => ofTokens tks false
    | .optTokens tks => ofTokens tks true
    | .unknown => ofTokens [] unknownNullable
  { part with endsWithFormula := formula }

end Adjacency

/-- A parser that reads one `x`, to see what a combinator does with a part (`unaryBehaviour`). -/
private def probe : Parser where
  fn c s :=
    if s.pos < c.endPos && String.Pos.Raw.get c.inputString s.pos == 'x' then
      (s.pushSyntax (.atom .none "x")).setPos ⟨s.pos.byteIdx + 1⟩
    else s.mkError "x"
  info := { firstTokens := .tokens ["x"] }

/-- What a unary combinator does with the part it is given. -/
structure UnaryBehaviour where
  /-- Whether it reads the part at all, rather than only looking at it, as `notFollowedBy`. -/
  consumes : Bool
  /-- Whether it may read the part more than once, as `many`. -/
  repeats : Bool
  /-- Whether it may read nothing, as `optional`. -/
  nullable : Bool

/-- What the unary combinator `n` does with a part, found by running it on a part that reads one
`x`: on `xx`, on `x`, and on `y`. -/
def unaryBehaviour (env : Environment) (n : Name) : IO UnaryBehaviour := do
  let p := (← getUnaryAlias parserAliasesRef n) probe
  let run (input : String) : ParserState :=
    p.fn.run (mkInputContext input "<probe>") { env, options := {} } {} (mkParserState input)
  let (twice, once, other) := (run "xx", run "x", run "y")
  let read (s : ParserState) : Nat := if s.hasError then 0 else s.pos.byteIdx
  return {
    consumes := read twice > 0 || read once > 0
    repeats := read twice > 1
    nullable := !other.hasError }

/-- What a parser description reads, as `Adjacency` says (see the section's description).

A slot read by a syntax category, or by a parser written in Lean, as ArtaReader's `formula` is, is
taken to end with a formula: Lean cannot say how such a parser ends, and assuming a formula there
can only report more clashes, never fewer. Such a slot is taken to read something unless its
first tokens say otherwise. A parser alias, as `ident` or `ppSpace`, is a token or reads nothing,
as its first tokens say. A unary combinator is read by what it does with a part that reads one
token, and may repeat it. -/
partial def adjacency (env : Environment) (categories : ParserCategories) :
    ParserDescr → IO Adjacency
  | .const n => do
    let p ← getConstAlias parserAliasesRef n
    return .ofFirstTokens p.info.firstTokens (formula := false) (unknownNullable := true)
  | .parser n => do
    match namedDescr? env n with
    | some descr => adjacency env categories descr
    | none =>
      let tokens := match (unsafe env.evalConst Parser {} n : Except String Parser) with
        | .ok p => p.info.firstTokens
        | .error _ => .unknown
      return .ofFirstTokens tokens (formula := true) (unknownNullable := false)
  | .cat .. => return .ofFirstTokens .unknown (formula := true) (unknownNullable := false)
  | .unary n d => do
    let inner ← adjacency env categories d
    let behaviour ← unaryBehaviour env n
    return if !behaviour.consumes then .ofTokens [] true
      else if behaviour.repeats then inner.repeated behaviour.nullable
      else if behaviour.nullable then inner.alt (.ofTokens [] true)
      else inner
  | .binary n p q => do
    let (p, q) := (← adjacency env categories p, ← adjacency env categories q)
    return if n == `andthen then p.seq q
      else if n == `orelse then p.alt q
      else (p.seq q).alt (q.seq p)
  | .node _ _ d | .trailingNode _ _ _ d | .nodeWithAntiquot _ _ d => adjacency env categories d
  | .sepBy p _ psep _ => do
    let (p, psep) := (← adjacency env categories p, ← adjacency env categories psep)
    return (((p.seq psep).repeated (nullable := true)).seq p).alt (.ofTokens [] true)
  | .sepBy1 p _ psep _ => do
    let (p, psep) := (← adjacency env categories p, ← adjacency env categories psep)
    return ((p.seq psep).repeated (nullable := true)).seq p
  | .symbol w | .nonReservedSymbol w _ => return .ofTokens [w] false
  | .unicodeSymbol a b _ => return .ofTokens [a, b] false

/-- The words `followingWords` last found, with the sentence forms it found them for. -/
initialize followingWordsFound : IO.Ref (Option (Array Name × List String)) ← IO.mkRef none

/-- The words that some sentence form of `env`, or some form of the words in formulas, places
right after a formula, read from the forms' declarations (`adjacency`). A word after a sentence's
last formula is not among them: the sentence's layout ends the formula there (`ArtaReader.Layout`).
The words of the same forms are found once. -/
def followingWords (env : Environment) : IO (List String) := do
  let forms := formulaFormKinds env
  if let some (found, words) ← followingWordsFound.get then
    if found == forms then return words
  let categories := (parserExtension.getState env).categories
  let descrs := forms.toList.filterMap (namedDescr? env)
  let words ← descrs.foldlM (init := []) fun words descr =>
    return words ++ (← adjacency env categories descr).following
  let words := (words.map (·.trimAscii.toString) |>.filter isWord).eraseDups
  followingWordsFound.set (some (forms, words))
  return words

/-- First tokens a sentence form shares with Lean's tactics without either reading the other's
text: `(`, whose tactic block never reads a label `(a)` or a number `(2.29)`; `$`, which begins
an antiquotation in every category; `if` and `let`, Lean's tactics and the lowercase sentences
that follow "To prove that p,", where only `Arta.sentence` reads. Lean's `let x := t` and
`if c then …` are never sentences, nor "let x ∈ S" and "if p, then q" tactics. -/
def sharedFirstTokens : List Name := [`«(», `«$», `if, `let]

/-- The kinds a parser builds, without the antiquotations every parser has. -/
def builtKinds (p : Parser) : List Name :=
  (p.info.collectKinds {}).toList.map (·.1) |>.filter fun k =>
    !(k.toString.endsWith "antiquot" || k.toString.startsWith "antiquot")

/-- Each clash in `env`, as a message: a term notation that continues a term with a word that a
sentence form places right after a formula (`followingWords`), a tactic that begins with a
sentence's first word, and a tactic that begins with any identifier other than Lean's `unknown`,
which only reports an unknown tactic. -/
def clashes (env : Environment) : IO (List MessageData) := do
  let categories := (parserExtension.getState env).categories
  let (some term, some tactic, some sentences) :=
      (categories.find? `term, categories.find? `tactic, sentenceCategory? env)
    | return []
  let module (kind : Name) : String :=
    ((env.getModuleIdxFor? kind).bind (env.header.moduleNames[·]?)).map (s!" ({·})") |>.getD ""
  let named (ps : List (Parser × Nat)) : List String :=
    ps.flatMap (builtKinds ·.1) |>.map fun k => s!"`{(privateToUserName? k).getD k}`{module k}"
  let mut found : List MessageData := []
  for word in ← followingWords env do
    if let some ps := term.tables.trailingTable.get? (.mkSimple word) then
      found := found ++ [m!"the notation {", ".intercalate (named ps)} continues a term with \
        `{word}`, a word that a sentence of ArtaReader's places after a formula, so that the \
        formula would read it"]
  -- A sentence's first word: a sentence form's, a lead's, or a reason's.
  let firsts := (sentences.tables.leadingTable.toList ++ ([`arta_lead, `arta_reason].flatMap
    fun name => match categories.find? name with
      | some category => category.tables.leadingTable.toList
      | none => [])).map (·.1) |>.eraseDups
  for first in firsts do
    if sharedFirstTokens.contains first then continue
    if let some ps := tactic.tables.leadingTable.get? first then
      found := found ++ [m!"the tactic {", ".intercalate (named ps)} begins with `{first}`, \
        which begins a sentence of ArtaReader's, so that Lean would weigh it against the sentence"]
  let identLed := ((tactic.tables.leadingTable.get? identKind).getD []).filter fun (p, _) =>
    !(builtKinds p).contains ``Lean.Parser.Tactic.unknown
  unless identLed.isEmpty do
    found := found ++ [m!"the tactic {", ".intercalate (named identLed)} begins with an \
      identifier, as every sentence of ArtaReader's does, so that Lean would weigh it against the \
      sentence"]
  return found

/-- Whether `stx` is a sentence of one of the forms `kinds`, or reads as one among other
readings. -/
partial def readsAsSentence (kinds : SyntaxNodeKindSet) (stx : Syntax) : Bool :=
  kinds.contains stx.getKind ||
    (stx.isOfKind choiceKind && stx.getArgs.any (readsAsSentence kinds))

/-- The `open` declaration of an `open … in` around a command, a term, or tactics, and what it
is around. -/
def openIn? (stx : Syntax) : Option (Syntax × Syntax) :=
  if stx.isOfKind ``Lean.Parser.Command.in && stx[0].isOfKind ``Lean.Parser.Command.open then
    some (stx[0][1], stx[2])
  else if stx.isOfKind ``Lean.Parser.Term.open || stx.isOfKind ``Lean.Parser.Tactic.open then
    some (stx[1], stx[3])
  else none

/-- For each sentence in `stx` of one of the forms `kinds`, the `open … in` declarations around
it, outermost first. A sentence in a syntax quotation is a pattern or a template, not part of a
proof, and is not counted. -/
partial def opensAtSentences (kinds : SyntaxNodeKindSet) (stx : Syntax)
    (opens : Array Syntax := #[]) : List (Array Syntax) :=
  if stx.isQuot then [] else
  match openIn? stx with
  | some (decl, body) => opensAtSentences kinds body (opens.push decl)
  | none =>
    let inner := stx.getArgs.toList.flatMap (opensAtSentences kinds · opens)
    if readsAsSentence kinds stx then opens :: inner else inner

/-- `env` with the scoped syntax of the namespaces `decls` open activated, as Lean's parser
activates it for what follows an `open … in` (`Lean.Parser.withOpenDecl`): `open N` and
`open scoped N` activate `N`'s, which the environment after the command no longer has. -/
def withOpens (env : Environment) (currNamespace : Name) (openDecls : List OpenDecl)
    (decls : Array Syntax) : Environment := Id.run do
  let mut (env, openDecls) := (env, openDecls)
  for decl in decls do
    let (ids, simple) :=
      if decl.isOfKind ``Lean.Parser.Command.openSimple then (decl[0].getArgs, true)
      else if decl.isOfKind ``Lean.Parser.Command.openScoped then (decl[1].getArgs, false)
      else (#[], false)
    for id in ids do
      for ns in ResolveName.resolveNamespace env currNamespace openDecls id.getId do
        env := parserExtension.activateScoped env ns
        if simple then openDecls := .simple ns [] :: openDecls
  return env

/-- The clashes reported in each file, so that each is reported once. -/
initialize clashesReported : IO.Ref (Std.HashSet (String × String)) ← IO.mkRef {}

/-- Report each clash of the environment once in each file, at the first command with a sentence
of ArtaReader's after the clash appeared, in the environment the sentence was read in. -/
def clashLinter : Linter where
  run stx := do
    let some sentences := sentenceCategory? (← getEnv) | return
    let contexts := (opensAtSentences sentences.kinds stx).eraseDups
    if contexts.isEmpty then return
    let file ← getFileName
    let scope ← getScope
    for opens in contexts do
      for message in ← clashes (withOpens (← getEnv) scope.currNamespace scope.openDecls opens) do
        let key := (file, ← message.toString)
        unless (← clashesReported.get).contains key do
          clashesReported.modify (·.insert key)
          logErrorAt stx message
  name := `arta.clashes

initialize addLinter clashLinter

end Arta
