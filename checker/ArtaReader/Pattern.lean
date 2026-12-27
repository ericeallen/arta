import Lean

/-!
# Patterns

A definition's left side, and the `written` pattern of a structure's field, write the defined
thing the way the text will write it later: `U ℓ`, `E(a, T)`,
`u + v`, `T is injective`. The pattern reader reads such a pattern as Lean's tokenizer reads it,
with its holes, the variables it binds, and says which of four shapes it has:

- an **application**, a name applied to holes, as `U ℓ`: a plain definition;
- **notation Lean already owns**, as `u + v`, `-v`, `a • v`, `x ≤ y` or `0`: an instance of the
  class whose operation the notation is, read from what the notation expands to;
- **new delimited notation**, as `E(a, T)`, `ℳ(T, v)`, `d(x, y)` or `⟨u, v⟩`: notation at
  maximal precedence, opened by a symbol written against its bracket, or by a bracket;
- a **phrase**, its subject hole first and then words and holes, as `T is injective` or
  `v is a basis of V over 𝐅` (`ArtaReader.Phrases`).

Nothing here depends on the words or symbols of any one subject: the shape is read from the
tokens and, for notation Lean owns, from Lean's own expansion of it.
-/

namespace Arta.Pattern

open Lean Parser Elab

/-- All arguments of a constant, including implicit standing variables, with whether each is
explicit. A phrase's written argument names must constrain these arguments, not become words
that Lean silently ignores when it infers the application. -/
def constantArguments (constant : Name) : MetaM (Array (Name × Bool)) := do
  let info ← getConstInfo constant
  Meta.forallTelescopeReducing info.type fun xs _ =>
    xs.mapM fun x => do
      let decl ← x.fvarId!.getDecl
      return (decl.userName, decl.binderInfo.isExplicit)

/-- A token of a pattern, as Lean's tokenizer reads it. -/
structure Token where
  /-- The token's text, as written. -/
  text : String
  /-- Whether Lean reads it as an identifier, rather than a symbol, keyword or literal. -/
  isIdent : Bool
  /-- Whether whitespace comes before it in the pattern. -/
  spaced : Bool
  deriving Inhabited, BEq, Repr

/-- A token of a pattern with its UTF-8 byte range `[start, stop)` inside the tokenized text. -/
structure SpannedToken where
  token : Token
  start : Nat
  stop : Nat
  deriving Inhabited, BEq, Repr

/-- The tokens of `text`, as Lean's tokenizer reads them in `env`, with their UTF-8 byte ranges
`[start, stop)` inside `text`. -/
def tokensWithSpans (env : Environment) (text : String) : Except String (Array SpannedToken) := Id.run do
  let ictx := mkInputContext text "<pattern>"
  let pmctx : ParserModuleContext := { env, options := {} }
  let table := getTokenTable env
  let mut s := whitespace.run ictx pmctx table (mkParserState text)
  let mut found : Array SpannedToken := #[]
  let mut previousEnd := s.pos
  while s.pos < text.rawEndPos do
    let start := s.pos
    s := (tokenFn []).run ictx pmctx table s
    if let some error := s.errorMsg then
      let c := String.Pos.Raw.get text start
      if c.isAlphanum || c.isWhitespace || isLetterLike c then
        return .error s!"cannot read the pattern {text} at position {start.byteIdx}: {error}"
      let next := String.Pos.Raw.next text start
      found := found.push
        { token := { text := c.toString, isIdent := false, spaced := start != previousEnd || found.isEmpty }
          start := start.byteIdx
          stop := next.byteIdx }
      previousEnd := next
      s := whitespace.run ictx pmctx table ((mkParserState text).setPos next)
      continue
    let stx := s.stxStack.back
    let tokenText := match stx with
      | .ident _ raw _ _ => raw.toString
      | _ => (stx.getTailPos?.map fun stop => String.Pos.Raw.extract text start stop).getD
          (stx.reprint.getD "").trimAscii.toString
    let stopPos := (stx.getTailPos?).getD ⟨start.byteIdx + tokenText.utf8ByteSize⟩
    found := found.push
      { token := { text := tokenText, isIdent := stx.isIdent, spaced := start != previousEnd || found.isEmpty }
        start := start.byteIdx
        stop := stopPos.byteIdx }
    previousEnd := (stx.getTailPos?).getD s.pos
    if s.pos == start then
      return .error s!"cannot read the pattern {text}: no token at position {start.byteIdx}"
  return .ok found

/-- The tokens of `text`, as Lean's tokenizer reads them in `env`, with its notation; an error
if Lean cannot read a token of it. A symbol character no token begins with, as the `⟫` of new
notation `⟪u, v⟫` that a structure's field introduces (`ArtaReader.Structures`), is a token of its own:
it is what the notation will declare. -/
def tokens (env : Environment) (text : String) : Except String (Array Token) :=
  (tokensWithSpans env text).map (·.map (·.token))

/-- A part of a pattern: a hole, or text the pattern fixes. -/
inductive Part where
  /-- A hole, one of the variables the pattern binds. -/
  | hole (name : Name)
  /-- A word or symbol the pattern fixes, with whether whitespace comes before it. -/
  | fixed (text : String) (isWord : Bool) (spaced : Bool)
  deriving Inhabited, BEq, Repr

/-- Whether a word may have the letter `c`: an ASCII letter, or one of those that Lean's names have beyond them, as
the σ of `σ-finite`. -/
def isLetter (c : Char) : Bool := c.isAlpha || isLetterLike c

/-- Whether a fixed text is a word: letters, perhaps joined by hyphens, as `injective` or
`finite-dimensional`. -/
def isWordText (text : String) : Bool :=
  !text.isEmpty && isLetter text.front && isLetter text.back && text.all fun c => isLetter c || c == '-'

/-- A positioned part of a pattern, carrying its UTF-8 byte span `[start, stop)` inside the
tokenized text. -/
structure SpannedPart where
  part : Part
  start : Nat
  stop : Nat
  isIdent : Bool := false
  deriving Inhabited, BEq, Repr

/-- Positioned parts of a pattern's spanned tokens, the identifiers in `holes` its holes. Words
joined by a hyphen with no space around it, as `finite-dimensional`, are one word. -/
def partsWithSpans (holes : List Name) (tokens : Array SpannedToken) : Array SpannedPart := Id.run do
  let mut out : Array SpannedPart := #[]
  for st in tokens do
    let token := st.token
    if token.isIdent && holes.contains token.text.toName then
      out := out.push { part := .hole token.text.toName, start := st.start, stop := st.stop, isIdent := true }
      continue
    -- A hyphen against a word before it, or a word against such a hyphen, continues the word.
    match out.back?, token.spaced with
    | some prev, false =>
      if let .fixed before _ spaced := prev.part then
        let joined := before ++ token.text
        if (isLetter before.back && token.text == "-") ||
            (before.back == '-' && isWordText token.text) then
          out := out.pop.push {
            part := .fixed joined (isWordText joined) spaced
            start := prev.start
            stop := st.stop
            isIdent := false
          }
          continue
    | _, _ => pure ()
    out := out.push {
      part := .fixed token.text (isWordText token.text) token.spaced
      start := st.start
      stop := st.stop
      isIdent := token.isIdent
    }
  return out

/-- The parts of a pattern's tokens, the identifiers in `holes` its holes. Words joined by a hyphen
with no space around it, as `finite-dimensional`, which Lean reads as three tokens, are one
word. -/
def parts (holes : List Name) (tokens : Array Token) : Array Part :=
  (partsWithSpans holes (tokens.map fun t => { token := t, start := 0, stop := 0 })).map (·.part)

/-- A part after a phrase's subject: a word, or a hole. -/
inductive PhrasePart where
  /-- A word, as `is` or `finite-dimensional`. -/
  | word (text : String)
  /-- A hole, which the text fills with a term. -/
  | hole (name : Name)
  deriving Inhabited, BEq, Repr, Hashable

/-- The holes after a phrase's subject, in written order. -/
def phraseHoles (parts : Array PhrasePart) : Array Name :=
  parts.filterMap fun | .hole name => some name | .word _ => none

/-- Check the final registration independently of hole classification: a fixed word must
never silently stand for an argument that Lean will infer from another written value. -/
def checkFixedArguments (constant : Name) (parts : Array PhrasePart) : MetaM Unit := do
  let arguments ← constantArguments constant
  for part in parts do
    if let .word word := part then
      for (argument, _) in arguments do
        if word == argument.eraseMacroScopes.toString then
          throwError "fixed word `{word}` names argument `{argument}` of {constant}; bind it as a hole"

/-- English function words: the articles, determiners, copulas, prepositions and conjunctions
that a phrase's other words are built around, as in `v is a basis of V over 𝐅`, with those
ArtaReader's readers read as words of their own: the article of `x is a N` (`Definitions.nounOf?`),
the determiners and `be` of noun phrase bindings (`NounBinders`), and the words of the stop
phrases (`Arta.StopSlot`). -/
def functionWords : List String :=
  ["a", "an", "the", "every", "each", "both", "is", "are", "be", "was", "has", "of", "on", "in",
    "to", "from", "by", "for", "with", "at", "as", "into", "onto", "over", "under", "between",
    "modulo", "than", "and", "or", "not", "so", "thus", "hence", "then", "that", "such", "which",
    "where", "since", "this", "it"]

/-- The articles: a hole named one of these is an argument only where no article can stand. -/
def articles : List String := ["a", "an"]

/-- Whether spanned token `i` is an article (`a`/`an`) standing before a non-function word,
matching `checkArgumentWords`. -/
def isArticleAt (tokens : Array SpannedToken) (i : Nat) : Bool :=
  match tokens[i]? with
  | some st =>
    articles.contains st.token.text && i > 0 &&
    match tokens[i + 1]? with
    | some next => !functionWords.contains next.token.text
    | none => false
  | none => false

/-- Positioned hole identifiers in `text` (byte spans relative to byte 0 of `text`) matching
`holes`, excluding `a`/`an` where an article stands before a non-function word. -/
def holeSpans (env : Environment) (holes : List Name) (text : String) :
    Array (Name × Nat × Nat) :=
  match tokensWithSpans env text with
  | .error _ => #[]
  | .ok toks => Id.run do
    let mut out : Array (Name × Nat × Nat) := #[]
    for i in [:toks.size] do
      let st := toks[i]!
      if st.token.isIdent && holes.contains st.token.text.toName && !isArticleAt toks i then
        out := out.push (st.token.text.toName, st.start, st.stop)
    return out

/-- Refuse a hole named like an English function word (`functionWords`) in `text`, a phrase or
noun phrase as the message names it, with the subject `subject?` and the words and holes `parts`.
Its author wrote the word, but an identifier naming one of the constant's arguments is a hole:
with an argument `a`, `n is a fixed value` would read `3 is a fixed value` as `3 = a`, for whatever
`a` the text has in scope. A hole named `a` or `an` is the argument where no article can stand: as
the subject, at the end, or before another function word, as in `f is integrable from a to b` and
`a is congruent to b modulo n`. -/
def checkArgumentWords (constant : Name) (text : String) (subject? : Option Name)
    (parts : Array PhrasePart) : MetaM Unit := do
  let wordOf (name : Name) : String := match name.eraseMacroScopes with
    | .str .anonymous s => s
    | other => other.toString
  let refuse (name : Name) (role : String) : MetaM Unit :=
    throwError "the {text} reads its {role} `{wordOf name}` as the argument `{name}` of \
      {constant}: rename the argument `{name}` of {constant}, so that the {role} reads as written"
  if let some subject := subject? then
    let word := wordOf subject
    if functionWords.contains word && !articles.contains word then refuse subject "word"
  for i in [:parts.size] do
    let .hole name := parts[i]! | continue
    let word := wordOf name
    unless functionWords.contains word do continue
    unless articles.contains word do refuse name "word"
    match parts[i + 1]? with
    | none => pure ()
    | some (.word next) => unless functionWords.contains next do refuse name "article"
    | some (.hole _) => refuse name "article"

/-- Argument names carried without source tokens by a phrase or noun phrase's constant node. -/
def argumentNode (constant : Name) (names : Array Name) : Syntax :=
  .node .none constant (names.map fun name => .node .none name #[])

/-- Bind every written hole by name, including holes for implicit arguments. Missing metadata
refuses instead of reverting to positional application, which could ignore a written ambient. -/
def namedArguments (names : Array Name) (values : Array Term) : Option (Array Term) := do
  guard (names.size == values.size)
  return names.zip values |>.map fun (name, value) =>
    ⟨mkNode ``Lean.Parser.Term.namedArgument
      #[mkAtom "(", mkIdentFrom value name, mkAtom ":=", value, mkAtom ")"]⟩

/- An internal node with no surface spelling: what `lostArguments` returns. -/
run_cmd modifyEnv (addSyntaxNodeKind · `Arta.Pattern.lostArgumentNames)

/-- What stands for `ref`, a phrase or noun phrase described by `what` whose argument names were
not retained, when `namedArguments` cannot bind its holes: an error at `ref` once elaborated
(`elabLostArgumentNames`). Every reader retains the names, so only syntax built by hand gets here.
`.missing` would not do: Lean elaborates it as a `sorry` and reports nothing, since it stands for
a parse error already reported. The callers build syntax outside any monad that could throw. -/
def lostArguments (ref : Syntax) (what : String) : Syntax :=
  .node .none `Arta.Pattern.lostArgumentNames #[ref, Syntax.mkStrLit what]

/-- A phrase or noun phrase whose argument names were lost (`lostArguments`) is an error. -/
@[term_elab lostArgumentNames] def elabLostArgumentNames : Term.TermElab := fun stx _ =>
  throwErrorAt stx[0] m!"internal error: {(stx[1].isStrLit?).getD "a phrase"} has lost the \
    names of its arguments, which its reader retains, so it cannot be applied by argument name"

/-- What a pattern declares (see the module's description). -/
inductive Shape where
  /-- A name applied to holes, as `U ℓ`. -/
  | application (head : Name) (arguments : Array Name)
  /-- Notation Lean already reads: the operation `operation` of the class `owner`. -/
  | owned (owner : Name) (operation : Name)
  /-- New notation with delimiters, its parts in order. -/
  | delimited (parts : Array Part)
  /-- A phrase: its subject hole, then words and holes. -/
  | phrase (subject : Name) (parts : Array PhrasePart)
  deriving Inhabited, BEq, Repr

/-- The pattern's parts read as a phrase: its subject hole, then at least one word, and then only
words and holes. -/
def phrase? (parts : Array Part) : Option Shape := do
  let .hole subject := (← parts[0]?) | none
  let rest ← parts.toList.drop 1 |>.mapM fun
    | .hole name => some (PhrasePart.hole name)
    | .fixed text true _ => some (.word text)
    | .fixed _ false _ => none
  let .word _ := (← rest.head?) | none
  return .phrase subject rest.toArray

/-- The pattern's parts read as an application: a name, then holes, each after a space. -/
def application? (tokens : Array Token) (parts : Array Part) : Option Shape := do
  let .fixed head _ _ := (← parts[0]?) | none
  unless (← tokens[0]?).isIdent do none
  let arguments ← parts.toList.drop 1 |>.mapM fun
    | .hole name => some name
    | .fixed .. => none
  return .application head.toName arguments.toArray

/-- The brackets that delimit notation: Lean's own pairs, as `(` and `)` or `⟨` and `⟩`. -/
def brackets : List (String × String) :=
  [("(", ")"), ("[", "]"), ("{", "}"), ("⟨", "⟩"), ("⟪", "⟫"), ("‖", "‖"), ("|", "|")]

/-- The pattern's parts read as new delimited notation: a symbol written against an opening
bracket, as `E(`, or an opening bracket, and the matching closing bracket at the end. -/
def delimited? (parts : Array Part) : Option Shape := do
  let .fixed last _ _ := (← parts.back?) | none
  let opens (text : String) : Bool := brackets.any fun (o, c) => text == o && last == c
  match (parts[0]? : Option Part), (parts[1]? : Option Part) with
  | some (.fixed first _ _), some (.fixed second _ false) =>
    if opens first || opens second then some (.delimited parts) else none
  | some (.fixed first _ _), _ => if opens first then some (.delimited parts) else none
  | _, _ => none

/-- The class and operation a term's notation stands for, if Lean already owns the notation: the
first constant in its expansion that is the operation of a class, as `HAdd.hAdd` of `HAdd` for
`u + v`, or `OfNat` for a numeral. An application, an identifier or a bracket Lean reads itself,
as `⟨u, v⟩`, expands to no class's operation. -/
partial def owner? (stx : Syntax) : TermElabM (Option (Name × Name)) := do
  if stx.isOfKind numLitKind then return some (``OfNat, ``OfNat.ofNat)
  let expanded ← liftMacroM <| expandMacros stx
  if expanded == stx && !(← isNotation stx) then return none
  let env ← getEnv
  let operation? := identifiers expanded |>.findSome? fun name =>
    match env.getProjectionFnInfo? name with
    | some info => if info.fromClass then some name else none
    | none => none
  return operation?.map fun operation => (operation.getPrefix, operation)
where
  /-- Whether `stx` is notation, not an application, identifier or literal. -/
  isNotation (stx : Syntax) : TermElabM Bool :=
    return !(stx.isIdent || stx.isOfKind ``Lean.Parser.Term.app || stx.isAtom)
  /-- The constants an expansion names, in order: those the quotation resolved, then as
  written. -/
  identifiers (stx : Syntax) : List Name :=
    match stx with
    | .ident _ _ name preresolved =>
      (preresolved.filterMap fun | .decl n _ => some n | _ => none) ++ [name.eraseMacroScopes]
    | .node _ _ args => args.toList.flatMap identifiers
    | _ => []

/-- The classified shape of a pattern together with its positioned parts and, for `.owned`
notation Lean already reads, the parsed Lean term syntax that `classify` produced. -/
inductive ClassifiedSpan where
  | application (head : Name) (headSpan : Nat × Nat) (args : Array (Name × Nat × Nat))
  | owned (owner operation : Name) (termStx : Syntax) (parts : Array SpannedPart)
  | delimited (parts : Array SpannedPart)
  | phrase (subject : Name) (subjectSpan : Nat × Nat) (parts : Array SpannedPart)
  | infixOp (left : Name) (leftSpan : Nat × Nat)
            (symbol : String) (symbolSpan : Nat × Nat)
            (right : Name) (rightSpan : Nat × Nat)
            (prec? : Option Nat := none)
            (model? : Option (String × Nat × Nat) := none)
  | holesOnly (holes : Array (Name × Nat × Nat))
  deriving Inhabited

/-- Read `text`, a pattern whose holes are `holes`, returning both its `Shape` and its positioned
`ClassifiedSpan` (preserving byte offsets and, for `.owned`, the parsed `Syntax` term). -/
def classifyWithSpan (text : String) (holes : List Name) : TermElabM (Shape × ClassifiedSpan) := do
  let spTokens ← ofExcept (tokensWithSpans (← getEnv) text)
  let rawTokens := spTokens.map (·.token)
  let spParts := partsWithSpans holes spTokens
  let rawParts := spParts.map (·.part)
  if let some shape@(.phrase subject _) := phrase? rawParts then
    let subjSpan := match spParts[0]? with | some p => (p.start, p.stop) | none => (0, 0)
    return (shape, .phrase subject subjSpan (spParts.extract 1 spParts.size))
  if let some shape@(.application head _) := application? rawTokens rawParts then
    let headSpan := match spParts[0]? with | some p => (p.start, p.stop) | none => (0, 0)
    let argSpans := (spParts.extract 1 spParts.size).filterMap fun sp =>
      match sp.part with | .hole n => some (n, sp.start, sp.stop) | _ => none
    return (shape, .application head headSpan argSpans)
  let owned ← match Parser.runParserCategory (← getEnv) `term text with
    | .ok stx => pure ((← owner? stx).map fun (o, op) => (o, op, stx))
    | .error _ => pure none
  if let some (owner, operation, termStx) := owned then
    return (.owned owner operation, .owned owner operation termStx spParts)
  if let some shape@(.delimited _) := delimited? rawParts then
    return (shape, .delimited spParts)
  throwError "the pattern {text} is none of: a name applied to its holes (`U ℓ`), notation Lean \
    already has (`u + v`), notation with delimiters (`E(a, T)`, `⟨u, v⟩`), or a phrase, its \
    subject first and then words and holes (`T is injective`)"

/-- Read `text`, a pattern whose holes are `holes`, and say its shape (see the module's
description); an error naming what the pattern is not. -/
def classify (text : String) (holes : List Name) : TermElabM Shape :=
  Prod.fst <$> classifyWithSpan text holes

end Arta.Pattern
