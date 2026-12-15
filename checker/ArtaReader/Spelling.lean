import ArtaReader.Prerequisites
import ArtaReader.Theorems
import ArtaReader.Standing
import ArtaReader.Theories

/-!
# One spelling per symbol, and types only by phrases

**One spelling per symbol**. ArtaReader text accepts only
the spelling of each symbol that the page shows, so the source and the page match symbol for
symbol. Refused, under `arta.spelling`:
- every ASCII alternative of a pair Lean or Mathlib declares (`unicodeSymbol "→" " -> "` in a
  parser, `unicode(" ≤ ", " <= ")` in a `syntax` declaration), and the separately declared ASCII
  notations `<->` and `exists`. The one exception goes the other way: `fun` is the spelling, and
  `λ` is refused;
- Lean's `·` and its ASCII form `.`, as a section or a tactic bullet, so that the only dot a reader
  sees is multiplication, and `*` as multiplication: ArtaReader's multiplication is `⋅`
 ;
- `<|`, `|>`, `|>.` and `$`, which spell application: write `f x` or `f(x)`;
- Lean's Booleans `!=`, `!`, `&&`, `||` and `==`, where a proposition is meant. Each is a different
  operation, not a spelling, so the message names the symbol meant: `≠`, `¬`, `∧`, `∨` or `=`. A
  transcription of a program that computes with Booleans has no other spelling, so they are
  refused only where the elaboration shows a proposition was meant (`propositionMeant`).

**Types only by phrases**. ArtaReader gives each type
variable its own universe, and types come into a text only through phrases, such as "Let X be a
set", "Let V be a vector space over F" and "Let F be ℝ or ℂ". So, under `arta.types`, ArtaReader
text never mentions `Type`, `Type*`, `Type u`, `Sort` or `Sort*`, and a book file declares no
universe, not even in the Lean setup above `arta_book`, since nothing in the book could use it.

**What is ArtaReader text.** Every sentence of ArtaReader and its justification, wherever it is,
including the sentences of a plain `theorem … := by` proof; and in a book or chunk, after
`arta_book` or `arta_chunk`, every ArtaReader top-level form: headings with their statements
and proofs, `Throughout`, and adaptor lines. Lean commands, the Lean setup above `arta_book`,
plain Lean theorem headers, and Lean tactic proofs with no sentence are Lean, and unaffected.
Quotations are data, not text.

**How it is read.** One table (`table`) and one walker (`refusals`) serve both options. The walker
reads the parse tree, never the characters: a row refuses an atom, the token as written, under
the node kinds it names, so `*` is refused as multiplication (`«term_*_»`) but not in `simp at *`
or `simp [*]`, and `exists` is refused as Lean's ASCII `∃` but not as the word of "there exists".
The linter `linter` runs them after every command, as ArtaReader's other parse-tree checks run, so a
refusal neither stops elaboration nor hides the refusals after it, and each fails `lake build` and
`arta-lean check` alike. Text a command reads again from its source, as a structure's axioms and an
inductive definition's clauses, is one atom in the command's parse tree; it is checked where it is
read (`refusalsInRead`, from `Definitions.parseSource`). A file not yet respelled opts out with `set_option arta.spelling "off"`
or `set_option arta.types "off"`.

**A definition's infix operator is its constant's one spelling**. A definition that introduces an infix operator, `Define v ⊗ w, grouping as ⋅
does, …` (`Definitions.declareInfix`), records its symbol here (`infixSpellings`), scoped as its
notation is; then the application the operator abbreviates, `tensor v w`, is refused in ArtaReader
text, which writes `v ⊗ w`.

**The table is checked against the toolchain.** `declaredPairs` reads every pair declared in the
sources of Lean and of each package the build uses, and the reader tests
requires each pair's ASCII side in the table, so that an upgrade cannot add a spelling the table
misses.
-/

namespace Arta.Spelling

open Lean Elab Command

register_option arta.spelling : String := {
  defValue := "error"
  descr := "one spelling per symbol in ArtaReader text, the one the page shows: error (the default), \
    or off in a file not yet respelled"
}

register_option arta.types : String := {
  defValue := "error"
  descr := "no Type, Sort or universe in ArtaReader text, whose types come in only through phrases: \
    error (the default), or off in a file not yet respelled"
}

/-- The applications in `stx` of a constant that has an infix spelling, applied to two arguments
or more, as `tensor v w` where `v ⊗ w` is its spelling: each with its message. -/
partial def infixRefusals (stx : Syntax) : CoreM (Array (Syntax × String)) := do
  let spellings := infixSpellings.getState (← getEnv)
  if spellings.isEmpty then return #[]
  let rec go (stx : Syntax) (found : Array (Syntax × String)) :
      CoreM (Array (Syntax × String)) := do
    let mut found := found
    if stx.isOfKind ``Lean.Parser.Term.app && stx[0].isIdent && stx[1].getNumArgs ≥ 2 then
      let resolved := (← resolveGlobalName stx[0].getId).filterMap fun (c, fields) =>
        if fields.isEmpty then some c else none
      if let some spelling := spellings.find? (resolved.contains ·.constant) then
        found := found.push (stx, s!"`{stx[0].getId}` applied to its operands is refused: ArtaReader \
          text writes each symbol one way, the way the page shows it, and its definition \
          introduces the operator `{spelling.symbol}`. Write `a {spelling.symbol} b`")
    for arg in stx.getArgs do found ← go arg found
    return found
  go stx #[]

/-! ## Lean's Booleans, where a proposition is meant

A Boolean operator is refused only where the command's elaboration shows that a proposition was
meant (`propositionMeant`): an operand is a proposition, which Lean turns into a Boolean by
`decide`; or the operator's value is stated, as a sentence's or a binder's statement or a part of
one joined by a connective, where Lean turns it into the proposition `b = true`. A program that
computes with Booleans keeps them: its operands are Booleans, `decide p` written where it decides
a proposition, and its value goes to the program, as an argument or the condition of a `guard` or
an `if`, or is compared, `b = true`. Where the elaboration recorded nothing for the operator or an
operand, the token is refused, so that the check fails closed. -/

/-- Original syntax read from source during a definition's elaboration. Unlike generated
term-info syntax, this records exactly what the reader wrote, before any macro expansion. -/
structure ReadText where
  stx : Syntax
  deriving TypeName

/-- Retain freshly parsed definition text for checks that need its eventual elaboration. -/
def recordReadText (stx : Syntax) : CommandElabM Unit :=
  pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk ({ stx := stx } : ReadText) })

/-- Freshly parsed definition text and the command contexts in which it was read. The
context retains scoped options; each term's own context supplies its phrase environment. -/
def readTexts (trees : PersistentArray InfoTree) : Array (ContextInfo × Syntax) :=
  trees.foldl (init := #[]) fun found tree =>
    tree.foldInfo (init := found) fun ctx info found =>
      match info with
      | .ofCustomInfo custom =>
        match custom.value.get? ReadText with
        | some read => found.push (ctx, read.stx)
        | none => found
      | _ => found

/-- The node kinds of ArtaReader's top-level forms, which are ArtaReader text in a book: headings, with
their statements and proofs, cited headings among them; `Throughout`; adaptor lines. -/
def topLevelKinds : Array Name :=
  #[``Theorems.resultHeading, ``Theorems.definitionHeading, ``Theorems.numberedTheorem,
    ``Standing.throughout, ``Theories.adaptorLine]

/-- Whether `stx` is a sentence of ArtaReader, given the sentence forms' kinds: as
`Arta.isSentenceSyntax` decides, with the kinds read once for a command. -/
partial def isSentence (kinds : NameSet) (stx : Syntax) : Bool :=
  stx.isOfKind ``unreadSentence || kinds.contains stx.getKind ||
    (stx.isOfKind choiceKind && stx.getNumArgs > 0 && stx.getArgs.all (isSentence kinds))

/-- Whether `stx` is data rather than text: a syntax quotation, or the quotation `⟪S⟫` of the core
text a sentence translates to (`ArtaReader.Certify.Quote`). -/
def isQuotation (stx : Syntax) : Bool :=
  stx.isQuot || stx.isOfKind `Arta.Certify.Quote.quotation

/-- Identifier elaborations joined to the identifier nodes of the authored syntax by
exact occurrence (range, spelling and resolved syntax identity), never source containment.
Macro-introduced identifiers cannot enter this view merely by borrowing a source position. -/
partial def authoredIdentifiers (stx : Syntax)
    (readings : Std.HashMap (String.Pos.Raw × String.Pos.Raw) (Array Elaborated)) :
    Array Elaborated :=
  if isQuotation stx then #[]
  else if stx.isIdent then
    match stx.getPos?, stx.getTailPos? with
    | some start, some stop =>
      (readings.getD (start, stop) #[]).filter fun term =>
        -- Lean's projection info wraps the authored field identifier; the wrapper
        -- is not part of the source tree (Lean.Parser.Term.identProjKind).
        let ref := if term.info.stx.isOfKind Lean.Parser.Term.identProjKind then
            term.info.stx[0]
          else term.info.stx
        Syntax.structRangeEq stx ref
    | _, _ => #[]
  else stx.getArgs.flatMap (authoredIdentifiers · readings)

/-- The head denoted by an authored identifier. Field notation can apply the declaration
or eta-expand it to put its receiver after other arguments. These binders are part of
the identifier's elaboration, not authored binders; do not unfold the declaration. -/
partial def identifierHead (expr : Expr) : Expr :=
  match expr.consumeMData with
  | .lam _ _ body _ => identifierHead body
  | .letE _ _ value body _ => identifierHead (body.instantiate1 value)
  | .app fn _ => identifierHead fn
  | head => head

/-- Native function provenance, indexed by occurrence. A term's first child with its
head is its function reading; argument subtrees are never searched for a replacement.
In particular a notation's synthetic identifier remains synthetic even if an argument
writes the same constant. Transparent wrappers and field elaboration retain that branch.
The separate authored-identifier join decides whether its terminal token was written. -/
partial def functionReadings (trees : PersistentArray InfoTree) :
    Std.HashMap (String.Pos.Raw × String.Pos.Raw) (Array Elaborated) := Id.run do
  let mut found := {}
  for tree in trees do
    let (_, next) := (go none tree).run found
    found := next
  return found
where
  go (ctx? : Option ContextInfo) (tree : InfoTree) :
      StateM (Std.HashMap (String.Pos.Raw × String.Pos.Raw) (Array Elaborated))
        (Array (Expr × Option Syntax)) := do
    match tree with
    | .context ctx tree => go (ctx.mergeIntoOuter? ctx?) tree
    | .hole _ => return #[]
    | .node info children =>
      let ctx? := info.updateContext? ctx?
      let mut branches := #[]
      for child in children do branches := branches ++ (← go ctx? child)
      let .ofTermInfo term := info | return branches
      let some ctx := ctx? | return #[]
      let head := identifierHead (instantiateMVarsCore ctx.mctx term.expr).1
      let ref := if term.stx.isOfKind Lean.Parser.Term.identProjKind then
          term.stx[0] else term.stx
      let head? := if ref.isIdent then some ref
        else (branches.find? (fun branch => branch.1 == head)).bind (·.2)
      if let some start := term.stx.getPos? then
        if let some stop := term.stx.getTailPos? then
          if start < stop then
            modify fun found => found.insert (start, stop)
              ((found.getD (start, stop) #[]).push { ctx, info := term, head? })
      return #[(head, head?)]

/-- What the checks read in the command `stx`, outermost first: every sentence, wherever it is,
and in a book (`book`), every top-level form and every `universe` declaration. -/
partial def checkedText (sentence : Syntax → Bool) (book : Bool) (stx : Syntax) : Array Syntax :=
  if isQuotation stx then #[]
  else if sentence stx then #[stx]
  else if book && (topLevelKinds.contains stx.getKind ||
      stx.isOfKind ``Lean.Parser.Command.«universe») then #[stx]
  else stx.getArgs.flatMap (checkedText sentence book)

/-! ## The check of a command -/

/-- Whether the check is on: its option is `error`, the default, or `off`; any other value is an
error, and leaves the check on, so that a misspelled value cannot turn it off. -/
def mode (options : Options) (check : Check) : Except String Bool :=
  let value := match check with
    | .spelling => arta.spelling.get options
    | .types => arta.types.get options
  match value with
  | "error" => .ok true
  | "off" => .ok false
  | other => .error s!"unknown {check.option} value `{other}`; use error or off"

/-- Whether this module is a book or a chunk, once `arta_book` or `arta_chunk` has declared
it (`Arta.Prerequisites.libraries`). -/
def inBook (env : Environment) : Bool :=
  (Prerequisites.libraries.getState env).contains env.mainModule

/-- Why the universes declared above `arta_book` are refused. -/
def universesAboveMessage (names : List Name) : String :=
  let written := " ".intercalate (names.reverse.map toString)
  s!"this book file declares `universe {written}` above `arta_book`: a book file declares no \
    universe, since nothing in the book can use one. {typesAdvice}"

/-- The refusals of the command `stx`, read after it in its scope, each with where it is and its
message, under the checks the options leave on: each refused token of its ArtaReader text, and at
`arta_book` or `arta_chunk`, under `arta.types`, the universes declared above it. An
option's value that is neither `error` nor `off` is refused too, at the command. -/
def refusalsIn (stx : Syntax) : CommandElabM (Array (Syntax × String)) := do
  let env ← getEnv
  let declaresBook := stx.isOfKind ``Prerequisites.artaBook ||
    stx.isOfKind ``Prerequisites.artaChunk
  let text := checkedText (isSentence (NameSet.ofList (sentenceFormKinds env))) (inBook env) stx
  if text.isEmpty && !declaresBook then return #[]
  let mut found : Array (Syntax × String) := #[]
  let mut checks : Array Check := #[]
  for check in #[Check.spelling, .types] do
    match mode (← getOptions) check with
    | .ok false => pure ()
    | .ok true => checks := checks.push check
    | .error why =>
      found := found.push (stx, why)
      checks := checks.push check
  let rows := table.filter fun row => checks.contains row.check
  let refused := text.flatMap (refusals rows)
  -- The command's info trees, with what was elaborated asynchronously, as proofs are, in place:
  -- the linter's already are; `arta-lean check`, which reads the command itself, waits for them.
  let elaborated ← if refused.any (·.row.whereProposition) then
      pure (elaborations (← IO.wait (← getInfoState).substituteLazy).trees) else pure {}
  for r in refused do
    if r.row.whereProposition then
      unless ← propositionMeant elaborated r do continue
    found := found.push (r.atom, r.row.message)
  if checks.contains .spelling then
    for t in text do found := found ++ (← liftCoreM (infixRefusals t))
  if declaresBook && checks.contains .types then
    let names := (← getScope).levelNames
    unless names.isEmpty do found := found.push (stx, universesAboveMessage names)
  return found

/-- The refusals of `stx`, ArtaReader text that a command reads again from its source
(`Definitions.parseSource`): a structure's axioms, an inductive definition's clauses, a
structure's function type. The command's parse tree holds such text as one atom, which the linter
cannot see into, so it is checked where it is read, in a book or chunk, as the rest of its heading
is. It is read before it is elaborated, so a Boolean operator is refused wherever it is, as
`propositionMeant` fails closed. An option's unknown value is the linter's to report. -/
def refusalsInRead (stx : Syntax) : CommandElabM (Array (Syntax × String)) := do
  unless inBook (← getEnv) do return #[]
  let options ← getOptions
  let checks := #[Check.spelling, .types].filter fun check =>
    (mode options check).toOption != some false
  let rows := table.filter fun row => checks.contains row.check
  let tabled := (refusals rows stx).map fun r => (r.atom, r.row.message)
  -- A constant's infix spelling binds read text as it binds the rest of a book (`infixRefusals`).
  if checks.contains .spelling then return tabled ++ (← liftCoreM (infixRefusals stx))
  return tabled

/-- The refusals of the command `stx` (`refusalsIn`), with the options of a `set_option … in` it
begins with: what the linter reports, and `arta-lean check` reads from the parse tree. -/
def refusalsOf (stx : Syntax) : CommandElabM (Array (Syntax × String)) := do
  let found ← IO.mkRef #[]
  withSetOptionIn (fun stx => do found.set (← refusalsIn stx)) stx
  found.get

/-- After every command, each refusal of its text, an error where it is (`refusalsOf`). -/
def linter : Linter where
  name := `arta.spelling
  run stx := do
    for (ref, message) in ← refusalsOf stx do
      logErrorAt ref message

initialize addLinter linter

/-! ## The toolchain's pairs

Lean and Mathlib declare a symbol's two spellings together, by `unicodeSymbol` in a parser and by
`unicode(…, …)` in a `syntax` declaration, the Unicode spelling first. `declaredPairs` reads them
from the sources of Lean and of every package the build uses but this one, for
the reader tests, which requires each pair in the table. -/

/-- A symbol's two spellings as a source declares them, and the file that declares them. -/
structure Pair where
  unicode : String
  ascii : String
  file : System.FilePath
  deriving Inhabited, Repr

/-- Whether the table covers the pair: it refuses its ASCII side, or writes the ASCII side in
place of the Unicode side, as it writes `fun` for `λ`. -/
def covers (rows : Array Row) (pair : Pair) : Bool :=
  let plain (text : String) : String := String.ofList (text.toList.filter (· != '`'))
  rows.any fun row => row.refused == pair.ascii ||
    (row.refused == pair.unicode && plain row.write == pair.ascii)

/-- The characters after `chars`'s leading whitespace. -/
private def skipSpace (chars : List Char) : List Char :=
  chars.dropWhile Char.isWhitespace

/-- The Lean string literal at the start of `chars`, unescaped, and what follows it. -/
private def stringLiteral? : List Char → Option (String × List Char)
  | '"' :: rest => go rest ""
  | _ => none
where
  go : List Char → String → Option (String × List Char)
    | '\\' :: c :: rest, out =>
      go rest (out.push (if c == 'n' then '\n' else if c == 't' then '\t' else c))
    | '"' :: rest, out => some (out, rest)
    | c :: rest, out => go rest (out.push c)
    | [], _ => none

/-- The pair whose declaration follows a mention of `unicodeSymbol` (`separator` none) or of
`unicode(` (`separator` `,`), if its text, `chars`, is one: two string literals. -/
private def pairAfter (separator : Option Char) (chars : List Char) : Option (String × String) := do
  let (unicode, rest) ← stringLiteral? (skipSpace chars)
  let rest := skipSpace rest
  let rest ← match separator, rest with
    | some s, c :: rest => if c == s then pure rest else none
    | some _, [] => none
    | none, rest => pure rest
  let (ascii, _) ← stringLiteral? (skipSpace rest)
  return (unicode.trimAscii.toString, ascii.trimAscii.toString)

/-- The pairs the source `text` of `file` declares: each mention of `unicodeSymbol` or `unicode(`
followed by two string literals. The words searched for are built here, so that this file's own
mention of them is not read as a declaration. -/
def pairsIn (file : System.FilePath) (text : String) : Array Pair := Id.run do
  let mut found := #[]
  for (word, separator) in [("unicode" ++ "Symbol", none), ("unicode" ++ "(", some ',')] do
    let pieces := text.splitOn word
    for (before, after) in pieces.zip (pieces.drop 1) do
      -- The word itself, not the end of a longer name or a string's text, as `"unicode("` is in
      -- the parser of `unicode(…)`.
      let previous := before.back
      if previous.isAlphanum || previous == '_' || previous == '"' then continue
      if let some (unicode, ascii) := pairAfter separator (after.take 200).toString.toList then
        found := found.push { unicode, ascii, file }
  return found

/-- The `.lean` files under `dir`, but a build's or a repository's own directories. -/
partial def leanFiles (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut found := #[]
  for entry in ← dir.readDir do
    if entry.fileName == ".lake" || entry.fileName == ".git" then continue
    if ← entry.path.isDir then found := found ++ (← leanFiles entry.path)
    else if entry.path.extension == some "lean" then found := found.push entry.path
  return found

/-- The roots whose sources `declaredPairs` reads: Lean's sources in its toolchain, and the root
of each package on the build's search path, a `.lake/build/lib/lean` directory, but the current
directory's, this package. Fails when Lean's sources are missing, so a test cannot pass by reading
nothing. Lean's are found from the running Lean, else from `lean --print-prefix`
(`findSysroot`). -/
def sourceRoots : IO (Array System.FilePath) := do
  -- The toolchain running this Lean, `bin/lean` in it, else the one `lean --print-prefix` names.
  let running := (← IO.appDir).parent.map (· / "src" / "lean")
  let lean ← match running with
    | some lean => do
      if ← (lean / "Init").isDir then pure lean else pure ((← findSysroot) / "src" / "lean")
    | none => pure ((← findSysroot) / "src" / "lean")
  unless ← (lean / "Init").isDir do
    throw <| .userError s!"Lean's sources are not at {lean}: install the toolchain's sources"
  let here ← IO.FS.realPath (← IO.currentDir)
  let mut roots := #[lean]
  for entry in ← searchPathRef.get do
    let parts := entry.components
    unless parts.length > 4 && parts.drop (parts.length - 4) == [".lake", "build", "lib", "lean"] do
      continue
    let root := System.mkFilePath (parts.take (parts.length - 4))
    unless ← root.isDir do continue
    let root ← IO.FS.realPath root
    if root != here && !roots.contains root then roots := roots.push root
  return roots

/-- Every pair the sources of Lean and of the build's other packages declare, with its file. -/
def declaredPairs : IO (Array Pair) := do
  let mut found := #[]
  for root in ← sourceRoots do
    for file in ← leanFiles root do
      let text ← IO.FS.readFile file
      if (text.splitOn "unicode").length > 1 then found := found ++ pairsIn file text
  return found

end Arta.Spelling
