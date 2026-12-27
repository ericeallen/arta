import ArtaReader.Libraries

/-! The spelling table, declared infix spellings, and original term readings
used in a theorem heading, and whether each check is on. A module importing only
the heading grammar can use these data without installing the whole-book
spelling linter. -/
namespace Arta.Spelling
open Lean Elab Command

/-- The check a row belongs to, each governed by its own option. -/
inductive Check where
  /-- One spelling per symbol, `arta.spelling`. -/
  | spelling
  /-- Types only by phrases, `arta.types`. -/
  | types
  deriving BEq, Repr, Inhabited

/-- The option that governs a check. -/
def Check.option : Check → Name
  | .spelling => `arta.spelling
  | .types => `arta.types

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

/-- Whether the check is on where it reads `ref` (`checkMode`). -/
def mode (options : Options) (check : Check) (ref : Syntax) : BaseIO (Except String Bool) :=
  checkMode (match check with | .spelling => arta.spelling | .types => arta.types) options ref

/-- Whether this module is a book or a chunk, once `arta_book` or `arta_chunk` has declared
it (`Arta.Prerequisites.libraries`). -/
def inBook (env : Environment) : Bool :=
  (Prerequisites.libraries.getState env).contains env.mainModule

/-- One token Arta text refuses, where, and what to write instead. -/
structure Row where
  /-- The token as written: an atom of the parse tree. -/
  refused : String
  /-- The node kinds in which the token is refused, as `*` only as multiplication; empty, in every
  one. A token's kind is its nearest enclosing node's, a `null` node, the parser's grouping,
  having none of its own. -/
  kinds : Array Name := #[]
  /-- Where the token is refused, in words, for the specification's table; empty, everywhere. -/
  context : String := ""
  /-- What to write instead. -/
  write : String
  /-- How VS Code types it, as `\le`; empty when it is typed as it is. -/
  shortcut : String := ""
  /-- Whether the shortcut is Arta's own VS Code input method, not the Lean extension's. -/
  artaInput : Bool := false
  /-- Why the token is refused, when it is not merely another spelling of what to write. -/
  reason : String := ""
  /-- Advice after what to write, as how a section is written. -/
  advice : String := ""
  check : Check := .spelling
  /-- Whether the token is refused only where a proposition is meant (`propositionMeant`), as
  Lean's Booleans are; otherwise wherever its kinds say. -/
  whereProposition : Bool := false
  deriving Repr, Inhabited

/-- How a refusal of the types check ends: what Arta does instead. -/
def typesAdvice : String :=
  "Arta gives each type variable its own universe, and types come in only through phrases, \
  such as \"Let X be a set\", \"Let V be a vector space over F\" and \"Let F be ℝ or ℂ\""

/-- Why `refused` is refused, and what to write instead. -/
def Row.message (row : Row) : String :=
  match row.check with
  | .types =>
    if row.kinds.contains ``Lean.Parser.Command.«universe» then
      s!"a `universe` declaration is refused in a book file, since nothing in the book can use \
        it: {typesAdvice}"
    else s!"`{row.refused}` is refused in Arta text: {typesAdvice}"
  | .spelling =>
    let reason := if row.reason.isEmpty then
        "Arta text writes each symbol one way, the way the page shows it"
      else row.reason
    let extension := if row.artaInput then ", with Arta's extension" else ""
    let shortcut := if row.shortcut.isEmpty then "" else s!" (VS Code: {row.shortcut}{extension})"
    let advice := if row.advice.isEmpty then "" else s!". {row.advice}"
    s!"`{row.refused}` is refused: {reason}. Write {row.write}{shortcut}{advice}"

/-- The kinds of Lean's `·`: a section, and a bullet of tactics, conversions and `grind`. -/
def cdotKinds : Array Name :=
  #[``Lean.Parser.Term.cdot, `Lean.cdotTk, `Lean.Parser.Tactic.Conv.«conv·_»,
    `Lean.Parser.Tactic.Grind.«grind·_»]

/-- Why `·` and `.` are refused, and how a section is written instead. -/
def cdotRow (refused : String) (kinds : Array Name := #[]) (context : String := "") : Row :=
  { refused, kinds, context, write := "⋅ for multiplication"
    shortcut := "\\*", artaInput := true
    reason := "Lean's `·` is banned from Arta text, so that the only dot a reader sees is \
      multiplication"
    advice := "A section such as `(· + 1)` is written `fun z ↦ z + 1`" }

/-- A row refusing a spelling of application. -/
def applicationRow (refused : String) (kind : Name) : Row :=
  { refused, kinds := #[kind], write := "`f x` or `f(x)`"
    reason := "it spells application, which Arta text writes by juxtaposition" }

/-- A row refusing one of Lean's Boolean operations where a proposition is meant: there it is no
spelling of the symbol meant. -/
def booleanRow (refused : String) (kind : Name) (operation write : String)
    (shortcut : String := "") (context : String := "") : Row :=
  { refused, kinds := #[kind], write, shortcut, whereProposition := true
    context := if context.isEmpty then "where a proposition is meant" else
      s!"{context}, where a proposition is meant"
    reason := s!"it is Lean's Boolean {operation}, a different operation, not a spelling of \
      {write}, and here a proposition is meant"
    advice := "A program that computes with Booleans keeps it: Boolean operands, `decide p` for \
      a proposition's value, and `b = true` where its value is stated" }

/-- A row of the types check. -/
def typesRow (refused : String) : Row :=
  { refused, write := "a phrase, such as `Let X be a set`", check := .types }

/-- Every token Arta text refuses: the one table both checks read. The ASCII sides of Lean's
and Mathlib's pairs first, then Arta's own refusals, then Lean's Booleans, then the types. -/
def table : Array Row := #[
  { refused := "->", write := "→", shortcut := "\\to" },
  { refused := "<->", write := "↔", shortcut := "\\iff" },
  { refused := "<=", write := "≤", shortcut := "\\le" },
  { refused := ">=", write := "≥", shortcut := "\\ge" },
  { refused := "/\\", write := "∧", shortcut := "\\and" },
  { refused := "\\/", write := "∨", shortcut := "\\or" },
  { refused := "forall", kinds := #[``Lean.Parser.Term.«forall»], context := "as `∀`", write := "∀",
    shortcut := "\\all" },
  { refused := "exists", kinds := #[`«termExists_,_»], context := "as `∃`", write := "∃",
    shortcut := "\\ex" },
  { refused := "<-", write := "←", shortcut := "\\l" },
  { refused := "=>", kinds := #[``Lean.Parser.Term.basicFun], context := "in `fun`", write := "↦",
    shortcut := "\\mapsto" },
  { refused := "λ", kinds := #[``Lean.Parser.Term.«fun»], write := "`fun`",
    reason := "`fun` is the one spelling of a function" },
  { refused := "λ₀", kinds := #[`Finsupp.fun₀], write := "`fun₀`",
    reason := "`fun` is the one spelling of a function" },
  { refused := "PiType", kinds := #[`PiNotation.piNotation], context := "as `Π`", write := "Π",
    shortcut := "\\Pi" },
  { refused := "=?=", write := "≟", shortcut := "\\?=" },
  cdotRow "·",
  cdotRow "." cdotKinds "as a section or a bullet",
  { refused := "*", kinds := #[`«term_*_»], context := "as multiplication", write := "⋅",
    shortcut := "\\*", artaInput := true,
    reason := "Arta's multiplication is ⋅, which the page shows as a centred dot" },
  applicationRow "<|" `«term_<|_»,
  applicationRow "|>" `«term_|>_»,
  applicationRow "|>." ``Lean.Parser.Term.pipeProj,
  applicationRow "$" `«term_$__»,
  booleanRow "!=" `«term_!=_» "inequality" "≠" "\\ne",
  booleanRow "!" `«term!_» "negation" "¬" "\\not" "as negation, not as a factorial",
  booleanRow "&&" `«term_&&_» "conjunction" "∧" "\\and",
  booleanRow "||" `«term_||_» "disjunction" "∨" "\\or",
  booleanRow "==" `«term_==_» "equality" "=",
  typesRow "Type",
  typesRow "Type*",
  typesRow "Sort",
  typesRow "Sort*",
  { refused := "universe", kinds := #[``Lean.Parser.Command.«universe»],
    context := "a declaration, anywhere in a book file", write := "nothing", check := .types }
]

/-! ## The walker -/

/-- The row that refuses the atom `value` under a node of kind `kind`, if one does. -/
def refusing? (rows : Array Row) (kind : Name) (value : String) : Option Row :=
  rows.find? fun row => row.refused == value && (row.kinds.isEmpty || row.kinds.contains kind)

/-- A refused token: the atom, its row, the node whose kind it has, and the node that node's value
goes to, through parentheses, if any. -/
structure Refusal where
  atom : Syntax
  row : Row
  node : Syntax
  consumer : Option Syntax

/-- The refused tokens of `stx`, Arta text, with their rows, in the order of the source: each
atom a row refuses under the atom's kind. Every reading of a tie (`choice`) is read, and a token
is found once. -/
partial def refusals (rows : Array Row) (stx : Syntax) : Array Refusal :=
  go [] stx #[]
where
  /-- The refusals of `stx`, inside the nodes `path`, nearest first, after `found`. -/
  go (path : List Syntax) (stx : Syntax) (found : Array Refusal) : Array Refusal :=
    match stx with
    | .atom _ value =>
      let node := path.head?.getD .missing
      match refusing? rows node.getKind value with
      | some row =>
        if found.any fun r => r.atom.getPos? == stx.getPos? && r.atom.getAtomVal == value then
          found
        else
          let consumer := path.drop 1 |>.find? (!·.isOfKind ``Lean.Parser.Term.paren)
          found.push { atom := stx, row, node, consumer }
      | none => found
    | .node _ k args =>
      let path := if k == nullKind || k == choiceKind then path else stx :: path
      args.foldl (fun found arg => go path arg found) found
    | _ => found

/-! ## A definition's infix operator -/

/-- A symbol a definition introduces as an infix operator for its constant
(`Definitions.declareInfix`): the operator's one spelling. -/
structure InfixSpelling where
  constant : Name
  symbol : String
  deriving Inhabited, Repr

/-- The infix operators definitions have introduced, scoped as their notation is. -/
initialize infixSpellings : SimpleScopedEnvExtension InfixSpelling (Array InfixSpelling) ←
  registerSimpleScopedEnvExtension { addEntry := fun found e => found.push e, initial := #[] }

/-- Record that `symbol` is the infix spelling of `constant`, under the attribute kind `kind`. -/
def addInfixSpelling (constant : Name) (symbol : String) (kind : AttributeKind) :
    CommandElabM Unit :=
  liftCoreM <| infixSpellings.add { constant, symbol } kind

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

/-- A term the command elaborated, with the context to read it in. -/
structure Elaborated where
  ctx : ContextInfo
  info : TermInfo
  /-- The terminal identifier on this term's native function branch, if recorded. -/
  head? : Option Syntax := none

/-- Info-tree contexts retain the local declarations but not the instance cache. Rebuild
that cache as Lean does when introducing those declarations, preserving their order. -/
def withRecordedInstances {α : Type} (k : MetaM α) : MetaM α := do
  let declarations := (← getLCtx).foldl (fun decls decl => decl :: decls) [] |>.reverse
  Meta.withLocalInstances declarations k

/-- The canonical range of `stx`, if it has one. -/
def rangeOf? (stx : Syntax) : Option (String.Pos.Raw × String.Pos.Raw) := do
  return (← stx.getPos? (canonicalOnly := true), ← stx.getTailPos? (canonicalOnly := true))

/-- The terms the info trees `trees` record, by the canonical range of their syntax. -/
def elaborations (trees : PersistentArray InfoTree) :
    Std.HashMap (String.Pos.Raw × String.Pos.Raw) (Array Elaborated) :=
  trees.foldl (init := {}) fun found tree =>
    tree.foldInfo (init := found) fun ctx info found =>
      match info with
      | .ofTermInfo ti =>
        match rangeOf? ti.stx with
        | some range => found.insert range ((found.getD range #[]).push { ctx, info := ti })
        | none => found
      | _ => found

/-- Index an elaboration by its recorded occurrence, including synthetic notation expansions.
Declaration lowering preserves authored token positions; there is no span recovery here. -/
def occurrenceReadings (trees : PersistentArray InfoTree) :
    Std.HashMap (String.Pos.Raw × String.Pos.Raw) (Array Elaborated) :=
  trees.foldl (init := {}) fun found tree =>
    tree.foldInfo (init := found) fun ctx info found =>
      match info with
      | .ofTermInfo ti =>
        match ti.stx.getPos?, ti.stx.getTailPos? with
        | some start, some stop =>
          if start < stop then
            found.insert (start, stop) ((found.getD (start, stop) #[]).push { ctx, info := ti })
          else found
        | _, _ => found
      | _ => found

/-- Whether the term `t` elaborated to is a proposition; none if its type cannot be read. -/
def Elaborated.isProposition (t : Elaborated) : IO (Option Bool) :=
  t.ctx.runMetaM t.info.lctx do
    try
      let type ← Meta.inferType (← instantiateMVars t.info.expr)
      return some (← Meta.whnfR (← instantiateMVars type)).isProp
    catch _ => return none

/-- Whether the term `t` was elaborated where a type is expected, its expected type a sort, as a
statement's is. -/
def Elaborated.expectsType (t : Elaborated) : IO Bool :=
  match t.info.expectedType? with
  | none => pure false
  | some expected => t.ctx.runMetaM t.info.lctx do
    try return (← Meta.whnfR (← instantiateMVars expected)).isSort catch _ => return false

/-- The node kinds whose operands are statements: the connectives and quantifiers, and the
binders whose types they are. -/
def statementKinds : Array Name :=
  #[`«term_∧_», `«term_∨_», `«term¬_», `«term_↔_», ``Lean.Parser.Term.arrow,
    ``Lean.Parser.Term.forall, ``Lean.Parser.Term.depArrow, `«term∃_,_», `Lean.«term∃__,_»,
    ``Lean.Parser.Term.explicitBinder, ``Lean.Parser.Term.implicitBinder,
    ``Lean.Parser.Term.strictImplicitBinder, ``Lean.Parser.Term.instBinder,
    ``Lean.Parser.Term.typeSpec]

/-- Whether a value that goes to `consumer` is stated there: `consumer` is a connective, a
quantifier or a binder (`statementKinds`), or one of Arta's forms, whose terms are its
statements and values. -/
def states (consumer : Syntax) : Bool :=
  statementKinds.contains consumer.getKind || (`Arta).isPrefixOf consumer.getKind

/-- Whether the elaboration shows that the Boolean operator of `r` is where a proposition is meant
(the section's description), the terms the command elaborated being `elaborated`. -/
def propositionMeant
    (elaborated : Std.HashMap (String.Pos.Raw × String.Pos.Raw) (Array Elaborated))
    (r : Refusal) : IO Bool := do
  let readings (stx : Syntax) : Array Elaborated :=
    match rangeOf? stx with
    | some range => elaborated.getD range #[]
    | none => #[]
  let operator := readings r.node
  if operator.isEmpty then return true
  for operand in r.node.getArgs.filter (!·.isAtom) do
    let found := readings operand
    if found.isEmpty then return true
    for t in found do
      if (← t.isProposition) != some false then return true
  if r.consumer.any states then
    for t in operator do
      if ← t.expectsType then return true
  return false

end Arta.Spelling
