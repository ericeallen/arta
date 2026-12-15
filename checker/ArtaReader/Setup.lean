import ArtaReader.Plumbing
import ArtaReader.Opaque
import ArtaReader.Theorems

/-!
# What a book's Lean setup may do

A corpus file is definitions, theorems and proofs, and besides them Lean setup: imports, plumbing
`variable`s and options, which the renderer folds away (the specification, §1). Since the reader never
sees it, the setup of a ArtaReader book or chunk may hold nothing that changes what the text says
:

- **No hidden premise.** `include` makes a variable a parameter of every theorem after it,
  which no statement shows; it is refused for any variable that is not an instance. What a
  theorem may take from the setup otherwise is checked with its statement
  (`ArtaReader.StatementCheck`, `ArtaReader.Plumbing`).
- **No change to existing syntax.** A book may not change what existing notation means:
  no `macro_rules`, `macro`, `syntax`, `notation`, `infix` and the like, `elab` or `elab_rules`,
  no attribute that registers a parser, macro or elaborator, Lean's or ArtaReader's, and no instance
  of an existing operation's class that is local or scoped, that is about existing types alone,
  or that removes one. Nor may it run code as it is elaborated (`#eval`, `run_cmd`,
  `initialize`), which could do any of these. New notation comes from a definition's phrase or a
  structure's `written` clause, or from the Almanac. Nor may it stop processing its text with
  `#exit`. These restrictions are checked by `syntaxRefusals` and `instanceRefusals`.
- **No widened check (I1).** Only ArtaReader and the Almanac's chunks decide which tactics
  close a justification or decide a theory, which classes' instances are structure or plumbing
  (`registrationRefusals`). Registrations a book makes do not count inside a book either
  (`Prerequisites.isTrustedSource`).
- **No hidden automation.** A book may not register what a justification's automation uses
  unnamed: `simp`, `aesop`, `ext` and the like, or a local instance. A fact a justification uses
  is named in it, `by simp [foo]`.
- **No Lean helper (D2(a)).** After its `arta_book`, a book declares no result proved in
  Lean rather than in ArtaReader: no `theorem` or `lemma`, and no `def`, `abbrev`, `instance` or
  `opaque` whose type is a proposition, unless its proof is ArtaReader text. A Lean term proves its
  statement out of the reader's sight, a case split as `| 0 => … | n + 1 => …` or an induction as
  a recursion, and only its axioms would be checked.

`refusalsOf` reads one command, in its scope, and gives each refusal with the modules it applies
to (`Applies`): what a chunk may do that a book may not. The linter `linter` reports them in a
book or chunk from its `arta_book` or `arta_chunk` on, and `arta-lean check` reads them for
every command of the file, the setup above that line too, from the parse tree, so that no option
or `#guard_msgs` hides one from the reader.
-/

namespace Arta.Setup

open Lean Elab Command Meta

/-- The modules a refusal applies to. -/
inductive Applies where
  /-- Every ArtaReader book and every Almanac chunk. -/
  | library
  /-- A book, not a chunk: the Almanac adapts Mathlib, and so may do what a book may
  not. -/
  | book
  deriving BEq, Inhabited, Repr

/-- One refusal of a command of the setup: where, why with what to write instead, and the
modules it applies to. -/
structure Refusal where
  ref : Syntax
  message : String
  applies : Applies
  deriving Inhabited

/-- Whether `refusal` applies in a module recorded as `kind`. -/
def Refusal.appliesTo (refusal : Refusal) : Prerequisites.LibraryKind → Bool
  | .book => true
  | .chunk => refusal.applies == .library

/-- The commands of `stx`, through `cmd₁ in cmd₂`, as `include h in theorem …`,
`#guard_msgs in cmd` and `arta_validated cmd`: each one Lean elaborates. -/
partial def commandsIn (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``Lean.Parser.Command.in then commandsIn stx[0] ++ commandsIn stx[2]
  else if stx.isOfKind ``Lean.guardMsgsCmd then commandsIn stx[stx.getNumArgs - 1]
  else if (stx.getArgs.find? (·.isAtom)).any (·.getAtomVal.trimAscii.toString == "arta_validated") then
    commandsIn stx.getArgs.back!
  else if stx.isOfKind ``Lean.Parser.Command.mutual then stx[1].getArgs.flatMap commandsIn
  else #[stx]

/-! ## No hidden premise -/

/-- The refusals of `include x …`: each named variable that is not an instance, whose type is
then a premise of every theorem after it that no statement shows. -/
def includeRefusals (cmd : Syntax) : CommandElabM (Array Refusal) := do
  unless cmd.isOfKind ``Lean.Parser.Command.include do return #[]
  let names := cmd[1].getArgs
  runTermElabM fun xs => do
    let mut found := #[]
    for name in names do
      let some x ← xs.findM? fun x => return (← x.fvarId!.getUserName).eraseMacroScopes ==
          name.getId.eraseMacroScopes
        | continue
      let type ← instantiateMVars (← inferType x)
      if (← isClass? type).isSome then continue
      let shown := (← ppExpr type).pretty 1000
      found := found.push {
        ref := name, applies := .library
        message := s!"`include {name.getId}` makes `{name.getId} : {shown}` a premise of every \
          theorem after it, which the reader never sees: state it, `Suppose {shown}.` in a \
          statement or `Throughout, suppose {shown}.`, and write no `include`; only an instance \
          variable may be included" }
    return found

/-! ## Attributes -/

/-- The name of the attribute an attribute instance `attr` applies, as Lean's `elabAttr` reads
it: its identifier, or the last part of its syntax kind. -/
def attributeName (attr : Syntax) : Name :=
  if attr.isOfKind ``Lean.Parser.Attr.simple then attr[0].getId.eraseMacroScopes
  else match attr.getKind with
    | .str _ s => .mkSimple s
    | _ => .anonymous

/-- One attribute a command applies or removes: its name, whether it is local or scoped, whether
it is removed (`attribute [-simp] foo`), where it is, and the declarations it applies to. -/
structure AttributeUse where
  name : Name
  local_ : Bool
  erased : Bool
  ref : Syntax
  targets : Array Syntax
  deriving Inhabited

/-- The declared name of a declaration command `decl`, its `declId`'s identifier, if it has one. -/
def declaredIdent? (decl : Syntax) : Option Syntax :=
  (decl.find? (·.isOfKind ``Lean.Parser.Command.declId)).map (·[0])

/-- The attributes the command `cmd` applies: in `attribute [a, -b] x y`, to `x` and `y`; in a
declaration's `@[a]`, to the declaration. -/
def attributeUses (cmd : Syntax) : Array AttributeUse := Id.run do
  if cmd.isOfKind ``Lean.Parser.Command.attribute then
    let targets := cmd[4].getArgs
    return cmd[2].getSepArgs.map fun a =>
      if a.isOfKind ``Lean.Parser.Command.eraseAttr then
        { name := a[1].getId.eraseMacroScopes, local_ := false, erased := true, ref := a, targets }
      else
        { name := attributeName a[1], local_ := !a[0][0].isNone, erased := false, ref := a,
          targets }
  let some attributes := cmd.find? (·.isOfKind ``Lean.Parser.Term.attributes) | return #[]
  let targets := (declaredIdent? cmd).toArray
  return attributes[1].getSepArgs.map fun a =>
    { name := attributeName a[1], local_ := !a[0][0].isNone, erased := false, ref := a, targets }

/-- Whether the constant `c` is the book's own: declared in this module, or a result of a book in
scope. -/
def isOwn (env : Environment) (c : Name) : Bool :=
  (env.getModuleIdxFor? c).isNone ||
    (Prerequisites.extension.getState env).books.any (·.isPrefixOf c)

/-! ## No change to existing syntax -/

/-- The first keyword of the command `cmd`, after its documentation, attributes, modifiers and
`local` or `scoped`: `macro_rules`, `notation`, `instance`. -/
partial def leadingKeyword (cmd : Syntax) : Option String :=
  if cmd.isOfKind ``Lean.Parser.Command.docComment || cmd.isOfKind ``Lean.Parser.Term.attributes ||
      cmd.isOfKind ``Lean.Parser.Term.attrKind ||
      cmd.isOfKind ``Lean.Parser.Command.declModifiers then none
  else if cmd.isAtom then some cmd.getAtomVal.trimAscii.toString
  else cmd.getArgs.findSome? leadingKeyword

/-- The commands that change Lean's syntax or what existing notation means, by their keyword. -/
def syntaxKeywords : List String :=
  ["macro_rules", "macro", "syntax", "declare_syntax_cat", "notation", "notation3", "infix",
   "infixl", "infixr", "prefix", "postfix", "elab", "elab_rules", "binder_predicate",
   "unif_hint", "scoped["]

/-- The commands that run code while the file is elaborated, which could change anything. -/
def codeKeywords : List String :=
  ["#eval", "#eval!", "run_cmd", "run_elab", "run_meta", "initialize", "builtin_initialize"]

/-- The attributes that register a parser, macro, elaborator or default, Lean's or ArtaReader's:
each extends or overrides how text is read. `fills_proofs` is not among them: it fills a proof
argument, which no statement's meaning depends on, from a fact the text states. -/
def syntaxAttributes : List Name :=
  [`macro, `term_elab, `tactic, `command_elab, `term_parser, `tactic_parser, `command_parser,
   `default_instance, `unif_hint, `heading_elab, `heading_lowering, `conclusion_hook,
   `preamble_items, `arta_move_elab, `arta_reason_elab, `move_walker, `reason_walker,
   `core_clause, `core_reason, `token_clause, `token_reason, `standing_adaptor]

/-- What a book writes instead of a syntax change. -/
def syntaxAdvice : String :=
  "new notation comes from a definition's left side, as `E(a, T)` or `T is diagonalizable`, or \
  a structure's `written` clause, or from the Almanac"

/-- The refusals of commands that change Lean's syntax or run code (see the module's
description). -/
def syntaxRefusals (cmd : Syntax) : Array Refusal := Id.run do
  let mut found := #[]
  if let some keyword := leadingKeyword cmd then
    if syntaxKeywords.contains keyword then
      found := found.push { ref := cmd, applies := .book, message := s!"a book may not change \
        Lean's syntax or what existing notation means (`{keyword}`): {syntaxAdvice}" }
    if codeKeywords.contains keyword then
      found := found.push { ref := cmd, applies := .book, message := s!"a book may not run code \
        while it is elaborated (`{keyword}`), which could change its syntax or its checks: \
        remove it" }
    if keyword == "#exit" then
      found := found.push { ref := cmd, applies := .book, message := "a book may not stop \
        processing its text (`#exit`): remove it so the whole book is checked" }
  for use in attributeUses cmd do
    if syntaxAttributes.contains use.name || use.name.toString.startsWith "builtin_" then
      found := found.push { ref := use.ref, applies := .book, message := s!"a book may not \
        register a parser, macro or elaborator (`{use.name}`), which changes how its text is \
        read: {syntaxAdvice}" }
  return found

/-- An instance a command declares, gives or removes: where, what to call it, whether it is local
or scoped, whether it is removed, its class, if it reads, and whether its type mentions a notion of
the book (`isOwn`). -/
structure InstanceUse where
  ref : Syntax
  what : String
  local_ : Bool
  erased : Bool
  cls? : Option Name
  mentionsOwn : Bool
  /-- Whether it gives the instance attribute to an instance the book itself declares (`isOwn`),
  to change its priority. -/
  ownInstance : Bool := false

/-- The class of the instance type `type`, `∀ xs, C as`, and whether `type` mentions a constant
of the book (`isOwn`). -/
def instanceClass (type : Expr) : MetaM (Option Name × Bool) := do
  let cls ← Prerequisites.classOfInstanceType type
  return (cls, (← instantiateMVars type).getUsedConstants.any (isOwn (← getEnv)))

/-- The instances the command `cmd` declares with `instance`, its type read again in its scope, or
gives or removes with `attribute [instance]`, `@[instance]`, `@[structure_instance]`,
or `@[inherits_structure]`. Inherited constructors obey the same restrictions as
ordinary instances: registration gives no scope exemption. -/
def instanceUses (cmd : Syntax) : CommandElabM (Array InstanceUse) := do
  let mut found := #[]
  if let some decl := cmd.find? (·.isOfKind ``Lean.Parser.Command.instance) then
    let signature := decl[4]
    let (cls?, mentionsOwn) ← runTermElabM fun _ => do
      let saved ← saveState
      try
        Term.elabBinders signature[0].getArgs fun xs => do
          let type ← Term.elabType signature[1][1]
          Term.synthesizeSyntheticMVarsNoPostponing
          instanceClass (← mkForallFVars xs type)
      catch _ => pure (none, false)
      finally saved.restore (restoreInfo := true)
    found := found.push { ref := decl, what := "this declaration", local_ := !decl[0][0].isNone,
                          erased := false, cls?, mentionsOwn }
  for use in attributeUses cmd do
    unless use.name == `instance || use.name == `structure_instance ||
        use.name == `inherits_structure do continue
    for target in use.targets do
      let some c ← liftCoreM <| try some <$> realizeGlobalConstNoOverload target catch _ => pure none
        | continue
      let some info := (← getEnv).find? c | continue
      let (cls?, mentionsOwn) ← liftTermElabM <| instanceClass info.type
      found := found.push { ref := use.ref, what := s!"`{c}`", local_ := use.local_,
                            erased := use.erased, cls?, mentionsOwn,
                            ownInstance := isOwn (← getEnv) c && (← liftCoreM (Lean.Meta.isInstance c)) }
  return found

/-- Whether instances of `cls` change nothing a reader reads: the book's own class; a citation,
which the cited check governs; or plumbing (`ArtaReader.Plumbing`), as `Decidable`, all of whose
instances agree, so that `attribute [local instance] Classical.propDecidable` is `open scoped
Classical`. -/
def isHarmlessClass (env : Environment) (cls : Name) : Bool :=
  isOwn env cls || Cited.isCitedClass env cls || Plumbing.isPlumbingClass env cls

/-- Why the instance `use` changes what existing notation means, if it does: it is removed, or its
class is an existing operation's and it is local or scoped, or about existing types alone. An
instance of the book's own class, or a global one about a notion of the book, as `Zero (LinearMap
V W)`, extends notation to the book's notions. -/
def instanceRefusal (env : Environment) (use : InstanceUse) : Option String := do
  if use.erased then
    return s!"removing the instance {use.what} changes what existing notation means: a book may not"
  let cls ← use.cls?
  if isHarmlessClass env cls then none
  -- A book may change the priority of its own instance, local or scoped too: that decides only
  -- between its own operation and another, as Axler's vector negation against the field's on
  -- the scalars, and adds no meaning to existing notation.
  if use.ownInstance then none
  if use.local_ then
    return s!"{use.what} is a local or scoped instance of `{cls}`, an existing operation's \
      class, which changes what its notation means in this book: a book may not add one. Give \
      the book's own notion the operation in its definition, or use the Almanac's \
      adaptor"
  if use.mentionsOwn then none
  return s!"{use.what} is an instance of `{cls}`, an existing operation's class, about \
    existing types alone, which changes what their notation means: a book may not add one. \
    Define the book's own notion, or use the Almanac"

/-- The refusals of instances of existing operations' classes (`instanceRefusal`). -/
def instanceRefusals (cmd : Syntax) : CommandElabM (Array Refusal) := do
  let env ← getEnv
  return (← instanceUses cmd).filterMap fun use =>
    (instanceRefusal env use).map fun why => { ref := use.ref, applies := .book, message := why }

/-! ## No widened check (I1) -/

/-- The attributes that decide what ArtaReader's checks accept: which tactics close a justification,
with the extensions of `norm_num` and `positivity`, which laws `by identification` uses unnamed,
and which classes' instances are plumbing.
A theory and its procedures, and the plumbing a scope admits, are declared with commands that
only a chunk may run (`arta_theory`, `arta_plumbing`). -/
def registrationAttributes : List Name :=
  [`justification_closer, `justification_structural, `plumbing_class, `norm_num, `positivity,
   `identification_derivation]

/-- The refusals of a book's registrations that would widen what its own check accepts. -/
def registrationRefusals (cmd : Syntax) : Array Refusal :=
  (attributeUses cmd).filterMap fun use =>
    if registrationAttributes.contains use.name then
      some { ref := use.ref, applies := .book, message := s!"a book may not register \
        `{use.name}`: only ArtaReader and the Almanac's chunks decide which tactics and \
        laws close a justification and what instances are structure or plumbing, so that a book \
        cannot widen its own check. Cite the result the tactic would apply, `:= foo x`" }
    else none

/-! ## No hidden automation -/

/-- The attributes that add a fact to what a justification's automation uses unnamed: `simp`,
`aesop`, `ext` and the like. -/
def automationAttributes : List Name :=
  [`simp, `simps, `aesop, `ext, `grind, `gcongr, `fun_prop, `mono, `continuity, `measurability,
   `norm_cast, `push_cast, `field_simps, `bound, `refl, `symm, `trans, `congr,
   `induction_eliminator, `cases_eliminator, `evident]

/-- The refusals of setup that changes what a justification's automation knows: `attribute [local simp] foo`, `@[simp]` on a
book's theorem, a local or scoped instance of any class but a plumbing one, or removing an
automation attribute.
Each makes automation use a fact the reader never sees, a hidden citation, which can carry
structure. A fact a justification uses is named in it, `by simp [foo]`; only the Almanac's chunks register automation. -/
def automationRefusals (cmd : Syntax) : CommandElabM (Array Refusal) := do
  let env ← getEnv
  -- A local or scoped instance, but of a plumbing class, whose instances all agree.
  let instances := (← instanceUses cmd).filterMap fun use =>
    if !use.local_ || use.erased || use.ownInstance ||
        use.cls?.any (Plumbing.isPlumbingClass env ·) then none
    else some { ref := use.ref, applies := .book, message := s!"a book may not make {use.what} \
      a local or scoped instance: instance synthesis, and the automation that uses it, would find \
      it unnamed. Declare the instance where its notion is defined, or name it where it is used" }
  return instances ++ (attributeUses cmd).filterMap fun use =>
    let targets := ", ".intercalate (use.targets.toList.map (s!"`{·.getId}`"))
    let what := if targets.isEmpty then "a declaration" else targets
    if automationAttributes.contains use.name then
      some { ref := use.ref, applies := .book, message := if use.erased then
        s!"a book may not remove `{use.name}` from {what}: that changes what a justification's \
          automation uses, which the reader never sees. Name what a justification uses in it, \
          `by simp only [foo]`" else
        s!"a book may not register {what} with `{use.name}`: a justification's automation \
          would use it without naming it, a citation the reader never sees. Name it where it \
          is used, `by simp [foo]`; only the Almanac's chunks register automation" }
    else none

/-! ## No Lean helper (D2(a)) -/

/-- The first tactic of a tactic block, past its sequence nodes. -/
private partial def firstTactic? (stx : Syntax) : Option Syntax :=
  if stx.isAtom || stx.isMissing then none
  else if #[nullKind, ``Lean.Parser.Tactic.tacticSeq, ``Lean.Parser.Tactic.tacticSeq1Indented,
      ``Lean.Parser.Tactic.tacticSeqBracketed].contains stx.getKind then
    stx.getArgs.findSome? firstTactic?
  else some stx

/-- The Lean declaration commands that may declare a result: `theorem`, Mathlib's `lemma` and
`alias`, and `def`, `abbrev`, `instance` and `opaque`, which declare one when their type is a
proposition. -/
def declaresResults (cmd : Syntax) : Bool :=
  cmd.isOfKind `lemma || leadingKeyword cmd == some "alias" ||
    let decl := Theorems.declaration cmd
    decl.isOfKind ``Lean.Parser.Command.declaration &&
      #[``Lean.Parser.Command.theorem, ``Lean.Parser.Command.definition,
        ``Lean.Parser.Command.abbrev, ``Lean.Parser.Command.instance,
        ``Lean.Parser.Command.opaque].contains decl[1].getKind

/-- The results the command `cmd` declares: each constant whose declaration lies in it and whose
type is a proposition. -/
def resultsDeclaredBy (cmd : Syntax) : CommandElabM (Array Name) := do
  let (some start, some stop) := (cmd.getPos?, cmd.getTailPos?) | return #[]
  let fileMap ← getFileMap
  let (start, stop) := (fileMap.toPosition start, fileMap.toPosition stop)
  let le (a b : Position) : Bool := a.line < b.line || (a.line == b.line && a.column ≤ b.column)
  let mut found := #[]
  for (name, info) in (← getEnv).constants.map₂.toList do
    let some ranges ← findDeclarationRanges? name | continue
    unless le start ranges.range.pos && le ranges.range.endPos stop do continue
    if ← liftTermElabM (Meta.isProp info.type) then found := found.push name
  return found.qsort (·.toString < ·.toString)

/-- Whether the declaration `name`'s value holds no proof at all: a constructor given only data,
as an instance of a field-less marker class, `⟨⟩` (`Arta.Standing.Scalars`), whose proof has no
step to hide. -/
private def holdsNoProof (name : Name) : CommandElabM Bool := do
  let env ← getEnv
  let some value := (match env.find? name with
      | some (.thmInfo info) => some info.value
      | some (.defnInfo info) => some info.value
      | _ => none) | return false
  liftTermElabM <| Meta.lambdaTelescope value fun _ body => do
    let .const c _ := body.getAppFn | return false
    unless env.find? c matches some (.ctorInfo _) do return false
    body.getAppArgs.allM fun arg => return !(← Meta.isProof arg)

/-- The refusals of a result declared after a book's `arta_book` whose proof is not ArtaReader
text (see the module's description), judged for each constant the command declares: a `where`
helper of a theorem proved in ArtaReader is a result of its own. Above that line the module is not
yet known to be a book, and what it declares there is its setup, which no book may cite
(`Prerequisites.setupDeclarations`). -/
def helperRefusals (cmd : Syntax) : CommandElabM (Array Refusal) := do
  unless Prerequisites.libraryKindOf (← getEnv) == some .book do return #[]
  unless declaresResults cmd do return #[]
  let env ← getEnv
  let fileMap ← getFileMap
  -- Where the names of the declarations the command proves in ArtaReader are written.
  let inArta := (Theorems.lower env cmd).filterMap fun lowered =>
    if lowered.block?.any fun block => (firstTactic? block).any (isSentenceSyntax env) then
      lowered.name.getPos?.map fileMap.toPosition
    else none
  let results ← (← resultsDeclaredBy cmd).filterM fun name => do
    if ← holdsNoProof name then return false
    let some ranges ← findDeclarationRanges? name | return true
    return !inArta.contains ranges.selectionRange.pos
  return results.map fun name =>
    { ref := (declaredIdent? cmd).getD cmd, applies := .book
      message := s!"a book holds no result proved in Lean: `{privateToUserName name.eraseMacroScopes}` is not \
        proved by ArtaReader text, so its proof's steps, a case split or an induction among them, \
        are out of the reader's sight, and only its axioms would be checked. Write it as a \
        `Lemma` with its proof in ArtaReader sentences" }

/-! ## Reading a command -/

/-- The refusals of the command `stx`, read after it in its scope, each with the modules it
applies to. -/
def refusalsOf (stx : Syntax) : CommandElabM (Array Refusal) := do
  let mut found := #[]
  for cmd in commandsIn stx do
    found := found ++ (← includeRefusals cmd)
    found := found ++ syntaxRefusals cmd
    found := found ++ (← instanceRefusals cmd)
    found := found ++ registrationRefusals cmd
    found := found ++ (← automationRefusals cmd)
    found := found ++ (← helperRefusals cmd)
  return found

/-- In a book or chunk, from its `arta_book` or `arta_chunk` on, each refusal of a command
of its setup, as an error where it is (`refusalsOf`). The setup above that line, before the
module is known to be one, is read by `arta-lean check`. -/
def linter : Linter where
  name := `arta.setup
  run stx := do
    let some kind := Prerequisites.libraryKindOf (← getEnv) | return
    for refusal in ← refusalsOf stx do
      if refusal.appliesTo kind then logErrorAt refusal.ref refusal.message

initialize addLinter linter

end Arta.Setup
