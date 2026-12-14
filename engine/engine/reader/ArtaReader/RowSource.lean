module
public import ArtaReader.RowShape
public import Lean.Data.Json.Parser

/-!
# Manifest Attachment Parser

Parses the declarative manifest-attachment text format (`at [chapter] [decl] { ... }`) used to
attach typeclass `instance` rows, `canonical ... displacing ...` selection rules, `derivation`
path aliases, `relation` class declarations, and `on binder ... { ... }` formal structure recipes
to their owning chapter declarations.

**Map:**
- `Names`, `mentioned`: caller-supplied name resolution hooks and pre-scan for referenced JSON
  identities.
- `Anchor`, `Attachment`, `attachments`: line-oriented grouping of top-level attachment blocks and
  nested `on binder` groups.
- `Formals`, `Item`, `BinderGroup`, `Relation`, `binderGroup`, `relation`, `readItem`: recursive-
  descent parser for individual attachment declarations.
-/
public section
namespace ArtaReader.Canonical.RowSource
open Lean RowAdmission

structure Names where
  term : String → Read Name
  declaration : Name → Read Name
  ordinary : {Γ : Binders} → Context Γ → Name → List (Term Γ) → Read (Term Γ)
  derivation : String → Read Path
  owner : Name → Read Owner

private abbrev Parser := StateT (List String) Read

private def punctuation (c : Char) := "()[]{},:→∀=".toList.contains c

private def tokens (s : String) : Read (List String) := go s.toList [] [] false false
where
  flush (word : List Char) (out : List String) := if word.isEmpty then out else String.ofList word.reverse :: out
  go : List Char → List Char → List String → Bool → Bool → Read (List String)
    | [], word, out, quoted, _ => if quoted then throw "unterminated name component" else pure (flush word out).reverse
    | c :: cs, word, out, true, escaped =>
      if c == '"' && !escaped then go cs [] (String.ofList ((c::word).reverse) :: out) false false
      else go cs (c::word) out true (c == '\\' && !escaped)
    | ':' :: '=' :: cs, word, out, false, _ => go cs [] (":=" :: flush word out) false false
    | c :: cs, word, out, false, _ =>
      if c == '"' then go cs ['"'] (flush word out) true false
      else if c.isWhitespace then go cs [] (flush word out) false false
      else if punctuation c then go cs [] (String.singleton c :: flush word out) false false
      else go cs (c::word) out false false

private def takeToken : Parser String := do
  let t :: ts ← get | throw "unexpected end of row"
  set ts
  return t

private def accept (s : String) : Parser Bool := do
  let t :: ts ← get | return false
  if t != s then return false
  set ts
  return true

private def expect (s : String) : Parser Unit := do
  let got ← takeToken
  unless got == s do throw s!"expected '{s}', found '{got}'"

private def spelling : Parser String := do
  let s ← takeToken
  unless s.toList.head?.any (fun c => c.isAlpha || c.toNat > 127) &&
      s.toList.all (fun c => (c.isAlphanum || c == '_' || c.toNat > 127) && !punctuation c) do
    throw s!"expected a public spelling, found '{s}'"
  return s

private def identity : Parser Name := do
  expect "["
  let component (parent : Name) : Parser Name := do
    match ← liftM (Json.parse (← takeToken)) with
    | .str s => return .str parent s
    | value => return .num parent (← liftM value.getNat?)
  let mut n ← component .anonymous
  while ← accept "," do n ← component n
  expect "]"
  return n

/-- Structured identities mentioned by the pinned source, for preparing the
inert signature. Reading an identity here grants no use of that declaration. -/
def mentioned (source : String) : Read (List Name) := do
  let mut rest ← tokens source
  let mut names := []
  for _ in [:rest.length] do
    match rest with
    | "[" :: x :: _ =>
      if x.startsWith "\"" || x.toNat?.isSome then
        let (n, tail) ← identity.run rest
        names := n :: names
        rest := tail
      else rest := rest.tail!
    | _ :: tail => rest := tail
    | [] => break
  return names.eraseDups

private def sequence (finish : String) (p : Parser α) : Parser (List α) := do
  if ← accept finish then return []
  let mut values := [← p]
  while ← accept "," do values := (← p) :: values
  expect finish
  return values.reverse

/-- Owning `(chapter, declaration)` anchor for a manifest attachment block. -/
structure Anchor where
  chapter : Name
  declaration : Name
  deriving BEq, Hashable, Repr

structure Attachment where
  anchor : Anchor
  /-- A binder group is represented by its opener, its items and its closing brace. -/
  lines : List String

/-- Continuations belong to their preceding item. Nested binder groups have
one explicit brace level, independent of whitespace. -/
def attachments (source : String) : Read (List Attachment) := do
  let mut groups := []
  let mut seen : Std.HashSet Anchor := {}
  let mut anchor : Option Anchor := none
  let mut items : List String := []
  let mut inBinder := false
  for line in source.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty then continue
    if line.startsWith "at " then
      unless anchor.isNone do throw "new anchor before the preceding group ended"
      let parse : Parser Anchor := do
        expect "at"
        let a := (⟨← identity, ← identity⟩ : Anchor)
        expect "{"
        return a
      let (a, []) ← parse.run (← tokens line) | throw "unexpected token after anchor"
      let (duplicate, next) := seen.containsThenInsert a
      if duplicate then throw s!"duplicate anchor {a.declaration}"
      seen := next
      anchor := some a
    else
      let some a := anchor | throw "item outside its declaration group"
      if line == "}" && !inBinder then
        unless !items.isEmpty do throw s!"empty group at {a.declaration}"
        groups := ⟨a,items.reverse⟩ :: groups
        items := []
        anchor := none
      else if line.startsWith "on binder " then
        if inBinder then throw "nested on-binder group"
        inBinder := true
        items := line :: items
      else if line == "}" || ["canonical ", "instance ", "derivation ", "relation ", "synonym ", "term "].any (line.startsWith ·) then
        if line == "}" then inBinder := false
        items := line :: items
      else
        let item :: rest := items | throw s!"unexpected first item: {line}"
        items := (item ++ " " ++ line) :: rest
  unless anchor.isNone do throw "unterminated attachment"
  return groups.reverse

private def localIndex (Γ : Binders) (n : Name) : Option (Var Γ) :=
  (List.finRange Γ.length).find? fun i => (Γ.get i).name == n

private def stop (t : String) := [")", "]", "}", "{", ",", ":", ":=", "→", "displacing"].contains t

private inductive HeadTerm (Γ : Binders) where
  | term (e : Term Γ)
  | named (n : Name)

private def HeadTerm.apply (c : Context Γ) (h : HeadTerm Γ) (args : List (Term Γ)) : Read (Term Γ) :=
  match h with
  | .term e => pure (Term.betaArgs e args)
  | .named n => applyDeclaration c n args

mutual
  private def term (names : Names) (levels : List Name) (fuel : Nat) (ctx : Context Γ) : Parser (Term Γ) := do
    let fuel+1 := fuel | throw "row term exceeds source depth"
    if ← accept "∀" then
      let b : Binder := {name := .str .anonymous (← spelling)}
      expect ":"
      let d ← term names levels fuel ctx
      expect ","
      return .forallE b d (← term names levels fuel (ctx.underBinder b d .default)) .default
    if (← get) matches "(" :: _ :: ":" :: _ then
      expect "("
      let b : Binder := {name := .str .anonymous (← spelling)}
      expect ":"
      let d ← term names levels fuel ctx
      expect ")"
      expect "→"
      return .forallE b d (← term names levels fuel (ctx.underBinder b d .default)) .default
    let h ← atom names levels fuel ctx
    let mut args := []
    while (← get).head?.any (!stop ·) do
      args := (← (← atom names levels fuel ctx).apply ctx []) :: args
    let e ← liftM (h.apply ctx args.reverse)
    if ← accept "→" then
      let b : Binder := {name := .anonymous}
      return .forallE b e (← term names levels fuel (ctx.underBinder b e .default)) .default
    return e

  private def atom (names : Names) (levels : List Name) (fuel : Nat) (ctx : Context Γ) : Parser (HeadTerm Γ) := do
    let fuel+1 := fuel | throw "row atom exceeds source depth"
    if ← accept "(" then
      let e ← term names levels fuel ctx
      expect ")"
      return .term e
    if let some n := (← get).head?.bind String.toNat? then
      let _ ← takeToken
      return .term (.lit (.natVal n))
    let s ← spelling
    if s == "Type" then
      let n := Name.str .anonymous (← spelling)
      unless levels.contains n do throw s!"undeclared universe {n}"
      return .term (.sort (.succ (.param n)))
    if s == "Prop" then return .term (.sort .zero)
    if s == "decl" || s == "row" then
      let n ← identity
      expect "("
      let args ← sequence ")" (term names levels fuel ctx)
      let v ← liftM <| if s == "decl" then names.declaration n >>= (applyDeclaration ctx · args)
                       else names.ordinary ctx n args
      return .term v
    if let some i := localIndex Γ (.str .anonymous s) then return .term (.var i)
    return .named (← liftM (names.term s))
end

structure Formals where
  binders : Binders
  context : Context binders
  witnesses : List (Var binders) := []

private def binder (names : Names) (levels : List Name) (fuel : Nat) (scope : Formals)
    (bracket guard : Bool) : Parser Formals := do
  let b : Binder := {name := .str .anonymous (← spelling)}
  if (localIndex scope.binders b.name).isSome then throw s!"duplicate row binder {b.name}"
  expect ":"
  let d ← term names levels fuel scope.context
  expect (if bracket then "]" else ")")
  let witnesses := scope.witnesses.map Fin.succ
  let ctx ← if guard then liftM (scope.context.underGuard b d)
            else pure (scope.context.underBinder b d (if bracket then .instImplicit else .default))
  return ⟨b :: scope.binders, ctx,
    if guard then witnesses ++ [0] else witnesses⟩

/-- Parsed body of one `instance`, `canonical` selection, or `derivation` line inside an
attachment. -/
inductive Item where
  | ordinary (name : String) (row : Ordinary)
  | selection (row : Selection)
  | derivation (name : String) (path : Path)

private def universeList : Parser (List Name) := do
  unless ← accept "universes" do return []
  expect "("
  let levels := (← sequence ")" spelling).map (Name.str .anonymous)
  unless !levels.isEmpty && levels.eraseDups == levels do throw "empty or duplicate universe"
  return levels

structure BinderGroup where
  levels : List Name
  scope : Formals
  structureBinder : Var scope.binders

def binderGroup (names : Names) (sigs : Signatures) (line : String) : Read BinderGroup := do
  let ts ← tokens line
  let p : Parser BinderGroup := do
    expect "on"
    expect "binder"
    let levels ← universeList
    let mut scope : Formals := ⟨[], .empty sigs, []⟩
    if ← accept "for" then
      while ← accept "(" do scope ← binder names levels (2*ts.length+2) scope false false
    expect "["
    let full ← binder names levels (2*ts.length+2) scope true true
    let [s] := full.witnesses | throw "missing formal structure"
    expect "{"
    return ⟨levels, {full with witnesses := []}, s⟩
  let (g, []) ← p.run ts | throw "unexpected tokens after formal structure"
  return g

structure Relation where
  name : Name
  levels : List Name
  type : Term []
  convention : ClassSignature

def relation (names : Names) (sigs : Signatures) (ns : Name) (line : String) : Read Relation := do
  let ts ← tokens line
  let p : Parser Relation := do
    expect "relation"
    let n := ns.str (← spelling)
    let levels ← universeList
    let mut scope : Formals := ⟨[], .empty sigs, []⟩
    let mut modes := []
    while ← accept "(" do
      scope ← binder names levels (2*ts.length+2) scope false false
      let some i := (List.finRange scope.binders.length).head? | throw "missing relation parameter"
      let d := (scope.context.lookup i).type
      modes := (if d.isAppOf `outParam then Mode.output else if d.isAppOf `semiOutParam then .semiOutput else .input) :: modes
    unless !modes.isEmpty do throw "relation needs parameters"
    expect ":"
    expect "Prop"
    return ⟨n,levels,scope.context.closeType (.sort .zero),⟨modes.reverse,[]⟩⟩
  let (r, []) ← p.run ts | throw "unexpected tokens after relation"
  return r

/-- Resolve one instance, choice or derivation in its actual source prefix.
The instance's public spelling is distinct from its declaring anchor. -/
def readItem (names : Names) (classes : Classes) (sigs : Signatures) (a : Anchor)
    (line : String) (group : Option BinderGroup := none) : Read Item := do
  let ts ← tokens line
  let fuel := ts.length * 2 + 2
  let parse : Parser Item := do
    let kind ← takeToken
    if kind == "derivation" then
      let pub ← spelling
      expect ":="
      let mut path : Path := ⟨← liftM (names.owner (← identity)), []⟩
      while ← accept "then" do path := ⟨← liftM (names.owner (← identity)), path.terminal :: path.preceding⟩
      return .derivation pub path
    unless kind == "canonical" || kind == "instance" do throw s!"expected an instance or canonical row at {a.declaration}"
    let pub ← if kind == "instance" then spelling else pure ""
    let ownLevels ← universeList
    if group.isSome && (!ownLevels.isEmpty || kind != "instance") then throw "a binder recipe uses its formal telescope"
    let levels := group.elim ownLevels (·.levels)
    let mut scope : Formals := group.elim ⟨[], .empty sigs, []⟩ (·.scope)
    if ← accept "for" then
      if group.isSome then throw "binder recipe has another telescope"
      unless (← get).head?.any (["(","["].contains ·) do throw "empty for telescope"
      while (← get).head?.any (["(","["].contains ·) do
        let bracket := (← takeToken) == "["
        scope ← binder names levels fuel scope bracket false
    if ← accept "guards" then
      unless (← get).head? == some "[" do throw "empty guard list"
      while ← accept "[" do scope ← binder names levels fuel scope true true
    let ⟨Γ, ctx, witnesses⟩ := scope
    let h ← liftM (classes.head (← term names levels fuel ctx))
    let guards ← liftM <| witnesses.mapM fun i => do return (⟨← classes.guard (ctx.lookup i).type, i⟩ : DirectedGuard Γ)
    let pattern : Pattern := {binders := Γ, formals := ctx, params := levels, head := h, guards}
    expect ":="
    if kind == "instance" then
      let v ← term names levels fuel ctx
      let id := if v.getAppFn.isConstOf a.declaration then a.declaration else a.chapter.str pub
      return .ordinary pub {pattern with origin := .book a.chapter id, template := v}
    let selected ← liftM (names.derivation (← spelling))
    expect "displacing"
    let firstRival ← liftM (names.derivation (← spelling))
    let mut rivals := []
    while ← accept "," do rivals := (← liftM (names.derivation (← spelling))) :: rivals
    return .selection {pattern with owner := a.declaration, selected, firstRival, rivals := rivals.reverse}
  let (item, []) ← parse.run ts | throw s!"unexpected trailing tokens at {a.declaration}"
  return item

end ArtaReader.Canonical.RowSource
