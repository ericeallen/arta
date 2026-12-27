import ArtaReader.Hygiene
import ArtaReader.StandingTable

/-!
# One meaning for each name

**A name in scope is not bound again** (the Definition, 3.2, "Fresh names"), by any sentence that
binds one: a statement's `Let`, `Throughout`, the last sentence of a `Definition`, a proof's `Let`,
`Define` or `Choose`, a claim's range, a `Case`, `, and call this h`, and between the groups of one
sentence.

One function decides it, `meaning?`: given a name and the scope where the text would bind it, what
already has the name there. What has a meaning is a variable, a fact or a definition in scope, a
name that the same heading or sentence has bound before, a standing name that the statement does not
use, or what a `Definition` of the file defines by a name, `c` in `Define c = 5`. A name that no source
can write has no meaning to a reader, so none is ever taken.

The refusal says what already has the name and what to write instead (`refusal`).
-/

namespace Arta.Names

open Lean Meta Elab

/-! ## What has a name -/

/-- What already has a name, where a text would bind it. -/
inductive Meaning where
  /-- A variable, a fact or a definition in scope. -/
  | declared (d : LocalDecl)
  /-- What the same heading or sentence has bound, with the text's own words for it, `x ∈ ℝ`. -/
  | written (words? : Option String)
  /-- What a `Throughout` introduced and the statement does not use, so that its proof's context lacks it. -/
  | unused (introduced : Standing.Introduced)
  /-- A standing definition, which the text writes without its standing variables. -/
  | standing (fixed : Standing.Fixed)
  /-- What a `Definition` of the file defines by this name. -/
  | defined
  deriving Inhabited

/-- What the file's `Definition`s have defined by a name that the text writes, `c` in `Define c = 5`, in order. An
imported chapter's are not among them, so the compiled file does not keep them. -/
initialize definitions : EnvExtension (Array Name) ← registerEnvExtension (pure #[])

/-- Record that a `Definition` of the file has defined `constant` by its name. -/
def addDefinition {m : Type → Type} [MonadEnv m] (constant : Name) : m Unit :=
  modifyEnv (definitions.modifyState · (·.push constant))

/-- A name that the same heading or sentence has bound, with the text's words for it, `x ∈ ℝ`. -/
structure Written where
  name : Name
  words? : Option String := none
  /-- Whether it names a fact, which has no value. -/
  isFact : Bool := false
  deriving Inhabited

/-- Where a text binds a name: the context, the other names in force there, and what the same
heading or sentence has bound so far, latest last. -/
structure Scope where
  context : LocalContext := {}
  /-- What the `Throughout`s in force introduced and the statement does not use. -/
  unused : Array Standing.Introduced := #[]
  /-- The standing definitions in force. -/
  fixed : NameMap Standing.Fixed := {}
  /-- The names that stand for what the file's `Definition`s define. -/
  defined : NameSet := {}
  written : Array Written := #[]
  /-- The variables that an induction, or the cases of a variable, take apart here: a case may go on with their
  names. -/
  takenApart : Array Name := #[]
  deriving Inhabited

/-- Every identifier in `stx`. -/
def identsIn (stx : Syntax) : Array Syntax := Id.run do
  let mut found := #[]
  for x in stx.topDown do
    if x.isIdent then found := found.push x
  return found

/-- Whether a source can write `n`, so that a reader could take it for another. -/
def writable (n : Name) : Bool :=
  !n.hasMacroScopes && !n.isInaccessibleUserName && n matches .str ..

/-- What already has the name `n` in `scope`, if anything does. -/
def meaning? (scope : Scope) (n : Name) : Option Meaning :=
  if !writable n then none
  else if let some binding := scope.written.findRev? (·.name == n) then some (.written binding.words?)
  else match scope.context.findFromUserName? n with
    -- The declaration being proved is no name of its own proof.
    | some d => if d.isAuxDecl then none else some (.declared d)
    | none => (scope.unused.find? (·.name == n)).map .unused <|> (scope.fixed.find? n).map .standing <|>
        if scope.defined.contains n then some .defined else none

/-- `scope` once the text has bound `n`, with its words for it. -/
def Scope.enter (scope : Scope) (n : Name) (words? : Option String := none) (isFact := false) : Scope :=
  { scope with written := scope.written.push { name := n, words?, isFact } }

/-- The scope of `d` where it was bound: what stood before it. -/
def Scope.before (scope : Scope) (d : LocalDecl) : Scope :=
  { scope with context := scope.context.foldl (start := d.index) (init := scope.context) fun context later =>
      context.erase later.fvarId }

/-- The names in force where the text stands, beside those of a context. -/
def namesInForce {m : Type → Type} [Monad m] [MonadEnv m] [MonadOptions m] [MonadResolveName m] : m Scope := do
  let env ← getEnv
  let (options, current, opened) := (← getOptions, ← getCurrNamespace, ← getOpenDecls)
  let short? (constant : Name) : Option Name := do
    let .str _ name := constant | none
    let short := .mkSimple name
    guard <| (ResolveName.resolveGlobalName env options current opened short).contains (constant, [])
    return short
  return { unused := Standing.introducedIn env, fixed := Standing.fixedIn env,
           defined := .ofArray ((definitions.getState env).filterMap short?) }

/-- The scope here: the context, and the other names in force. A heading's context has every standing name, and a
proof's begins with those that its statement uses: one of them that is gone from the context since then was taken
apart by an induction or by cases, whose text goes on with the name. -/
def scopeHere : MetaM Scope := do
  let context ← getLCtx
  let first := ((← firstGoal?).map (·.lctx)).getD context
  let names ← namesInForce
  return { names with
    context, unused := names.unused.filter fun introduced => (first.findFromUserName? introduced.name).isNone }

/-! ## Subscripts -/

/-- The letters that Unicode has below the line, each after the letter it lowers. -/
def lowered : List (String × Char) :=
  [("a", 'ₐ'), ("e", 'ₑ'), ("h", 'ₕ'), ("i", 'ᵢ'), ("j", 'ⱼ'), ("k", 'ₖ'), ("l", 'ₗ'), ("m", 'ₘ'),
   ("n", 'ₙ'), ("o", 'ₒ'), ("p", 'ₚ'), ("r", 'ᵣ'), ("s", 'ₛ'), ("t", 'ₜ'), ("u", 'ᵤ'), ("v", 'ᵥ'),
   ("x", 'ₓ'), ("β", 'ᵦ'), ("γ", 'ᵧ'), ("ρ", 'ᵨ'), ("φ", 'ᵩ'), ("χ", 'ᵪ')]

/-- `name` without its subscript `n`, if it has one: `a` for `aₙ`, and for `a_n`, TeX's spelling. A
prime belongs to the whole (`aₙ'`, `a_n'`). -/
def withoutSubscript? (name n : String) : Option String := do
  if let some below := lowered.lookup n then
    if name.contains below then return name.replace below.toString ""
  let base :: marks := name.splitOn "_" | none
  guard !base.isEmpty
  let isSubscript (mark : String) : Bool := mark.startsWith n && (mark.drop n.length).all (· == '\'')
  let at_ ← marks.findIdx? isSubscript
  let primes := ((marks[at_]?.getD "").drop n.length).toString
  return "_".intercalate ((base ++ primes) :: marks.eraseIdx at_)

/-- Whether `d` is a fact, whose type states what it proves. Where Lean cannot tell, as from a type that it has
not settled, it is taken for a value. -/
def isFact (d : LocalDecl) : MetaM Bool := do
  try isProp d.type catch _ => return false

/-- The first value in `scope` whose name has the name `n` below the line, as `aₙ` and `a_n` have, and
what it means. Each is one name (the Definition, 2.3), so a text that binds the value `n` under it says
nothing of it, though it seems to. A fact is no value: `haₙ` is one about `aₙ`, and in `part_a`, the
fact of a theorem's part, the letter is the part's label. A case of an induction on `n` binds no new `n`,
but goes on with the one that stood beside `aₙ`. -/
def subscripted? (scope : Scope) (n : Name) : MetaM (Option (Name × Meaning)) := do
  if scope.takenApart.contains n then return none
  let n := n.toString (escape := false)
  let has (m : Name) : Bool := writable m && (withoutSubscript? (m.toString (escape := false)) n).isSome
  let written? := (scope.written.find? fun binding => !binding.isFact && has binding.name).map (·.name)
  let declared? ← scope.context.findDeclM? fun d => do
    if has d.userName && !(← isFact d) then return some d.userName else return none
  let unused? := (scope.unused.find? fun introduced => !introduced.isFact && has introduced.name).map (·.name)
  let defined? := scope.defined.toList.find? has
  return do
    let found ← written? <|> declared? <|> unused? <|> defined?
    return (found, ← meaning? scope found)

/-- The name of a value that a text inducts on and does not name, as in `We use strong induction on x + 0`: the
first of these letters that has no meaning in `scope` and that no name there has below the line, if there is one. -/
def forValue? (scope : Scope) : MetaM (Option Name) :=
  [`n, `m, `k, `n', `m', `k'].findM? fun n => do
    return (meaning? scope n).isNone && (← subscripted? scope n).isNone

/-! ## The refusal -/

/-- `d` as a text states it: `x ∈ ℝ`, `f : ℝ → ℝ`, `A ⊆ ℝ`, `d = 2` for a definition, a fact by
its statement; none for a type, or where it does not fit on a line. -/
def statedAs? (d : LocalDecl) : MetaM (Option String) := do
  let name := d.userName.eraseMacroScopes.toString
  let shown (e : Expr) : MetaM String := return (← ppExpr e).pretty 10000
  let type ← instantiateMVars d.type
  let stated ← if ← isProp type then shown type
    else if let some value := d.value? then pure s!"{name} = {← shown value}"
    else if type.isSort then return none
    else if type.isAppOfArity `Set 1 then pure s!"{name} ⊆ {← shown type.appArg!}"
    else if type.isForall then pure s!"{name} : {← shown type}"
    else pure s!"{name} ∈ {← shown type}"
  return if stated.contains '\n' || stated.length > 80 then none else some stated

/-- The words that say what `n` is where it means `m`, if there are any. -/
def Meaning.words? (m : Meaning) (n : Name) : MetaM (Option String) :=
  match m with
  | .declared d => statedAs? d
  | .written words? => return words?
  | .unused introduced => return introduced.words?
  | .standing fixed => do
    return some s!"the standing definition {fixed.meaning (← getCurrNamespace)}"
  | .defined => return some s!"the definition {n.toString (escape := false)}"

/-- What to do where the text wants a name for something else. -/
def otherName : String := "choose another name"

/-- The same, as a sentence. -/
def chooseAnother : String := s!"{otherName.capitalize}."

/-- The refusal of the name `n`, which already means `m`, and `advice`, a sentence that says what to
write instead. -/
def refusal (n : Name) (m : Meaning) (advice := chooseAnother) : MetaM MessageData := do
  let said := match ← m.words? n with
    | some words => s!" ({words})"
    | none => ""
  return m!"{n.toString (escape := false)} already has a meaning here{said}. {advice}"

/-- The refusal of the name `n` under the name `under`, `aₙ`, which means `m` whatever `n` is. -/
def subscriptRefusal (n under : Name) (m : Meaning) : MetaM MessageData := do
  let spelled := under.toString (escape := false)
  let base := (withoutSubscript? spelled (n.toString (escape := false))).getD spelled
  let said := ((← m.words? under).map (s!" ({·})")).getD ""
  return m!"{spelled} already has a meaning here{said}, and {n} does not change it. For a sequence, \
    write `{base} {n}`, where {base} is a function. Otherwise choose another letter for {n}."

/-- Refuse to bind the name `n` at `ref` in `scope`, where it already has a meaning, or where a value's
name has it below the line, unless `n` names a fact (`isFact`). `advice?` says what to write instead;
there is none for a binder inside a sentence, which may take the name of a variable or of what the file
defines (`formulaNamesLinter`), though not that of a standing definition, which its formula could not
tell from the binder's. -/
def refuseBoundName (scope : Scope) (n : Name) (ref : Syntax)
    (advice? : Option String := some chooseAnother) (isFact : MetaM Bool := return false) : MetaM Unit := do
  match meaning? scope n, advice? with
  | none, _ | some (.declared _), none | some (.unused _), none | some .defined, none => pure ()
  | some meaning, _ => throwErrorAt ref (← refusal n meaning (advice?.getD chooseAnother))
  if let some (under, meaning) ← subscripted? scope n then
    unless ← isFact do throwErrorAt ref (← subscriptRefusal n under meaning)

end Arta.Names
