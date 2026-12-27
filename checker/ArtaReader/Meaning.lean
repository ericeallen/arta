import ArtaReader.Budget
import ArtaReader.Names
import ArtaReader.Opaque
import ArtaReader.Pattern
import ArtaReader.Plumbing
import ArtaReader.SpellingData

/-!
# What already has a meaning may not be given another

`+` has a meaning on ℕ, so no file gives ℕ, or an abbreviation of ℕ, another. It may give `+` a
meaning on a notion of its own, such as the linear maps from V to W, where it has none.

**Signs.** Lean finds what a sign means at a type by a search among instances. So whatever gives it a meaning, a
`Define` sentence, `instance`, an attribute, an `open`, a class that extends the operator's class or a structure's
`written` clause, adds an entry to one table. A numeral, a cast and a topology are instances too, and so are
covered. Two instances that are the same by definition are one meaning, and so are two that differ only in plumbing,
as in how to decide whether two numbers are equal.

Which signs have a meaning is a question about the text, not about Lean (`isSignOf`): Lean multiplies two functions
value by value, but `f ⋅ g` is no sign of Arta's until a text defines it.

**One question.** Many commands can change what a sign means at a type, and some do not show it: when a text adds
two pairs in its own way if the left side has a class, + means something else on ℕ × ℕ from the command on that
gives ℕ this class. So the question is asked where a reader reads the sign (`History.second?`): did it mean
something else before? Lean has found the same since the last instance on which this meaning rests was given, for
what came later was there to be found too, and was not: no text takes one of the library's instances away. So it is
enough to ask what Lean finds without that one. If that is nothing, the text has the first meaning. If it is the
same, the question goes on from there. Anything else is an older meaning, and the formula is refused.

It is asked about each formula of a text, in a statement, a definition or a sentence of a proof, and about each new
instance at its own type, so that most often the command itself is refused. A formula where a class means what it
meant in an earlier one, in a scope with the same instances, asks nothing again (`History.isAsked`). An instance of
low priority that Lean never takes where there was one gives no second meaning: on the scalars, `-v` stays the
negation of numbers. A meaning for every type, as `x ⋅ y = x` for every set X, is refused in the first formula that
has it on ℕ.

The order is that in which a reader meets the texts, and an instance that needs an `open` counts from where its text
gave it. Chapters that do not see each other have no order. Where both give a sign a meaning at a type, each has the
first for its own reader, and a third that sees both can use neither.

**Casts.** Where Lean reads an element of A as one of B, it writes out what the cast does, and the formula no longer
shows which instance gave it (`leavesNoTrace`). So the question is asked where any instance is given, at the types of
each cast that a text gave, and a cast for every type of a class has to name a type of a text (`tooWide?`). What two
casts in a row come to is not asked.

**Letters.** After `Define S(n) = n + 1`, the text `S(3)` is that notation, whatever a variable named S
is. So no text has both where a reader could take the one for the other (`sharedLetters`).

**Limits.** A search that stops at a limit has answered nothing. So it is an error here, and the file has no
verdict (`Setup.stoppedRefusal`). A text may raise these limits, but not lower them (`searchBudgets`).
-/

namespace Arta.Meaning

open Lean Meta

/-! ## Which signs have a meaning -/

/-- What a text writes for the operation of a class. The names of Mathlib's classes are data:
ArtaReader does not import Mathlib. -/
def signs : List (Name × String) := [
  (``Add, "+"), (``HAdd, "+"), (``Sub, "-"), (``HSub, "-"), (``Neg, "-"), (``Mul, "⋅"), (``HMul, "⋅"),
  (``SMul, "•"), (``HSMul, "•"), (``Div, "/"), (``HDiv, "/"), (``Inv, "⁻¹"), (``Pow, "^"), (``HPow, "^"),
  (``Mod, "%"), (``HMod, "%"), (``Dvd, "∣"), (``LE, "≤"), (``LT, "<"), (``Zero, "0"), (``One, "1"),
  (``Membership, "∈"), (``HasSubset, "⊆"), (``HasSSubset, "⊂"), (``Union, "∪"), (``Inter, "∩"),
  (``SDiff, "\\"), (``EmptyCollection, "∅"), (`Norm, "‖·‖"), (`Dist, "the distance"), (`Inner, "⟪·, ·⟫")]

/-- The sign of the class `type` at its arguments: `+` of `Add ℕ`, and 0 of `OfNat ℕ 0`. -/
def signOf? (type : Expr) : Option String :=
  if type.isAppOf ``OfNat then
    if type.getAppArgs[1]?.bind (·.rawNatLit?) == some 0 then "0" else "a numeral"
  else type.getAppFn.constName? >>= (signs.lookup ·)

/-- The signs that a function, a sequence, a pair and a table have: those of a vector space, with = and
≤. Any other, as in `f ⋅ g`, `f⁻¹`, `f < g`, `A = 1` or `‖x‖`, Lean reads value by value, or as a largest
value, where a reader may expect another meaning. It has none until a text defines one. -/
def signsOfValues : List String := ["+", "-", "•", "0", "=", "≤"]

/-- Whether `sign` has a meaning at `type` in Arta's text, when no book has defined one: this is the one
place that says which signs a type has. -/
def isSignOf (sign : String) (type : Expr) : MetaM Bool := do
  let type ← whnfR type
  return signsOfValues.contains sign || !(type.isForall || type.isAppOf ``Prod)

/-- Whether the constant `name` is of a book or a chunk, or of this file. -/
def isOfText (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some index => (Prerequisites.libraries.getState env).contains env.header.moduleNames[index.toNat]!
  | none => true

/-- Lean's own instances from an operation in one type to the one that a sign is: `m + n` is `HAdd.hAdd`. -/
def toSigns : List Name :=
  [``instHAdd, ``instHSub, ``instHMul, ``instHDiv, ``instHMod, ``instHPow, ``instHSMul]

/-- The instance that says what `value` does, past the classes that only hand it on. -/
partial def giver? (env : Environment) (value : Expr) : Option Name := do
  let name ← value.getAppFn.constName?
  if toSigns.contains name then giver? env (← value.getAppArgs.back?)
  else if let some info := env.getProjectionFnInfo? name then
    guard info.fromClass
    giver? env (← value.getAppArgs[info.numParams]?)
  else some name

/-! ## Instances -/

/-- An instance: the class at its arguments, `Add ℕ`, and what is given there. -/
structure Given where
  type : Expr
  value : Expr
  deriving Inhabited

/-- The instance `value` of the class that it has. -/
def givenBy (value : Expr) : MetaM Given :=
  return { type := ← whnfR (← instantiateMVars (← inferType value)), value }

/-- The fields of `inst`'s class at `inst`, without the parents that are fields. -/
def fieldsOf (inst : Given) : MetaM (Array Given) := do
  let env ← getEnv
  let .const cls levels := inst.type.getAppFn | return #[]
  let some info := getStructureInfo? env cls | return #[]
  info.fieldNames.filterMapM fun field => do
    if (isSubobjectField? env cls field).isSome then return none
    let some projection := getProjFnForField? env cls field | return none
    let value := mkAppN (.const projection levels) (inst.type.getAppArgs.push inst.value)
    let type ← inferType value
    return if ← isProp type then none else some { type, value }

/-- Whether `type` is a class that carries data at its arguments, as `Add ℕ` does. -/
def isDataClass (type : Expr) : MetaM Bool := do
  return (← isClass? type).isSome && !type.isForall && !(← isProp type)

/-- What the class of `inst` holds itself, apart from the classes that it brings with it. -/
def ownData (inst : Given) : MetaM (Array Given) := do
  if isStructure (← getEnv) (inst.type.getAppFn.constName?.getD .anonymous) then
    (← fieldsOf inst).filterM fun field => return !(← isDataClass field.type)
  else return #[inst]

/-- `inst`, after every class with data that it brings with it: a ring brings `+`, and a metric space its
topology, through the parents of the class and through its fields that are instances. -/
partial def broughtBy (inst : Given) (found : Array Given := #[]) : MetaM (Array Given) := do
  let type ← whnfR (← instantiateMVars inst.type)
  let inst := { inst with type }
  if found.any (·.type == type) || !(← isDataClass type) then return found
  let .const cls levels := type.getAppFn | return found
  let env ← getEnv
  let mut found := found
  if isStructure env cls then
    for parent in getStructureParentInfo env cls do
      let value := mkAppN (.const parent.projFn levels) (type.getAppArgs.push inst.value)
      found ← broughtBy { type := ← inferType value, value } found
    for field in ← fieldsOf inst do
      found ← broughtBy field found
  return found.push inst

/-- `value`, where one that its type determines stands for each instance in it that is plumbing. Any two of these agree,
though not by definition: two ways to decide whether two numbers are equal make one union of finite sets. -/
def withoutPlumbing (value : Expr) : MetaM Expr := do
  let env ← getEnv
  Meta.transform value (pre := fun e => do
    unless e.isApp do return .continue
    let mut args := e.getAppArgs
    for (param, i) in (← getFunInfoNArgs e.getAppFn args.size).paramInfo.zipIdx do
      unless param.isInstance do continue
      let type ← inferType args[i]!
      if (← isClass? type).any (Plumbing.isPlumbingClass env) then args := args.set! i (← mkSorry type true)
    return .continue (mkAppN e.getAppFn args))

/-- Whether two instances of one class are the same by definition, up to plumbing: what the class holds itself
agrees. What it brings with it is asked about on its own (`broughtBy`). What a declaration spent before leaves the
comparison its whole budget. -/
def same (older newer : Given) : MetaM Answer := do
  if older.value == newer.value then return .yes
  let agree (a b : Given) : MetaM Bool := do
    let (a, b) := (← ownData a, ← ownData b)
    unless a.size == b.size do return false
    (a.zip b).allM fun (x, y) => isDefEq x.value y.value
  withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <| comparing <| withNewMCtxDepth do
    if ← agree older newer then return true
    agree { older with value := ← withoutPlumbing older.value } { newer with value := ← withoutPlumbing newer.value }

/-! ## What Lean finds -/

/-- `type` with the arguments that its class determines from the others left open, so that
`HAdd ℕ ℕ Count` asks what `+` means on ℕ. -/
def withResultsOpen (type : Expr) : MetaM Expr := do
  let .const cls _ := type.getAppFn | return type
  let some results := getOutParamPositions? (← getEnv) cls | return type
  let mut args := type.getAppArgs
  let mut fnType ← inferType type.getAppFn
  for i in [0:args.size] do
    let .forallE _ domain body _ ← whnf fnType | return type
    if results.contains i then args := args.set! i (← mkFreshExprMVar domain)
    fnType := body.instantiate1 args[i]!
  return mkAppN type.getAppFn args

/-- The limits of the searches and comparisons that a question of this module makes, which a text may raise but not
lower. -/
def searchBudgets : List BudgetFloor :=
  [{ option := synthInstance.maxHeartbeats, zeroIsUnlimited := true },
   { option := arta.comparisonHeartbeats, zeroIsUnlimited := true },
   anyInstanceSize]

/-- What Lean finds for the class `type`, in which no type is open: in an instance of at most `size?` parts, if that is
given. A search that stops at a limit is an error, which keeps the limit (`ResourceLimit.ofException?`). -/
def found? (type : Expr) (size? : Option Nat := none) : MetaM (Option Given) := do
  let value? ← withNewMCtxDepth do
    match ← trySynthInstance (← withResultsOpen (← instantiateMVars type)) size? with
    | .some value => some <$> instantiateMVars value
    | .none => return none
    | .undef => throwError "Lean gives no answer about{indentExpr type}\nin which a type is open"
  value?.mapM givenBy

/-- What Lean finds for the class `type` in the environment `env`, which has everything that `type` names. -/
def foundIn? (env : Environment) (type : Expr) : MetaM (Option Given) := do
  let cache := (← getThe Meta.State).cache
  try withEnv env (found? type) finally modifyThe Meta.State ({ · with cache })

/-- Lean's classes of ways from one type to another, out of which it puts one together where a formula needs it. -/
def casts : List Name :=
  [``Coe, ``CoeTC, ``CoeOut, ``CoeOTC, ``CoeHead, ``CoeHTC, ``CoeTail, ``CoeHTCT, ``CoeDep, ``CoeT]

/-- Whether a formula does not show that it takes the instance `name`: Lean writes out what a cast does, and also how it
reads an element as a function or as a type. -/
def leavesNoTrace (name : Name) : MetaM Bool :=
  return (← isClass? (← getConstInfo name).type).any (casts ++ [``CoeFun, ``CoeSort]).contains

/-- `k` of what Lean looks for where a formula uses the class `type`. That is `type` itself, but for a way from A to B:
there it is `CoeT A a B`, for an element a of A, whichever of `casts` a text gives. -/
def asLookedFor {α : Type} (type : Expr) (k : Expr → MetaM α) : MetaM α := do
  let .const cls levels := type.getAppFn | k type
  unless casts.contains cls do return ← k type
  match type.getAppArgs with
  | #[source, target] =>
    withLocalDeclD `a source fun a => k (mkApp3 (.const ``CoeT levels) source a target)
  | args => k (mkAppN (.const ``CoeT levels) args)

/-! ## What a refusal says -/

/-- `e` with each abbreviation of a type in it unfolded, as a search for an instance reads it. -/
def unfoldAbbreviations (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    let .const name _ := e.getAppFn | return .continue
    unless ← isReducible name do return .continue
    unless ← isTypeFormer e do return .continue
    let some unfolded ← unfoldDefinition? e | return .continue
    return .visit unfolded)

/-- The types that the class `type` is about, each once: ℕ in `HAdd ℕ ℕ ℕ`. -/
def typesOf (type : Expr) : MetaM (Array Expr) := do
  let results := type.getAppFn.constName? >>= getOutParamPositions? (← getEnv) |>.getD #[]
  let mut types := #[]
  for (arg, i) in type.getAppArgs.zipIdx do
    if !results.contains i && (← isTypeFormer arg) && !types.contains arg then types := types.push arg
  return types

/-- The class `type` as a reader names it: its sign, or what it is called. -/
def nameOf (type : Expr) : String :=
  let cls := type.getAppFn.constName?.getD .anonymous
  (signOf? type).getD <| match cls with
    | ``NatCast => "the cast of a natural number"
    | ``IntCast => "the cast of an integer"
    | _ => if casts.contains cls then "a cast" else s!"`{privateToUserName cls}`"

/-- The types that the class `type` is about as a reader writes them, `ℕ and ℝ`, with a remark on each that
is an abbreviation, ` (Count is another name for ℕ)`, and the first such name. -/
def shownTypes (type : Expr) : MetaM (String × String × Option String) := do
  let show_ (e : Expr) : MetaM String := return (← ppExpr e).pretty 1000
  let mut shown := #[]
  let mut names := #[]
  for type in ← typesOf type do
    let (name, meant) := (← show_ type, ← show_ (← unfoldAbbreviations type))
    unless shown.contains meant do shown := shown.push meant
    unless name == meant || names.any (·.1 == name) do names := names.push (name, meant)
  let remark := if names.isEmpty then "" else
    s!" ({"; ".intercalate (names.map fun (a, b) => s!"{a} is another name for {b}").toList})"
  return (" and ".intercalate shown.toList, remark, names[0]?.map (·.1))

/-- The one answer to "does this have a meaning?", for the class `inst.type`, which Lean finds to be `inst.value`: one
that a book or a chunk gave counts, and so does one of a class that no sign stands for, as a topology. Any
other is a meaning if Arta's text has the sign (`isSignOf`). -/
def isMeaning (inst : Given) : MetaM Bool := do
  let env ← getEnv
  if (giver? env inst.value).any (isOfText env) then return true
  let some sign := signOf? inst.type | return true
  (← typesOf inst.type).allM (isSignOf sign)

/-- What to do instead of giving the class `type` another meaning: to give it on another type, unless the type is a
text's own, and to use another symbol, if the class has one that the text could change. -/
def insteadOf (type : Expr) : MetaM String := do
  let env ← getEnv
  let hasSymbol := (signOf? type).any (· != "a numeral")
  let isOwn := (← typesOf type).any (·.getAppFn.constName?.any (isOfText env))
  let onAnother := match (← shownTypes type).2.2 with
    | some name => some s!"Define your own type for {name}"
    | none => if isOwn then none else some "Give it a meaning on a type of your own"
  return match onAnother, hasSymbol with
    | some instead, true => s!"{instead}, or use another symbol"
    | some instead, false => instead
    | none, true => "Use another symbol"
    | none, false => "Leave this one out"

/-- Why the class `type`, which has a meaning, may be given no other. `another` tells how it is given one, and
`instead?` what to do instead, if that is not `insteadOf`. -/
def alreadyMessage (type : Expr) (another : String := "") (instead? : Option String := none) : MetaM String := do
  let (types, remark, _) ← shownTypes type
  let place := if types.isEmpty then "" else s!" on {types}"
  let instead ← instead?.elim (insteadOf type) pure
  return s!"{nameOf type} already has a meaning{place}{remark}{another}. {instead}"

/-- Why the class `inst.type` may be given no other meaning than `inst.value`, if it is one (`isMeaning`). -/
def already? (inst : Given) : MetaM (Option String) := do
  if ← isMeaning inst then some <$> alreadyMessage inst.type else return none

/-! ## What the texts gave, in the order in which a reader meets it -/

/-- Where a reader first has the instance that a text gives. -/
inductive Place where
  /-- In the imported text `text`, after `position` others. -/
  | imported (text : Name) (position : Nat)
  /-- In this file, by the command `step` of those that give one. -/
  | here (step : Nat)
  deriving Inhabited

/-- The instances that the search has had up to a place in a file, and which of them texts gave. -/
structure History where
  /-- All of them. One that is taken away stays, as at the end of a section or a namespace: that makes no room for
  another meaning. -/
  table : Instances
  /-- The imported texts, books and chunks, each with those that it sees. -/
  texts : NameMap NameSet
  /-- Where each instance of a text was given, also one that only an `open` lets Lean find, and where this file gave or
  opened one of the library. Any other was there from the start. -/
  places : NameMap Place
  /-- The instances of the imports that only an `open` lets Lean find. -/
  behindOpen : NameMap InstanceEntry
  /-- How many commands of this file gave one. -/
  steps : Nat
  /-- What formulas were asked about: each class at its type, closed over its scope, with the variables there and what
  it means (`History.isAsked`). -/
  asked : PHashMap Expr (Array Expr × Expr) := {}
  deriving Inhabited

/-- `history`, where the instance `entry` has the place `place` if it had none. -/
def History.withPlace (history : History) (place : Place) (entry : InstanceEntry) : History :=
  match entry.globalName? with
  | some name =>
    if history.places.contains name then history else { history with places := history.places.insert name place }
  | none => history

/-- The history of a file whose imports give the environment `env`. -/
def History.start (env : Environment) : History := Id.run do
  let libraries := Prerequisites.libraries.getState env
  let scopes := (instanceExtension.ext.getState env).scopedEntries.map
  let behindOpen : NameMap InstanceEntry := scopes.fold (init := {}) fun found _ entries =>
    entries.foldl (init := found) fun found entry => entry.globalName?.elim found (found.insert · entry)
  let mut history : History :=
    { table := instanceExtension.getState env, texts := {}, places := {}, behindOpen, steps := 0 }
  -- The texts that each module sees. Lean has a module after those that it imports.
  let mut seen : Std.HashMap Name NameSet := {}
  for (module, index) in env.header.moduleNames.zipIdx do
    let texts := env.header.moduleData[index]!.imports.foldl (init := {}) fun texts imported =>
      let texts := (seen.getD imported.module {}).foldl NameSet.insert texts
      if libraries.contains imported.module then texts.insert imported.module else texts
    unless texts.isEmpty do seen := seen.insert module texts
    if libraries.contains module then
      history := { history with texts := history.texts.insert module texts }
      for (entry, position) in (instanceExtension.ext.getModuleEntries env index).zipIdx do
        let entry := match entry with
          | .global entry | .«scoped» _ entry => entry
        history := history.withPlace (.imported module position) entry
  return history

/-- The instances that a command gave, whatever its form: those that the search has in `after` and had
not in `before`, or not with that priority. -/
def instancesGiven (before after : Environment) : Array InstanceEntry :=
  if before.trackedGen == after.trackedGen then #[] else
  let older := (instanceExtension.getState before).instanceNames
  (instanceExtension.getState after).instanceNames.foldl (init := #[]) fun found name entry =>
    if (older.find? name).any (·.priority == entry.priority) then found else found.push entry

/-- `history` after a command of this file that gave the instances `gifts`. An answer to an older formula holds as long
as each of them is new, since that comes after every one asked about. An instance that another text gave, and that
this file opens or gives another priority, can come before. -/
def History.next (history : History) (gifts : Array InstanceEntry) : History :=
  let gifts := gifts.filter fun entry => !entry.globalName?.any fun name =>
    (history.table.instanceNames.find? name).any (·.priority == entry.priority)
  if gifts.isEmpty then history else
  let areNew := gifts.all (·.globalName?.any (!history.places.contains ·))
  let asked := if areNew then history.asked else {}
  gifts.foldl (init := { history with steps := history.steps + 1, asked }) fun history entry =>
    { history.withPlace (.here history.steps) entry with table := addInstanceEntry history.table entry }

/-- Whether an instance at `later` was given where one at `earlier` was there. Two that one command gives have no order,
and neither have those of two texts that do not see each other. -/
def History.isAfter (history : History) (later earlier : Place) : Bool :=
  match later, earlier with
  | .here later, .here earlier => earlier < later
  | .here _, .imported .. => true
  | .imported .., .here _ => false
  | .imported text later, .imported other earlier =>
    if text == other then earlier < later else (history.texts.find? text).any (·.contains other)

/-- The instances with a place on which `value`, which Lean found without the instances `without`, rests, but only
those after which no other of them was given. One of `without` is there only because the type that was asked about
names it. -/
def History.latest (history : History) (value : Expr) (without : PHashSet Name := {}) : Array (Name × Place) :=
  let placed := value.getUsedConstants.filterMap fun name =>
    if without.contains name then none else (history.places.find? name).map ((name, ·))
  placed.filter fun (_, place) => placed.all fun (_, other) => !history.isAfter other place

/-! ## One meaning -/

/-- Whether a meaning of the class `cls` is none that a text could name: of plumbing, any two of which
agree, or of `SizeOf`, by which Lean itself sees that a recursion ends. -/
def isUnnamed (env : Environment) (cls : Name) : Bool :=
  cls == ``SizeOf || Plumbing.isPlumbingClass env cls

/-- What `inst` gives a meaning: its class and those that it brings with it, if they say something themselves. -/
def meaningsOf (inst : Given) : MetaM (Array Given) := do
  let env ← getEnv
  (← broughtBy inst).filterM fun part => do
    if part.type.getAppFn.constName?.any (isUnnamed env) then return false
    return !(← ownData part).isEmpty

/-- A second meaning, for whoever reports it outside the scope in which it was found. -/
structure Second where
  /-- The instance that gives it. -/
  gift : Name
  /-- Why it is refused. -/
  message : String
  /-- The same where `gift` itself stands: its author knows what it gives. -/
  whereGiven : String

/-- Why the class `type` may not have another meaning since the instance `gift`, where `giver` now says what the class
means, and `older?` said it before, if a text did. Where another text gives the second one, neither of the two is
wrong by itself, and a text can only do with one of them: `isBehindOpen` tells which of them it has by an `open`. -/
def second (type : Expr) (giver gift : Name) (older? : Option Name) (isBehindOpen : Name → Bool) : MetaM Second := do
  let env ← getEnv
  let textOf? (name : Name) : Option Name :=
    (env.getModuleIdxFor? name).map (env.header.moduleNames[·.toNat]!)
  let another := s!", and `{privateToUserName giver}` gives it another there"
  let since := if giver == gift then "" else s!", from `{privateToUserName gift}` on"
  let message ← match textOf? gift, older?.map fun older => (older, textOf? older) with
    | none, none | none, some (_, none) => alreadyMessage type (another ++ since)
    | some text, none => alreadyMessage type (another ++ s!" in {text}" ++ since) s!"Do without {text} here"
    | giftText?, some (older, olderText?) =>
      let (types, remark, _) ← shownTypes type
      let place := if types.isEmpty then "" else s!" on {types}{remark}"
      let texts := #[olderText?, giftText?].filterMap id
      let only := match texts.size == 2, isBehindOpen gift, isBehindOpen older with
        | true, true, true => "Open only one of them"
        | true, false, false => "Import only one of them"
        | _, _, _ => "Keep only one of them here"
      if giver == gift then
        let two := (if texts.size == 2 then #[] else #["This file"]) ++ texts.map toString
        pure s!"{" and ".intercalate two.toList} each say what {nameOf type} means{place}. {only}"
      else
        let within (text? : Option Name) : String := (text?.map (s!" in {·}")).getD ""
        alreadyMessage type (within olderText? ++ another ++ within giftText? ++ since)
          s!"Neither is wrong by itself. {only}"
  let from_ ← match older?, older? >>= textOf? with
    | none, _ => pure ""
    | some _, some text => pure s!", from {text}"
    | some older, none =>
      -- The instance that a `Definition` declares stands under the name that it defines, which has a place.
      let ranges? := (← findDeclarationRanges? older) <|> (← findDeclarationRanges? older.getPrefix)
      pure ((ranges?.map fun ranges => s!", from line {ranges.range.pos.line}").getD "")
  return { gift, message, whereGiven := ← alreadyMessage type from_ }

/-- The second meaning that the class `part.type` has where it means `part.value`, if that is one. This one question
decides whether a text gives a symbol a second meaning; the module's description says why it is enough. -/
partial def History.second? (history : History) (part : Given) : MetaM (Option Second) := before part {}
where
  /-- The question from where Lean finds `now`, which is the same as `part`, without the instances `without`. It ends,
  since each time there is one more of these. -/
  before (now : Given) (without : PHashSet Name) : MetaM (Option Second) := do
    let env ← getEnv
    (history.latest now.value without).findSomeM? fun (gift, place) => do
      let without := history.places.foldl (init := without.insert gift) fun without name later =>
        if history.isAfter later place then without.insert name else without
      let table := { history.table with erased := without }
      let some older ← foundIn? (instanceExtension.modifyState env fun _ => table) part.type | return none
      if ← (← same older part).get then return ← before older without
      unless ← isMeaning { older with type := part.type } do return none
      let givenBy? := (history.latest older.value without)[0]?.map (·.1)
      return some (← second part.type ((giver? env part.value).getD gift) gift givenBy? history.behindOpen.contains)

/-- The class `part.type` closed over its scope, and the variables there: those on which `part` or an instance in scope
depends. What Lean finds for a class depends on nothing else in the scope. -/
def closed (part : Given) : MetaM (Expr × Array Expr) := do
  let used := (← getLocalInstances).foldl (collectFVars · ·.fvar) (collectFVars (collectFVars {} part.type) part.value)
  let used ← used.addDependencies
  let variables := (← getLCtx).foldl (init := #[]) fun found decl =>
    if used.fvarSet.contains decl.fvarId then found.push decl.toExpr else found
  let question ← mkLambdaFVars variables part.type (usedLetOnly := false)
  -- A variable of the text that a statement does not use has an open universe there, another one in each statement.
  return ((← abstractMVars question).expr, variables)

/-- Whether a formula asked about the class `part.type` in such a scope, where it is seen to have meant the same as
here. If not, the question is asked again. -/
def History.isAsked (history : History) (part : Given) : MetaM Bool := do
  let (question, variables) ← closed part
  let some (theirs, value) := history.asked.find? question | return false
  return (← same { part with value := value.replaceFVars theirs variables } part).isYes

/-- `history` once a formula asked about the class `part.type`. -/
def History.withAsked (history : History) (part : Given) : MetaM History := do
  let (question, variables) ← closed part
  return { history with asked := history.asked.insert question (variables, part.value) }

/-- The second meaning that one of the classes in `inst` has where a formula uses `inst`, and `history` with what was
asked. -/
def History.secondIn? (history : History) (inst : Given) : MetaM (Option Second × History) := do
  let mut history := history
  for part in ← meaningsOf inst do
    if ← history.isAsked part then continue
    if let some second ← history.second? part then return (some second, history)
    history ← history.withAsked part
  return (none, history)

/-- The second meaning that the instance `gift`, just given, gives where Lean takes it: at the type that it is for, and
at those of each instance of a text that leaves no trace in a formula. -/
def History.secondBy? (history : History) (gift : Name) : MetaM (Option Second) := do
  let untraced ← history.places.foldlM (init := #[]) fun found name _ =>
    return if name != gift && (← leavesNoTrace name) then found.push name else found
  -- The text would pass over an instance of more parts, and take the new one instead.
  let size := synthInstance.maxSize.get (← getOptions)
  withBudgetFloors searchBudgets <| (#[gift] ++ untraced).findSomeM? fun name => do
    let constant ← mkConstWithLevelParams name
    forallTelescopeReducing (← inferType constant) fun args type => do
      (← meaningsOf { type, value := mkAppN constant args }).findSomeM? fun part => asLookedFor part.type fun type => do
        let some now ← found? type size | return none
        unless now.value.getUsedConstants.contains gift do return none
        let some second ← history.second? { now with type } | return none
        return some <| if second.gift == gift then { second with message := second.whereGiven } else second

/-- Why the types `names` may not become other names for their values, as `attribute [reducible]` makes them:
the first instance about one of them whose class meant something else in `before`. Once Count is
another name for ℕ, `+` on Count is that of ℕ. It is said after the words of the attribute. -/
def changedBy? (before : Environment) (names : Array Name) : MetaM (Option String) := do
  let about := (instanceExtension.getState before).instanceNames.foldl (init := #[]) fun found name _ =>
    match before.find? name with
    | some info => if info.type.getUsedConstants.any names.contains then found.push name else found
    | none => found
  withBudgetFloors searchBudgets <| about.findSomeM? fun name => do
    let constant ← mkConstWithLevelParams name
    forallTelescopeReducing (← inferType constant) fun args type => do
      (← meaningsOf { type, value := mkAppN constant args }).findSomeM? fun part => do
        let some older ← foundIn? before part.type | return none
        if let some now ← found? part.type then
          if ← (← same older now).get then return none
        unless ← isMeaning { older with type := part.type } do return none
        let (types, _, name?) ← shownTypes part.type
        let isNow := (name?.map (s!"{·} another name for {types}")).getD s!"it another name for {types}"
        return some s!"makes {isNow}, where {nameOf part.type} has a meaning. Leave it out"

/-- The operation at the head of `term`, `+` on ℕ in `m + n`: its class there, and the instance. -/
def operationOf? (term : Expr) : MetaM (Option Given) := do
  let some operation := term.getAppFn.constName? | return none
  let some info := (← getEnv).getProjectionFnInfo? operation | return none
  unless info.fromClass do return none
  term.getAppArgs[info.numParams]?.mapM givenBy

/-! ## What a command gave -/

/-- Whether the constant `name` is of a book: of an imported one, or of this file. -/
def isOfBook (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some index =>
    (Prerequisites.libraries.getState env).find? env.header.moduleNames[index.toNat]! == some .book
  | none => true

/-- Whether the instance `gift` says something of a notion of a book: its class is a book's, or one of
the types that its class is about names a book's notion when abbreviations are unfolded, or is a
variable that a book's class is supposed of. -/
def isAboutOwnNotion (gift : Name) : MetaM Bool := do
  let own := isOfBook (← getEnv)
  forallTelescopeReducing (← inferType (← mkConstWithLevelParams gift)) fun _ type => do
    let type ← whnfR type
    if type.getAppFn.constName?.any own then return true
    let types ← (← typesOf type).mapM unfoldAbbreviations
    if types.any (·.getUsedConstants.any own) then return true
    let variables := types.foldl collectFVars {}
    (← getLocalInstances).anyM fun supposed => do
      if !own supposed.className then return false
      return (← inferType supposed.fvar).getAppArgs.any fun arg =>
        arg.isFVar && variables.fvarSet.contains arg.fvarId!

/-- What the instance `gift` does, for a message about it: `this says what + means on ℕ`. -/
def whatItSays (gift : Name) : MetaM String := do
  forallTelescopeReducing (← inferType (← mkConstWithLevelParams gift)) fun _ type => do
    let type ← whnfR type
    let (types, remark, _) ← shownTypes type
    return s!"this says what {nameOf type} means on {types}{remark}"

/-- Why a book's setup may not give the instance `gift`, which is about no notion of a book. -/
def notOwnMessage (gift : Name) : MetaM String :=
  return s!"{← whatItSays gift}, which is not a notion of this book, and the reader never sees it. \
    Give it a meaning on a type of your own, or define it in a sentence, `Define …`"

/-- Why a text may not give the instance `gift`, if that is a cast for every type of a class, and no type that it
names is a text's: it could change what a cast of the library means at one of them, and no formula would show it. -/
def tooWide? (gift : Name) : MetaM (Option String) := do
  unless ← leavesNoTrace gift do return none
  let env ← getEnv
  forallTelescopeReducing (← getConstInfo gift).type fun _ type => do
    let types ← (← typesOf (← whnfR type)).mapM unfoldAbbreviations
    if types.all (!·.hasFVar) || types.any (·.getUsedConstants.any (isOfText env)) then return none
    return some s!"{← whatItSays gift} for every type of a class, and a formula does not show which cast it takes. \
      Give a cast from or to a type of your own"

/-! ## What a text says

Only the sentences of a text count here, not the Lean code of a justification. -/

/-- The terms that Lean read in the texts `texts` of one command, without those in the code of a justification. -/
def termsOf (texts : Array Syntax) (trees : PersistentArray Elab.InfoTree) : Array Spelling.Elaborated :=
  let code := texts.flatMap outermostJustifications
  let inCode (stx : Syntax) : Bool := stx.getPos?.any fun place => code.any fun justification =>
    justification.getPos?.any (· ≤ place) && justification.getTailPos?.any (place < ·)
  trees.foldl (init := #[]) fun found tree => tree.foldInfo (init := found) fun ctx info found => match info with
    | .ofTermInfo info => if inCode info.stx then found else found.push { ctx, info }
    | _ => found

/-- The instances that functions in `e` are given, without the parts of one, where `e` is a part of `term`. `StateM`
holds what was looked at before in the same command: a term is a part of the term around it. -/
partial def instancesIn (term : Spelling.Elaborated) (e : Expr) : StateM (Std.HashSet Expr) (Array Expr) := do
  if (← get).contains e then return #[]
  let mctx := term.ctx.mctx
  match e with
  | .mvar id =>
    let id := ((mctx.dAssignment.find? id).map (·.mvarIdPending)).getD id
    let some value := mctx.eAssignment.find? id | return #[]
    modify (·.insert e)
    instancesIn term value
  | .app .. =>
    modify (·.insert e)
    let function := e.getAppFn
    let supposed := ((function.constName? >>= term.ctx.env.find?).map fun info => suppositions 0 info.type #[]).getD #[]
    let mut found ← instancesIn term function
    for (arg, i) in e.getAppArgs.zipIdx do
      if supposed.contains i then
        let inst := (instantiateMVarsCore mctx arg).1
        unless inst.hasExprMVar || inst.hasLooseBVars || (← get).contains inst || !isInScope inst do
          modify (·.insert inst)
          found := found.push inst
      else found := found ++ (← instancesIn term arg)
    return found
  | .lam _ type body _ | .forallE _ type body _ =>
    modify (·.insert e)
    return (← instancesIn term type) ++ (← instancesIn term body)
  | .letE _ type value body _ =>
    modify (·.insert e)
    return (← instancesIn term type) ++ (← instancesIn term value) ++ (← instancesIn term body)
  | .mdata _ e | .proj _ _ e => instancesIn term e
  | _ => return #[]
where
  /-- The places, after the first `i`, of the arguments of a function of the type `type` that are instances. -/
  suppositions (i : Nat) (type : Expr) (found : Array Nat) : Array Nat :=
    match type with
    | .forallE _ _ body info => suppositions (i + 1) body (if info.isInstImplicit then found.push i else found)
    | _ => found
  /-- Whether `term` has each variable of `inst`. A part of `term` that Lean read later can have more. -/
  isInScope (inst : Expr) : Bool := (collectFVars {} inst).fvarIds.all term.info.lctx.contains

/-- Whether the instance `name` leads from a class to one that it extends. That was asked about when the class was
declared: a type has what it leads to from an instance of the class, which was given later. -/
def isWayToParent (env : Environment) (name : Name) : Bool :=
  (getStructureInfo? env name.getPrefix).any (·.parentInfo.any (·.projFn == name))

/-- The instances that `terms`, those of one command, use: each once, with a term that uses it. -/
def usesOf (terms : Array Spelling.Elaborated) : Array (Spelling.Elaborated × Expr) :=
  let start : Array (Spelling.Elaborated × Expr) × Std.HashSet Expr := (#[], {})
  (terms.foldl (init := start) fun (uses, seen) term =>
    let (instances, seen) := (instancesIn term term.info.expr).run seen
    (uses ++ instances.map ((term, ·)), seen)).1

/-- `history` after formulas with the instances `used`, where an `open` inside one, as in
`(open scoped Pointwise in s + t)`, let Lean find an instance that no command had opened. -/
def History.nextAfterUse (history : History) (used : Array Expr) : History :=
  history.next (used.flatMap (·.getUsedConstants.filterMap history.behindOpen.find?))

/-- Whether the instance `inst` of a formula rests on one with a place in `history`. Any other is as it was from the
start. -/
def History.hasPlaced (history : History) (env : Environment) (inst : Expr) : Bool :=
  inst.getUsedConstants.any fun name => history.places.contains name && !isWayToParent env name

/-- What a formula uses, for a message about it: `this uses + on ℕ`. -/
def whatItUses (inst : Expr) : MetaM String := do
  let type := (← givenBy inst).type
  let (types, remark, _) ← shownTypes type
  return s!"this uses {nameOf type} on {types}{remark}"

/-! ## Letters that a notation uses

`S(3)` is a notation whatever S is. So a text that also has a variable S says two things with one letter, if
a reader could take `S(3)` to speak of that variable: a function has a value at 3, and a number a product
with 3. Nobody takes `r(h, x, y)` for a product, so a number r may stand beside it. A text is one
declaration: its statement with its proof, and the standing sentences in whose scope it is read. Only its
sentences count, not the Lean code of a justification. A text that never writes the notation may call any
variable S. -/

/-- The parts of `text`, outermost first, without the Lean code of its justifications. -/
partial def foldText {α : Type} (text : Syntax) (init : α) (f : α → Syntax → α) : α :=
  if text.isOfKind `Arta.justification then init
  else text.getArgs.foldl (fun found part => foldText part found f) (f init text)

/-- The letter that the notation `stx` opens with, S in `S(3)`: what a reader takes for a name. -/
def letterOf? (stx : Syntax) : Option Name := do
  let .atom _ symbol := (← stx.getArgs[0]?) | none
  let symbol := symbol.trimAscii.toString
  let letter := (symbol.dropEnd 1).toString
  guard (Pattern.brackets.any fun (opening, _) => letter ++ opening == symbol)
  guard (!letter.isEmpty && isIdFirst letter.front && letter.all isIdRest)
  return .mkSimple letter

/-- Run `k` in a scope that Lean recorded, with the instances that are there. -/
def inScope {α : Type} (ctx : Elab.ContextInfo) (scope : LocalContext) (k : MetaM α) :
    Elab.Command.CommandElabM α := do
  let answer ← ctx.runMetaM scope <| withBudgetFloors searchBudgets <| Spelling.withRecordedInstances <|
    tryCatchRuntimeEx (Except.ok <$> k) fun error => return .error error
  match answer with
  | .ok value => return value
  | .error error => throw error

/-- The variable that has the name `name` in the scope `scope`: `Names.meaning?` says what a name means
there, a standing definition apart, which is no variable. -/
def variableNamed? (name : Name) (scope : LocalContext) : Option LocalDecl :=
  match Names.meaning? { context := scope, fixed := {} } name with
  | some (.declared x) => some x
  | _ => none

/-- Whether the variable `x` can be applied: a function, or what Lean applies as one, such as a linear map. -/
def canBeApplied (x : LocalDecl) : MetaM Bool := do
  if (← whnf (← instantiateMVars x.type)).isForall then return true
  try return (← coerceToFunction? x.toExpr).isSome catch error => Unanswered.rethrow error; return false

/-- Whether the variable `x` times a term of the type `type` means something. -/
def canBeMultiplied (x : LocalDecl) (type : Expr) : MetaM Bool :=
  withLocalDeclD `t type fun t => Elab.Term.TermElabM.run' do
    try
      let product ← `($(← Elab.Term.exprToSyntax x.toExpr) * $(← Elab.Term.exprToSyntax t))
      discard <| Elab.Term.withoutErrToSorry <| Elab.Term.elabTermAndSynthesize product none
      return true
    catch error => Unanswered.rethrow error; return false

/-- The type of `term`, said of the variables of `scope`: one that is not in scope there stands for the one
with its name, as the variables of a statement do in its proof. -/
def typeIn? (term : Spelling.Elaborated) (scope : LocalContext) :
    Elab.Command.CommandElabM (Option Expr) := do
  let type? ← inScope term.ctx term.info.lctx do
    try some <$> instantiateMVars (← inferType term.info.expr)
    catch error => Unanswered.rethrow error; return none
  return do
    let type ← type?
    guard !type.hasMVar
    let own := (collectFVars {} type).fvarIds
    let others ← own.mapM fun id => do
      if scope.contains id then return .fvar id
      return (← scope.findFromUserName? (← term.info.lctx.find? id).userName).toExpr
    return type.replaceFVars (own.map .fvar) others

/-- How a reader could take the notation `v(t)` to speak of the variable v: as its value at t, or as its
product with t. Or an error stopped the check before it could tell. -/
inductive Reading where
  | application
  | product
  | unknown (why : Exception)
  deriving Inhabited

/-- Why the check could not tell, if it could not. -/
def Reading.unanswered? : Reading → Option Unanswered
  | .unknown why => some (.ofException why)
  | .application | .product => none

/-- A letter that one text writes at the head of a notation, and has for a variable of which a reader could
take the notation to speak. -/
structure SharedLetter where
  letter : Name
  /-- The notation as written, `S(3)`. -/
  notation_ : Syntax
  reading : Reading
  /-- Where the text writes the variable. A standing sentence may have it instead. -/
  variable? : Option Syntax
  deriving Inhabited

/-- What the notation `stx` writes in its brackets, h, x and y in `r(h, x, y)`. -/
def argumentsOf (stx : Syntax) : Array Syntax := stx.getArgs.filter (!·.isAtom)

/-- The letters that the texts `texts` of one command share between a notation and a variable of which a
reader could take it to speak, each once. `terms` are the terms that Lean read there (`termsOf`). -/
def sharedLetters (texts : Array Syntax) (terms : Array Spelling.Elaborated) :
    Elab.Command.CommandElabM (Array SharedLetter) := do
  let parts := texts.foldl (init := #[]) fun found text => foldText text found Array.push
  let notations := parts.filterMap fun part => (letterOf? part).map ((·, part))
  if notations.isEmpty then return #[]
  let letters := notations.foldl (init := #[]) fun found (letter, _) =>
    if found.contains letter then found else found.push letter
  letters.filterMapM fun letter => do
    let written := notations.filterMap fun (head, stx) => if head == letter then some stx else none
    -- Each variable with the letter, with a term in whose scope it is.
    let variables := terms.foldl (init := #[]) fun found term => match variableNamed? letter term.info.lctx with
      | some x => if found.any (·.1.fvarId == x.fvarId) then found else found.push (x, term)
      | none => found
    let shared (reading : Reading) (notation_ : Syntax) : SharedLetter := {
      letter, notation_, reading
      variable? := parts.find? fun part => part.isIdent && part.getId.eraseMacroScopes.getRoot == letter }
    try
      if ← variables.anyM fun (x, place) => inScope place.ctx place.info.lctx (canBeApplied x) then
        return written[0]?.map (shared .application)
      let product? ← written.findM? fun stx => do
        let #[argument] := argumentsOf stx | return false
        let readings := terms.filter fun term =>
          term.info.stx.getPos? == argument.getPos? && term.info.stx.getTailPos? == argument.getTailPos?
        readings.anyM fun term => do
          -- The type of `term` may name variables that are in scope only where `term` stands: ask there first.
          let here := (variableNamed? letter term.info.lctx).toArray.map ((·, term))
          (here ++ variables).anyM fun (x, place) => do
            let some type ← typeIn? term place.info.lctx | return false
            inScope place.ctx place.info.lctx (canBeMultiplied x type)
      return product?.map (shared .product)
    catch why => return written[0]?.map (shared (.unknown why))

/-- The first constant that the syntax `stx` names, as a notation's expansion names what it stands for. -/
partial def constantNamed? (stx : Syntax) : Option Name :=
  match stx with
  | .ident _ _ _ preresolved => preresolved.findSome? fun
    | .decl name _ => some name
    | _ => none
  | .node _ _ args => args.findSome? constantNamed?
  | _ => none

/-- Why one letter may not be both, naming the two places, where the notation comes from, and what else a
reader can take it for. -/
def SharedLetter.message (shared : SharedLetter) : Elab.Command.CommandElabM String := do
  let (env, fileMap) := (← getEnv, ← getFileMap)
  let sourceOf (stx : Syntax) : String := (stx.reprint.getD "").trimAscii.toString
  let line := match shared.notation_.getPos? with
    | some place => s!"line {(fileMap.toPosition place).line} writes"
    | none => "the text writes"
  let expansion? ← try Elab.liftMacroM <| expandMacro? shared.notation_ catch _ => pure none
  let constant := (expansion?.bind constantNamed?).map (s!" for `{privateToUserName ·}`") |>.getD ""
  let source := match env.getModuleIdxFor? shared.notation_.getKind with
    | some index => s!"{env.header.moduleNames[index.toNat]!}"
    | none => "this file"
  let arguments := ", ".intercalate ((argumentsOf shared.notation_).map sourceOf).toList
  let other ← match shared.reading with
    | .application => pure s!"a reader can take it for the variable {shared.letter} applied to {arguments}"
    | .product => pure s!"a reader can take it for the product of {shared.letter} and {arguments}"
    | .unknown why => do
      pure s!"the check cannot tell whether a reader can take it for the variable {shared.letter} \
        ({← why.toMessageData.toString})"
  let place := if shared.variable?.isSome then "for the variable" else
    "in the standing sentence that gives the variable"
  return s!"{shared.letter} already has a meaning here: {line} `{sourceOf shared.notation_}`, a notation{constant} \
    from {source}, and {other}. Choose another letter {place}"

end Arta.Meaning
