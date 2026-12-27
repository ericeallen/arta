import ArtaReader
import ArtaReader.Almanac.ElementaryFunctions

/-!
# One meaning for each sign, on generated commands

`Setup.Known.after` refuses each command that gives a sign a second meaning at the type that it names, and the
first formula with any other. `scripts/test_setup.py` checks whole files with one example of each form. This
control states the rule over all of them, for every sign in `operations`, every type of numbers in `numbers` and
every form in `forms`:

* a command, or the next formula with the sign, is refused exactly when `a + b` means something else after the
  command than before, and what it says names the sign and the type. The meaning is read from the formula, as Lean
  elaborates it, and not from the instances that `Meaning.History.second?` asks about, so that the two can disagree;
* each form that gives the sign's own class changes the meaning. One that gives it through a class of the
  file may not: `+` on ℕ stays Lean's beside a class that extends `Add`;
* on a type of the file's own, where the sign has no meaning yet, no command is refused but a `local`
  one, whose meaning would end with its section.

Which signs a function, a pair and a table have is `Meaning.isSignOf`'s to say, and the second control
states its answers.

The last control is about the attributes that a book may write: `Setup.setupAttributes` lists each by the word
that a text has for it, and Lean knows every one of them.
-/

namespace Arta.MeaningControls

open Lean Elab Command

/-- A sign with its class and an operation that is not the usual one. -/
structure Operation where
  cls : String
  sign : String
  value : String

def operations : List Operation :=
  let first := "⟨fun a _ ↦ a⟩"
  let always := "⟨fun _ _ ↦ True⟩"
  [⟨"Add", "+", first⟩, ⟨"Sub", "-", first⟩, ⟨"Mul", "⋅", first⟩, ⟨"Div", "/", first⟩,
   ⟨"LE", "≤", always⟩, ⟨"LT", "<", always⟩]

def numbers : List String := ["ℕ", "ℤ", "ℝ"]

/-- A form in which a book can give an instance: the commands before it, and the one that gives it, for the
class `cls` at the type `type`. -/
structure Form where
  name : String
  /-- Whether it gives the class itself, and not through a class of the file. -/
  direct : Bool := true
  before : Operation → String → List String := fun _ _ => []
  command : Operation → String → String

/-- The definition of the operation, with no instance yet. -/
def plain (op : Operation) (type : String) : String :=
  s!"@[instance_reducible] noncomputable def given : {op.cls} {type} := {op.value}"

def forms : List Form := [
  { name := "instance", command := fun op type => s!"noncomputable instance : {op.cls} {type} := {op.value}" },
  { name := "scoped instance"
    command := fun op type => s!"noncomputable scoped instance : {op.cls} {type} := {op.value}" },
  { name := "attribute on a definition"
    command := fun op type => s!"@[instance_reducible, instance] noncomputable def given : {op.cls} {type} := {op.value}" },
  { name := "attribute after a definition", before := fun op type => [plain op type]
    command := fun _ _ => "attribute [instance] given" },
  { name := "of higher priority", before := fun op type => [plain op type]
    command := fun _ _ => "attribute [instance 2000] given" },
  { name := "an abbreviation", before := fun _ type => [s!"abbrev Other := {type}"]
    command := fun op _ => s!"noncomputable instance : {op.cls} Other := {op.value}" },
  { name := "a class of the file, its operation written with the sign", direct := false
    before := fun op _ => [s!"class Own (α : Type) where\n  own : {op.cls} α",
      s!"instance \{α : Type} [Own α] : {op.cls} α := Own.own"]
    command := fun op type => s!"noncomputable instance : Own {type} := ⟨{op.value}⟩" },
  { name := "a class of the file that extends the sign's", direct := false
    before := fun op _ => [s!"class Own (α : Type) extends {op.cls} α"]
    command := fun op type => s!"noncomputable instance : Own {type} := \{ to{op.cls} := {op.value} }" }]

/-- The command that `text` is. -/
def read (text : String) : CommandElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `command text with
  | .ok stx => return stx
  | .error why => throwError "cannot read{indentD text}\n{why}"

/-- What `a + b` is for a and b of the type `type`, if it means anything, for the sign of `op`. -/
def reading? (op : Operation) (type : String) : CommandElabM (Option Expr) := do
  match Parser.runParserCategory (← getEnv) `term s!"fun a b : {type} ↦ a {op.sign} b" with
  | .error why => throwError why
  | .ok stx => liftTermElabM do
    try some <$> (Term.withoutErrToSorry (Term.elabTermAndSynthesize stx none) >>= instantiateMVars)
    catch _ => return none

/-- What a command did: why it, or the next formula with the sign, is refused in a book, and whether the sign means
something else after it. -/
structure Outcome where
  refusals : Array String
  changed : Bool

/-- Elaborate the commands `before`, then `text`, then a formula with the sign of `op` on `type`, and tell what `text`
did for that sign. The environment is as it was afterwards. -/
def outcomeOf (op : Operation) (type : String) (before : List String) (text : String) :
    CommandElabM Outcome := do
  let saved ← get
  try
    modify ({ · with messages := {} })
    let elaborate (known : Setup.Known) (text : String) : CommandElabM Setup.Known := do
      let (environment, stx) := (← getEnv, ← read text)
      elabCommandTopLevel stx
      if (← get).messages.hasErrors then
        throwError "cannot elaborate{indentD text}\n{← (← get).messages.toList.mapM (·.toString)}"
      known.after environment stx
    let known ← before.foldlM elaborate (.start (← getEnv))
    let older? ← reading? op type
    let known ← elaborate known text
    let newer? ← reading? op type
    let changed ← match older?, newer? with
      | none, _ => pure false
      | some _, none => pure true
      | some older, some newer => liftTermElabM do return !(← Meta.isDefEq older newer)
    let known ← elaborate known s!"def again (a b : {type}) : Prop := (a {op.sign} b) = (a {op.sign} b)"
    return { changed, refusals := known.refusals.filterMap fun refusal =>
      if refusal.appliesTo (some .book) then some refusal.message else none }
  finally set saved

/-- Whether `part` occurs in `text`. -/
def mentions (text part : String) : Bool := (text.splitOn part).length > 1

/-- A type of the file's own, with no operation. -/
structure Quantity where
  amount : ℝ

elab "#check_second_meanings" : command => do
  let mut failures : Array String := #[]
  let mut checked : Nat := 0
  for op in operations do
    for form in forms do
      for type in numbers do
        checked := checked + 1
        let { refusals, changed } ← outcomeOf op type (form.before op type) (form.command op type)
        let what := s!"{form.name}, {op.cls} {type}"
        if form.direct && !changed then failures := failures.push s!"{what}: the meaning is as before"
        let isRefused := refusals.any (mentions · s!"{op.sign} already has a meaning on {type}")
        unless isRefused == changed && isRefused == !refusals.isEmpty do
          failures := failures.push s!"{what}: another meaning is {changed}, and it is refused for {refusals}"
      checked := checked + 1
      let { refusals, .. } ← outcomeOf op "Quantity" (form.before op "Quantity") (form.command op "Quantity")
      unless refusals.isEmpty do
        failures := failures.push s!"{form.name}, {op.cls} Quantity: expected no refusal, found {refusals}"
    let { refusals, .. } ← outcomeOf op "Quantity" [] s!"local instance : {op.cls} Quantity := {op.value}"
    unless refusals.any (mentions · "`local`") do
      failures := failures.push s!"local, {op.cls} Quantity: expected a refusal, found {refusals}"
  unless failures.isEmpty do
    throwError "{failures.size} of {checked} commands:\n{"\n".intercalate failures.toList}"

elab "#check_signs_of_values" : command => liftTermElabM do
  let values ← ["ℕ → ℝ", "Fin 2 → Fin 2 → ℝ", "ℝ × ℝ", "(x : ℝ) → Fin 2 → ℝ"].mapM fun text => do
    match Parser.runParserCategory (← getEnv) `term text with
    | .ok stx => Term.elabType stx
    | .error why => throwError why
  let others := [mkConst ``Nat, mkConst ``Quantity]
  let all := (Meaning.signs.map (·.2)).eraseDups ++ ["=", "a numeral"]
  for sign in all do
    let expected := ["+", "-", "•", "0", "=", "≤"].contains sign
    for type in values do
      unless (← Meaning.isSignOf sign type) == expected do throwError "{sign} on {type}: expected {expected}"
    for type in others do
      unless ← Meaning.isSignOf sign type do throwError "{sign} on {type}: expected a meaning"

/-- A command that gives every attribute on the list, in its order. -/
def everyAttribute : String :=
  "attribute [phrase \"n is small\", ref 1.1, case_name \"zero\" h, premise_name \"h\", operation \"the sum\", \
    application_domain P [0], transcribes f, junk_condition, junk_ok \"why\", degenerate_witness \"why\", \
    fills_proofs, instance, inherits_structure, instance_reducible, reducible, eqns f] small"

elab "#check_listed_attributes" : command => do
  let uses := Setup.attributeUses (← read everyAttribute)
  for use in uses do discard <| Elab.elabAttr use.ref
  let written := uses.toList.map (·.name)
  unless written == Setup.setupAttributes do
    throwError "the list has {Setup.setupAttributes}, and a text gives {written}"

#check_second_meanings
#check_signs_of_values
#check_listed_attributes

end Arta.MeaningControls
