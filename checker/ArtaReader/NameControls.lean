import ArtaReader
import ArtaReader.Certify.Certify
import ArtaReader.Almanac.Calculation
import ArtaReader.Almanac.FiniteSums
import ArtaReader.Almanac.IntegerArithmetic
import ArtaReader.Almanac.LeanLibrary.List
import ArtaReader.Almanac.LeanLibrary.Nat
import ArtaReader.Almanac.Logic
import ArtaReader.Almanac.Modular
import ArtaReader.Almanac.Naturals
import ArtaReader.Almanac.Order
import ArtaReader.Almanac.Reals
import ArtaReader.Almanac.Sets

/-!
# Name controls: one meaning for each name

Two rules of the book reader, each on small texts that a reader could write:

* **A name in scope is not bound again**: in a statement, after `Throughout`, in a proof, and
  between the groups of one sentence.
* **A bound is read before its variable is bound**: in `Let N ∈ {j : ℕ | j < N}` the second N is
  not the first.

Beside them stand the two that only look like them, a binder of n under a name with the subscript
n and a sum whose index follows its body; the spelling `Let x ∈ ℝ be such that x > 0`, which the
messages offer, with and without `be`; and the fact of `Let x ∈ S`, which has no name.

Each text is the body of a book of its own. A refused text must be refused where the table says,
by its first error, with the words that the table gives; an accepted one leaves no error, and the
validator and the certificate accept each of its proofs, as `arta-lean check` asks them.
-/

namespace Arta.NameControls

open Lean Elab Command

/-- What the reader must say of a text. -/
inductive Verdict where
  /-- No error, and the validator and the certificate accept its proofs. -/
  | accepted
  /-- An error, the first one at a position where the source goes on with `source`, its words
  containing `words`. -/
  | refused (source words : String)
  /-- The same, and it says nothing else. -/
  | saidOnly (source words : String)

/-- A text, what it is about, and what the reader must say of it. -/
structure Control where
  about : String
  verdict : Verdict
  text : String

/-- An error that reading a text leaves: its place, what the source goes on with there, and its
words. -/
structure Said where
  place : String.Pos.Raw
  rest : String
  words : String

/-- What the validator and the certificate have against the proofs of `command`, which has been
elaborated: nothing, if `arta-lean check` accepts them. The state is put back. -/
def uncertified (command : Syntax) : CommandElabM (Array String) := do
  unless (Validate.theoremBlockIn? (← getEnv) command).isSome do return #[]
  let saved ← get
  try
    let (_, mismatches) ← Validate.validateCommand command
    let differs ← mismatches.mapM fun m => return s!"the validator says: {← m.message.toString}"
    let verdicts ← Certify.Certificates.certifyCommand command
    return differs ++ (verdicts.filter (·.stage != .checked)).map fun v =>
      s!"the certificate stops at {v.stage.name}: {v.why}"
  finally set saved

/-- What a text comes to: the errors of the reader, in the order in which they are said, and what
the validator and the certificate have against its proofs (`uncertified`), asked only of a text that
the reader accepts. -/
structure Outcome where
  said : Array Said
  uncertified : Array String

/-- What reading `text` as a book comes to. A warning is no error, whatever the options of this
file. The state is put back. -/
def outcomeOf (text : String) : CommandElabM Outcome := do
  let opening := "namespace Control\n\narta_book\n"
  let source := s!"{opening}{text}\nend Control\n"
  let input := Parser.mkInputContext source "<name-control>"
  let saved ← get
  -- Read in turn, so that a proof's errors are among the command's messages. The linters begin anew, for the
  -- text's own setup is what they ask about, and not that of this file.
  modify fun s => { s with prevLinterStates := none, scopes := s.scopes.map fun scope =>
    { scope with opts := warningAsError.set (Elab.async.set scope.opts false) false } }
  -- `arta_book` refuses the certificate's module among a book's imports, which this file has.
  let isError (m : Message) : Bool :=
    m.severity == .error && input.fileMap.ofPosition m.pos ≥ opening.rawEndPos
  let read : CommandElabM (MessageLog × Array String) := do
    let mut state : Parser.ModuleParserState := {}
    let mut said : MessageLog := {}
    let mut against : Array String := #[]
    repeat
      let scope ← getScope
      let (command, next, parsed) := Parser.parseCommand input
        { env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace,
          openDecls := scope.openDecls } state {}
      said := said ++ parsed
      if Parser.isTerminalCommand command then break
      -- What the reader asks of a command it asks by its kind.
      if command.isOfKind choiceKind then
        said := said.add { fileName := input.fileName, pos := input.fileMap.toPosition (command.getPos?.getD 0),
                           data := "this command has two readings" }
      -- A command clears the messages of the one before it.
      elabCommandTopLevel command
      said := said ++ (← get).messages
      unless said.toList.any isError do against := against ++ (← uncertified command)
      state := next
    return (said, against)
  try
    let (said, uncertified) ← withReader
      (fun ctx => { ctx with fileName := input.fileName, fileMap := input.fileMap }) read
    let said ← (said.toList.toArray.filter isError).mapM fun m => do
      let place := input.fileMap.ofPosition m.pos
      return { place, rest := String.Pos.Raw.extract source place source.rawEndPos,
               words := ← m.data.toString }
    return { said, uncertified }
  finally set saved

/-- The errors of `outcomeOf`, in the order in which they are said. -/
def saidOf (text : String) : CommandElabM (Array Said) :=
  return (← outcomeOf text).said

/-- Whether what `c`'s text comes to is what the table says; if not, what it comes to instead. The
first error is the first by its place: what is said of a sentence after it has been read comes later
in the log than its place. -/
def problem? (c : Control) : CommandElabM (Option String) := do
  let { said, uncertified } ← outcomeOf c.text
  match c.verdict, (said.insertionSort (·.place < ·.place))[0]? with
  | .accepted, none =>
    return uncertified[0]?.map (s!"the reader accepts it, but {·}")
  | .accepted, some said => return s!"refused: {said.words}"
  | .refused _ words, none | .saidOnly _ words, none => return s!"accepted, though it should say: {words}"
  | .refused source words, some said | .saidOnly source words, some said =>
    if !said.words.contains words then return s!"refused in other words: {said.words}"
    if (c.verdict matches .saidOnly ..) && said.words != words then return s!"says more: {said.words}"
    if !said.rest.startsWith source then
      return s!"refused at another place, before `{(said.rest.take 30).toString}`: {said.words}"
    return none

def accept (about text : String) : Control := { about, verdict := .accepted, text }

def refuse (about source words text : String) : Control :=
  { about, verdict := .refused source words, text }

def refuseSaying (about source words text : String) : Control :=
  { about, verdict := .saidOnly source words, text }

/-! ## A name in scope is not bound again -/

def statements : List Control := [
  refuse "control: this file sees an error" "z, as desired" "Unknown identifier `z`"
"Theorem t
  Let x ∈ ℝ
  Then x = x
Proof
  Then x = z, as desired
    := rfl",
  refuse "a second group after a comma" "x > 0"
    "x already has a meaning here (x ∈ ℝ). To say more about it, write `Let x ∈ ℝ be such that x > 0`."
"Theorem t
  Let x ∈ ℝ, x > 0
  Then x ≥ 1
Proof
  Then x ≥ 1, as desired
    := by omega",
  refuse "a second group after `and`" "x > 0"
    "x already has a meaning here (x ∈ ℝ). To say more about it, write `Let x ∈ ℝ be such that x > 0`."
"Theorem t
  Let x ∈ ℝ and x > 0
  Then x ≥ 1
Proof
  Then x ≥ 1, as desired
    := by omega",
  refuse "a second sentence" "x > 0"
    "x already has a meaning here (x ∈ ℝ). To say more about it, write `Let x ∈ ℝ be such that x > 0`."
"Theorem t
  Let x ∈ ℝ
  Let x > 0
  Then x ≥ 1
Proof
  Then x ≥ 1, as desired
    := by omega",
  refuse "two conditions are joined with ∧" "x < 1"
    "x already has a meaning here (x ∈ ℝ). To say more about it, write `Let x ∈ ℝ be such that x > 0 ∧ x < 1`."
"Theorem t
  Let x ∈ ℝ be such that x > 0
  Let x < 1
  Then x = x
Proof
  Then x = x, as desired
    := rfl",
  refuse "a definition's parameter" "x > 0"
    "x already has a meaning here (x ∈ ℝ). Leave out `x > 0`, or choose another name."
"Definition big
  Let x ∈ ℝ, x > 0
  x is big iff x ≥ 1",
  refuse "a defined function's parameter" "x > 0"
    "x already has a meaning here (x ∈ ℝ). Leave out `x > 0`, or choose another name."
"Definition half
  Let x ∈ ℝ, x > 0
  Define half x = x / 2",
  refuse "a second variable of the same type" "n ∈ ℕ\n  Then"
    "n already has a meaning here (n ∈ ℕ). Choose another name."
"Theorem t
  Let n ∈ ℕ
  Let n ∈ ℕ
  Then n = n
Proof
  Then n = n, as desired
    := rfl",
  refuse "one name for two suppositions" "h\n  Then"
    "h already has a meaning here (a = b). Choose another name."
"Theorem t
  Let a, b, c ∈ ℕ
  Suppose a = b, and call this h
  Suppose b = c, and call this h
  Then b = c
Proof
  By h, b = c, as desired
    := h",
  refuse "a supposition with a variable's name" "h\n  Then"
    "h already has a meaning here (h ∈ ℕ). Choose another name."
"Theorem t
  Let a, h ∈ ℕ
  Suppose a = 2, and call this h
  Then a = 2
Proof
  Then a = 2, as desired
    := ‹a = 2›",
  refuse "a cited result" "x > 0"
    "x already has a meaning here (x ∈ ℝ). To say more about it, write `Let x ∈ ℝ be such that x > 0`."
"Theorem t (cited: Basics, Theorem 1)
  Let x ∈ ℝ, x > 0
  Then x ≥ 1",
  refuse "a structure's parameter" "n > 0"
    "n already has a meaning here (n ∈ ℕ). Leave out `n > 0`, or choose another name."
"Definition Marked (marked set)
  Let n ∈ ℕ and n > 0
  A marked set of size n is a set X together with
    a mark, written mark X ∈ ℕ",
  refuse "a looser condition stands in brackets" "x < 1"
    "x already has a meaning here (x ∈ ℝ). To say more about it, write `Let x ∈ ℝ be such that (x > 0 ∨ x = 0) ∧ x < 1`."
"Theorem t
  Let x ∈ ℝ be such that x > 0 ∨ x = 0
  Let x < 1
  Then x = x
Proof
  Then x = x, as desired
    := rfl",
  refuse "a second structure is no condition" "G be a commutative group"
    "G already has a meaning here (G is a group). Choose another name."
"attribute [local phrase \"G is a group\"] Group
attribute [local phrase \"G is a commutative group\"] CommGroup

example : True := trivial

Theorem t
  Let G be a group
  Let G be a commutative group
  Then G = G
Proof
  Then G = G, as desired
    := rfl",
  refuse "a property of a structure" "G be nontrivial"
    "G already has a meaning here (G is a group). To say more about it, write `Let G be a group such that G is nontrivial`."
"attribute [local phrase \"G is a group\"] Group
attribute [local phrase \"α is nontrivial\"] Nontrivial

example : True := trivial

Theorem t
  Let G be a group
  Let G be nontrivial
  Then G = G
Proof
  Then G = G, as desired
    := rfl",
  refuse "a property of a function" "f be injective"
    "f already has a meaning here (f : ℕ → ℕ). To say more about it, write `Let f : ℕ → ℕ be such that f is injective`."
"attribute [local phrase \"f is injective\"] Function.Injective

example : True := trivial

Theorem t
  Let f : ℕ → ℕ
  Let f be injective
  Then f = f
Proof
  Then f = f, as desired
    := rfl",
  refuse "two names, then a condition on both" "a < b"
    "a already has a meaning here (a ∈ ℝ). To say more about it, write `Let a, b ∈ ℝ be such that a < b`."
"Theorem t
  Let a, b ∈ ℝ and a < b
  Then a = a
Proof
  Then a = a, as desired
    := rfl",
  refuse "two groups, then a condition on both" "a < b"
    "a already has a meaning here (a ∈ ℝ). To say more about it, write `Let a ∈ ℝ and b ∈ ℝ be such that a < b`."
"Theorem t
  Let a ∈ ℝ, b ∈ ℝ, and a < b
  Then a = a
Proof
  Then a = a, as desired
    := rfl",
  refuse "a condition on each of two names" "a, b > 0"
    "a already has a meaning here (a ∈ ℝ). To say more about it, write `Let a, b ∈ ℝ be such that a > 0 ∧ b > 0`."
"Theorem t
  Let a, b ∈ ℝ
  Let a, b > 0
  Then a = a
Proof
  Then a = a, as desired
    := rfl",
  refuse "the first sentence says something of two names" "a < b"
    "a already has a meaning here (a ∈ ℝ). To say more about it, write `Let a, b ∈ ℝ be such that a > 0 ∧ a < b`."
"Theorem t
  Let a, b ∈ ℝ be such that a > 0
  Let a < b
  Then a = a
Proof
  Then a = a, as desired
    := rfl",
  refuse "a condition that names a variable of a later sentence" "x > y"
    "x already has a meaning here (x ∈ ℝ). To say more about it, write `Suppose x > y`. Otherwise choose another name."
"Theorem t
  Let x ∈ ℝ
  Let y ∈ ℝ
  Let x > y
  Then x = x
Proof
  Then x = x, as desired
    := rfl",
  refuse "the variable again, with a condition" "n ∈ ℕ be such that n > 0"
    "n already has a meaning here (n ∈ ℕ). To say more about it, write `Let n ∈ ℕ be such that n > 0`."
"Theorem t
  Let n ∈ ℕ
  Let n ∈ ℕ be such that n > 0
  Then n = n
Proof
  Then n = n, as desired
    := rfl",
  refuseSaying "a fact's name" "h > 0" "h already has a meaning here (a > 0). Choose another name."
"Theorem t
  Let a ∈ ℝ
  Suppose a > 0, and call this h
  Let h > 0
  Then a = a
Proof
  Then a = a, as desired
    := rfl",
  accept "control: another letter"
"Theorem t
  Let x ∈ ℝ
  Let y ∈ ℝ
  Then x + y = y + x
Proof
  Then x + y = y + x, as desired
    := by ring"]

def standing : List Control := [
  refuse "a standing variable, with a condition" "x > 0"
    "x already has a meaning here (x ∈ ℝ). To say more about it, write `Suppose x > 0`. Otherwise choose another name."
"Throughout, let x ∈ ℝ

Theorem t
  Let x > 0
  Then x ≥ 1
Proof
  Then x ≥ 1, as desired
    := by omega",
  refuse "a standing variable, again" "n ∈ ℕ\n  Suppose n = 0"
    "n already has a meaning here (n ∈ ℕ). Leave it out, or choose another name."
"Throughout, let n ∈ ℕ, and suppose n > 0

Definition 1.1 twice
  Define twice = n + n

Theorem t
  Let n ∈ ℕ
  Suppose n = 0
  Then twice > 0
Proof
  By the definition of twice, twice > 0, as desired
    := by unfold twice; omega",
  refuse "a standing variable, again, with a condition" "n ∈ ℕ be such"
    "n already has a meaning here (n ∈ ℕ). To say more about it, write `Suppose n > 0`. Otherwise choose another name."
"Throughout, let n ∈ ℕ

Theorem t
  Let n ∈ ℕ be such that n > 0
  Then n ≥ 1
Proof
  Then n ≥ 1, as desired
    := by omega",
  refuse "a standing variable beside a new one" "n, m ∈ ℕ be such"
    "n already has a meaning here (n ∈ ℕ). Leave it out, or choose another name."
"Throughout, let n ∈ ℕ

Theorem t
  Let n, m ∈ ℕ be such that n > m
  Then n = n
Proof
  Then n = n, as desired
    := rfl",
  refuse "one name for two standing facts" "bound"
    "bound already has a meaning here (0 < a). Choose another name."
"Throughout, let a, b ∈ ℕ, and suppose 0 < a, and call this bound

Throughout, suppose 0 < b, and call this bound

Theorem t
  0 < b
Proof
  By bound, 0 < b, as desired
    := bound",
  refuse "a second `Throughout`" "n ∈ ℤ"
    "n already has a meaning here (n ∈ ℕ). Choose another name."
"Throughout, let n ∈ ℕ

Throughout, let n ∈ ℤ",
  refuse "a second `Throughout` inside the section of the first" "n ∈ ℤ"
    "n already has a meaning here (n ∈ ℕ). End the section of the first `Throughout`, or choose another name."
"section Numbers

Throughout, let n ∈ ℕ

section Integers

Throughout, let n ∈ ℤ

end Integers

end Numbers",
  refuse "a second `Throughout` that says more" "x > 0"
    "x already has a meaning here (x ∈ ℝ). To say more about it, write `Throughout, suppose x > 0`. Otherwise choose another name."
"Throughout, let x ∈ ℝ

Throughout, let x > 0",
  refuse "one `Throughout` that binds a name twice" "x > 0"
    "x already has a meaning here (x ∈ ℝ). To say more about it, write `Throughout, let x ∈ ℝ be such that x > 0`."
"Throughout, let x ∈ ℝ and x > 0",
  refuse "a standing variable that the statement does not use, in its proof" "n ∈ ℕ\n  Then n"
    "n already has a meaning here (n ∈ ℕ). Choose another name."
"Throughout, let n ∈ ℕ, and suppose n > 0

Theorem t
  ∀ m : ℕ, m = m
Proof
  Let n ∈ ℕ
  Then n = n, as desired
    := rfl",
  refuse "the same, chosen" "n ∈ ℕ such" "n already has a meaning here (n ∈ ℕ). Choose another name."
"Throughout, let n ∈ ℕ, and suppose n > 0

Theorem t
  ∃ m : ℕ, m = 0
Proof
  Choose n ∈ ℕ such that n = 0
    := ⟨0, rfl⟩
  Then ∃ m : ℕ, m = 0, as desired
    := ⟨n, ‹n = 0›⟩",
  refuse "the same, defined" "n = 0\n" "n already has a meaning here (n ∈ ℕ). Choose another name."
"Throughout, let n ∈ ℕ, and suppose n > 0

Theorem t
  ∃ m : ℕ, m = 0
Proof
  Define n = 0
  Then n = 0
    := rfl
  Then ∃ m : ℕ, m = 0, as desired
    := ⟨n, ‹n = 0›⟩",
  refuse "a standing fact that the statement does not use, in its proof" "bound\n"
    "bound already has a meaning here (0 < a). Choose another name."
"Throughout, let a ∈ ℕ, and suppose 0 < a, and call this bound

Theorem t
  ∀ m : ℕ, m + 0 = m
Proof
  Let m ∈ ℕ
  Note that m + 0 = m, and call this bound
    := rfl
  By bound, m + 0 = m, as desired
    := bound",
  accept "an induction on a standing variable goes on with its name"
"Throughout, let n ∈ ℕ

Theorem t
  0 + n = n
Proof
  We use induction on n
  Case 0
    Then 0 + 0 = 0, as desired
      := rfl
  Case n + 1
    By the induction hypothesis, 0 + (n + 1) = n + 1, as desired
      := congrArg (fun k ↦ k + 1) ‹0 + n = n›",
  accept "the cases of a standing variable go on with its name"
"Throughout, let n ∈ ℕ

Theorem t
  n = 0 ∨ 0 < n
Proof
  We consider the cases of n
  Case 0
    Then 0 = 0 ∨ 0 < 0, as desired
      := Or.inl rfl
  Case n + 1
    Then n + 1 = 0 ∨ 0 < n + 1, as desired
      := Or.inr (Nat.succ_pos n)",
  accept "a formula takes the letter of a standing variable that the statement does not use"
"Throughout, let n ∈ ℕ

Theorem t
  ∃ m : ℕ, m = 0
Proof
  Then ∃ n : ℕ, n = 0, as desired
    := ⟨0, rfl⟩",
  accept "control: the section of the standing variable has ended, and a proof takes its letter"
"section Numbers

Throughout, let n ∈ ℕ

end Numbers

Theorem t
  ∀ m : ℕ, m = m
Proof
  Let n ∈ ℕ
  Then n = n, as desired
    := rfl",
  accept "control: the section of the first has ended"
"section Numbers

Throughout, let n ∈ ℕ

end Numbers

section Integers

Throughout, let n ∈ ℤ

Theorem t
  n + 0 = n
Proof
  Then n + 0 = n, as desired
    := by ring

end Integers",
  accept "control: the same with another letter"
"Throughout, let n ∈ ℕ, and suppose n > 0

Definition 1.1 twice
  Define twice = n + n

Theorem t
  Let m ∈ ℕ
  Suppose m = 0
  Then twice > 0
Proof
  By the definition of twice, twice > 0, as desired
    := by unfold twice; omega"]

def proofs : List Control := [
  refuse "a `Let` of the statement's own variable" "n ∈ ℕ\n  Then n = n"
    "n already has a meaning here (n ∈ ℕ). Choose another name."
"Theorem t
  Let n ∈ ℕ
  Then ∀ m : ℕ, m = m
Proof
  Let n ∈ ℕ
  Then n = n, as desired
    := rfl",
  refuseSaying "the statement's `Let` again" "n ∈ ℕ\n  Then n + 0"
    "n already has a meaning here (n ∈ ℕ). Leave this sentence out."
"Theorem t
  Let n ∈ ℕ
  Then n + 0 = n
Proof
  Let n ∈ ℕ
  Then n + 0 = n, as desired
    := rfl",
  refuseSaying "the statement's `Let` again, with its condition" "n ∈ ℕ be such"
    "n already has a meaning here (n ∈ ℕ). Leave this sentence out."
"Theorem t
  Let n ∈ ℕ be such that n > 0
  Then n ≥ 1
Proof
  Let n ∈ ℕ be such that n > 0
  Then n ≥ 1, as desired
    := by omega",
  refuseSaying "the statement's variable, with the premise of its conclusion" "x ∈ ℝ be such"
    "x already has a meaning here (x ∈ ℝ). To say more about it, write `Suppose x > 0`."
"Theorem t
  Let x ∈ ℝ
  Then x > 0 → x = x
Proof
  Let x ∈ ℝ be such that x > 0
  Then x = x, as desired
    := rfl",
  refuseSaying "the statement's variable beside the goal's" "n, m ∈ ℕ"
    "n already has a meaning here (n ∈ ℕ). Leave n out."
"Theorem t
  Let n ∈ ℕ
  Then ∀ m : ℕ, n + m = n + m
Proof
  Let n, m ∈ ℕ
  Then n + m = n + m, as desired
    := rfl",
  refuseSaying "a second group of one `Let` that is the goal's premise" "x > 0\n  Then"
    "x already has a meaning here (x ∈ ℝ). To say more about it, write `Let x ∈ ℝ be such that x > 0`."
"Theorem t
  For all x ∈ ℝ such that x > 0, x = x
Proof
  Let x ∈ ℝ and x > 0
  Then x = x, as desired
    := rfl",
  refuse "a `Let` inside a claim" "a ∈ ℕ\n    Then"
    "a already has a meaning here (a ∈ ℕ). Choose another name."
"Theorem t
  Let a ∈ ℕ
  Suppose 0 < a, and call this h
  Then 0 < a ∧ ∀ n : ℕ, n = n
Proof
  We claim that ∀ n : ℕ, n = n
    Let a ∈ ℕ
    Then a = a, as desired
      := rfl
  By h, 0 < a ∧ ∀ n : ℕ, n = n, as desired
    := ⟨h, this⟩",
  refuse "a second group of one `Let`" "x > 0\n  Then"
    "x already has a meaning here (x ∈ ℝ). To say more about it, write `Let x ∈ ℝ be such that x > 0`. Otherwise choose another name."
"Theorem t
  For all x ∈ ℝ, for all y > 0, y = y
Proof
  Let x ∈ ℝ and x > 0
  Then x = x, as desired
    := rfl",
  refuse "a local definition by `Let`" "n = (2 : ℕ)"
    "n already has a meaning here (n ∈ ℕ). Choose another name."
"Theorem t
  Let n ∈ ℕ
  Then ∃ y : ℕ, y = 2
Proof
  Let n = (2 : ℕ)
  Then ∃ y : ℕ, y = 2, as desired
    := ⟨n, rfl⟩",
  refuse "a local definition by `Define`" "a = 2\n  Then"
    "a already has a meaning here (a ∈ ℕ). Choose another name."
"Theorem t
  Let a ∈ ℕ
  Then ∃ x : ℕ, x = 2
Proof
  Define a = 2
  Then ∃ x : ℕ, x = 2, as desired
    := ⟨a, rfl⟩",
  refuse "a definition whose equation has a fact's name" "d = 2\n  Then"
    "d_def already has a meaning here (a = a)."
"Theorem t
  Let a ∈ ℕ
  Then ∃ x : ℕ, x = 2 ∧ a = a
Proof
  We have a = a, and call this d_def
    := rfl
  By d_def, a = a ∧ a = a
    := ⟨d_def, d_def⟩
  Define d = 2
  Then ∃ x : ℕ, x = 2 ∧ a = a, as desired
    := ⟨d, d_def, ‹a = a›⟩",
  refuse "a choice" "n : ℕ such"
    "n already has a meaning here (n ∈ ℕ). Choose another name."
"Theorem t
  Let n ∈ ℕ
  Then ∃ y : ℕ, 3 < y
Proof
  Choose n : ℕ such that 3 < n
    := ⟨4, Nat.lt_succ_self 3⟩
  Then ∃ y : ℕ, 3 < y, as desired
    := ⟨n, this⟩",
  refuse "a choice that says more of its variable" "n > 5 such"
    "n already has a meaning here. To say more about it, write `Choose n ∈ ℕ such that n > 5 ∧ n = 6`."
"Theorem t
  ∃ m : ℕ, m = 6
Proof
  Choose n ∈ ℕ and n > 5 such that n = 6
    := ⟨6, by omega⟩
  Then ∃ m : ℕ, m = 6, as desired
    := ⟨n, ‹n = 6›⟩",
  refuse "a choice that says more of two variables" "a < b such"
    "a already has a meaning here. To say more about it, write `Choose a, b ∈ ℕ such that a < b ∧ a = 5`."
"Theorem t
  ∃ m : ℕ, m = 5
Proof
  Choose a, b ∈ ℕ and a < b such that a = 5
    := ⟨5, 6, by omega⟩
  Then ∃ m : ℕ, m = 5, as desired
    := ⟨a, ‹a = 5›⟩",
  refuse "a choice after a reason that says more" "n > 5 such"
    "n already has a meaning here. To say more about it, write `there exists n ∈ ℕ such that n > 5 ∧ n = 6`."
"Theorem t
  Suppose ∃ m : ℕ, m > 5 ∧ m = 6, and call this h
  Then ∃ m : ℕ, m = 6
Proof
  By h, there exists n ∈ ℕ and n > 5 such that n = 6
    := h
  Then ∃ m : ℕ, m = 6, as desired
    := ⟨n, this.2⟩",
  refuse "`For each` that says more of its variable" "k > 0, define"
    "k already has a meaning here. To say more about it, write `For each k ∈ ℕ such that k > 0`."
"Theorem t
  ∃ g : ℕ → ℕ, g 1 = 1
Proof
  For each k ∈ ℕ and k > 0, define w k = k
  Take w
  Then w 1 = 1, as desired
    := this 1 (by omega)",
  refuse "a range that says more of its variable" "y > 0\n    := by"
    "y already has a meaning here. To say more about it, write `for every y : ℕ such that y > 0`."
"Theorem t
  0 = 0
Proof
  We have y + 0 = y for every y : ℕ and y > 0
    := by simp
  Then 0 = 0, as desired
    := rfl",
  refuse "the same letter chosen twice" "a such that n = 2 ⋅ a"
    "a already has a meaning here (a ∈ ℕ). Choose another name."
"Theorem t
  Let m, n ∈ ℕ
  Suppose ∃ k : ℕ, m = 2 ⋅ k and ∃ k : ℕ, n = 2 ⋅ k
  Then ∃ k : ℕ, n = 2 ⋅ k
Proof
  Choose a such that m = 2 ⋅ a
    := ‹∃ k : ℕ, m = 2 ⋅ k›
  Choose a such that n = 2 ⋅ a
    := ‹∃ k : ℕ, n = 2 ⋅ k›
  Then ∃ k : ℕ, n = 2 ⋅ k, as desired
    := ⟨a, this⟩",
  refuse "a choice after a reason" "n : ℕ such"
    "n already has a meaning here (n ∈ ℕ). Choose another name."
"Theorem t
  Let n ∈ ℕ
  Suppose ∃ m : ℕ, 3 < m, and call this h
  Then ∃ y : ℕ, 3 < y
Proof
  By h, there exists n : ℕ such that 3 < n
    := h
  Then ∃ y : ℕ, 3 < y, as desired
    := ⟨n, this⟩",
  refuse "a supposition with a variable's name" "h\n  By h"
    "h already has a meaning here (h ∈ ℕ). Choose another name."
"Theorem t
  Let p : Prop
  Let h ∈ ℕ
  Then p → p
Proof
  Suppose p, and call this h
  By h, p, as desired
    := h",
  refuse "a claim with a fact's name" "h\n    := h.symm"
    "h already has a meaning here (a = b). Choose another name."
"Theorem t
  Let a, b ∈ ℕ
  Suppose a = b, and call this h
  Then b ≤ a
Proof
  By h, b = a, and call this h
    := h.symm
  By h, b ≤ a, as desired
    := Nat.le_of_eq h",
  accept "control: a case names the variable of its induction again"
"Theorem t
  Let n ∈ ℕ
  Then 0 + n = n
Proof
  We use induction on n
  Case 0
    Then 0 + 0 = 0, as desired
      := rfl
  Case n + 1
    Then 0 + (n + 1) = n + 1, as desired
      := by rw [← Nat.add_assoc, ‹0 + n = n›]",
  accept "control: two blocks may use one letter"
"Theorem t
  (∀ n : ℕ, n = n) ∧ ∀ m : ℕ, 0 + m = m
Proof
  We claim that ∀ n : ℕ, n = n
    Let k ∈ ℕ
    Then k = k, as desired
      := rfl
  We claim that ∀ m : ℕ, 0 + m = m
    Let k ∈ ℕ
    Then 0 + k = k, as desired
      := by omega
  Then (∀ n : ℕ, n = n) ∧ ∀ m : ℕ, 0 + m = m, as desired
    := ⟨‹∀ n : ℕ, n = n›, ‹∀ m : ℕ, 0 + m = m›⟩",
  refuse "the value of a strong induction" "m = l.length"
    "m already has a meaning here (m ∈ ℕ). Choose another name."
"Theorem t
  Let l : List ℕ and m ∈ ℕ
  Suppose m = 7
  Then l.length = l.length
Proof
  We use strong induction on m = l.length
  Then l.length = l.length, as desired
    := rfl",
  refuse "the same under a subscript" "m = l.length"
    "aₘ already has a meaning here (aₘ ∈ ℕ), and m does not change it."
"Theorem t
  Let l : List ℕ and aₘ ∈ ℕ
  Suppose aₘ = 7
  Then l.length = l.length
Proof
  We use strong induction on m = l.length
  Then l.length = l.length, as desired
    := rfl",
  refuse "the same with the name of a standing definition" "m = l.length"
    "m already has a meaning here (the standing definition m c). Choose another name."
"Throughout, let c ∈ ℕ

Definition twice
  Define m = c + c

Theorem t
  Let l : List ℕ
  Then l.length + m = m + l.length
Proof
  We use strong induction on m = l.length
  Then l.length + m = m + l.length, as desired
    := Nat.add_comm _ _",
  -- The certificate names the value n (the Definition's footnote `strong`), which this n is not.
  accept "a value that the text does not name, beside a standing n"
"Throughout, let c ∈ ℕ

Definition twice
  Define n = c + c

Theorem t
  Let l : List ℕ
  Then 0 ≤ l.length + n
Proof
  We use strong induction on l.length
  We consider the cases of l
  Case []
    Then 0 ≤ ([] : List ℕ).length + n, as desired
      := Nat.zero_le _
  Case a :: k
    By the induction hypothesis, 0 ≤ k.length + n
      := ih k.length (by rw [← ‹(a :: k).length = m›, List.length_cons]; omega) k rfl
    Thus 0 ≤ (a :: k).length + n, as desired
      := by rw [List.length_cons]; omega",
  refuse "a function's argument, in a definition by its action" "x = 2 ⋅ x"
    "x already has a meaning here (x ∈ ℕ). Choose another name."
"Theorem t
  Let x ∈ ℕ
  Suppose x = 7
  Then x = 7
Proof
  Define double : ℕ → ℕ by double x = 2 ⋅ x
  Then x = 7, as desired
    := ‹x = 7›",
  accept "control: another letter for the argument"
"Theorem t
  Let x ∈ ℕ
  Suppose x = 7
  Then x = 7
Proof
  Define double : ℕ → ℕ by double y = 2 ⋅ y
  Then x = 7, as desired
    := ‹x = 7›"]

/-! ## The names of a case's fields -/

def cases : List Control := [
  refuse "a field with the name of a variable" "k\n    Then"
    "k already has a meaning here (k ∈ ℕ). Choose another name."
"Theorem t
  Let m, k ∈ ℕ
  Suppose k = 7
  Then m = m
Proof
  We use induction on m
  Case 0
    Then 0 = 0, as desired
      := rfl
  Case succ k
    Then k + 1 = k + 1, as desired
      := rfl",
  refuse "the same, by the case's value" "k + 1\n    Then"
    "k already has a meaning here (k ∈ ℕ). Write `Case n + 1`, with a letter that has none."
"Theorem t
  Let m, k ∈ ℕ
  Suppose k = 7
  Then m = m
Proof
  We use induction on m
  Case 0
    Then 0 = 0, as desired
      := rfl
  Case k + 1
    Then k + 1 = k + 1, as desired
      := rfl",
  refuse "a field with the name of a fact" "hk\n    Then"
    "hk already has a meaning here (k = 7). Choose another name."
"inductive Ev : ℕ → Prop
  | zero : Ev 0
  | step (n : ℕ) (h : Ev n) : Ev (n + 2)

Theorem t
  Let m, k ∈ ℕ
  Suppose Ev m, and call this hm
  Suppose k = 7, and call this hk
  Then m = m
Proof
  We use induction on hm
  Case zero
    Then 0 = 0, as desired
      := rfl
  Case step n hk
    Then n + 2 = n + 2, as desired
      := rfl",
  refuse "one name for two fields" "x\n    Then"
    "x already has a meaning here. Choose another name."
"Theorem t
  Let l : List ℕ
  Suppose l = l
  Then 0 = 0
Proof
  We consider the cases of l
  Case nil
    Then 0 = 0, as desired
      := rfl
  Case cons x x
    Then 0 = 0, as desired
      := rfl",
  refuse "a case of an expression" "k\n    Then"
    "k already has a meaning here (k ∈ ℕ). Choose another name."
"Theorem t
  Let f : ℕ → Option ℕ and k ∈ ℕ
  Suppose k = 7
  Then f 0 = f 0
Proof
  We consider the cases of f 0
  Case none
    Then f 0 = f 0, as desired
      := rfl
  Case some k
    Then f 0 = f 0, as desired
      := rfl",
  refuse "a computation's case" "k + 1, n"
    "k already has a meaning here (k ∈ ℕ). Choose another name."
"def pick : ℕ → ℕ → ℕ
  | 0, b => b
  | a + 1, b => a + b

Theorem t
  Let m, n, k ∈ ℕ
  Then pick m n = pick m n
Proof
  We consider how pick m n was computed
  Case 0, n
    Then n = n, as desired
      := rfl
  Case k + 1, n
    Then k + n = k + n, as desired
      := rfl",
  refuse "a computation's case, the second pattern" "k\n    Then"
    "k already has a meaning here (k ∈ ℕ). Choose another name."
"def pick : ℕ → ℕ → ℕ
  | 0, b => b
  | a + 1, b => a + b

Theorem t
  Let m, n, k ∈ ℕ
  Then pick m n = pick m n
Proof
  We consider how pick m n was computed
  Case 0, k
    Then k = k, as desired
      := rfl
  Case a + 1, b
    Then a + b = a + b, as desired
      := rfl",
  refuse "the same, the subscript of a name in scope" "i\n    Then"
    "aᵢ already has a meaning here (aᵢ ∈ ℝ), and i does not change it."
"def pick : ℕ → ℕ → ℕ
  | 0, b => b
  | a + 1, b => a + b

Theorem t
  Let m, n ∈ ℕ and aᵢ ∈ ℝ
  Then pick m n = pick m n
Proof
  We consider how pick m n was computed
  Case 0, i
    Then i = i, as desired
      := rfl
  Case a + 1, b
    Then a + b = a + b, as desired
      := rfl",
  refuse "`In the case`" "k,"
    "k already has a meaning here (k ∈ ℕ). Choose another name."
"Theorem t
  Let f : ℕ → Option ℕ and k ∈ ℕ
  Suppose k = 7
  Then f 0 = f 0
Proof
  We consider the cases of f 0
  In the case some k,
    Then f 0 = f 0, as desired
      := rfl
  Case none
    Then f 0 = f 0, as desired
      := rfl",
  refuse "`In the case`, where the variable is the case's value" "m,"
    "m already has a meaning here. Choose another name."
"Theorem t
  Let m ∈ ℕ
  Then m = m
Proof
  We consider the cases of m
  In the case succ m,
    Then m = m, as desired
      := rfl
  Case zero
    Then 0 = 0, as desired
      := rfl",
  accept "control: a derivation's case, the names of the derivation and of its index"
"inductive Ev : ℕ → Prop
  | zero : Ev 0
  | step (n : ℕ) (h : Ev n) : Ev (n + 2)

Theorem t
  Let m ∈ ℕ
  Suppose Ev m, and call this hm
  Then m = m
Proof
  We use induction on hm
  Case zero
    Then 0 = 0, as desired
      := rfl
  Case step m hm
    Then m + 2 = m + 2, as desired
      := by rw [‹m = m›]",
  accept "control: a computation's case, the names of its arguments"
"def pick : ℕ → ℕ → ℕ
  | 0, b => b
  | a + 1, b => a + b

Theorem t
  Let m, n ∈ ℕ
  Then pick m n = pick m n
Proof
  We consider how pick m n was computed
  Case 0, n
    Then n = n, as desired
      := rfl
  Case m + 1, n
    Then m + n = m + n, as desired
      := rfl",
  refuse "a value that has the last word of a rule's name" "@Other.zero"
    "this case names none of the rules open here"
"def Other.zero : ℕ := 1

Theorem t
  Let k, m ∈ ℕ
  Then m = m
Proof
  We consider the cases of k
  Case @Other.zero
    Then m = m, as desired
      := rfl
  Case succ j
    Then m = m, as desired
      := rfl",
  accept "control: the rule's own value"
"def Other.zero : ℕ := 1

Theorem t
  Let k, m ∈ ℕ
  Then m = m
Proof
  We consider the cases of k
  Case @Nat.zero
    Then m = m, as desired
      := rfl
  Case succ j
    Then m = m, as desired
      := rfl",
  refuse "a field that the statement fixes" "k h"
    "k already has a meaning here (k ∈ ℕ). The statement fixes this field: write `_`."
"inductive Ev : ℕ → Prop
  | zero : Ev 0
  | step (n : ℕ) (h : Ev n) : Ev (n + 2)

Theorem t
  Let k ∈ ℕ
  Suppose Ev (k + 2), and call this hk
  Then k = k
Proof
  We consider how hk was derived
  Case step k h
    Then k = k, as desired
      := rfl",
  accept "control: such a field is passed over"
"inductive Ev : ℕ → Prop
  | zero : Ev 0
  | step (n : ℕ) (h : Ev n) : Ev (n + 2)

Theorem t
  Let k ∈ ℕ
  Suppose Ev (k + 2), and call this hk
  Then k = k
Proof
  We consider how hk was derived
  Case step _ h
    Then k = k, as desired
      := rfl"]

/-! ## The names of a defining sentence -/

/-- A definition of c. -/
def five : String := "Definition five
  Define c = (5 : ℕ)

"

/-- What is said of another c after `five`. -/
def fiveIsTaken : String := "c already has a meaning here (the definition c). Choose another name."

def definitions : List Control := [
  refuse "a function's argument, a standing variable" "x = 2 ⋅ x"
    "x already has a meaning here (x ∈ ℕ). Choose another name."
"Throughout, let x ∈ ℕ

Definition double
  Define double : ℕ → ℕ by double x = 2 ⋅ x",
  refuse "the variable of a pattern, a standing variable" "n + 1) = 2"
    "n already has a meaning here (n ∈ ℕ). Choose another name."
"Throughout, let n ∈ ℕ

Definition powers
  Define power by power 0 = 1, power (n + 1) = 2 ⋅ power n",
  refuse "one n for the variable of a pattern and for the preamble's, which another equation uses" "n + 1) = count"
    "n already has a meaning here (n ∈ ℕ). Choose another name."
"Definition counts
  Let n ∈ ℕ
  Define count by count 0 = n, count (n + 1) = count n + 1",
  accept "the preamble's variable, which only types the pattern"
"Definition powers
  Let n ∈ ℕ
  Define power by power 0 = 1, power (n + 1) = 2 ⋅ power n",
  accept "control: another letter for the pattern"
"Definition counts
  Let n ∈ ℕ
  Define count by count 0 = n, count (m + 1) = count m + 1",
  refuse "the unique value, a standing variable" "u ∈ ℤ such"
    "u already has a meaning here (u ∈ ℤ). Choose another name."
"Throughout, let u ∈ ℤ

Definition opposite
  Let v ∈ ℤ
  Define opposite v to be the unique u ∈ ℤ such that v + u = 0
Proof of existence and uniqueness
  There is a unique u ∈ ℤ such that v + u = 0, as desired
    := ⟨-v, by omega, fun w h ↦ by omega⟩",
  accept "control: another letter for the unique value"
"Throughout, let u ∈ ℤ

Definition opposite
  Let v ∈ ℤ
  Define opposite v to be the unique w ∈ ℤ such that v + w = 0
Proof of existence and uniqueness
  There is a unique w ∈ ℤ such that v + w = 0, as desired
    := ⟨-v, by omega, fun w h ↦ by omega⟩",
  refuse "a structure's set, a standing variable" "set M"
    "M already has a meaning here. Choose another name."
"open Arta.Almanac.Sets

Throughout, let M be a set

Definition Magma (magma)
  A magma is a set M together with
    a product, written x ⋄ y ∈ M, for x, y ∈ M,
  such that
    (idempotence) for all x ∈ M, x ⋄ x = x",
  refuse "a structure's set, the preamble's variable" "set n"
    "n already has a meaning here (n ∈ ℕ). Choose another name."
"Definition Magma (magma)
  Let n ∈ ℕ
  A magma of order n is a set n together with
    a product, written x ⋄ y ∈ n, for x, y ∈ n",
  refuse "a kind of map, its function a standing variable" "function T"
    "T already has a meaning here (T : ℕ → ℕ). Choose another name."
"Throughout, let T : ℕ → ℕ

Definition Additive (additive map)
  An additive map is a function T : ℕ → ℕ such that
    (additivity) for all x, y ∈ ℕ, T (x + y) = T x + T y",
  accept "control: another letter for the function"
"Throughout, let T : ℕ → ℕ

Definition Additive (additive map)
  An additive map is a function S : ℕ → ℕ such that
    (additivity) for all x, y ∈ ℕ, S (x + y) = S x + S y",
  refuse "an operation of a structure, a standing variable" "d x y"
    "d already has a meaning here (d ∈ ℕ). Choose another name."
"Throughout, let d ∈ ℕ

Definition Spaced (spaced set)
  A spaced set is a set X together with
    a distance, written d x y ∈ ℕ, for x, y ∈ X,
  such that
    (symmetry) for all x, y ∈ X, d x y = d y x",
  refuse "an element of a structure, a standing variable" "(identity) there is an element e"
    "e already has a meaning here (e ∈ ℕ). Choose another name."
"Throughout, let e ∈ ℕ

Definition Unital (unital magma)
  A unital magma is a set M together with
    a product, written x ⋄ y ∈ M, for x, y ∈ M,
  such that
    (identity) there is an element e ∈ M such that ∀ x : M, x ⋄ e = x;
    (inverse) for all x ∈ M, ∃ y : M, x ⋄ y = e",
  accept "a range in a structure takes the letter of a standing variable"
"Throughout, let x ∈ ℕ

Definition Magma (magma)
  A magma is a set M together with
    a product, written x ⋄ y ∈ M, for x, y ∈ M,
  such that
    (idempotence) for all x ∈ M, x ⋄ x = x",
  refuse "the variable of a smallest set, a standing variable" "n ∈ ℕ such"
    "n already has a meaning here (n ∈ ℕ). Choose another name."
"Throughout, let n ∈ ℕ

Definition greedy
  The n ∈ ℕ such that n is greedy form the smallest set such that
    (base) 0 is greedy;
    (step) if m is greedy, then (m + 3) is greedy",
  accept "control: another letter for the variable of a smallest set"
"Throughout, let n ∈ ℕ

Definition greedy
  The k ∈ ℕ such that k is greedy form the smallest set such that
    (base) 0 is greedy;
    (step) if m is greedy, then (m + 3) is greedy",
  refuse "a letter that the file defines, in a heading" "c ∈ ℕ\n  Then c" fiveIsTaken <| five ++
"Theorem t
  Let c ∈ ℕ
  Then c = c
Proof
  Then c = c, as desired
    := rfl",
  refuse "the same with a condition" "c ∈ ℕ be such" fiveIsTaken <| five ++
"Theorem t
  Let c ∈ ℕ be such that c > 0
  Then c ≥ 1
Proof
  Then c ≥ 1, as desired
    := by omega",
  refuse "a letter that the file defines, in a proof" "c ∈ ℕ\n  Then c" fiveIsTaken <| five ++
"Theorem t
  ∀ m : ℕ, m = m
Proof
  Let c ∈ ℕ
  Then c = c, as desired
    := rfl",
  refuse "a letter that the file defines, in a `Throughout`" "c ∈ ℕ\n" fiveIsTaken <| five ++
"Throughout, let c ∈ ℕ",
  refuse "a letter that the file defines, in another definition's preamble" "c ∈ ℕ\n  Define" fiveIsTaken <| five ++
"Definition twice
  Let c ∈ ℕ
  Define twice c = c + c",
  refuse "a letter that the file defines, for a function's argument" "c = 2" fiveIsTaken <| five ++
"Definition double
  Define double : ℕ → ℕ by double c = 2 ⋅ c",
  refuse "a function that the file defines by its formula" "double ∈ ℕ"
    "double already has a meaning here (the definition double). Choose another name."
"Definition twice
  Define double : ℕ → ℕ by double k = 2 ⋅ k

Theorem t
  Let double ∈ ℕ
  Then double = double
Proof
  Then double = double, as desired
    := rfl",
  refuse "a function that the file defines by recursion" "power ∈ ℕ"
    "power already has a meaning here (the definition power). Choose another name."
"Definition powers
  Let n ∈ ℕ
  Define power by power 0 = 1, power (n + 1) = 2 ⋅ power n

Theorem t
  Let power ∈ ℕ
  Then power = power
Proof
  Then power = power, as desired
    := rfl",
  accept "a formula takes a letter that the file defines" <| five ++
"Theorem t
  ∀ c : ℕ, c = c
Proof
  Let m ∈ ℕ
  Then m = m, as desired
    := rfl",
  accept "control: the namespace of the definition has ended" <|
"namespace Numbers

" ++ five ++
"end Numbers

Theorem t
  Let c ∈ ℕ
  Then c = c
Proof
  Then c = c, as desired
    := rfl",
  accept "control: the title of a definition, which defines another name" <| five ++
"Theorem t
  Let five ∈ ℕ
  Then five = five
Proof
  Then five = five, as desired
    := rfl",
  refuse "the defined name for its own argument" "double = 2" "`double` is repeated"
"Definition double
  Define double : ℕ → ℕ by double double = 2 ⋅ double"]

/-! ## The other forms of a sentence that bind a name

Each form in a proof under `Let k ∈ ℕ`, twice: refused where it binds k again, and accepted with another letter. -/

/-- A form of a sentence that binds a name: what follows the name where the form binds it, the claim of the theorem, and
its proof with the name `x` there. -/
structure Form where
  about : String
  after : String
  claim : String
  proof : String → String

def forms : List Form := [
  { about := "the index of `For each`"
    after := " : ℕ, choose"
    claim := "∃ f : ℕ → ℕ, ∀ j : ℕ, f j = j + 1"
    proof := fun x => s!"  For each {x} : ℕ, choose f {x} such that f {x} = {x} + 1
    := fun {x} ↦ ⟨{x} + 1, rfl⟩
  Take f
  Then ∀ j : ℕ, f j = j + 1, as desired
    := this" },
  { about := "the function that `For each j, choose` chooses"
    after := " j such that"
    claim := "∃ f : ℕ → ℕ, ∀ j : ℕ, f j = j + 1"
    proof := fun x => s!"  For each j : ℕ, choose {x} j such that {x} j = j + 1
    := fun j ↦ ⟨j + 1, rfl⟩
  Take {x}
  Then ∀ j : ℕ, {x} j = j + 1, as desired
    := this" },
  { about := "the function that `For each j, define` defines"
    after := " j = j + 1"
    claim := "∃ f : ℕ → ℕ, ∀ j : ℕ, f j = j + 1"
    proof := fun x => s!"  For each j : ℕ, define {x} j = j + 1
  Take {x}
  Then ∀ j : ℕ, {x} j = j + 1, as desired
    := this" },
  { about := "the argument in `Define f x = e`"
    after := " = "
    claim := "∃ f : ℕ → ℕ, ∀ j : ℕ, f j = j + 1"
    proof := fun x => s!"  Define f {x} = {x} + 1
  Take f
  Then ∀ j : ℕ, f j = j + 1, as desired
    := this" },
  { about := "the variable of `If x such that p`"
    after := " such that"
    claim := "0 + 1 = 1"
    proof := fun x => s!"  If {x} such that {x} = 0, then {x} + 1 = 1
    := by omega
  Then 0 + 1 = 1, as desired
    := this 0 rfl" },
  { about := "the variable of `We use induction on k, proving p`"
    after := ", proving"
    claim := "k = k"
    proof := fun x => s!"  We use induction on {x}, proving {x} = {x} for {x} = 0, …, k
  Case 0
    Then 0 = 0, as desired
      := rfl
  Case j + 1
    Then j + 1 = j + 1, as desired
      := rfl
  Then k = k, as desired
    := rfl" },
  { about := "the size in `We use strong induction on the size m of l`"
    after := " of l"
    claim := "∀ l : List ℕ, l = l"
    proof := fun x => s!"  Let l : List ℕ
  We use strong induction on the size {x} of l
  We consider the cases of l
  Case []
    Then ([] : List ℕ) = [], as desired
      := rfl
  Case a :: r
    By the induction hypothesis, r = r
      := ih (sizeOf r) (by rw [← ‹sizeOf (a :: r) = {x}›, List.cons.sizeOf_spec]; omega) r rfl
    Hence a :: r = a :: r, as desired
      := congrArg (fun s ↦ a :: s) this" },
  { about := "the unique value of `Define v to be the unique u`"
    after := " ∈ ℕ such that"
    claim := "∃ j : ℕ, j = 0"
    proof := fun x => s!"  Define v to be the unique {x} ∈ ℕ such that {x} = 0
    := ⟨0, rfl, fun _ h ↦ h⟩
  Take v
  Then v = 0, as desired
    := this" }]

def boundByForms : List Control :=
  forms.flatMap fun form =>
    let text (x : String) : String := s!"Theorem t\n  Let k ∈ ℕ\n  Then {form.claim}\nProof\n{form.proof x}"
    [refuse form.about s!"k{form.after}" "k already has a meaning here (k ∈ ℕ). Choose another name." (text "k"),
     accept s!"control: another letter for {form.about}" (text "w")]

/-! ## Ranges -/

def ranges : List Control := [
  refuse "a reason, then a range of a name in scope is about a new one" "‹y = 2›]" "y✝ = 2"
"Theorem t
  Let y ∈ ℕ
  Suppose y = 2
  Suppose y > 0
  Then y ⋅ y = y ⋅ 2
Proof
  Because y = 2, y ⋅ y = y ⋅ 2 for every y such that y > 0
    := by rw [‹y = 2›]
  By this, y ⋅ y = y ⋅ 2, as desired
    := this ‹y > 0›",
  refuse "a consequence for a name in scope is about a new one" "‹y = 2›]" "y✝ = 2"
"Theorem t
  Let y ∈ ℕ
  Suppose y + 1 = 3, and call this h
  Suppose y > 0
  Then y ⋅ y = y ⋅ 2
Proof
  By h, y = 2
    := by omega
    which implies that y ⋅ y = y ⋅ 2 for every y such that y > 0
      := by rw [‹y = 2›]
  By this, y ⋅ y = y ⋅ 2, as desired
    := this ‹y > 0›",
  refuse "a second group that is a name in scope is about a new one" "‹y = 2›]" "y✝ = 2"
"Theorem t
  Let y ∈ ℕ
  Suppose y = 2
  Suppose y > 0
  Then 3 + y = 3 + 2
Proof
  Then x + y = x + 2 for every x : ℕ and y > 0
    := by rw [‹y = 2›]
  By this, 3 + y = 3 + 2, as desired
    := this 3 ‹y > 0›",
  refuse "a plain claim for a name in scope is about a new one" "‹y = 2›]" "y✝ = 2"
"Theorem t
  Let y ∈ ℕ
  Suppose y = 2
  Suppose y > 0
  Then y ⋅ y = y ⋅ 2
Proof
  Then y ⋅ y = y ⋅ 2 for every y such that y > 0
    := by rw [‹y = 2›]
  By this, y ⋅ y = y ⋅ 2, as desired
    := this ‹y > 0›",
  refuse "a range whose bound names its own variable" "n}\n"
    "n has no meaning here yet: a bound is read before its variable is bound"
"Theorem t
  Let y ∈ ℕ
  Then y = y
Proof
  Then n = n for every n ∈ {k : ℕ | k ≤ n}
    := rfl
  Then y = y, as desired
    := rfl",
  accept "control: a second group with a letter of its own"
"Theorem t
  Let y ∈ ℕ
  Suppose y > 0
  Then 3 + y > 3
Proof
  Then x + z > x for every x : ℕ and z : ℕ such that z > 0
    := by omega
  By this, 3 + y > 3, as desired
    := this 3 y ‹y > 0›",
  accept "control: a range that says its set may take the letter"
"Theorem t
  Let y ∈ ℕ
  Suppose y = 2
  Then y + 0 = 2
Proof
  Then y + 0 = y for every y ∈ ℕ
    := by omega
  By this, y + 0 = 2, as desired
    := by rw [this y, ‹y = 2›]",
  refuse "control: its letter is then new" "‹y = 2›]\n  By this" "y✝ = 2"
"Theorem t
  Let y ∈ ℕ
  Suppose y = 2
  Then y ⋅ y = y ⋅ 2
Proof
  Then y ⋅ y = y ⋅ 2 for every y ∈ ℕ
    := by rw [‹y = 2›]
  By this, y ⋅ y = y ⋅ 2, as desired
    := this y",
  accept "control: a range with a letter of its own"
"Theorem t
  Let y ∈ ℕ
  Then y ⋅ 2 = y + y
Proof
  Then z ⋅ 2 = z + z for every z : ℕ
    := by omega
  By this, y ⋅ 2 = y + y, as desired
    := this y"]

/-! ## What a claim's binding binds

The names that a claim's range or `If` binds, in the order in which they are written, each with its
set, type or bound, and the condition on them. The reader, the validator and the certificate take
them from one function (`Arta.bindingOf`), so an accepted text here is a certified one. -/

/-- A theorem after `preamble` whose proof is the claim `sentence`, justified by `reason`, then the
conclusion, which `last` takes from the claim. The conclusion has a second part, so that the claim
does not close the goal. -/
def claiming (conclusion sentence : String) (preamble : List String := []) (reason := "by omega")
    (last := "this") : String :=
  let stated := s!"({conclusion}) ∧ 0 = 0"
  let statement := if preamble.isEmpty then s!"  {stated}\n"
    else String.join (preamble.map (s!"  {·}\n")) ++ s!"  Then {stated}\n"
  s!"Theorem t\n{statement}Proof\n  {sentence}\n    := {reason}\n  By this, {stated}, as desired\n    \
    := ⟨{last}, rfl⟩"

def equalPairs : List String := ["Let S ⊆ ℕ × ℕ", "Suppose ∀ a b : ℕ, (a, b) ∈ S → a = b"]

def equalPair : String := "‹∀ a b : ℕ, (a, b) ∈ S → a = b› a b this"

def zeroOnS : List String := ["Let S ⊆ ℕ", "Let f : ℕ → ℕ", "Suppose ∀ x ∈ S, f x = 0"]

def primeNumbers : String :=
  "attribute [local phrase \"p is a prime number\"] Nat.Prime\n\nexample : True := trivial\n\n"

def bindsNames : String := "`for every` binds names, and a term stands here"

/-- The binding of names, after a claim and in an `If`. -/
def bindings : List Control := [
  refuse "a pair of names in scope" "(x, y) ≠ (0, 0)\n    := by rw" bindsNames
"Theorem t
  Let x, y ∈ ℕ
  Suppose x = 2
  Suppose (x, y) ≠ (0, 0)
  Then x ⋅ x = x ⋅ 2
Proof
  Then x ⋅ x = x ⋅ 2 for every (x, y) ≠ (0, 0)
    := by rw [‹x = 2›]
  By this, x ⋅ x = x ⋅ 2, as desired
    := this ‹(x, y) ≠ (0, 0)›",
  refuse "a pair of new names" "(a, b) ∈ S\n    := by" bindsNames <|
    claiming "∀ a b : ℕ, (a, b) ∈ S → a ≤ a + b" "Then a ≤ a + b for every (a, b) ∈ S" ["Let S ⊆ ℕ × ℕ"],
  refuse "a pair with a condition" "(a, b) ∈ S such" bindsNames <|
    claiming "∀ a b : ℕ, ((a, b) ∈ S ∧ a > 0) → a = b" "Then a = b for every (a, b) ∈ S such that a > 0" equalPairs,
  refuse "a pair as a second group" "(a, b) ∈ S\n    := ‹" bindsNames <|
    claiming "∀ x a b : ℕ, (a, b) ∈ S → a = b" "Then a = b for every x ∈ ℕ and (a, b) ∈ S" equalPairs equalPair,
  refuse "a term that is no pair" "(f x) > 0\n" bindsNames <|
    claiming "∀ x : ℕ, f x > 0 → f x ≥ 1" "Then f x ≥ 1 for every (f x) > 0" ["Let f : ℕ → ℕ"],
  accept "the message's advice, with a pair" <|
    claiming "∀ x y : ℕ, (x, y) ≠ (0, 0) → (0, 0) ≠ (x, y)"
      "Then (0, 0) ≠ (x, y) for all x, y ∈ ℕ such that (x, y) ≠ (0, 0)" (reason := "this.symm"),
  accept "names of one set with a condition" <|
    claiming "∀ a b : ℕ, (a, b) ∈ S → a = b" "Then a = b for all a, b ∈ ℕ such that (a, b) ∈ S" equalPairs equalPair,
  accept "a set for each name, and a condition" <|
    claiming "∀ a b : ℕ, (a, b) ∈ S → a = b" "Then a = b for every a ∈ ℕ and b ∈ ℕ such that (a, b) ∈ S" equalPairs
      equalPair,
  accept "names of one type with a condition" <|
    claiming "∀ a b : ℕ, (a, b) ∈ S → a = b" "Then a = b for all a, b : ℕ such that (a, b) ∈ S" equalPairs equalPair,
  accept "a condition on one name of a set" <|
    claiming "∀ x : ℕ, (x ∈ S ∧ x > 1) → x > 0" "Then x > 0 for every x ∈ S such that x > 1" ["Let S ⊆ ℕ"],
  accept "names of one set that is no type, with a condition" <|
    claiming "∀ x y : ℕ, ((x ∈ S ∧ y ∈ S) ∧ x < y) → x + 1 ≤ y" "Then x + 1 ≤ y for all x, y ∈ S such that x < y"
      ["Let S ⊆ ℕ"],
  accept "two sets" <|
    claiming "∀ x y : ℕ, (x ∈ S ∧ y ∈ T) → x ≤ x + y" "Then x ≤ x + y for every x ∈ S and y ∈ T" ["Let S, T ⊆ ℕ"],
  accept "two bounds" <|
    claiming "∀ x y : ℕ, (x > 1 ∧ y > x) → y > 2" "Then y > 2 for every x > 1 and y > x",
  accept "a bound, then a type" <|
    claiming "∀ ε > (0 : ℤ), ∀ n : ℕ, ε + n > 0" "Then ε + n > 0 for every ε > (0 : ℤ) and n ∈ ℕ"
      (last := "fun ε hε n ↦ this ε n hε"),
  accept "a set, then a type" <|
    claiming "∀ x ∈ S, ∀ y : ℕ, x ≤ x + y" "Then x ≤ x + y for every x ∈ S and y : ℕ" ["Let S ⊆ ℕ"]
      (last := "fun x hx y ↦ this x y hx"),
  accept "a type, then a set" <|
    claiming "∀ n : ℕ, ∀ x ∈ S, x ≤ x + n" "Then x ≤ x + n for every n ∈ ℕ and x ∈ S" ["Let S ⊆ ℕ"],
  accept "a type that names an earlier variable" <|
    claiming "∀ n : ℕ, ∀ k : Fin n, (k : ℕ) < n" "Then (k : ℕ) < n for every n : ℕ and k : Fin n"
      (reason := "k.isLt"),
  accept "a type that the condition gives" <|
    claiming "∀ (x : ℤ) (n : ℕ), (x > 0 ∧ f x = n) → f x ≥ 0"
      "Then f x ≥ 0 for every x > 0 and n ∈ ℕ such that f x = n" ["Let f : ℤ → ℤ"],
  accept "a range, then the next link" <|
"Theorem t
  Let f : ℕ → ℕ
  Suppose ∀ x : ℕ, f x = 0
  Then (∀ x : ℕ, f x = 0 + 0) ∧ 0 = 0
Proof
  Then f x = 0 for every x : ℕ := ‹∀ x : ℕ, f x = 0› x
           = 0 + 0 := rfl
  By this, (∀ x : ℕ, f x = 0 + 0) ∧ 0 = 0, as desired
    := ⟨this, rfl⟩",
  refuse "a range before the claim's relation" "f x for every" "a chain must begin with a relation"
"Theorem t
  Let f : ℕ → ℕ
  Suppose ∀ x : ℕ, f x = 0
  Then (∀ x : ℕ, f x = 0) ∧ 0 = 0
Proof
  Then f x for every x : ℕ
           = 0 := ‹∀ x : ℕ, f x = 0› x
  By this, (∀ x : ℕ, f x = 0) ∧ 0 = 0, as desired
    := ⟨this, rfl⟩",
  accept "a leading `∀`, then a range" <|
    claiming "∀ x : ℕ, x ∈ S → ∀ n : ℕ, x ≤ x + n" "Then ∀ n : ℕ, x ≤ x + n for every x ∈ S" ["Let S ⊆ ℕ"],
  accept "bare names in the condition's order" <|
    claiming "∀ y x : ℕ, f y < x → 0 < x" "Then 0 < x for every y, x such that f y < x" ["Let f : ℕ → ℕ"],
  accept "bare names in another order" <|
    claiming "∀ x y : ℕ, f y < x → 0 < x" "Then 0 < x for every x, y such that f y < x" ["Let f : ℕ → ℕ"],
  refuse "a bare name of which nothing is said" "y such" "nothing says what y is" <|
    claiming "∀ x : ℕ, x > 0 → 0 < x" "Then 0 < x for every x, y such that x > (0 : ℕ)",
  refuse "a noun phrase" "prime number p\n" "`for every p such that p is prime number`" <|
    primeNumbers ++ claiming "∀ p : ℕ, Nat.Prime p → p is a prime number"
      "Then p is a prime number for every prime number p" (reason := "this"),
  accept "the message's advice for it" <|
    primeNumbers ++ claiming "∀ p : ℕ, Nat.Prime p → p is a prime number"
      "Then p is a prime number for every p such that p is a prime number" (reason := "this"),
  accept "a letter in scope, of a type" <|
    claiming "y ⋅ 2 = y + y" "Then y ⋅ 2 = y + y for every y : ℕ" ["Let y ∈ ℕ"] (last := "this y"),
  accept "a letter in scope, with a condition alone" <|
    claiming "y + 1 > 1" "Then y + 1 > 1 for every y such that y > 0" ["Let y ∈ ℕ", "Suppose y > 0"]
      (last := "this y ‹y > 0›"),
  accept "a letter in scope, of a set, then another" <|
    claiming "y + 1 > y" "Then y + z > y for every y ∈ S and z > 0" ["Let S ⊆ ℕ", "Let y ∈ S"]
      (last := "this y 1 ⟨‹y ∈ S›, Nat.one_pos⟩"),
  accept "in an `If`, a type for each name and a condition" <|
    claiming "∀ x y : ℕ, x < y → x + 1 ≤ y" "If x ∈ ℕ and y ∈ ℕ such that x < y, then x + 1 ≤ y",
  accept "in an `If`, a written type for each name and a condition" <|
    claiming "∀ x y : ℕ, x < y → x + 1 ≤ y" "If x : ℕ and y : ℕ such that x < y, then x + 1 ≤ y",
  accept "in an `If`, names of one type and a condition" <|
    claiming "∀ x y : ℕ, x < y → x + 1 ≤ y" "If x, y ∈ ℕ such that x < y, then x + 1 ≤ y",
  accept "in an `If`, a type, then a bound" <|
    claiming "∀ m n : ℕ, n > m → n > 0" "If m ∈ ℕ and n > m, then n > 0",
  accept "in an `If`, a set, then a type" <|
    claiming "∀ x ∈ S, ∀ y : ℕ, x ≤ x + y" "If x ∈ S and y : ℕ, then x ≤ x + y" ["Let S ⊆ ℕ"]
      (last := "fun x hx y ↦ this x y hx"),
  accept "in an `If`, a set for each name and a condition" <|
    claiming "∀ x y : ℕ, (x ∈ S ∧ y ∈ S ∧ x < y) → x + 1 ≤ y" "If x ∈ S and y ∈ S such that x < y, then x + 1 ≤ y"
      ["Let S ⊆ ℕ"],
  refuse "in an `If`, a bare name of which nothing is said" "x such that 0 = 0, then" "nothing says what x is" <|
    claiming "1 = 1" "If x such that 0 = 0, then 1 = 1",
  accept "in an `If`, bare names in another order than their condition's" <|
    claiming "∀ x y : ℕ, f y < x → 0 < x" "If x, y such that f y < x, then 0 < x" ["Let f : ℕ → ℕ"],
  accept "in an `If`, a bound on a letter in scope, then a new name" <|
    claiming "∀ y : ℕ, x ∈ S → x ≤ x + y" "If x ∈ S and y ∈ ℕ, then x ≤ x + y" ["Let S ⊆ ℕ", "Let x ∈ ℕ"],
  refuse "in an `If`, a noun phrase" "a prime number p, then" "`If p is a prime number, then q`" <|
    primeNumbers ++ claiming "∀ (n : ℕ) (p : ℕ), Nat.Prime p → n + p = p + n"
      "If n ∈ ℕ and a prime number p, then n + p = p + n",
  accept "in an `If`, the message's advice for it" <|
    primeNumbers ++ claiming "∀ p : ℕ, Nat.Prime p → p is a prime number"
      "If p is a prime number, then p is a prime number" (reason := "this"),
  refuse "in an `If`, the subscript of a name in scope" "n > 2, then"
    "aₙ already has a meaning here (aₙ ∈ ℕ), and n does not change it." <|
    claiming "∀ m : ℕ, m > 2 → aₙ < aₙ + m" "If n > 2, then aₙ < aₙ + n" ["Let aₙ ∈ ℕ"],
  refuse "in an `If`, a formula that brings a new name after one of a type" "n > m, then" "`If m ∈ ℕ and n > m, then" <|
    claiming "∀ m n : ℕ, n > m → n > 0" "If m ∈ ℕ ∧ n > m, then n > 0",
  refuse "in an `If`, a letter in scope, of a type" "y ∈ ℕ, then y ⋅" "y already has a meaning here (y ∈ ℕ)." <|
    claiming "y ⋅ 2 = y + y" "If y ∈ ℕ, then y ⋅ 2 = y + y" ["Let y ∈ ℕ"] (last := "this y"),
  refuse "in an `If`, a letter in scope in a list" "u, w ∈ U" "u already has a meaning here (u ∈ ℕ)." <|
    claiming "∀ w ∈ U, u ∈ U → u ≤ u + w" "If u, w ∈ U, then u ≤ u + w" ["Let U ⊆ ℕ", "Let u ∈ ℕ"],
  accept "in an `If`, the message's advice for it" <|
    claiming "∀ w : ℕ, (u ∈ U ∧ w ∈ U) → u ≤ u + w" "If u ∈ U and w ∈ U, then u ≤ u + w" ["Let U ⊆ ℕ", "Let u ∈ ℕ"]]

/-- One binding for each claim and its consequences, whose conclusions name what it binds. -/
def oneBinding : List Control :=
  let after (said reason : String) (range := "x ∈ S") (stated := "∀ x ∈ S, f x + 1 = 1") : String :=
    claiming stated s!"Then f x = 0 for every {range}" zeroOnS
      s!"‹∀ x ∈ S, f x = 0› x {if range == "x ∈ S" then "‹x ∈ S›" else "this.1"}\n    {said}\n      := {reason}"
  let bounded (word conclusion : String) : String :=
    claiming s!"∀ x ∈ S, {conclusion}" "We have 1 ≤ f x ∧ f x ≤ M for every x ∈ S"
      ["Let S ⊆ ℕ", "Let f : ℕ → ℕ", "Let M ∈ ℕ", "Suppose ∀ x ∈ S, 1 ≤ f x ∧ f x ≤ M"]
      s!"‹∀ x ∈ S, 1 ≤ f x ∧ f x ≤ M› x ‹x ∈ S›\n    {word} {conclusion}\n      := by omega"
  -- `If …, then f x = 0`, and what follows from it for the range `range`.
  let underIf (supposed range : String) (stated := "∀ x ∈ S, f x + 1 = 1") (preamble := zeroOnS)
      (zero := "‹∀ x ∈ S, f x = 0› x ‹x ∈ S›") (said := "f x + 1 = 1") (reason := "by omega") : String :=
    claiming stated s!"If {supposed}, then f x = 0" preamble
      s!"{zero}\n    which implies that {said} for every {range}\n      := {reason}"
  let further := "∀ x : ℕ, (x ∈ S ∧ x > 1) → f x + 1 = 1"
  let pairs := "∀ x y : ℕ, (x ∈ S ∧ y ∈ S) → f x + 1 = f y + 1"
  let equalOnS (supposed range : String) (stated := pairs) (preamble := zeroOnS) : String :=
    claiming stated s!"If {supposed}, then f x = f y" preamble
      s!"by rw [‹∀ x ∈ S, f x = 0› x this.1, ‹∀ x ∈ S, f x = 0› y this.2]\n    \
        so f x + 1 = f y + 1 for every {range}\n      := by omega"
  let boundedIf (supposed conclusion : String) (stated := s!"∀ x ∈ S, {conclusion}")
      (preamble : List String := []) (reason := "‹∀ x ∈ S, 1 ≤ f x ∧ f x ≤ M› x ‹x ∈ S›") : String :=
    claiming stated s!"If {supposed}, then 1 ≤ f x ∧ f x ≤ M"
      (["Let S ⊆ ℕ", "Let f : ℕ → ℕ", "Let M ∈ ℕ", "Suppose ∀ x ∈ S, 1 ≤ f x ∧ f x ≤ M"] ++ preamble)
      s!"{reason}\n    so {conclusion}\n      := by omega"
  let refuting (claim : String) (consequence := "") : String :=
    claiming "∀ x : ℕ, ¬ x ∈ S" claim
      ["Let S ⊆ ℕ", "Let f : ℕ → ℕ", "Let M ∈ ℕ", "Suppose M ≠ 0", "Suppose ∀ x ∈ S, f x = 0 ∧ M = f x"]
      s!"‹∀ x ∈ S, f x = 0 ∧ M = f x› x ‹x ∈ S›{consequence}\n    so M = 0, a contradiction\n      := by omega"
  [refuse "a range on each of two links" "for every x ∈ ℕ := rfl" "a sentence of its own"
"Theorem t
  Let S ⊆ ℕ
  Let f : ℕ → ℕ
  Suppose ∀ x ∈ S, f x = 0
  Then (∀ x ∈ S, f x = 0 + 0) ∧ 0 = 0
Proof
  Then f x = 0 for every x ∈ S := ‹∀ x ∈ S, f x = 0› x ‹x ∈ S›
           = 0 + 0 for every x ∈ ℕ := rfl
  By this, (∀ x ∈ S, f x = 0 + 0) ∧ 0 = 0, as desired
    := ⟨this, rfl⟩",
   refuse "after an `If`, a range of a new name" "for every y ∈ ℕ\n" "a sentence of its own" <|
     claiming "x > 0 → ∀ y : ℕ, y < x + y" "If x > 0, then y < x + y for every y ∈ ℕ" ["Let x ∈ ℕ"],
   refuse "after an `If`, a range of a letter in scope" "for every y ∈ ℕ\n" "a sentence of its own" <|
     claiming "x > 0 → y < x + y" "If x > 0, then y < x + y for every y ∈ ℕ" ["Let x, y ∈ ℕ"],
   accept "the message's advice for it" <|
     claiming "∀ y : ℕ, x > 0 → y < x + y" "If x > 0 and y ∈ ℕ, then y < x + y" ["Let x ∈ ℕ"],
   refuse "a consequence with a range of its own" "for every x ∈ ℕ\n" "a sentence of its own" <|
     after "which implies that f x + 1 = 1 for every x ∈ ℕ" "by omega",
   accept "a consequence that repeats its claim's range" <|
     after "which implies that f x + 1 = 1 for every x ∈ S" "by omega",
   accept "a consequence without a range" <|
     after "which implies that f x + 1 = 1" "by omega",
   accept "a consequence that repeats a range with a condition" <|
     after "which implies that f x + 1 = 1 for every x ∈ S such that x > 1" "by omega" "x ∈ S such that x > 1"
       "∀ x : ℕ, (x ∈ S ∧ x > 1) → f x + 1 = 1",
   accept "a consequence without its claim's condition" <|
     after "which implies that f x + 1 = 1" "by omega" "x ∈ S such that x > 1" "∀ x : ℕ, (x ∈ S ∧ x > 1) → f x + 1 = 1",
   accept "a consequence's range where its claim has none" <|
     claiming "∀ x ∈ S, f x + 1 = 1" "Then ∀ x ∈ S, f x = 0" zeroOnS
       "‹∀ x ∈ S, f x = 0›\n    which implies that f y + 1 = 1 for every y ∈ S\n      \
        := by rw [‹∀ x ∈ S, f x = 0› y ‹y ∈ S›]",
   accept "a consequence that says an `If` again as its range" <| underIf "x ∈ S" "x ∈ S",
   accept "a consequence of an `If` without a range" <|
     claiming "∀ x ∈ S, f x + 1 = 1" "If x ∈ S, then f x = 0" zeroOnS
       "‹∀ x ∈ S, f x = 0› x ‹x ∈ S›\n    which implies that f x + 1 = 1\n      := by omega",
   accept "the same after a consequence without a range" <|
     claiming "∀ x ∈ S, f x + 2 = 2" "If x ∈ S, then f x = 0" zeroOnS
       "‹∀ x ∈ S, f x = 0› x ‹x ∈ S›\n    so f x + 1 = 1\n      := by omega\n    \
        so f x + 2 = 2 for every x ∈ S\n      := by omega",
   accept "the same, and then a consequence without a range" <|
     claiming "∀ x ∈ S, f x + 2 = 2" "If x ∈ S, then f x = 0" zeroOnS
       "‹∀ x ∈ S, f x = 0› x ‹x ∈ S›\n    so f x + 1 = 1 for every x ∈ S\n      := by omega\n    \
        so f x + 2 = 2\n      := by omega",
   accept "the same after a cited fact" <|
     claiming "∀ x ∈ S, f x + 1 = 1" "By h, if x ∈ S, then f x = 0"
       ["Let S ⊆ ℕ", "Let f : ℕ → ℕ", "Suppose ∀ x ∈ S, f x = 0, and call this h"]
       "h x ‹x ∈ S›\n    which implies that f x + 1 = 1 for every x ∈ S\n      := by omega",
   accept "a bound that an `If` states" <|
     underIf "x > 0" "x > 0" "∀ x > 0, f x + 1 = 1" ["Let f : ℕ → ℕ", "Suppose ∀ x > 0, f x = 0"] "‹∀ x > 0, f x = 0› x ‹x > 0›",
   accept "a type that an `If` states" <|
     claiming "∀ k : Fin n, (k : ℕ) < n + 1" "If k ∈ Fin n, then (k : ℕ) < n" ["Let n ∈ ℕ"]
       "k.isLt\n    so (k : ℕ) < n + 1 for every k ∈ Fin n\n      := by omega",
   accept "what an `If` supposes besides the set, as the range's condition" <|
     underIf "x ∈ S ∧ x > 1" "x ∈ S such that x > 1" further (zero := "‹∀ x ∈ S, f x = 0› x this.1"),
   accept "a condition of an `If`" <|
     underIf "x ∈ S such that x > 1" "x ∈ S such that x > 1" further (zero := "‹∀ x ∈ S, f x = 0› x this.1"),
   accept "a formula that an `If` supposes, as the range's condition" <|
     underIf "g x = 1" "x such that g x = 1" "∀ x : ℕ, g x = 1 → f x + 1 = 1"
       ["Let f : ℕ → ℕ", "Let g : ℕ → ℕ", "Suppose ∀ x : ℕ, g x = 1 → f x = 0"] "‹∀ x : ℕ, g x = 1 → f x = 0› x this",
   accept "two names of one set, as an `If` has them" <| equalOnS "x, y ∈ S" "x, y ∈ S",
   accept "two names, each with its set, as an `If` has them" <| equalOnS "x ∈ S and y ∈ S" "x ∈ S and y ∈ S",
   refuse "the names of an `If` in another order" "for every y, x ∈ S\n" "leave its range out" <|
     equalOnS "x, y ∈ S" "y, x ∈ S",
   refuse "one name of the two that an `If` binds" "for every x ∈ S\n" "leave its range out" <|
     equalOnS "x ∈ S and y ∈ S" "x ∈ S",
   refuse "another letter than an `If`'s" "for every y ∈ S\n" "leave its range out" <|
     underIf "x ∈ S" "y ∈ S" (said := "f y + 1 = 1") (reason := "by rw [‹∀ x ∈ S, f x = 0› y ‹y ∈ S›]"),
   refuse "another set than an `If`'s" "for every x ∈ ℕ\n" "leave its range out" <| underIf "x ∈ S" "x ∈ ℕ",
   refuse "more than an `If` supposes" "for every x ∈ S such that x > 1\n" "leave its range out" <|
     underIf "x ∈ S" "x ∈ S such that x > 1",
   refuse "less than an `If` supposes" "for every x ∈ S\n" "leave its range out" <|
     underIf "x ∈ S ∧ x > 1" "x ∈ S" further (zero := "‹∀ x ∈ S, f x = 0› x this.1"),
   refuse "a range without a name that the `If` binds in its condition" "for every x ∈ S such that y > x\n"
     "leave its range out" <|
     underIf "x ∈ S ∧ y > x" "x ∈ S such that y > x" "∀ x y : ℕ, (x ∈ S ∧ y > x) → f x + 1 = 1"
       (zero := "‹∀ x ∈ S, f x = 0› x this.1"),
   refuse "the claim of an `If` itself, which says the `If` again as its range" "for every x ∈ S\n"
     "a claim under an `If` has no range" <|
     claiming "∀ x ∈ S, f x = 0" "If x ∈ S, then f x = 0 for every x ∈ S" zeroOnS "‹∀ x ∈ S, f x = 0› x ‹x ∈ S›",
   refuse "a consequence whose range would bind a letter that an `If` speaks of" "for every x ∈ S\n"
     "x already has a meaning here, and the `If` is about that x" <|
     underIf "x ∈ S" "x ∈ S" "x ∈ S → f x + 1 = 1" (zeroOnS ++ ["Let x ∈ ℕ"]),
   refuse "the same where the `If` binds another letter" "for every x ∈ S and y ∈ S\n"
     "x already has a meaning here, and the `If` is about that x" <|
     equalOnS "x ∈ S and y ∈ S" "x ∈ S and y ∈ S" "∀ y : ℕ, (x ∈ S ∧ y ∈ S) → f x + 1 = f y + 1" (zeroOnS ++ ["Let x ∈ ℕ"]),
   refuse "a range on what follows from an `If` that binds nothing" "for every y ∈ ℕ\n" "leave its range out" <|
     claiming "x > 0 → ∀ y : ℕ, y < x + y" "If x > 0, then x ≥ 1" ["Let x ∈ ℕ"]
       "by omega\n    so y < x + y for every y ∈ ℕ\n      := by omega",
   refuse "a conclusion that names nothing of its claim's range" "1 ≤ M\n      := by" "names no x" <| bounded "so" "1 ≤ M",
   refuse "the same after `hence`" "1 ≤ M\n      := by" "names no x" <| bounded "hence" "1 ≤ M",
   refuse "the same after `which shows that`" "1 ≤ M\n      := by" "names no x" <| bounded "which shows that" "1 ≤ M",
   accept "the message's advice for it, in a sentence of its own" <|
     claiming "∀ x ∈ S, 1 ≤ M" "For every x ∈ S, 1 ≤ M"
       ["Let S ⊆ ℕ", "Let f : ℕ → ℕ", "Let M ∈ ℕ", "Suppose ∀ x ∈ S, 1 ≤ M ∧ f x ≤ M"]
       "fun x hx ↦ (‹∀ x ∈ S, 1 ≤ M ∧ f x ≤ M› x hx).1",
   accept "a conclusion that names what its claim ranges over" <| bounded "so" "1 ≤ f x + M",
   refuse "a conclusion that binds a name and names nothing of the range"
     "∃ z : ℕ, z ≤ M\n      := by" "names no x" <| bounded "so" "∃ z : ℕ, z ≤ M",
   refuse "a conclusion that names nothing of what its claim's `If` binds" "1 ≤ M\n      := by"
     "names no x, so it is known only if x ∈ S" <| boundedIf "x ∈ S" "1 ≤ M",
   accept "the message's advice for it, an `If` of its own" <|
     claiming "∀ x ∈ S, 1 ≤ M" "If x ∈ S, then 1 ≤ M"
       ["Let S ⊆ ℕ", "Let f : ℕ → ℕ", "Let M ∈ ℕ", "Suppose ∀ x ∈ S, 1 ≤ M ∧ f x ≤ M"]
       "(‹∀ x ∈ S, 1 ≤ M ∧ f x ≤ M› x ‹x ∈ S›).1",
   refuse "the same where the `If` has a formula" "1 ≤ M\n      := by" "names no x, so it is known only if f x = 1" <|
     boundedIf "f x = 1" "1 ≤ M" "∀ x : ℕ, f x = 1 → 1 ≤ M" ["Suppose ∀ x : ℕ, 1 ≤ f x ∧ f x ≤ M"]
       "‹∀ x : ℕ, 1 ≤ f x ∧ f x ≤ M› x",
   refuse "the same where the `If` binds two names" "1 ≤ M\n      := by" "names none of x, y" <|
     boundedIf "x, y ∈ S" "1 ≤ M" "∀ x y : ℕ, (x ∈ S ∧ y ∈ S) → 1 ≤ M" []
       "‹∀ x ∈ S, 1 ≤ f x ∧ f x ≤ M› x this.1",
   accept "a conclusion that names what its claim's `If` binds" <| boundedIf "x ∈ S" "1 ≤ f x + M",
   accept "a conclusion that names one of the two names of an `If`" <|
     boundedIf "x, y ∈ S" "1 ≤ f x + M" "∀ x y : ℕ, (x ∈ S ∧ y ∈ S) → 1 ≤ f x + M" []
       "‹∀ x ∈ S, 1 ≤ f x ∧ f x ≤ M› x this.1",
   accept "a contradiction, which refutes what the `If` supposes" <|
     refuting "If x ∈ S, then f x = 0 ∧ M = f x",
   accept "the same after a consequence that says the `If` again as its range" <|
     refuting "If x ∈ S, then f x = 0 ∧ M = f x"
       "\n    so M = f x ∧ f x = 0 for every x ∈ S\n      := ⟨this.2, this.1⟩",
   refuse "the same contradiction after a range" "M = 0, a contradiction" "names no x" <|
     refuting "Then f x = 0 ∧ M = f x for every x ∈ S",
   accept "a conclusion under an `If` about a letter in scope, which binds nothing" <|
     boundedIf "x ∈ S" "1 ≤ M" "x ∈ S → 1 ≤ M" ["Let x ∈ ℕ"],
   accept "a range on what the supposition of a condition gives"
"Theorem t
  Let f : ℕ → ℕ
  Then the following are equivalent:
    (a) ∀ x : ℕ, f x = 0;
    (b) ∀ x : ℕ, 0 = f x
Proof
  Suppose (a) holds, so 0 = f x for every x ∈ ℕ := (this x).symm
    Then (b) holds, completing the proof that (a) implies (b)
      := this
  Suppose (b) holds, so f x = 0 for every x ∈ ℕ := (this x).symm
    Then (a) holds, completing the proof that (b) implies (a)
      := this"]

def separateQuantifiers : Control :=
  accept "control: two quantifiers side by side" <|
"Theorem t
  (∀ n : ℕ, n = n) ∧ ∀ n : ℕ, 0 + n = n
Proof
  Then (∀ n : ℕ, n = n) ∧ ∀ n : ℕ, 0 + n = n, as desired
    := ⟨fun _ ↦ rfl, fun n ↦ by omega⟩"

def nestedQuantifier : Control :=
  refuse "a quantifier inside the scope of its letter" "k : ℕ, k = k) → k"
    "k already has a meaning here (k ∈ ℕ). Choose another name." <|
"Theorem t
  ∀ k : ℕ, (∀ k : ℕ, k = k) → k = k
Proof
  Let n ∈ ℕ
  Suppose ∀ m : ℕ, m = m
  Then n = n, as desired
    := rfl"

def formulas : List Control := [
  refuse "a name after a comma that is read as the quantifier's, `n, a < f n`" "n, a < 5"
    "n has no meaning here yet: a bound is read before its variable is bound"
"Theorem t
  Let f : ℕ → ℕ
  Let a, b : ℕ
  Suppose for all n, a < f n, a < 5, and b = 2
  Then b = 2
Proof
  Then b = 2, as desired
    := ‹b = 2›",
  accept "control: ∃ that says its set, after a name in scope"
"Theorem t
  ∃ n : ℕ, n > 2
Proof
  Choose n : ℕ such that n = 3
    := ⟨3, rfl⟩
  We have n > 2
    := by omega
  Then ∃ n : ℕ, n > 2, as desired
    := ⟨n, this⟩",
  separateQuantifiers,
  nestedQuantifier,
  refuse "a set whose elements have the letter of its quantifier" "n : ℕ | n > 2}, n = n"
    "n already has a meaning here (n ∈ ℕ). Choose another name."
"Theorem t
  ∀ n : ℕ, ∀ m ∈ {n : ℕ | n > 2}, n = n
Proof
  Let n ∈ ℕ
  Let m ∈ {k : ℕ | k > 2}
  Then n = n, as desired
    := rfl",
  refuse "a second group of one quantifier" "x > 0"
    "x already has a meaning here (x ∈ ℝ)."
"Theorem t
  For all x ∈ ℝ and x > 0, x = x
Proof
  Let x ∈ ℝ
  Let y > 0
  Then y = y, as desired
    := rfl",
  refuse "a chosen sequence's index, bound again" "k : ℕ, x k = k"
    "k already has a meaning here (k ∈ ℕ). Choose another name."
"Theorem t
  ∃ y : ℕ → ℕ, y 0 = 1
Proof
  For each k : ℕ, choose x k such that x k = k + 1 ∧ ∃ k : ℕ, x k = k
    := fun k ↦ ⟨k + 1, rfl, k + 1, rfl⟩
  We have x 0 = 1
    := (this 0).1
  Take x
  Then x 0 = 1, as desired
    := this",
  refuse "a chosen sequence's index, bound again without its values" "k : ℕ, f k = 0"
    "k already has a meaning here (k ∈ ℕ). Choose another name."
"Theorem t
  ∃ g : ℕ → ℕ, g 0 = 0
Proof
  For each k : ℕ, choose f k : ℕ such that (∀ k : ℕ, f k = 0) ↔ k = 0
    := fun k ↦ ⟨k, by simp⟩
  Take f
  Then f 0 = 0, as desired
    := ((this 0).2 rfl) 0",
  refuse "`For all`, whose second group says more of its variable" "x > 0, x = x"
    "x already has a meaning here (x ∈ ℝ). To say more about it, write `For all x ∈ ℝ such that x > 0`."
"Theorem t
  For all x ∈ ℝ and x > 0, x = x
Proof
  Let x ∈ ℝ
  Suppose x > 0
  Then x = x, as desired
    := rfl",
  refuse "the same of two variables, beside a condition" "a < b such"
    "a already has a meaning here (a ∈ ℝ). To say more about it, write `For all a, b ∈ ℝ such that a < b ∧ a > 0`."
"Theorem t
  For all a, b ∈ ℝ and a < b such that a > 0, a = a
Proof
  Let a, b ∈ ℝ
  Suppose a < b
  Suppose a > 0
  Then a = a, as desired
    := rfl",
  refuse "`there exists`, whose second group says more of its variable" "n > 5 such"
    "n already has a meaning here (n ∈ ℕ). To say more about it, write `There exists n ∈ ℕ such that n > 5 ∧ n = 6`."
"Theorem t
  There exists n ∈ ℕ and n > 5 such that n = 6
Proof
  Take 6
    := by omega
  Then 6 = 6, as desired
    := rfl",
  accept "control: a function's argument"
"Theorem t
  Let x ∈ ℕ
  Then (fun x ↦ x + 1) x = x + 1
Proof
  Then (fun x ↦ x + 1) x = x + 1, as desired
    := rfl",
  accept "control: the inner index has a letter of its own, so the property is about x j"
"Theorem t
  ∃ y : ℕ → ℕ, y 0 = 1
Proof
  For each k : ℕ, choose x k such that x k = k + 1 ∧ ∃ j : ℕ, j = k
    := fun k ↦ ⟨k + 1, rfl, k, rfl⟩
  We have x 0 = 1
    := (this 0).1
  Take x
  Then x 0 = 1, as desired
    := this"]

/-! ## A bound is read before its variable is bound -/

/-- What a bound that names its own variable is told. -/
def unread (n : String) : String :=
  s!"{n} has no meaning here yet: a bound is read before its variable is bound"

def bounds : List Control := [
  refuse "a statement's `Let`" "N}\n  Then" (unread "N")
"Theorem t
  Let N ∈ {j : ℕ | j < N}
  Then 1 = 2
Proof
  We have N < N
    := ‹N ∈ {j : ℕ | j < N}›
  Thus 1 = 2, as desired
    := by omega",
  refuse "control: a statement's `Let`, the variable of a later group" "x} and x" "Unknown identifier `x`"
"Theorem t
  Let y ∈ {j : ℕ | j ≤ x} and x : ℕ
  Then y = y
Proof
  Then y = y, as desired
    := rfl",
  refuse "`there exists`" "N such that N = 6" (unread "N")
"Theorem t
  There exists N ≥ N such that N = 6
Proof
  Take 6
    := Nat.le_refl 6
  Then 6 = 6, as desired
    := rfl",
  refuse "`there exists` under a name in scope" "N ≥ N such" "N already has a meaning here (N ∈ ℕ). Choose another name."
"Theorem t
  Let N ∈ ℕ
  Then there exists N ≥ N such that N = 6
Proof
  Take 6
    := Nat.le_refl 6
  Then 6 = 6, as desired
    := rfl",
  refuse "∃" "N, N = 6" (unread "N")
"Theorem t
  ∃ N ≥ N, N = 6
Proof
  Take 6
    := Nat.le_refl 6
  Then 6 = 6, as desired
    := rfl",
  refuse "∃ in a set that names the variable in scope" "N ∈ {j : ℕ | j ≥ N}, N = 6"
    "N already has a meaning here (N ∈ ℕ). Choose another name."
"Theorem t
  Let N ∈ ℕ
  Then ∃ N ∈ {j : ℕ | j ≥ N}, N = 6
Proof
  Take 6
    := Nat.le_refl 6
  Then 6 = 6, as desired
    := rfl",
  refuse "∃ under a name in scope" "N ≥ N, N = 6" "N already has a meaning here (N ∈ ℕ). Choose another name."
"Theorem t
  Let N ∈ ℕ
  Then ∃ N ≥ N, N = 6
Proof
  Take 6
    := Nat.le_refl 6
  Then 6 = 6, as desired
    := rfl",
  refuse "`for all`, a bound that uses the variable of a later group" "x and x ∈ ℕ"
    "Unknown identifier `x`"
"Theorem t
  For all y ≤ x and x ∈ ℕ, y = y
Proof
  Let x ∈ ℕ
  Then x = x, as desired
    := rfl",
  refuse "`for every`" "N, N = 100" (unread "N")
"Theorem t
  For every N < N, N = 100
Proof
  Let N ∈ ℕ
  Suppose N < N
  Thus N = 100, as desired
    := by omega",
  refuse "`there exists a unique`" "N such that N = 6" (unread "N")
"Theorem t
  There exists a unique N ≤ N such that N = 6
Proof
  Then there exists a unique N ≤ N such that N = 6, as desired
    := ⟨6, ⟨Nat.le_refl 6, rfl⟩, fun _ h ↦ h.2⟩",
  refuse "a choice" "N such that N = 6" (unread "N")
"Theorem t
  ∃ m : ℕ, m > 5
Proof
  Choose N ≥ N such that N = 6
    := ⟨6, by omega⟩
  Take N
  Then N > 5, as desired
    := by omega",
  refuse "a choice under a name in scope" "N ≥ N such" "N already has a meaning here (N ∈ ℕ)."
"Theorem t
  Let N ∈ ℕ
  Then ∃ m : ℕ, m > 5
Proof
  Choose N ≥ N such that N = 6
    := ⟨6, by omega⟩
  Take N
  Then N > 5, as desired
    := by omega",
  refuse "a choice bounded by the letter chosen after it" "x and x ∈ ℕ"
    "x has no meaning here yet. Write `Choose x ∈ ℕ and y ≤ x such that y > 5`."
"Theorem t
  ∃ z : ℕ, z > 5
Proof
  Choose y ≤ x and x ∈ ℕ such that y > 5
    := ⟨6, 6, by omega⟩
  Take y
  Then y > 5, as desired
    := ‹y ≤ x ∧ y > 5›.2",
  refuse "a choice of two numbers bounded by the second" "y such" (unread "y")
"Theorem t
  ∃ z : ℕ, z > 5
Proof
  Choose x, y ≤ y such that y > 5
    := ⟨6, 6, by omega⟩
  Take y
  Then y > 5, as desired
    := ‹y ≤ y ∧ y > 5›.2",
  refuse "a choice in a set of numbers below it" "n} such" (unread "n")
"Theorem t
  ∃ z : ℕ, z > 5
Proof
  Choose n ∈ {k : ℕ | k ≤ n} such that n > 5
    := ⟨6, Nat.le_refl 6, by omega⟩
  Take n
  Then n > 5, as desired
    := ‹n ∈ {k : ℕ | k ≤ n} ∧ n > 5›.2",
  refuse "`For each`, before `define`" "k}, define" (unread "k")
"Theorem t
  ∃ g : ℕ → ℕ, g 100 = 101
Proof
  For each k ∈ {j : ℕ | j ≤ k}, define w k = k + 1
  We have 100 ≤ 100
    := Nat.le_refl 100
  Hence w 100 = 100 + 1
    := ‹∀ k ∈ {j : ℕ | j ≤ k}, w k = k + 1› 100 this
  Take w
  Then w 100 = 101, as desired
    := this",
  refuse "the range of a chosen sequence" "x} such" (unread "x")
"Theorem t
  ∃ g : ℕ → ℕ, g 0 > 5
Proof
  For each k : ℕ, choose x k ∈ {j : ℕ | j ≤ x} such that x k > 5
    := fun k ↦ ⟨6, Nat.le_refl 6, by omega⟩
  We have x 0 > 5
    := (this 0).2
  Take x
  Then x 0 > 5, as desired
    := this",
  refuse "a proof's `Let`" "r}\n" (unread "r")
"Theorem t
  ∀ s ∈ {s : ℕ | s > 2}, s > 1
Proof
  Let r ∈ {s : ℕ | s > r}
  Then r > 1, as desired
    := by omega",
  refuse "a relation that a chunk declares" "x, x = 2" (unread "x")
"Theorem t
  ∃ x ∤ x, x = 2
Proof
  Then ∃ x ∤ x, x = 2, as desired
    := sorry",
  refuse "a set whose type is told after its bound" "A, A = (A" (unread "A")
"Theorem t
  ∀ A ⊆ A, A = (A : Set ℕ)
Proof
  Let A ⊆ ℕ
  Suppose A ⊆ A
  Then A = A, as desired
    := rfl",
  refuse "a set that a chunk's relation compares" "A, A = (A" "Unknown identifier `A`"
"Theorem t
  ∀ A ⊈ A, A = (A : Set ℕ)
Proof
  Let A ⊆ ℕ
  Suppose A ⊈ A
  Then A = A, as desired
    := rfl",
  refuse "control: a bound that names the setup's variable is about that one" "omega⟩" "a := ↑x"
"Theorem t
  Let x ∈ ℕ
  Then ∃ y : ℕ, y > 5
Proof
  Choose y ≤ x such that y > 5
    := ⟨6, by omega⟩
  Take y
  Then y > 5, as desired
    := ‹y ≤ x ∧ y > 5›.2",
  accept "control: a bound that uses the letter for a variable of its own"
"Theorem t
  Let r ∈ {r : ℕ | r > 2}
  Then ∀ s ∈ {s : ℕ | s > r}, s > 1
Proof
  Let s ∈ {s : ℕ | s > r}
  We have r > 2
    := ‹r ∈ {r : ℕ | r > 2}›
  We have s > r
    := ‹s ∈ {s : ℕ | s > r}›
  Thus s > 1, as desired
    := by omega",
  accept "control: the same in a choice"
"Theorem t
  ∃ n : ℕ, n > 5
Proof
  We have 6 > 2
    := by omega
  We have 6 > 5
    := by omega
  Choose r ∈ {r : ℕ | r > 2} such that r > 5
    := ⟨6, ‹6 > 2›, ‹6 > 5›⟩
  Take r
  Then r > 5, as desired
    := ‹r ∈ {r : ℕ | r > 2} ∧ r > 5›.2",
  accept "control: a bound that names a variable that stands before it"
"Theorem t
  Let N ∈ ℕ
  Let M ∈ {j : ℕ | j < N}
  Then M < N
Proof
  Then M < N, as desired
    := ‹M ∈ {j : ℕ | j < N}›",
  accept "control: a group bounded by the group before it"
"Theorem t
  ∃ z : ℕ, z > 5
Proof
  Choose x ∈ ℕ and y ≥ x such that y > 5
    := ⟨0, 6, by omega⟩
  Take y
  Then y > 5, as desired
    := ‹y ≥ x ∧ y > 5›.2"]

/-! ## Two that only look like them -/

/-- Were it accepted, every sequence of real numbers would be bounded. -/
def boundedSequence : Control :=
  refuse "a quantifier over the subscript of a name in scope" "n ∈ ℕ, aₙ ≤ C"
    "aₙ already has a meaning here (aₙ ∈ ℝ), and n does not change it. For a sequence, write `a n`, where a is a function. Otherwise choose another letter for n." <|
"Theorem t
  Let aₙ ∈ ℝ
  Then there exists C ∈ ℝ such that for all n ∈ ℕ, aₙ ≤ C
Proof
  Take aₙ
  Let m ∈ ℕ
  Then aₙ ≤ aₙ, as desired
    := by linarith"

/-- The text of a function f with f 0 = 0 and f (j + 1) = f j, that f `e` = 0 for the number `x`, beside aₙ, with the
proof `proof`. -/
def constant (x e proof : String) : String :=
s!"Theorem t
  Let f : ℕ → ℕ, {x} ∈ ℕ and aₙ ∈ ℝ
  Suppose f 0 = 0
  Suppose ∀ j : ℕ, f (j + 1) = f j
  Then f ({e}) = 0
Proof
{proof}"

/-- A proof of `constant "x" "x + 0"` by induction on the value of x + 0, which it calls `value` and does not name. -/
def inductsOnValue (value : String) : String :=
s!"  We use strong induction on x + 0
  We consider the cases {value} = 0 and 0 < {value}
    := by omega
  Case {value} = 0
    Then f (x + 0) = 0, as desired
      := by rw [‹x + 0 = {value}›, ‹{value} = 0›]; exact ‹f 0 = 0›
  Case 0 < {value}
    By the induction hypothesis, f ({value} - 1 + 0) = 0
      := ih ({value} - 1) (by omega) ({value} - 1) rfl
    Hence f (x + 0) = 0, as desired
      := by
        rw [‹x + 0 = {value}›, show {value} = {value} - 1 + 1 by omega, ‹∀ j : ℕ, f (j + 1) = f j›]
        exact ‹f ({value} - 1 + 0) = 0›"

def subscripts : List Control := [
  boundedSequence,
  refuse "a quantifier over the subscript of a name written `a_n`" "n ∈ ℕ, a_n ≤ C"
    "a_n already has a meaning here (a_n ∈ ℝ), and n does not change it. For a sequence, write `a n`, where a is a function. Otherwise choose another letter for n."
"Theorem t
  Let a_n ∈ ℝ
  Then there exists C ∈ ℝ such that for all n ∈ ℕ, a_n ≤ C
Proof
  Take a_n
  Let n ∈ ℕ
  Then a_n ≤ a_n, as desired
    := by linarith",
  refuse "a `Let` of the subscript of a name written `a_n'`" "n ∈ ℕ\n  Then a_n'"
    "a_n' already has a meaning here (a_n' ∈ ℝ), and n does not change it. For a sequence, write `a' n`, where a' is a function."
"Theorem t
  Let a_n' ∈ ℝ
  Then ∀ m : ℕ, a_n' = a_n'
Proof
  Let n ∈ ℕ
  Then a_n' = a_n', as desired
    := rfl",
  accept "control: another letter beside a name written `a_n`"
"Theorem t
  Let a_n ∈ ℝ
  Then there exists C ∈ ℝ such that for all m ∈ ℕ, a_n ≤ C
Proof
  Take a_n
  Let m ∈ ℕ
  Then a_n ≤ a_n, as desired
    := by linarith",
  accept "control: the label of a part, which is no subscript"
"Theorem t
  Let x ∈ ℝ
  Then the following hold:
    (a) x ≤ x;
    (b) for all a ∈ ℝ, a ≤ a
Proof of (a)
  Then x ≤ x, as desired
    := by linarith
Proof of (b)
  Let a ∈ ℝ
  Then a ≤ a, as desired
    := by linarith",
  accept "control: the name of a fact, which has no value to depend on the letter"
"Theorem t
  Let x ∈ ℝ
  Then ∀ a : ℝ, x ≤ x + 1 ∨ a = 0
Proof
  We have x ≤ x + 1, and call this claim_a
    := by linarith
  Let a ∈ ℝ
  By claim_a, x ≤ x + 1 ∨ a = 0, as desired
    := Or.inl claim_a",
  accept "control: a fact named by the second word of a value's name, as in Axler's chapter 5A"
"Theorem t
  Let x ∈ ℝ
  Then x + 1 = 1 + x ∨ x = 0
Proof
  Define shifted_bound = x + 1
  We have shifted_bound = 1 + x, and call this bound
    := by unfold shifted_bound; ring
  By bound, x + 1 = 1 + x ∨ x = 0, as desired
    := Or.inl bound",
  refuse "a quantifier over the subscript of a value whose subscript is a word" "place ∈ ℕ, a_place ≤ C"
    "a_place already has a meaning here (a_place ∈ ℝ), and place does not change it. For a sequence, write `a place`, where a is a function. Otherwise choose another letter for place."
"Theorem t
  Let a_place ∈ ℝ
  Then there exists C ∈ ℝ such that for all place ∈ ℕ, a_place ≤ C
Proof
  Take a_place
  Let m ∈ ℕ
  Then a_place ≤ a_place, as desired
    := by linarith",
  refuse "a `Let` of the subscript of a name in scope" "n ∈ ℕ\n  Then aₙ"
    "aₙ already has a meaning here (aₙ ∈ ℝ), and n does not change it."
"Theorem t
  Let aₙ ∈ ℝ
  Then ∀ m : ℕ, aₙ = aₙ
Proof
  Let n ∈ ℕ
  Then aₙ = aₙ, as desired
    := rfl",
  refuse "a `Let` of the subscript of a definition in scope" "n ∈ ℕ\n  Then n"
    "aₙ already has a meaning here (aₙ = 1), and n does not change it. For a sequence, write `a n`, where a is a function. Otherwise choose another letter for n."
"Theorem t
  ∀ m : ℕ, m = m
Proof
  Define aₙ = 1
  Let n ∈ ℕ
  Then n = n, as desired
    := rfl",
  refuse "a `Let` of the subscript of a standing definition" "n ∈ ℕ\n  Then aₙ"
    "aₙ already has a meaning here (the standing definition aₙ c), and n does not change it."
"Throughout, let c ∈ ℕ

Definition twice
  Define aₙ = c + c

Theorem t
  Let n ∈ ℕ
  Then aₙ = aₙ
Proof
  Then aₙ = aₙ, as desired
    := rfl",
  refuse "a `Let` of the subscript of a definition of the file" "n ∈ ℕ\n  Then n"
    "aₙ already has a meaning here (the definition aₙ), and n does not change it. For a sequence, write `a n`, where a is a function. Otherwise choose another letter for n."
"Definition five
  Define aₙ = (5 : ℕ)

Theorem t
  Let n ∈ ℕ
  Then n = n
Proof
  Then n = n, as desired
    := rfl",
  refuse "a `Let` of the subscript of a standing name that the statement does not use" "n ∈ ℕ\n  Then n"
    "aₙ already has a meaning here (aₙ ∈ ℝ), and n does not change it."
"Throughout, let aₙ ∈ ℝ

Theorem t
  ∀ m : ℕ, m = m
Proof
  Let n ∈ ℕ
  Then n = n, as desired
    := rfl",
  accept "control: the name of a standing fact that the statement does not use"
"Throughout, let x ∈ ℝ, and suppose 0 < x, and call this claim_n

Theorem t
  ∀ m : ℕ, m = m
Proof
  Let n ∈ ℕ
  Then n = n, as desired
    := rfl",
  refuse "a case's variable, the subscript of a name in scope" "n + 1"
    "aₙ already has a meaning here (aₙ ∈ ℝ), and n does not change it."
"Theorem t
  Let aₙ ∈ ℝ
  Then ∀ m : ℕ, aₙ = aₙ
Proof
  Let m ∈ ℕ
  We use induction on m
  Case 0
    Then aₙ = aₙ, as desired
      := rfl
  Case n + 1
    Then aₙ = aₙ, as desired
      := rfl",
  accept "an induction on n goes on with n beside aₙ"
"Theorem t
  Let n ∈ ℕ and aₙ ∈ ℝ
  Then 0 + n = n
Proof
  We use induction on n
  Case 0
    Then 0 + 0 = 0, as desired
      := rfl
  Case n + 1
    By the induction hypothesis, 0 + (n + 1) = n + 1, as desired
      := congrArg (fun k ↦ k + 1) ‹0 + n = n›",
  accept "the cases of n go on with n"
"Theorem t
  Let n ∈ ℕ and aₙ ∈ ℝ
  Then 0 + n = n
Proof
  We consider the cases of n
  Case 0
    Then 0 + 0 = 0, as desired
      := rfl
  Case n + 1
    Then 0 + (n + 1) = n + 1, as desired
      := by omega",
  accept "a strong induction on n goes on with n" <| constant "n" "n"
"  We use strong induction on n
  We consider the cases n = 0 and 0 < n
    := by omega
  Case n = 0
    Then f n = 0, as desired
      := by rw [‹n = 0›]; exact ‹f 0 = 0›
  Case 0 < n
    By the induction hypothesis, f (n - 1) = 0
      := ih (n - 1) (by omega)
    Hence f n = 0, as desired
      := by rw [show n = n - 1 + 1 by omega, ‹∀ j : ℕ, f (j + 1) = f j›]; exact ‹f (n - 1) = 0›",
  refuse "a case of an induction on m, which binds n anew" "n + 1"
    "aₙ already has a meaning here (aₙ ∈ ℝ), and n does not change it."
"Theorem t
  Let m ∈ ℕ and aₙ ∈ ℝ
  Then 0 + m = m
Proof
  We use induction on m
  Case 0
    Then 0 + 0 = 0, as desired
      := rfl
  Case n + 1
    Then 0 + (n + 1) = n + 1, as desired
      := by omega",
  accept "a value that the text does not name is m beside aₙ" <| constant "x" "x + 0" <| inductsOnValue "m",
  refuse "and it is not n" "n = 0 and 0 < n" "Unknown identifier `n`" <| constant "x" "x + 0" <| inductsOnValue "n",
  accept "nor is it n under a standing n that the statement does not use" <| "Throughout, let n ∈ ℕ\n\n" ++
    (constant "x" "x + 0" <| inductsOnValue "m").replace " and aₙ ∈ ℝ" "",
  accept "a value that the text does not name, where each of its letters has a meaning"
"Theorem t
  Let f : ℕ → ℕ and n, m, k, n', m', k', x ∈ ℕ
  Suppose f 0 = 0
  Suppose ∀ j : ℕ, f (j + 1) = f j
  Suppose n = 7
  Then f (x + 0) = 0 ∧ n = 7
Proof
  We use strong induction on x + 0
  We consider the cases x = 0 and 0 < x
    := by omega
  Case x = 0
    Then f (x + 0) = 0 ∧ n = 7, as desired
      := ⟨by rw [‹x = 0›]; exact ‹f 0 = 0›, ‹n = 7›⟩
  Case 0 < x
    By the induction hypothesis, f (x - 1 + 0) = 0 ∧ n = 7
      := ih (x - 1) (by omega) (x - 1) rfl
    Hence f (x + 0) = 0 ∧ n = 7, as desired
      := by
        rw [show x + 0 = x - 1 + 0 + 1 by omega, ‹∀ j : ℕ, f (j + 1) = f j›]
        exact ‹f (x - 1 + 0) = 0 ∧ n = 7›",
  accept "control: a case that uses the subscript, which has its meaning already"
"Theorem t
  Let n ∈ ℕ and aₙ ∈ ℝ
  Then (n = 0 ∨ 0 < n) ∧ aₙ = aₙ
Proof
  We consider the cases n = 0 and 0 < n
    := by omega
  Case n = 0
    Then (n = 0 ∨ 0 < n) ∧ aₙ = aₙ, as desired
      := ⟨Or.inl ‹n = 0›, rfl⟩
  Case 0 < n
    Then (n = 0 ∨ 0 < n) ∧ aₙ = aₙ, as desired
      := ⟨Or.inr ‹0 < n›, rfl⟩",
  accept "control: the subscript first, then the name"
"Theorem t
  Let n ∈ ℕ
  Then ∃ aₙ : ℕ, aₙ = n
Proof
  Take n
  Then n = n, as desired
    := rfl"]

def indexAfterItsSum : Control :=
  refuse "a sum whose index follows its body" "i, x i + y i"
    "i already has a meaning here (i ∈ Fin 5). The i after the sum is that one: write `∑ i, (x i + y i)`, or choose another letter for the sum." <|
"Theorem t
  Let x, y : Fin 5 → ℝ and i ∈ Fin 5
  Suppose ∑ i, x i + y i = 0, and call this h
  Then ∑ j, x j + y i = 0
Proof
  By h, ∑ j, x j + y i = 0, as desired
    := h"

def sums : List Control := [
  indexAfterItsSum,
  refuse "the same with a bounded index, and a difference" "i ∈ Finset.range 5, x i - y i"
    "i already has a meaning here (i ∈ ℕ). The i after the sum is that one: write `∑ i ∈ Finset.range 5, (x i - y i)`, or choose another letter for the sum."
"Theorem t
  Let x, y : ℕ → ℝ and i ∈ ℕ
  Suppose ∑ i ∈ Finset.range 5, x i - y i = 0, and call this h
  Then ∑ j ∈ Finset.range 5, x j - y i = 0
Proof
  By h, ∑ j ∈ Finset.range 5, x j - y i = 0, as desired
    := h",
  refuse "an index that follows its sum on both sides of an equation" "i, x i + y i"
    "i already has a meaning here (i ∈ Fin 5). The i after the sum is that one: choose another letter for the sum."
"Theorem t
  Let x, y : Fin 5 → ℝ and i ∈ Fin 5
  Then ∑ i, x i + y i = y i + ∑ i, x i
Proof
  Then ∑ i, x i + y i = y i + ∑ i, x i, as desired
    := by ring",
  refuse "the same with a standing index" "i ∈ Finset.range 5, x i + y i"
    "i already has a meaning here (i ∈ ℕ). The i after the sum is that one: choose another letter for the sum."
"Throughout, let i ∈ ℕ

Theorem t
  Let x, y : ℕ → ℝ
  Then ∑ i ∈ Finset.range 5, x i + y i = y i + ∑ i ∈ Finset.range 5, x i
Proof
  Then ∑ i ∈ Finset.range 5, x i + y i = y i + ∑ i ∈ Finset.range 5, x i, as desired
    := by ring",
  refuse "a product whose index follows its body, with no sum of the two" "i, x i = x i"
    "i already has a meaning here (i ∈ Fin 5). The i after the product is that one: choose another letter for the product."
"Theorem t
  Let x : Fin 5 → ℝ and i ∈ Fin 5
  Suppose ∏ i, x i = x i, and call this h
  Then ∏ j, x j = x i
Proof
  By h, ∏ j, x j = x i, as desired
    := h",
  accept "control: brackets around the sum"
"Theorem t
  Let x, y : Fin 5 → ℝ and i ∈ Fin 5
  Then (∑ i, x i) + y i = y i + ∑ j, x j
Proof
  Then (∑ i, x i) + y i = y i + ∑ j, x j, as desired
    := by ring",
  accept "control: another letter"
"Theorem t
  Let x, y : Fin 5 → ℝ and i ∈ Fin 5
  Then ∑ j, x j + y i = y i + ∑ j, x j
Proof
  Then ∑ j, x j + y i = y i + ∑ j, x j, as desired
    := by ring"]

/-! ## Texts that are read after their command

A structure's axiom, a clause of a smallest set, a `with` clause and a part's heading are one token of
the command until it is elaborated. What they bind follows the same rules. -/

/-- A structure for the `with` clauses below. -/
def stillSets : String :=
"Definition Still (still set)
  A still set is a set V together with
    a move, written u ⋄ v ∈ V, for u, v ∈ V,
  such that
    (still) for all u, v ∈ V, u ⋄ v = u

"

def laterTexts : List Control := [
  refuse "an axiom's quantifier over the subscript of a name in scope" "n ∈ ℕ and x"
    "aₙ already has a meaning here (aₙ ∈ ℕ), and n does not change it."
"Definition Spaced (spaced set)
  Let aₙ ∈ ℕ
  A spaced set over aₙ is a set X together with
    a distance, written d x y ∈ ℕ, for x, y ∈ X,
  such that
    (bounded) for all n ∈ ℕ and x ∈ X, d x x ≤ aₙ + n",
  accept "control: another letter for the quantifier of the axiom"
"Definition Spaced (spaced set)
  Let aₙ ∈ ℕ
  A spaced set over aₙ is a set X together with
    a distance, written d x y ∈ ℕ, for x, y ∈ X,
  such that
    (bounded) for all m ∈ ℕ and x ∈ X, d x x ≤ aₙ + m",
  refuse "a clause's quantifier over the subscript of a name that the clause leaves unbound" "n : ℕ, n = n"
    "aₙ already has a meaning here (aₙ ∈ ℕ), and n does not change it."
"Definition greedy
  The k ∈ ℕ such that k is greedy form the smallest set such that
    (base) 0 is greedy;
    (step) if ∀ n : ℕ, n = n, then (aₙ + 3) is greedy",
  accept "control: another letter for the quantifier of the clause"
"Definition greedy
  The k ∈ ℕ such that k is greedy form the smallest set such that
    (base) 0 is greedy;
    (step) if ∀ i : ℕ, i = i, then (aₙ + 3) is greedy",
  refuse "an axiom's quantifier over the structure's set" "M : ℕ, M = 0"
    "M already has a meaning here. Choose another name."
"Definition Magma (magma)
  A magma is a set M together with
    a product, written x ⋄ y ∈ M, for x, y ∈ M,
  such that
    (idempotence) for all x ∈ M, x ⋄ x = x ∧ ∃ M : ℕ, M = 0",
  refuse "an axiom's quantifier over the name of an operation" "d : ℕ, d = 0"
    "d already has a meaning here (d : X → X → ℕ). Choose another name."
"Definition Spaced (spaced set)
  A spaced set is a set X together with
    a distance, written d x y ∈ ℕ, for x, y ∈ X,
  such that
    (bounded) for all x ∈ X, d x x = 0 ∧ ∃ d : ℕ, d = 0",
  accept "control: other letters for both"
"Definition Spaced (spaced set)
  A spaced set is a set X together with
    a distance, written d x y ∈ ℕ, for x, y ∈ X,
  such that
    (bounded) for all x ∈ X, d x x = 0 ∧ ∃ c : ℕ, c = 0",
  refuse "an axiom's element, which no later axiom uses, a standing variable" "(point) there is an element e"
    "e already has a meaning here (e ∈ ℕ). Choose another name."
"Throughout, let e ∈ ℕ

Definition Pointed (pointed set)
  A pointed set is a set M such that
    (point) there is an element e ∈ M such that e = e",
  refuse "an axiom's element, an operation" "(point) there is an element d"
    "d already has a meaning here. Choose another name."
"Definition Spaced (spaced set)
  A spaced set is a set X together with
    a distance, written d x y ∈ ℕ, for x, y ∈ X,
  such that
    (point) there is an element d ∈ X such that d = d",
  accept "control: another letter for the element"
"Throughout, let e ∈ ℕ

Definition Spaced (spaced set)
  A spaced set is a set X together with
    a distance, written d x y ∈ ℕ, for x, y ∈ X,
  such that
    (point) there is an element c ∈ X such that c = c",
  refuse "a clause's quantifier over a name that the clause leaves unbound" "m : ℕ, m = m"
    "m already has a meaning here (m ∈ ℕ). Choose another name."
"Definition greedy
  The k ∈ ℕ such that k is greedy form the smallest set such that
    (base) 0 is greedy;
    (step) if ∀ m : ℕ, m = m, then (m + 3) is greedy",
  accept "control: another letter for the quantifier"
"Definition greedy
  The k ∈ ℕ such that k is greedy form the smallest set such that
    (base) 0 is greedy;
    (step) if ∀ i : ℕ, i = i, then (m + 3) is greedy",
  refuse "a part's heading that binds the subscript of a name in scope" "n ∈ ℕ, aₙ ≤ C)"
    "aₙ already has a meaning here (aₙ ∈ ℕ), and n does not change it."
"Theorem t
  Let aₙ, C ∈ ℕ
  Suppose aₙ ≤ C
  Then (for all m ∈ ℕ, aₙ ≤ C) ∧ 0 = 0
Proof that (for all n ∈ ℕ, aₙ ≤ C)
  Let m ∈ ℕ
  Then aₙ ≤ C, as desired
    := ‹aₙ ≤ C›
Proof that 0 = 0
  Then 0 = 0, as desired
    := rfl",
  accept "control: another letter in the heading"
"Theorem t
  Let aₙ, C ∈ ℕ
  Suppose aₙ ≤ C
  Then (for all m ∈ ℕ, aₙ ≤ C) ∧ 0 = 0
Proof that (for all k ∈ ℕ, aₙ ≤ C)
  Let m ∈ ℕ
  Then aₙ ≤ C, as desired
    := ‹aₙ ≤ C›
Proof that 0 = 0
  Then 0 = 0, as desired
    := rfl",
  refuse "a part's heading that binds a name in scope" "k ∈ ℕ, k = k)"
    "k already has a meaning here (k ∈ ℕ). Choose another name."
"Theorem t
  Let k ∈ ℕ
  Then (for all m ∈ ℕ, m = m) ∧ k = k
Proof that (for all k ∈ ℕ, k = k)
  Let m ∈ ℕ
  Then m = m, as desired
    := rfl
Proof that k = k
  Then k = k, as desired
    := rfl",
  accept "control: a new letter in that heading"
"Theorem t
  Let k ∈ ℕ
  Then (for all m ∈ ℕ, m = m) ∧ k = k
Proof that (for all j ∈ ℕ, j = j)
  Let m ∈ ℕ
  Then m = m, as desired
    := rfl
Proof that k = k
  Then k = k, as desired
    := rfl",
  refuse "a `with` clause that binds the subscript of a name in scope" "n ⋄ v = aₙ, is not"
    "aₙ already has a meaning here (aₙ ∈ ℕ), and n does not change it."
    (stillSets ++
"Theorem t
  Let aₙ ∈ ℕ
  Then ℕ, with the move n ⋄ v = aₙ, is not a still set
Proof
  We have aₙ ≠ aₙ + 1
    := (Nat.succ_ne_self aₙ).symm
  Suppose ℕ, with the move u ⋄ v = aₙ, is a still set, and call this h
  By h, aₙ = aₙ + 1, a contradiction
    := h (aₙ + 1) 0"),
  refuse "a `with` clause that binds a name of its own sentence" "u ⋄ v = u, is"
    "u already has a meaning here (u ∈ ℕ). Choose another name."
    (stillSets ++
"Theorem t
  For all u ∈ ℕ, ℕ, with the move u ⋄ v = u, is a still set
Proof
  Let w ∈ ℕ
  Then ℕ, with the move u ⋄ v = u, is a still set, as desired
    := fun u v ↦ rfl"),
  accept "control: other letters in the `with` clauses"
    (stillSets ++
"Theorem t
  Let aₙ ∈ ℕ
  Then ℕ, with the move u ⋄ v = aₙ, is not a still set
Proof
  We have aₙ ≠ aₙ + 1
    := (Nat.succ_ne_self aₙ).symm
  Suppose ℕ, with the move u ⋄ v = aₙ, is a still set, and call this h
  By h, aₙ = aₙ + 1, a contradiction
    := h (aₙ + 1) 0

Theorem s
  For all w ∈ ℕ, ℕ, with the move u ⋄ v = u, is a still set
Proof
  Let w ∈ ℕ
  Then ℕ, with the move u ⋄ v = u, is a still set, as desired
    := fun u v ↦ rfl")]

/-! ## A name in an operation -/

def operations : List Control := [
  refuse "an x in the operand is no variable of the operation's" "this" "a ⋅ x = b ⋅ x"
"Theorem t
  Let a, b, x ∈ ℕ
  Then a = b → a ⋅ a = b ⋅ b
Proof
  Suppose a = b, and call this h
  Applying (fun y ↦ y ⋅ x) to both sides of h gives a ⋅ a = b ⋅ b
    := this",
  accept "the text's own x"
"Theorem t
  Let a, b, x ∈ ℕ
  Then a = b → a ⋅ x = b ⋅ x
Proof
  Suppose a = b, and call this h
  Applying (fun y ↦ y ⋅ x) to both sides of h gives a ⋅ x = b ⋅ x
    := this"]

/-! ## The spellings that the messages offer -/

def spellings : List Control := [
  accept "two names and a condition on both"
"Theorem t
  Let a, b ∈ ℝ be such that a > 0 ∧ a < b
  Then a = a
Proof
  Then a = a, as desired
    := rfl",
  accept "two groups and a condition on both"
"Theorem t
  Let a ∈ ℝ and b ∈ ℝ be such that a < b
  Then a = a
Proof
  Then a = a, as desired
    := rfl",
  accept "a condition on a standing variable, supposed"
"Throughout, let n ∈ ℕ

Theorem t
  Suppose n > 0
  Then n ≥ 1
Proof
  Then n ≥ 1, as desired
    := by omega",
  accept "the statement's `Let` not written again"
"Theorem t
  Let n ∈ ℕ be such that n > 0
  Then n ≥ 1
Proof
  Then n ≥ 1, as desired
    := by omega",
  accept "the premise of the conclusion, supposed"
"Theorem t
  Let x ∈ ℝ
  Then x > 0 → x = x
Proof
  Suppose x > 0
  Then x = x, as desired
    := rfl",
  accept "a choice whose bound uses a variable chosen before it"
"Theorem t
  ∃ z : ℕ, z > 5
Proof
  Choose x ∈ ℕ and y ≤ x such that y > 5
    := ⟨6, 6, by omega⟩
  Take y
  Then y > 5, as desired
    := ‹y ≤ x ∧ y > 5›.2",
  accept "`for all`, the same"
"Theorem t
  For all x ∈ ℕ and y ≤ x, y = y
Proof
  Let x ∈ ℕ
  Let y ≤ x
  Then y = y, as desired
    := rfl",
  accept "a choice with a condition"
"Theorem t
  ∃ m : ℕ, m = 6
Proof
  Choose n ∈ ℕ such that n > 5 ∧ n = 6
    := ⟨6, by omega⟩
  Then ∃ m : ℕ, m = 6, as desired
    := ⟨n, this.2⟩",
  accept "a choice of two with a condition"
"Theorem t
  ∃ m : ℕ, m = 5
Proof
  Choose a, b ∈ ℕ such that a < b ∧ a = 5
    := ⟨5, 6, by omega⟩
  Then ∃ m : ℕ, m = 5, as desired
    := ⟨a, this.2⟩",
  accept "`there exists` after a reason, with a condition"
"Theorem t
  Suppose ∃ m : ℕ, m > 5 ∧ m = 6, and call this h
  Then ∃ m : ℕ, m = 6
Proof
  By h, there exists n ∈ ℕ such that n > 5 ∧ n = 6
    := h
  Then ∃ m : ℕ, m = 6, as desired
    := ⟨n, this.2⟩",
  accept "`For each` with a condition"
"Theorem t
  ∃ g : ℕ → ℕ, g 1 = 1
Proof
  For each k ∈ ℕ such that k > 0, define w k = k
  Take w
  Then w 1 = 1, as desired
    := this 1 (by omega)",
  accept "a range with a condition"
"Theorem t
  1 ≤ 3
Proof
  We have 1 ≤ y for every y : ℕ such that y > 0
    := by omega
  Then 1 ≤ 3, as desired
    := this 3 (by omega)",
  accept "`For all` with a condition"
"Theorem t
  For all x ∈ ℝ such that x > 0, x = x
Proof
  Let x ∈ ℝ be such that x > 0
  Then x = x, as desired
    := rfl",
  accept "`For all` of two variables, with two conditions"
"Theorem t
  For all a, b ∈ ℝ such that a < b ∧ a > 0, a = a
Proof
  Let a, b ∈ ℝ be such that a < b ∧ a > 0
  Then a = a, as desired
    := rfl",
  accept "`There exists` with two conditions"
"Theorem t
  There exists n ∈ ℕ such that n > 5 ∧ n = 6
Proof
  Take 6
    := by omega
  Then 6 = 6, as desired
    := rfl",
  accept "a statement, with `be`"
"Theorem t
  Let x ∈ ℝ be such that x > 0
  Then x > 0
Proof
  Then x > 0, as desired
    := ‹x > 0›",
  accept "a statement, without `be`"
"Theorem t
  Let x ∈ ℝ such that x > 0
  Then x > 0
Proof
  Then x > 0, as desired
    := ‹x > 0›",
  accept "two conditions"
"Theorem t
  Let x ∈ ℝ be such that x > 0 ∧ x < 1
  Then x < 1
Proof
  Then x < 1, as desired
    := ‹x > 0 ∧ x < 1›.2",
  accept "`Throughout`, with `be`"
"Throughout, let x ∈ ℝ be such that x > 0

Theorem t
  x > 0
Proof
  Then x > 0, as desired
    := ‹x > 0›",
  accept "`Throughout`, without `be`"
"Throughout, let x ∈ ℝ such that x > 0

Theorem t
  x > 0
Proof
  Then x > 0, as desired
    := ‹x > 0›",
  accept "a condition on a standing variable"
"Throughout, let x ∈ ℝ

Theorem t
  Suppose x > 0
  Then x > 0
Proof
  Then x > 0, as desired
    := ‹x > 0›",
  accept "a proof, with `be`"
"Theorem t
  ∀ x : ℝ, x > 0 → 0 < x
Proof
  Let x ∈ ℝ be such that x > 0
  Then 0 < x, as desired
    := ‹x > 0›",
  accept "a proof, without `be`"
"Theorem t
  ∀ x : ℝ, x > 0 → 0 < x
Proof
  Let x ∈ ℝ such that x > 0
  Then 0 < x, as desired
    := ‹x > 0›",
  accept "a noun, without `be`"
"attribute [local phrase \"G is a group\"] Group
attribute [local phrase \"α is nontrivial\"] Nontrivial

example : True := trivial

Theorem t
  Let G be a group such that G is nontrivial
  Then G is nontrivial
Proof
  Then G is nontrivial, as desired
    := ‹G is nontrivial›",
  accept "a function that has a property"
"attribute [local phrase \"f is injective\"] Function.Injective

example : True := trivial

Theorem t
  Let f : ℕ → ℕ be such that f is injective
  Then f is injective
Proof
  Then f is injective, as desired
    := ‹f is injective›"]

/-! ## The fact of `Let x ∈ S` has no name -/

def unnamed : List Control := [
  accept "a statement may call another fact hx"
"Theorem t
  Let S ⊆ ℕ
  Suppose ∃ y : ℕ, y ∈ S, and call this hx
  Let x ∈ S
  Then ∃ y : ℕ, y ∈ S
Proof
  By hx, ∃ y : ℕ, y ∈ S, as desired
    := hx",
  refuse "a proof cites a name that no text gives" "hx" "hx"
"Theorem t
  Let S ⊆ ℕ
  Let x ∈ S
  Then x ∈ S
Proof
  By hx, x ∈ S, as desired
    := hx",
  accept "control: the fact itself"
"Theorem t
  Let S ⊆ ℕ
  Let x ∈ S
  Then x ∈ S
Proof
  Then x ∈ S, as desired
    := ‹x ∈ S›",
  accept "`the definition of x` is that fact, in the statement"
"Theorem t
  Let x ∈ {n : ℕ | n > 2}
  Then x > 2
Proof
  By the definition of x, x > 2, as desired
    := ‹x ∈ {n : ℕ | n > 2}›",
  accept "the same, in the proof"
"Theorem t
  ∀ x ∈ {n : ℕ | n > 2}, x > 2
Proof
  Let x ∈ {n : ℕ | n > 2}
  By the definition of x, x > 2, as desired
    := ‹x ∈ {n : ℕ | n > 2}›",
  accept "the same, beside a fact that the statement calls hx"
"Theorem t
  Let x ∈ {n : ℕ | n > 2}
  Suppose x < 9, and call this hx
  Then x > 2 ∧ x < 9
Proof
  By the definition of x, x > 2
    := ‹x ∈ {n : ℕ | n > 2}›
  By hx, x < 9
    := hx
  Thus x > 2 ∧ x < 9, as desired
    := ⟨‹x > 2›, ‹x < 9›⟩",
  refuse "a proof that uses the fact called hx, and cites `the definition of x` too"
    "By hx and the definition" "the justification does not use"
"Theorem t
  Let x ∈ {n : ℕ | n > 2}
  Suppose x < 9, and call this hx
  Then x < 9
Proof
  By hx and the definition of x, x < 9, as desired
    := hx"]

/-! ## A heading under `… in`

Lean gives a linter `open Nat in Theorem …` as one command, which is not Arta's. What the reader says of a formula
is the same with such a line and without it. -/

def underLines : List Control :=
  [("set_option", "set_option maxHeartbeats 400000 in\n"),
   ("open", "open Nat in\n"),
   ("omit", "variable {α : Type} [DecidableEq α]\n\nomit [DecidableEq α] in\n")].flatMap fun (word, lines) =>
    [separateQuantifiers, nestedQuantifier, boundedSequence, indexAfterItsSum].map fun c =>
      { c with about := s!"{c.about}, under `{word} … in`", text := lines ++ c.text }

/-! ## A number before a name

`Theorem 3.8 t` begins Lean's own form of a numbered theorem too, whose grammar takes `Let n : Nat` and `Then n = n` for
binders and a type. The text has one reading, the heading, and what the reader says of it is the same with a number
and without. -/

def numbered : List Control :=
  ["t", "3.8 t"].flatMap fun name => [
    accept s!"sentences that are binders and a type to Lean, under `Theorem {name}`" <|
      s!"Theorem {name}
  Let n : Nat
  Then n = n
Proof
  Then n = n, as desired
    := rfl",
    refuse s!"a quantifier inside the scope of its letter, under `Theorem {name}`" "k : Nat, k = k) → k"
      "k already has a meaning here (k ∈ ℕ). Choose another name." <|
      s!"Theorem {name}
  Let n : Nat
  Then (∀ k : Nat, (∀ k : Nat, k = k) → k = k)
Proof
  Let k : Nat
  Suppose ∀ m : Nat, m = m
  Then k = k, as desired
    := rfl"]

/-- Two results with the number 1.1, both in scope, and a proof of `claim` that begins with `citation`. -/
def citedTwice (citation : String) (claim := "n = n") (ending := "Then n = n, as desired\n    := rfl") : String :=
  s!"namespace One

Theorem 1.1 first
  ∃ k : ℕ, k = 1
Proof
  Take 1
  Then (1 : ℕ) = 1
    := rfl

end One

namespace Two

Theorem 1.1 second
  ∃ k : ℕ, k = 2
Proof
  Take 2
  Then (2 : ℕ) = 2
    := rfl

end Two

open One Two

Theorem 1.2 third
  Let n ∈ ℕ
  Then {claim}
Proof
  {citation}
  {ending}"

def sharedNumber : List Control :=
  let text (cited : String) := citedTwice s!"By {cited}, choose m ∈ ℕ such that m = 1\n    := first" "∃ m : ℕ, m = 1"
    "Take m\n  Then m = 1, as desired\n    := this"
  [refuse "a citation by a number that two results have" "1.1, choose" "1.1 is the number of 2 results here: `"
     (text "1.1"),
   accept "control: the citation by the result's name" (text "first")]

/-! ## A text that is kept and read later -/

/-- The statement in a part's heading is one token, which is read after the heading. A book spells its signs there as
everywhere. -/
def readLater : List Control := [
  refuse "a sign of a part's heading" "<= 1" "`<=`"
"Theorem t
  0 ≤ 1 ∧ True
Proof that 0 <= 1
  Then 0 ≤ 1, as desired
    := Nat.zero_le 1
Proof that True
  Then True, as desired
    := trivial",
  accept "control: the sign of the text"
"Theorem t
  0 ≤ 1 ∧ True
Proof that 0 ≤ 1
  Then 0 ≤ 1, as desired
    := Nat.zero_le 1
Proof that True
  Then True, as desired
    := trivial"]

/-- Every table, by its name. -/
def tables : List (String × List Control) := [
  ("statements", statements), ("standing", standing), ("proofs", proofs), ("cases", cases),
  ("definitions", definitions), ("forms", boundByForms), ("ranges", ranges),
  ("bindings", bindings), ("oneBinding", oneBinding),
  ("formulas", formulas), ("bounds", bounds), ("subscripts", subscripts), ("sums", sums),
  ("underLines", underLines), ("numbered", numbered), ("sharedNumber", sharedNumber),
  ("later texts", laterTexts),
  ("operations", operations), ("spellings", spellings), ("readLater", readLater), ("unnamed", unnamed)]

elab "#name_controls" : command => do
  for (table, controls) in tables do
    let mut failed := 0
    for c in controls do
      if let some said ← problem? c then
        failed := failed + 1
        logError m!"NAME_CONTROL_FAILED/{table}/{c.about}: {said}"
    logInfo m!"NAME_CONTROLS/{table}: {controls.length - failed} of {controls.length} hold"

#name_controls

/-! ## Two faults in one sentence

A text is refused for its first fault. Where one sentence has two, this comes first:

* the point of a number such as `1.`, since the sentence then does not parse;
* a name that already has a meaning, before the letter of a notation, a sign with a meaning of its own
  and a number that two results have;
* that meaning of a sign, before a name that the sentence which defines the sign binds after it;
* the reason that a list of cases owes, before the letter of a notation.

Where the letter comes second it is said too, since it is looked for after the whole command. -/

/-- A text with two faults in one sentence: what they are, the one that comes first at the front, and
how each error begins, in the order in which they are said. -/
structure Meeting where
  about : String
  said : List String
  text : String

/-- What the errors of `m`'s text are, if they are not those of the table. -/
def Meeting.problem? (m : Meeting) : CommandElabM (Option String) := do
  let said := (← saidOf m.text).toList.map (·.words)
  if said.length == m.said.length && (said.zip m.said).all fun (words, start) => words.startsWith start then
    return none
  return s!"it says: {said}"

/-- A definition of `S(n)`, after which `S(3)` is a notation. -/
def plusOne : String := "Definition plus_one
  Let n ∈ ℕ
  Define S(n) = n + 1
"

def meetings : List Meeting := [
  { about := "a point and a name, in a statement"
    said := ["Delete the point, or write 1.0."]
    text :=
"Theorem t
  Let x ∈ ℝ
  Let x ∈ ℝ be such that 1. < x
  Then x = x
Proof
  Then x = x, as desired
    := rfl" },
  { about := "a point and a name, in a proof"
    said := ["Delete the point, or write 1.0.", "unsolved goals"]
    text :=
"Theorem t
  Let x ∈ ℝ
  Then x = x
Proof
  Choose x ∈ ℝ such that 1. < x
    := ⟨2, by norm_num⟩
  Then x = x, as desired
    := rfl" },
  { about := "a point and a letter"
    said := ["Delete the point, or write 1.0."]
    text := plusOne ++
"Theorem t
  Let S ∈ ℕ
  Suppose S(3) = S ∧ (1. : ℝ) = 1
  Then S = 4
Proof
  Then S = 4, as desired
    := ‹S(3) = S ∧ (1.0 : ℝ) = 1›.1.symm" },
  { about := "a point and a sign"
    said := ["Delete the point, or write 1.0."]
    text :=
"Definition half_more
  Let a, b ∈ ℝ
  Define a + b = a + 1. / 2" },
  { about := "a point and a list of cases"
    said := ["Delete the point, or write 1.0.", "unsolved goals"]
    text :=
"Theorem t
  Let x ∈ ℝ
  Then x = x
Proof
  We consider the cases x = 1. and x ≠ 2
  Case x = 1
    Then x = x, as desired
      := rfl
  Case x ≠ 2
    Then x = x, as desired
      := rfl" },
  { about := "a name and a letter, in a statement"
    said := ["S already has a meaning here (S ∈ ℕ)"]
    text := plusOne ++
"Theorem t
  Let S ∈ ℕ
  Let S ∈ ℕ be such that S(3) = S
  Then S = 4
Proof
  Then S = 4, as desired
    := ‹S(3) = S›.symm" },
  { about := "a name and a letter, in a proof"
    said := ["S already has a meaning here (S ∈ ℕ)"]
    text := plusOne ++
"Theorem t
  Let S ∈ ℕ
  Then S = S
Proof
  Choose S ∈ ℕ such that S(3) = S
    := ⟨4, rfl⟩
  Then S = S, as desired
    := rfl" },
  { about := "a name and a letter, in a formula"
    said := ["S already has a meaning here (S ∈ ℕ)", "S already has a meaning here: line "]
    text := plusOne ++
"Theorem t
  ∀ S : ℕ, (∀ S : ℕ, S = S) → S(3) = 4
Proof
  Let S ∈ ℕ
  Suppose ∀ T : ℕ, T = T
  Then S(3) = 4, as desired
    := rfl" },
  { about := "a name and a sign"
    said := ["a already has a meaning here (a ∈ ℕ)"]
    text :=
"Definition first_of_two
  Let a, b ∈ ℕ
  Let a ∈ ℕ
  Define a + b = a" },
  { about := "a sign and a name that its definition binds"
    said := ["+ already has a meaning on ℕ"]
    text :=
"Definition plus_again
  Let a, b ∈ ℕ
  Define a + b to be the unique a ∈ ℕ such that a = b
Proof of existence and uniqueness
  Take b
  Then b = b
    := rfl" },
  { about := "a name and a number that two results have"
    said := ["n already has a meaning here (n ∈ ℕ)"]
    text := citedTwice "By 1.1, choose n ∈ ℕ such that n = 1\n    := first" },
  { about := "a list of cases and a letter"
    said := ["unjustified sentence that no draft proves", "S already has a meaning here: line "]
    text := plusOne ++
"Theorem t
  Let S ∈ ℕ
  Then S = S
Proof
  We consider the cases S(3) = S and S(3) ≠ 0
  Case S(3) = S
    Then S = S, as desired
      := rfl
  Case S(3) ≠ 0
    Then S = S, as desired
      := rfl" }]

elab "#meetings" : command => do
  let mut failed := 0
  for m in meetings do
    if let some said ← m.problem? then
      failed := failed + 1
      logError m!"NAME_CONTROL_FAILED/meetings/{m.about}: {said}"
  logInfo m!"NAME_CONTROLS/meetings: {meetings.length - failed} of {meetings.length} hold"

#meetings

/-! ## The macro that reads a bound -/

/-- Lean tries the latest macro first, and a chunk that declares a relation, `∃ x ∤ d, p`, brings
one that reads the bound after `x`. The reader's own must come before them all. -/
elab "#bound_reader_control" : command => do
  let macros := macroAttribute.getEntries (← getEnv) ``Lean.«termSatisfies_binder_pred%__»
  unless (macros.head?.map (·.declName)) == some ``Arta.Bounds.readPredicateBefore do
    logError m!"NAME_CONTROL_FAILED/reader: the first macro is {macros.map (·.declName)}"
  logInfo m!"NAME_CONTROLS/reader: {macros.length} macros read"

#bound_reader_control

end Arta.NameControls
