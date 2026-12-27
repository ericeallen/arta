import ArtaReader.Certify.Emission

/-!
# Certificate theorems are written only for a text that gives its reasons

A draft can prove what a text gives no reason for. The proof is then whole, its certificate accepts it,
and only the text shows the gap. `arta-lean check` and `arta-lean dev certify` refuse such a text, and
`#certify_theorems` must refuse it by the same judgment (`ArtaReader.Obligations`). Each text here gets
its two theorems as it stands, and none without its reason, which a draft then supplies.
-/

namespace Arta.Certify.EmissionControls

open Lean Elab Command

/-- An equation only once it is unfolded, so that the core text of a substitution by it does not show
that a reason is missing. -/
def Twice (a b : Nat) : Prop := b = 2 ⋅ a

/-- A theorem with one reason to leave out: `reason`, on the line after `before`, whose last line begins
the sentence that owes it. -/
structure Text where
  name : Name
  before : List String
  reason : String
  after : List String

/-- A substitution by an equation that a definition hides. -/
def substitution : Text where
  name := `twice
  before := [
    "Theorem twice",
    "  Let a, b ∈ Nat",
    "  Suppose Twice a b",
    "  Then b + b = 2 ⋅ a + 2 ⋅ a",
    "Proof",
    "  Substituting 2 ⋅ a for b"]
  reason := "‹Twice a b›"
  after := [
    "  Then 2 ⋅ a + 2 ⋅ a = 2 ⋅ a + 2 ⋅ a, as desired",
    "    := rfl"]

/-- A fact that the statement notes, which no certificate covers. -/
def notedFact : Text where
  name := `noted
  before := [
    "Theorem noted",
    "  Let n ∈ Nat",
    "  Note that 0 < n + 1"]
  reason := "Nat.succ_pos n"
  after := [
    "  Then n + 0 = n",
    "Proof",
    "  Then n + 0 = n, as desired",
    "    := rfl"]

/-- What `#certify_theorems` makes of `text`, with its reason or without: the errors, and whether both
theorems of the certificate are there after it. A draft has the reason to try. The environment and the
messages are left as they are. -/
def certifying (text : Text) (withReason : Bool) : CommandElabM (List String × Bool) := do
  let command := "#certify_theorems kernel" :: text.before
  let reason := if withReason then [s!"    := {text.reason}"] else []
  let source := "\n".intercalate (command ++ reason ++ text.after) ++ "\n"
  let drafts := Json.mkObj [("<emission>",
    Json.mkObj [(s!"{command.length}:2", toJson #[s!"exact {text.reason}"])])]
  let saved ← get
  try
    IO.FS.withTempDir fun dir => do
      let path := (dir / "drafts.json").toString
      IO.FS.writeFile path drafts.compress
      modify ({ · with messages := {} })
      -- That a draft was needed is a warning, whatever this run's options make of one.
      withScope (fun scope => { scope with
          opts := warningAsError.set (arta.draftCandidates.set scope.opts path) false }) do
        let scope ← getScope
        let context : Parser.ParserModuleContext := {
          env := ← getEnv, options := scope.opts, currNamespace := scope.currNamespace
          openDecls := scope.openDecls }
        let (stx, _, messages) :=
          Parser.parseCommand (Parser.mkInputContext source "<emission>") context {} {}
        modify ({ · with messages })
        withReader ({ · with fileMap := source.toFileMap, fileName := "<emission>" }) <|
          elabCommandTopLevel stx
    let errors ← ((← get).messages.toList.filter (·.severity == .error)).mapM (·.data.toString)
    let certificate := (← getCurrNamespace) ++ text.name ++ `certificate
    let env ← getEnv
    return (errors, [`accepted, `correspondence].all fun part => env.contains (certificate ++ part))
  finally set saved

run_cmd
  for text in [substitution, notedFact] do
    let (errors, written) ← certifying text (withReason := true)
    unless errors.isEmpty && written do
      logError m!"{text.name}: no certificate theorems for a text that gives its reason: {errors}"
    let (errors, written) ← certifying text (withReason := false)
    let refusal := s!"gives no reason on line {text.before.length + 1}"
    if written || errors.length != 1 || !errors.all (·.contains refusal) then
      logError m!"{text.name}: {if written then "certificate theorems" else "no refusal"} for a text \
        that {refusal}: {errors}"

end Arta.Certify.EmissionControls
