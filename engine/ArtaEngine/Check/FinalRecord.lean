module
public import ArtaEngine.Check.Result
public import ArtaEngine.Check.Kernel
public import ArtaEngine.Modules.ChapterShape
public import ArtaEngine.StatementPage.Publish
public import Lean.Data.Json.FromToJson

public section
/-! The public result of checking a statement. The verdict, the wire record and the generated
schema share one declaration of each field, and take their words and exit statuses from
`Verdict`. A fact the check did not observe is JSON `null`, never a string, so no name or word in
a record can be mistaken for an absence. -/
namespace ArtaEngine.Check
open Lean System Modules StatementPage
open ArtaEngine.Core (Limit Refusal Result)

inductive Tier where | replay | modular
  deriving DecidableEq

private def Tier.label : Tier → String
  | .replay => "replay"
  | .modular => "modular"

private def qualificationFor : Tier → Bool → Bool → Qualification
  | .modular, _, _ => .modular
  | .replay, true, _ => .statementBook
  | .replay, false, true => .relative
  | .replay, false, false => .unconditional

inductive FileKind where | statement | exported | written | imported | solution | evidentChoices | html | plain
  deriving DecidableEq

private def FileKind.label : FileKind → String
  | .statement => "statement"
  | .exported => "export"
  | .written => "proof text"
  | .imported => "imported source"
  | .solution => "generated solution"
  | .evidentChoices => "evident choices"
  | .html => "HTML"
  | .plain => "plain text"

private def fileKinds : List FileKind := [.statement, .exported, .written, .imported, .solution, .evidentChoices, .html, .plain]
private theorem fileKinds_complete (k : FileKind) : k ∈ fileKinds := by cases k <;> decide

structure FileEvidence where
  file : FilePath
  kind : FileKind
  digest : Option Digest

/-- An input as the check read it, so its digest is known. -/
structure Observed where
  file : FilePath
  kind : FileKind
  digest : Digest

def Observed.evidence (o : Observed) : FileEvidence := ⟨o.file, o.kind, some o.digest⟩

/-- A line and column of an input, each counted from 1 as the record's schema requires. A literal
position proves itself; any other needs its proofs. -/
structure Position where
  line : Nat
  column : Nat
  line_pos : 0 < line := by decide
  column_pos : 0 < column := by decide

/-- Where a failure is: a position in one input, or a declaration. -/
inductive Occurrence where
  | input (kind : FileKind) (position : Position)
  | declaration (name : Name)

/-- The words a record gives for a failure whose producer gave none: no reason it reports is
blank. -/
private def reported (why : String) : String :=
  if why.trimAscii.isEmpty then "operation returned no diagnostic" else why

/-- The Arta rules' audit of a proof text: a pass, or a failure with its reason and, when the
rules can say, where in the text it is. Outside this module an audit comes only from `pass` and
`fail`, so a failure's reason is never blank, and an audit never says "not checked": that is
what a record reports when no audit completed. -/
inductive Audit where
  | private passed
  | private failed (why : String) (occurrence : Option Occurrence)

def Audit.pass : Audit := .passed

/-- A failure of the rules. A blank reason becomes the diagnostic every blank cause gets. -/
def Audit.fail (why : String) (occurrence : Option Occurrence := none) : Audit :=
  .failed (reported why) occurrence

/-- That the Arta rules passed the proof text with this digest. Only `Audit.toResult` makes one,
from a passing audit of that text. -/
structure Passed (text : Digest) where
  private mk ::

/-- The audit of the text with digest `text` as the result of the proof-text stage: a pass yields
its evidence; a failure refuses the text, for its reason. -/
def Audit.toResult (audit : Audit) (text : Digest) : Result (Passed text) :=
  match audit with
  | .passed => .ok ⟨⟩
  | .failed why _ => .refused ⟨why⟩

/-- Where the rules found a failure, if they said. -/
def Audit.occurrence : Audit → Option Occurrence
  | .passed => none
  | .failed _ occurrence => occurrence

structure Selection where
  target : Name
  bookKind : BookKind

structure Assumptions where
  holes : Array Json
  imports : Array Json
  conjectures : Array Json

abbrev Installation := List (String × Json)

/-- What a check had observed when it stopped. Each fact it had not reached is `none`, and so is
the digest of an input it named but had not read. A supporting input is reported only as read.
The audit is `none` until a written proof's audit completes. -/
structure Evidence where
  selection : Option Selection := none
  assumptions : Option Assumptions := none
  statement : Option FileEvidence := none
  proofInput : Option FileEvidence := none
  supportingInputs : Array Observed := #[]
  challenge : Option Digest := none
  solutionExport : Option SolutionExport := none
  kernel : Option Verdict := none
  audit : Option Audit := none
  pages : Option Published := none
  requestedTier : Tier := .replay
  achievedTier : Option Tier := none
  installation : Option Installation := none

/-- The proof input of an accepted check, as read: an export the kernel replayed, or a proof text
with the evidence that the Arta rules passed that very text. -/
inductive ProofRead where
  | exported (file : FilePath) (digest : Digest)
  | written (file : FilePath) (digest : Digest) (rules : Passed digest)

def ProofRead.evidence : ProofRead → FileEvidence
  | .exported file digest => ⟨file, .exported, some digest⟩
  | .written file digest _ => ⟨file, .written, some digest⟩

/-- What an accepted record reports, none of it absent (WE1): the target and its linked
assumptions, every input as read, the challenge, the retained solution the kernel replayed, the
kernel's answer, the installation, the checked editions and the tier the request asked for. A
written proof carries the evidence that its text passed the Arta rules, which only a passing audit
yields, and an export has no text to audit. So an acceptance reports the rules as passed or not
checked, never failed. -/
structure Completion where
  selected : Selection
  linked : Assumptions
  statement : Observed
  proof : ProofRead
  supportingInputs : Array Observed
  challenge : Digest
  solutionExport : SolutionExport
  kernel : Verdict
  installation : Installation
  pages : Published
  requested : Tier

/-- Why a check stopped: the refusal or the limit its producer reported. -/
inductive Failure where
  | refused (why : Refusal)
  | unavailable (why : Limit)

/-- How a check ended. An acceptance holds only a `Completion`, whose inputs were all read, with
its qualification and the tier it achieved: it has no field for an unobserved fact or for an
occurrence. A stop holds its stage, its failure, where that failure is when the stopping stage
observed it, and the evidence gathered until then. -/
inductive Ending where
  | accepted (qualification : Qualification) (done : Completion) (tier : Tier)
  | stopped (stage : Stage) (failure : Failure) (occurrence : Option Occurrence) (soFar : Evidence)

/-- The one public result of a check. Outside this module a record comes only from `stopped` and
`completed`, and its verdict only from `Result.verdict`. -/
structure FinalRecord where
  private mk ::
  private ending : Ending

/-- A stage either yields its value or ends the check with a record of the evidence gathered so
far and the occurrence the stage itself observed, if any. This is the only place a stage is
attached to a failure. -/
def FinalRecord.stopped {α : Type} (stage : Stage) (soFar : Evidence) (occurrence : Option Occurrence) :
    Result α → Except FinalRecord α
  | .ok value => .ok value
  | .refused why => .error ⟨.stopped stage (.refused why) occurrence soFar⟩
  | .unavailable why => .error ⟨.stopped stage (.unavailable why) occurrence soFar⟩

/-- A completion's facts as a record reports them. Every input in it was read. -/
private def Completion.evidence (done : Completion) (tier : Tier) : Evidence where
  selection := some done.selected
  assumptions := some done.linked
  statement := some done.statement.evidence
  proofInput := some done.proof.evidence
  supportingInputs := done.supportingInputs
  challenge := some done.challenge
  solutionExport := some done.solutionExport
  kernel := some done.kernel
  audit := match done.proof with
    | .written .. => some .passed
    | .exported .. => none
  pages := some done.pages
  requestedTier := done.requested
  achievedTier := some tier
  installation := some done.installation

/-- A completed check. Only the kernel's acceptance completes one: with any other answer the
record has no verdict. Its public qualification and its reported assumptions come from the same
values, and it reports nothing it did not take from the completion. -/
def FinalRecord.completed (done : Completion) (tier : Tier) (requireUnconditional : Bool) : FinalRecord :=
  if done.kernel != .accepted then
    ⟨.stopped .kernel (.unavailable (.engine "a check was completed without the kernel's acceptance")) none
      (done.evidence tier)⟩
  else if requireUnconditional && (tier != .replay || !done.linked.holes.isEmpty) then
    ⟨.stopped .policy (.refused ⟨"requested unconditional replay requires replay and an empty hole list"⟩) none
      (done.evidence tier)⟩
  else
    ⟨.accepted (qualificationFor tier (done.selected.bookKind == .statementBook) (!done.linked.holes.isEmpty))
      done tier⟩

/-- The record of a launcher that could not start Lean at all. -/
def FinalRecord.startupFailure : FinalRecord :=
  match stopped (α := Empty) .installation {} none
      (.unavailable (.process "could not start the reader with its fixed environment")) with
  | .error record => record
  | .ok impossible => nomatch impossible

/-- How a record ended, as a result: the acceptance's qualification, or the stop's failure. -/
private def Ending.result : Ending → Result Qualification
  | .accepted q _ _ => .ok q
  | .stopped _ (.refused why) _ _ => .refused why
  | .stopped _ (.unavailable why) _ _ => .unavailable why

def FinalRecord.verdict (r : FinalRecord) : Verdict := Result.verdict r.ending.result

/-- What a record reports. An acceptance reports its completion, and a stop what it had gathered. -/
private def FinalRecord.evidence (r : FinalRecord) : Evidence :=
  match r.ending with
  | .accepted _ done tier => done.evidence tier
  | .stopped _ _ _ soFar => soFar

/-- Where a failure is. An acceptance has none. -/
private def FinalRecord.occurrence (r : FinalRecord) : Option Occurrence :=
  match r.ending with
  | .accepted .. => none
  | .stopped _ _ occurrence _ => occurrence

/-- The public label of an ending: the verdict's word, with an acceptance's qualification. -/
private def endingLabel : Result Qualification → String
  | .ok q => Verdict.accepted.word ++ q.suffix
  | failed => (Result.verdict failed).word

/-- Every public label with its exit status: an acceptance with each qualification, then each
verdict that is not an acceptance. -/
private def labelExits : List (String × UInt32) :=
  Qualification.all.map (fun q => (endingLabel (.ok q), Verdict.accepted.exit)) ++
  (Verdict.all.filter (· != .accepted)).map fun v => (v.word, v.exit)

/-- The cause a record reports for a limit. -/
private def limitCause : Limit → String
  | .exhausted => "the check's work allowance was exhausted"
  | .source why | .process why | .engine why => why

private def FinalRecord.diagnosis (r : FinalRecord) : Option (Stage × String) :=
  match r.ending with
  | .accepted .. => none
  | .stopped stage (.refused why) _ _ => some (stage, reported why.message)
  | .stopped stage (.unavailable why) _ _ => some (stage, reported (limitCause why))

/-- Field descriptors pair a projection with the schema for its type. Both the
encoder and the schema generator traverse that very list. -/
private structure Wire (α : Type) where
  encode : α → Json
  schema : Json

private structure Field (α : Type) where
  name : String
  value : α → Json
  schema : Json

private def field {α β : Type} (name : String) (wire : Wire β) (get : α → β) : Field α :=
  ⟨name, wire.encode ∘ get, wire.schema⟩

private def object {α : Type} (fields : List (Field α)) : Wire α :=
  ⟨fun v => Json.mkObj (fields.map fun f => (f.name, f.value v)),
   Json.mkObj [("type", "object"), ("additionalProperties", toJson false),
     ("required", toJson (fields.map Field.name)),
     ("properties", Json.mkObj (fields.map fun f => (f.name, f.schema)))]⟩

private def ofType (name : String) : Json := Json.mkObj [("type", .str name)]
private def constant (j : Json) : Json := Json.mkObj [("const", j)]
private def enumeration (values : List String) : Json := Json.mkObj [("enum", toJson values)]
private def stringWire : Wire String := ⟨Json.str, ofType "string"⟩

/-- A fact the check may not have observed: `null` when it did not. -/
private def nullable {α : Type} (wire : Wire α) : Wire (Option α) :=
  ⟨fun v => (v.map wire.encode).getD .null, Json.mkObj [("anyOf", .arr #[constant .null, wire.schema])]⟩

private def labels {α : Type} (all : List α) (label : α → String) : Wire α :=
  ⟨fun x => .str (label x), enumeration (all.map label)⟩

private def digestWire : Wire Digest :=
  ⟨fun d => .str d.hex, Json.mkObj [("type", "string"), ("pattern", "^[a-f0-9]{64}$")]⟩

private def fileWire : Wire FileEvidence := object [
  field "file" stringWire (fun f => f.file.toString),
  field "kind" (labels fileKinds FileKind.label) FileEvidence.kind,
  field "observedSha256" (nullable digestWire) FileEvidence.digest]

private def observedFileWire : Wire Observed := object [
  field "file" stringWire (fun f => f.file.toString),
  field "kind" (labels fileKinds FileKind.label) Observed.kind,
  field "observedSha256" digestWire Observed.digest]

private def positionWire : Wire Nat := ⟨toJson, Json.mkObj [("type", "integer"), ("minimum", toJson 1)]⟩

/-- An occurrence is either of two objects, told apart by their fields. -/
private def occurrenceWire : Wire Occurrence :=
  let input : Wire (FileKind × Position) := object [
    field "input" (labels fileKinds FileKind.label) (·.1),
    field "line" positionWire (·.2.line),
    field "column" positionWire (·.2.column)]
  let declaration : Wire Name := object [field "declaration" stringWire objectName]
  ⟨(fun | .input kind position => input.encode (kind, position)
        | .declaration name => declaration.encode name),
   Json.mkObj [("oneOf", .arr #[input.schema, declaration.schema])]⟩

/-- What a record says of the Arta rules, from the proof input's kind and the audit: the audit's
result if one completed; otherwise not checked, because an export has no text to audit, or because
no audit of the text completed. Only a pass has no reason. -/
private def rulesOf (proof : Option FileKind) : Option Audit → String × Option String
  | some .passed => ("pass", none)
  | some (.failed why _) => ("fail", some why)
  | none => ("not checked", some (if proof == some .exported then "no proof text" else "no completed derivation"))

private def rulesWire : Wire (String × Option String) :=
  let branch (results : List String) (reason : Json) := Json.mkObj [("type", "object"),
    ("additionalProperties", toJson false), ("required", toJson ["result", "reason"]),
    ("properties", Json.mkObj [("result", enumeration results), ("reason", reason)])]
  ⟨fun (result, reason) => Json.mkObj [("result", .str result), ("reason", (reason.map Json.str).getD .null)],
   Json.mkObj [("oneOf", .arr #[branch [(rulesOf none (some .passed)).1] (constant .null),
     branch [(rulesOf none (some (.failed "" none))).1, (rulesOf none none).1]
       (Json.mkObj [("type", "string"), ("minLength", toJson 1)])])]⟩

private def pagesWire : Wire Published := object [
  field "html" observedFileWire (fun p => ⟨p.html, .html, p.htmlHash⟩),
  field "plain" observedFileWire (fun p => ⟨p.plain, .plain, p.plainHash⟩)]

private def jsonArray : Wire (Array Json) := ⟨Json.arr, ofType "array"⟩
private def tiers : List Tier := [.replay, .modular]
private theorem tiers_complete (t : Tier) : t ∈ tiers := by cases t <;> decide
private def tierWire : Wire Tier := labels tiers Tier.label

private def verdictField : Field FinalRecord :=
  field "verdict" ⟨Json.str, enumeration (labelExits.map Prod.fst)⟩ (fun r => endingLabel r.ending.result)

private def exitField : Field FinalRecord :=
  field "exitCode" ⟨toJson, ofType "integer"⟩ (fun r => r.verdict.exit.toNat)

private def stageWire : Wire Stage := labels Stage.all Stage.label
private def causeWire : Wire String := ⟨Json.str, Json.mkObj [("type", "string"), ("minLength", toJson 1)]⟩

private def stageField : Field FinalRecord :=
  field "stage" (nullable stageWire) (fun r => r.diagnosis.map Prod.fst)
private def causeField : Field FinalRecord :=
  field "cause" (nullable causeWire) (fun r => r.diagnosis.map Prod.snd)
private def occurrenceField : Field FinalRecord :=
  field "occurrence" (nullable occurrenceWire) FinalRecord.occurrence

private def targetField : Field FinalRecord :=
  field "target" (nullable stringWire) (fun r => r.evidence.selection.map (objectName ·.target))

/-- The statement and the proof input, each `null` before the request names it, then every
supporting input, each as read. -/
private def inputsWire : Wire Evidence :=
  let f := nullable fileWire
  ⟨fun e => .arr (#[f.encode e.statement, f.encode e.proofInput] ++ e.supportingInputs.map observedFileWire.encode),
   Json.mkObj [("type", "array"), ("minItems", toJson 2),
     ("prefixItems", .arr #[f.schema, f.schema]), ("items", observedFileWire.schema)]⟩

private def achievedField : Field FinalRecord :=
  field "achievedTier" (nullable tierWire) (fun r => r.evidence.achievedTier)
private def bookField : Field FinalRecord :=
  field "statementBook" (nullable ⟨toJson, ofType "boolean"⟩)
    (fun r => r.evidence.selection.map (·.bookKind == .statementBook))
private def holesField : Field FinalRecord :=
  field "holes" (nullable jsonArray) (fun r => r.evidence.assumptions.map (·.holes))
private def importsField : Field FinalRecord :=
  field "assumedImports" (nullable jsonArray) (fun r => r.evidence.assumptions.map (·.imports))
private def conjecturesField : Field FinalRecord :=
  field "conjectures" (nullable jsonArray) (fun r => r.evidence.assumptions.map (·.conjectures))
private def pagesField : Field FinalRecord :=
  field "pages" (nullable pagesWire) (fun r => r.evidence.pages)
private def inputsField : Field FinalRecord := field "inputs" inputsWire FinalRecord.evidence
private def challengeField : Field FinalRecord :=
  field "challengeObservedSha256" (nullable digestWire) (fun r => r.evidence.challenge)
/-- The retained solution: its path relative to the run's directory, and the digest of the exact
bytes the kernel replayed. -/
private def solutionWire : Wire SolutionExport := object [
  field "file" stringWire (fun s => s.file.toString),
  field "observedSha256" digestWire SolutionExport.digest]
private def solutionField : Field FinalRecord :=
  field "solution_export" (nullable solutionWire) (fun r => r.evidence.solutionExport)
private def kernelField : Field FinalRecord :=
  field "kernel" (nullable (labels Verdict.all Verdict.word)) (fun r => r.evidence.kernel)
private def installationField : Field FinalRecord :=
  field "installation" (nullable ⟨Json.mkObj, ofType "object"⟩) (fun r => r.evidence.installation)

private def rulesField : Field FinalRecord :=
  field "Arta rules" rulesWire (fun r => rulesOf (r.evidence.proofInput.map (·.kind)) r.evidence.audit)

private def recordWire : Wire FinalRecord := object [
  verdictField, exitField, stageField, causeField, occurrenceField, targetField,
  field "requestedTier" tierWire (fun r => r.evidence.requestedTier),
  achievedField, bookField, importsField, conjecturesField, holesField, inputsField, challengeField,
  solutionField, kernelField, rulesField, pagesField, installationField]

def FinalRecord.json : FinalRecord → Json := recordWire.encode

private def Qualification.cases (q : Qualification) : List Json :=
  tiers.flatMap fun tier => [false, true].flatMap fun book => [false, true].filterMap fun hasHoles =>
    if qualificationFor tier book hasHoles != q then none else
      let holes := if hasHoles then jsonArray.schema.mergeObj (Json.mkObj [("minItems", toJson 1)])
                   else constant (.arr #[])
      some (Json.mkObj [("properties", Json.mkObj [(achievedField.name, constant (tierWire.encode tier)),
        (bookField.name, constant (toJson book)), (holesField.name, holes)])])

/-- The machine-readable and printable public contract. Each verdict branch binds
the operating-system status and requires a diagnosis precisely when checking stopped. An
accepted branch also requires every fact `Completion` supplies, none of them absent, and the Arta
rules passed, or not checked because the proof was an export. -/
def FinalRecord.schema : Json :=
  let branch (label : String) (exit : UInt32) (facts : List (String × Json)) (more : List (String × Json)) :=
    Json.mkObj (("properties", Json.mkObj ([(verdictField.name, constant (.str label)),
      (exitField.name, constant (toJson exit.toNat))] ++ facts)) :: more)
  let accepted := Qualification.all.map fun q =>
    branch (endingLabel (.ok q)) Verdict.accepted.exit
      [(stageField.name, constant .null), (causeField.name, constant .null),
       (occurrenceField.name, constant .null),
       (targetField.name, stringWire.schema),
       (importsField.name, jsonArray.schema), (conjecturesField.name, jsonArray.schema),
       (inputsField.name, Json.mkObj [("type", "array"), ("items", observedFileWire.schema)]),
       (challengeField.name, digestWire.schema), (solutionField.name, solutionWire.schema),
       (kernelField.name, constant (.str Verdict.accepted.word)),
       (rulesField.name, Json.mkObj [("enum", .arr #[rulesWire.encode (rulesOf (some .written) (some .passed)),
         rulesWire.encode (rulesOf (some .exported) none)])]),
       (pagesField.name, ofType "object"), (installationField.name, ofType "object")]
      [("oneOf", toJson q.cases)]
  let stopped := (Verdict.all.filter (· != .accepted)).map fun v =>
    branch v.word v.exit [(stageField.name, stageWire.schema), (causeField.name, causeWire.schema)] []
  recordWire.schema.mergeObj (Json.mkObj [
    ("$schema", "https://json-schema.org/draft/2020-12/schema"), ("oneOf", toJson (accepted ++ stopped)),
    ("x-arta-verdict-exits", Json.mkObj (labelExits.map fun (label, exit) => (label, toJson exit.toNat)))])

/-- The one line a check prints. -/
def FinalRecord.line (r : FinalRecord) : String := r.json.compress ++ "\n"

/-- The only place a verdict becomes a process status. -/
def FinalRecord.emit (r : FinalRecord) : IO UInt32 := do
  let out ← IO.getStdout
  out.putStr r.line
  out.flush
  return r.verdict.exit

end ArtaEngine.Check
