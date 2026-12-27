import Lean

/-!
# How a module's texts are built

The options that say how ArtaReader elaborates a module's texts rather than what the texts say.
They are read by the parser as well as by the elaborators, so this module comes before both.

A module declares its phase in the module, `set_option arta.phase "statements"`, rather than
leaving a tool to infer it from where the module is or to pass it from outside:
- `statements`: every sentence's obligation is admitted, justified or not, so that the module's
  statements and its sentences' structure are checked, and the modules after it have its
  statements at once;
- `definitions`: the module defines, and a theorem in it is an error;
- `native`, the default: every obligation is justified and checked.

`arta.admitObligations`, which a first pass over a book sets from outside, admits every
obligation as `statements` does.

Collecting failures (`arta.collectFailures`, set by `lake build -K collectFailures`) is for
finding every failure of a build at once, never for a text's own build. A failure is then a
warning marked `[collected]`, and elaboration goes on, so that the module compiles and the
modules importing it are diagnosed too:
- a failed check of a text, as a draft that proves nothing (`reportFailure`);
- a sentence whose elaborator throws, or that logs an error (`ArtaReader/Collect.lean`): its goal
  is admitted;
- a sentence that does not parse (`ArtaReader/Sentence.lean`): it and the rest of its block are
  read as one `unreadSentence`, whose goal is admitted.
-/

namespace Arta

open Lean

/-! ## A check that is relaxed says so

A text can set an option in more ways than anyone can list: `set_option`, a macro, an elaborator of its
own, the project's lakefile. Only the check that reads the option sees them all. So each check reads its
option through `checkOption`, which writes down a value other than the default, and `arta-lean check` names
what was written down with its verdict. -/

/-- A check that was read with its option away from the default, where the check may pass what it refuses
at the default. -/
structure Relaxed where
  option : Name
  /-- The option's value, as `set_option` writes it. -/
  value : String
  /-- The first byte, in the file as Lean reads it, of the text that the check was reading, and the byte after
  its last. -/
  start : Nat
  stop : Nat
  deriving BEq, Hashable, Inhabited

/-- What each check that was read with its option away from the default wrote down, while `arta-lean` reads
a file to decide on it. -/
initialize relaxedChecks : IO.Ref (Option (Std.HashSet Relaxed)) ← IO.mkRef none

/-- The option's value `value`, as `set_option` writes it. -/
def optionText : DataValue → String
  | .ofString text => text.quote
  | value => toString value

/-- Write down that a check read `ref` with its option `option` at `value`, which relaxes it
(`relaxedChecks`). A text without a character, as the end of a file, has nothing to check. -/
def relaxes {α : Type} [KVMap.Value α] (option : Lean.Option α) (value : α) (ref : Syntax) : BaseIO Unit := do
  let (start?, stop?) := (ref.getPos?, ref.getTailPos?)
  if start?.isSome && start? == stop? then return
  relaxedChecks.modify (·.map (·.insert {
    option := option.name, value := optionText (KVMap.Value.toDataValue value)
    start := (start?.getD 0).byteIdx, stop := (stop?.getD 0).byteIdx }))

/-- The value that `options` give the option of a check that is reading `ref`. A value other than the default
is written down (`relaxes`). -/
def checkOption {α : Type} [KVMap.Value α] [BEq α] (option : Lean.Option α) (options : Options)
    (ref : Syntax) : BaseIO α := do
  let value := option.get options
  unless value == option.defValue do relaxes option value ref
  return value

/-- Whether the check of `option` is on where it reads `ref`: at `error`, the default, or at any other value
but `off`, which is an error of its own, so that a misspelled value cannot turn a check off. -/
def checkMode (option : Lean.Option String) (options : Options) (ref : Syntax) :
    BaseIO (Except String Bool) := do
  match ← checkOption option options ref with
  | "error" => return .ok true
  | "off" => return .ok false
  | other => return .error s!"unknown {option.name} value `{other}`; use error or off"

/-- Whether the check of `option` is on here (`checkMode`). -/
def checkIsOn {m : Type → Type} [Monad m] [MonadOptions m] [MonadError m] [MonadLiftT BaseIO m]
    (option : Lean.Option String) : m Bool := do
  match ← checkMode option (← getOptions) (← getRef) with
  | .ok on => return on
  | .error why => throwError why

/-! ## Collecting failures -/

register_option arta.collectFailures : Bool := {
  defValue := false
  descr := "report each failure of a text as a warning marked [collected], so that one build \
    reports every failure, not only the first of a chain of modules that import each other: a \
    failed check, a sentence that throws or logs an error, whose goal is then admitted, and a \
    sentence that does not parse, which is skipped with the rest of its block. For finding \
    failures, never for a text's own build; set with `lake build -K collectFailures`, which the \
    build records, so that its modules are never taken for an ordinary build's"
}

/-- Whether `arta-lean` reads the file, to decide on it (`deciding`). Kept in the environment, for a
text can set any option, even one that nothing registers (Mathlib's `sudo set_option`). -/
initialize decidingExt : EnvExtension Bool ← registerEnvExtension (pure false)

/-- `env`, for `arta-lean` to read a file in: a verdict counts every failure as one, so none is
collected (`collecting`). -/
def deciding (env : Environment) : Environment :=
  decidingExt.setState env true

/-- Whether failures are being collected (`arta.collectFailures`): never while `arta-lean` decides
on a file (`deciding`), wherever the option is set. -/
def collecting (env : Environment) (options : Options) : Bool :=
  arta.collectFailures.get options && !decidingExt.getState env

/-- `options` without collecting failures: for a text read or elaborated as a trial, whose warnings
are lost, so that what fails in it must fail there. -/
def withoutCollecting (options : Options) : Options :=
  arta.collectFailures.set options false

/-- `message`, marked as a failure collected rather than reported as an error. -/
def collectedMessage (message : MessageData) : MessageData :=
  m!"[collected] {message}"

/-- Report `message` at `ref` as an error, or, collecting failures (`arta.collectFailures`),
as a warning marked `[collected]`, so that elaboration goes on to the next. In the caller's
monad, whose context the message needs, as a goal does to print. -/
def reportFailure {m : Type → Type} [Monad m] [MonadLog m] [AddMessageContext m] [MonadOptions m]
    [MonadEnv m] (ref : Syntax) (message : MessageData) : m Unit := do
  if collecting (← getEnv) (← getOptions) then logWarningAt ref (collectedMessage message)
  else logErrorAt ref message

/-- A module's phase (`arta.phase`): how far its texts are from checked. -/
inductive Phase where
  /-- Every obligation without a justification admitted: the statements, the sentences'
  structure, and the justifications written are checked. -/
  | statements
  /-- Definitions only: a theorem in the module is an error. -/
  | definitions
  /-- Every obligation justified and checked. -/
  | native
  deriving DecidableEq, Repr, Inhabited

namespace Phase

/-- Every phase. -/
def all : List Phase := [.statements, .definitions, .native]

/-- The phase's name, as `set_option arta.phase` writes it. -/
def name : Phase → String
  | .statements => "statements"
  | .definitions => "definitions"
  | .native => "native"

/-- The phase named `name`, if one is. -/
def ofName? (name : String) : Option Phase :=
  all.find? (·.name == name)

end Phase

register_option arta.phase : String := {
  defValue := Phase.native.name
  descr := "the module's phase, set in the module: statements (every obligation without a \
    justification admitted, the justifications written checked), definitions (a theorem is an \
    error), or native (every obligation justified and checked)"
}

register_option arta.admitObligations : Bool := {
  defValue := false
  descr := "admit every sentence's obligation, neither checking its justification nor drafting \
    one: a first pass over a book, whose modules give the files after them its statements, so \
    that each file's proofs can then be checked or drafted at once"
}

/-- Why `value` is no phase. -/
def unknownPhaseMessage (value : String) : MessageData :=
  let names := Phase.all.map (s!"`{·.name}`")
  m!"`{value}` is not a phase: a module's phase is {", ".intercalate names.dropLast}, or \
    {names.getLast!}"

/-- The phase `options` declare, if their `arta.phase` names one. -/
def phaseOf? (options : Options) : Option Phase :=
  Phase.ofName? (arta.phase.get options)

/-- The phase the module declares; a value that names none is an error. -/
def currentPhase {m : Type → Type} [Monad m] [MonadOptions m] [MonadError m] [MonadLiftT BaseIO m] :
    m Phase := do
  let value ← checkOption arta.phase (← getOptions) (← getRef)
  match Phase.ofName? value with
  | some phase => return phase
  | none => throwError (unknownPhaseMessage value)

/-- Whether `options` admit obligations: every obligation, with `arta.admitObligations`, or
those without a justification, in phase `statements`. A phase that names none admits nothing
here; it is an error where it is set and where it is read (`currentPhase`). -/
def admitsObligations (options : Options) : Bool :=
  arta.admitObligations.get options || phaseOf? options == some .statements

/-- Whether obligations are admitted here (`admitsObligations`); a phase that names none is an
error. -/
def obligationsAdmitted {m : Type → Type} [Monad m] [MonadOptions m] [MonadError m]
    [MonadLiftT BaseIO m] : m Bool := do
  discard currentPhase
  discard <| checkOption arta.admitObligations (← getOptions) (← getRef)
  return admitsObligations (← getOptions)

/-- The linters of the tactics a proof runs, which flag each tactic of a justification never
elaborated: Batteries' and Lean's of unreachable tactics (`linter.unreachableTactic`,
`linter.extra.unreachableTactic`) and Mathlib's of unused ones (`linter.unusedTactic`). -/
def tacticLinters : List Name :=
  [`Batteries.Linter.UnreachableTactic.unreachableTacticLinter,
    `Lean.Linter.Extra.UnreachableTactic.unreachableTacticLinter,
    `Mathlib.Linter.UnusedTactic.unusedTacticLinter]

/-- Whether `options` leave written justifications unelaborated: only
`arta.admitObligations`, which admits every obligation, justified or not. Phase `statements`
admits only the obligations without a justification, and elaborates those written. -/
def skipsJustifications (options : Options) : Bool :=
  arta.admitObligations.get options

open Elab Command in
/-- The linter `run`, silent where justifications are left unelaborated
(`skipsJustifications`), as the command it lints, `set_option … in` included, sets the options. -/
def quietWhereJustificationsSkipped (run : Syntax → CommandElabM Unit) :
    Syntax → CommandElabM Unit :=
  Lean.withSetOptionIn fun stx => do
    unless skipsJustifications (← getOptions) do run stx

/-- Whether the tactic linters have been made quiet where justifications are skipped. -/
initialize tacticLintersQuiet : IO.Ref Bool ← IO.mkRef false

open Elab Command in
/-- With `arta.admitObligations`, every obligation is admitted and no written justification
is elaborated, so the linters of unreachable and unused tactics (`tacticLinters`) would flag
each tactic. In this mode the tactic linters are silent. In phase `statements` they report
warnings: there a written justification is elaborated, so a tactic it
never runs, or one that does nothing, is a real fault of the text, while the unused variables
of an admitted obligation are not. They offer no hook to ignore what they lint, so each is
wrapped (`quietWhereJustificationsSkipped`). ArtaReader imports none of them, so they are wrapped
when a declaration is first elaborated (`ArtaReader/Phase.lean`), once every imported module has
registered its linters, and once only. -/
def quietTacticLintersWhileAdmitted : IO Unit := do
  if ← tacticLintersQuiet.modifyGet fun quiet => (quiet, true) then return
  lintersRef.modify (·.map fun linter =>
    if tacticLinters.contains (privateToUserName linter.name) then
      { linter with run := quietWhereJustificationsSkipped linter.run }
    else linter)

end Arta
