module
public import ArtaEngine.Core.Term

/-!
# Reading, Typing, and Conversion Interface

The narrow boundary between Arta's proof rules and the underlying surface-syntax elaborator and
type checker. Every term entering a rule (whether written by the user or supplied by the engine)
passes through `Reader` and emerges as a `Sealed` reading whose type has been checked in the
current telescope.

**Design choices:**
- **Certify every inferred type and conversion.** `Reader.infer` and `Reader.converts` are treated
  as uncertified queries: `typeOf` rechecks every inferred type with `checkType`, and `conversion`
  turns a `true` answer into a kernel-checked `Eq.refl` witness so the proof term carries an
  explicit reflexivity proof.
- **Data versus propositions.** `classAtSort` separates `Prop` (`Sort 0`, checked up to conversion)
  from data universes (`Sort u`). `requireData` refuses to treat a proposition as data so data
  holes cannot stand in for missing proofs.
- **Sealed reading clauses.** Like `Clauses.lean`, the three reading judgments (`written`,
  `suppliedAt`, `suppliedInfer`) are encoded as a typestate `ReadProgram` (`readClause`). Wrapping
  the interpreter in `ReadInterpreter` with a `private` runner lets `evalRead` stay `@[expose]`
  for specification checks without letting callers run forged clauses.

**Map:**
- `Mode`, `ReadId`, and `Reader`: syntax modes and the abstract elaborator/checker capability.
- `Conversion`, `typeOf`, `sortOf`, `domainClass`, `requireData`: certified typing and conversion
  helpers.
- `Supplied`, `ReadOperands`, `Origin`, `Sealed`: typed inputs and sealed outputs of a read.
- `ReadProgram`, `readClause`, `runRead`, `evalRead`: the typestate reading interpreter.

Lean notation: `(x : A) × B x` is a dependent pair (sigma type `Sigma`); `unless c do e` runs `e`
when `c` is false; `let .pat ← e | fallback` is monadic pattern matching with an early refusal.
-/

public section
set_option genSizeOf false
namespace ArtaEngine.Rules
open Core

/-- Whether a surface syntax tree comes directly from raw expression syntax (`raw`) or from a
stated claim position (`stated`). -/
inductive Mode where | raw | stated

/-- Which of the three reading judgments produced a `Sealed` term: elaborating a user-written
tree (`written`), checking an engine-supplied term against an expected type (`suppliedAt`), or
inferring the type of an engine-supplied term (`suppliedInfer`). -/
inductive ReadId where | written | suppliedAt | suppliedInfer
  deriving BEq, Repr

variable {I : Frozen} {u : Nat} {s : Scope}

/-- The tree and origin map come from the fixed reader. In particular the map may
retain written subtrees erased by elaboration. The adapter owns the reading and typing judgments
at the same interface, universe frame and telescope. -/
structure Reader (I : Frozen) (u : Nat) where
  private mk ::
  Tree : Scope → Mode → Type
  Origins : {w : Scope} → Tm I u w → Type
  private fixed : {w : Scope} → (ctx : Ctx I u w) → {m : Mode} → Tree w m →
    Option (Tm I u w) → Work ((goal : Goal I u w) × Tm I u w × Origins goal.claim)
  private infer : {w : Scope} → Ctx I u w → Tm I u w → Work (Tm I u w)
  formation : {w : Scope} → (ctx : Ctx I u w) → Formation ctx
  reduction : {w : Scope} → Ctx I u w → Reduction I u w
  private converts : {w : Scope} → Ctx I u w → Tm I u w → Tm I u w → Work Bool
  private typeAt : {w : Scope} → Ctx I u w → Tm I u w → Tm I u w → Work Unit

/-! ## Certified Conversion, Typing, and Sort Classification

These wrappers sit directly above the `Reader`'s private hooks so no rule can rely on an
unchecked inference or an unwitnessed conversion check. -/

/-- The premise is tied to this prefix and this ordered pair. Its value and
type are assembled here and retained for the sentence inventory. -/
structure Conversion (ctx : Ctx I u s) (common left right : Tm I u s) where
  private mk ::
  equation : Tm I u s
  witness : Tm I u s

/-- Checks that `left` and `right` are definitionally equal in `ctx` at common type `common` (of
sort `level`), then builds and type-checks `Eq.refl common left : Eq common left right`. -/
def Reader.conversion (reader : Reader I u) (ctx : Ctx I u s) (level : Level u)
    (common left right : Tm I u s) : Work (Conversion ctx common left right) := do
  unless ← reader.converts ctx left right do refuse "the stated operands do not convert"
  let eq ← Tm.global `Eq #[level]
  let eqAt ← Tm.build (.app eq common)
  let eqLeft ← Tm.build (.app eqAt left)
  let equation ← Tm.build (.app eqLeft right)
  let refl ← Tm.global `Eq.refl #[level]
  let reflAt ← Tm.build (.app refl common)
  let witness ← Tm.build (.app reflAt left)
  -- Type-check the assembled `Eq.refl` proof so conversion is backed by a valid kernel term.
  reader.typeAt ctx witness equation
  return ⟨equation, witness⟩

/-- Check the assembled sentence in its actual telescope. -/
def Reader.checkType (reader : Reader I u) (ctx : Ctx I u s)
    (term type : Tm I u s) : Work Unit := reader.typeAt ctx term type

/-- Inference supplies a candidate type. The typing premise certifies it at
this prefix before it becomes an operand of a later rule. -/
def Reader.typeOf (reader : Reader I u) (ctx : Ctx I u s) (term : Tm I u s) : Work (Tm I u s) := do
  let type ← reader.infer ctx term
  reader.checkType ctx term type
  return type

/-- Infers the type of `type`, reduces it to WHNF to expose `Sort level`, and certifies
`type : Sort level` in `ctx`. Refuses if `type` is not a type. -/
def Reader.sortOf (reader : Reader I u) (ctx : Ctx I u s) (type : Tm I u s) : Work (Level u) := do
  let .sort level ← (← (← reader.typeOf ctx type).whnf (reader.reduction ctx)).view | refuse "expected a type"
  reader.checkType ctx type (← Tm.build (.sort level))
  return level

/-- Propose the class at the checked sort, keeping its universe expression for Core's probe. -/
def Reader.classAtSort (reader : Reader I u) (ctx : Ctx I u s) (level : Level u) : Work (Class u) := do
  let sort ← Tm.build (.sort level)
  -- `Sort 0` (up to conversion, e.g. `Sort (max 0 0)`) classifies propositions (`Prop`).
  if ← reader.converts ctx sort (← Tm.build (.sort .zero)) then return .proposition
  return .data level

/-- Classifies `domain` as either `.proposition` or `.data level` after certifying its sort. -/
def Reader.domainClass (reader : Reader I u) (ctx : Ctx I u s) (domain : Tm I u s) : Work (Class u) := do
  reader.classAtSort ctx (← reader.sortOf ctx domain)

/-- The negative premise is a completed source-cut comparison at a checked
sort. An exhausted comparison propagates through Work. -/
def Reader.requireData (reader : Reader I u) (ctx : Ctx I u s) (type : Tm I u s) : Work Unit := do
  let .data _ ← reader.domainClass ctx type | refuse "a data hole cannot fill a proposition"
  pure ()

/-! ## Supplied Terms and Sealed Readings

Every term accepted by a rule is sealed together with its input operands and provenance (`Origin`),
binding the resulting `Goal` to the exact context and expectation under which it was read. -/

/-- A supplied input retains the generating position and its exact value. A
contradiction premise can only be made from an undefined fact in this context. -/
structure Supplied (ctx : Ctx I u s) where
  private mk ::
  site : BinderId
  term : Tm I u s

/-- Extracts an engine-supplied term referencing an existing proposition assumption at `pos` in
`ctx`. Refuses if the binder is a data variable or a local definition. -/
def Supplied.fact {id : BinderId} (ctx : Ctx I u s) (site : BinderId) (pos : At id s) :
    Work (Supplied ctx) := do
  let .assumption .proposition _ ← ctx.lookup pos | refuse "the selected premise is not an undefined fact"
  return ⟨site, ← Tm.build (.var pos)⟩

/-- Input operands for each `ReadId`: a surface tree with an optional expected type, or an
engine-supplied term with or without an expected type. -/
inductive ReadOperands (reader : Reader I u) (ctx : Ctx I u s) (m : Mode) : ReadId → Type where
  | written (tree : reader.Tree s m) (expected : Option (Tm I u s)) : ReadOperands reader ctx m .written
  | suppliedAt (input : Supplied ctx) (expected : Tm I u s) : ReadOperands reader ctx m .suppliedAt
  | suppliedInfer (input : Supplied ctx) : ReadOperands reader ctx m .suppliedInfer

/-- Provenance of a sealed term: either the reader's source-origin map for a written tree, or the
generating `BinderId` site for a supplied term. -/
inductive Origin (reader : Reader I u) (term : Tm I u s) : ReadId → Type where
  | written (map : reader.Origins term) : Origin reader term .written
  | suppliedAt (site : BinderId) : Origin reader term .suppliedAt
  | suppliedInfer (site : BinderId) : Origin reader term .suppliedInfer

/-- A read belongs to its original operands, including the exact expectation and
source tree or supplied term. Its tag also determines what sort of origin it has. -/
structure Sealed {reader : Reader I u} {ctx : Ctx I u s} {m : Mode} {r : ReadId}
    (input : ReadOperands reader ctx m r) where
  private mk ::
  goal : Goal I u s
  type : Tm I u s
  origin : Origin reader goal.claim r

/-- Shorthand for the underlying checked term inside a `Sealed` reading. -/
abbrev Sealed.term {reader : Reader I u} {ctx : Ctx I u s} {m : Mode} {r : ReadId}
    {input : ReadOperands reader ctx m r} (reading : Sealed input) : Tm I u s := reading.goal.claim

/-! ## Reading Clauses and Interpreter

Each of the three reading judgments follows a fixed `ReadProgram` chain ending in a mandatory
`typed` premise (`reader.typeAt`) before sealing the result. -/

/-- Typestate stages for a `ReadProgram`: initial state, after mode admission, once a term and
candidate type are available (`atType`), and after `reader.typeAt` succeeds (`checked`). -/
inductive ReadStage where | start | admitted | atType | checked

/-- Each step binds the operands of the next premise. The written tree already
carries its admitted mode. Inference supplies an operand to the same typing
premise that checks a supplied expectation. -/
inductive ReadProgram : (r : ReadId) → ReadStage → Type where
  | admissible (next : ReadProgram .written .admitted) : ReadProgram .written .start
  | reads (next : ReadProgram .written .atType) : ReadProgram .written .admitted
  | expected (next : ReadProgram .suppliedAt .atType) : ReadProgram .suppliedAt .start
  | infer (next : ReadProgram .suppliedInfer .atType) : ReadProgram .suppliedInfer .start
  | typed {r} (next : ReadProgram r .checked) : ReadProgram r .atType
  | assemble {r} : ReadProgram r .checked

/-- A complete reading program starting at `.start`. -/
abbrev ReadClause (r : ReadId) := ReadProgram r .start

/-- Canonical premise sequence for each `ReadId`. -/
@[expose] def readClause : (r : ReadId) → ReadClause r
  | .written => .admissible (.reads (.typed .assemble))
  | .suppliedAt => .expected (.typed .assemble)
  | .suppliedInfer => .infer (.typed .assemble)

variable {reader : Reader I u} {ctx : Ctx I u s} {m : Mode}

/-- Intermediate payload carried between `ReadProgram` stages: nothing before elaboration or
inference, then the `(goal, type, origin)` triple from `.atType` onward. -/
private def ReadEvidence (r : ReadId) : ReadStage → Type
  | .start | .admitted => Unit
  | .atType | .checked => (goal : Goal I u s) × Tm I u s × Origin reader goal.claim r

/-- Interprets a `ReadProgram` step by step, running `reader.typeAt` at `.typed` before sealing. -/
private def runRead : {r : ReadId} → {stage : ReadStage} → ReadProgram r stage →
    (input : ReadOperands reader ctx m r) → ReadEvidence (reader := reader) (s := s) r stage → Work (Sealed input)
  | _, _, .admissible next, .written tree expected, _ => runRead next (.written tree expected) ()
  | _, _, .reads next, .written tree expected, _ => do
    let ⟨term, inferred, origins⟩ ← reader.fixed ctx tree expected
    -- Certify an explicit expectation in `.typed`; fall back to `inferred` only when omitted.
    runRead next (.written tree expected) ⟨term, expected.getD inferred, .written origins⟩
  | _, _, .expected next, .suppliedAt supplied type, _ =>
    runRead next (.suppliedAt supplied type) ⟨.supplied supplied.term, type, .suppliedAt supplied.site⟩
  | _, _, .infer next, .suppliedInfer supplied, _ => do
    let type ← reader.infer ctx supplied.term
    runRead next (.suppliedInfer supplied) ⟨.supplied supplied.term, type, .suppliedInfer supplied.site⟩
  | _, _, .typed next, input, e => do
    reader.typeAt ctx e.1.claim e.2.1
    runRead next input e
  | _, _, .assemble, _, ⟨term, type, origin⟩ => return ⟨term, type, origin⟩

/-- Only this module may eliminate the interpreter. Its executable equation
can therefore expose the selected clause without publishing a way to run a
caller-supplied one. -/
structure ReadInterpreter where
  private mk ::
  private run : {I : Frozen} → {u : Nat} → {s : Scope} → {reader : Reader I u} →
    {ctx : Ctx I u s} → {m : Mode} → {r : ReadId} → ReadClause r →
    (input : ReadOperands reader ctx m r) → Work (Sealed input)

/-- The sole `ReadInterpreter` instance, executing `runRead` from empty initial evidence. -/
def ReadInterpreter.fixed : ReadInterpreter := ⟨fun clause input => runRead clause input ()⟩

/-- Executes the canonical `readClause r` on `input` through `ReadInterpreter.fixed`. -/
@[expose] def evalRead (r : ReadId) (input : ReadOperands reader ctx m r) : Work (Sealed input) :=
  ReadInterpreter.fixed.casesOn fun run => run (readClause r) input

/-- Elaborates and type-checks a user-written syntax `tree` in `ctx`, with an optional `expected`
type. -/
@[expose] def readWritten (reader : Reader I u) (ctx : Ctx I u s) {m : Mode}
    (tree : reader.Tree s m) (expected : Option (Tm I u s)) :=
  evalRead .written (.written (ctx := ctx) tree expected)

/-- Checks an engine-supplied `input` term against an explicit `expected` type in `ctx`. -/
@[expose] def readSuppliedAt (reader : Reader I u) {ctx : Ctx I u s} (m : Mode)
    (input : Supplied ctx) (expected : Tm I u s) :=
  evalRead .suppliedAt (.suppliedAt (reader := reader) (m := m) input expected)

/-- Infers and certifies the type of an engine-supplied `input` term in `ctx`. -/
@[expose] def readSuppliedInfer (reader : Reader I u) {ctx : Ctx I u s} (m : Mode)
    (input : Supplied ctx) :=
  evalRead .suppliedInfer (.suppliedInfer (reader := reader) (m := m) input)

end ArtaEngine.Rules
