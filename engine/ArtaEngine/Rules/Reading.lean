module
public import ArtaEngine.Core.Term

public section
set_option genSizeOf false
namespace ArtaEngine.Rules
open Core

inductive Mode where | raw | stated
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

/-- The premise is tied to this prefix and this ordered pair. Its value and
type are assembled here and retained for the sentence inventory. -/
structure Conversion (ctx : Ctx I u s) (common left right : Tm I u s) where
  private mk ::
  equation : Tm I u s
  witness : Tm I u s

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

def Reader.sortOf (reader : Reader I u) (ctx : Ctx I u s) (type : Tm I u s) : Work (Level u) := do
  let .sort level ← (← (← reader.typeOf ctx type).whnf (reader.reduction ctx)).view | refuse "expected a type"
  reader.checkType ctx type (← Tm.build (.sort level))
  return level

/-- Propose the class at the checked sort, keeping its universe expression for Core's probe. -/
def Reader.classAtSort (reader : Reader I u) (ctx : Ctx I u s) (level : Level u) : Work (Class u) := do
  let sort ← Tm.build (.sort level)
  if ← reader.converts ctx sort (← Tm.build (.sort .zero)) then return .proposition
  return .data level

def Reader.domainClass (reader : Reader I u) (ctx : Ctx I u s) (domain : Tm I u s) : Work (Class u) := do
  reader.classAtSort ctx (← reader.sortOf ctx domain)

/-- The negative premise is a completed source-cut comparison at a checked
sort. An exhausted comparison propagates through Work. -/
def Reader.requireData (reader : Reader I u) (ctx : Ctx I u s) (type : Tm I u s) : Work Unit := do
  let .data _ ← reader.domainClass ctx type | refuse "a data hole cannot fill a proposition"
  pure ()

/-- A supplied input retains the generating position and its exact value. A
contradiction premise can only be made from an undefined fact in this context. -/
structure Supplied (ctx : Ctx I u s) where
  private mk ::
  site : BinderId
  term : Tm I u s

def Supplied.fact {id : BinderId} (ctx : Ctx I u s) (site : BinderId) (pos : At id s) :
    Work (Supplied ctx) := do
  let .assumption .proposition _ ← ctx.lookup pos | refuse "the selected premise is not an undefined fact"
  return ⟨site, ← Tm.build (.var pos)⟩

inductive ReadOperands (reader : Reader I u) (ctx : Ctx I u s) (m : Mode) : ReadId → Type where
  | written (tree : reader.Tree s m) (expected : Option (Tm I u s)) : ReadOperands reader ctx m .written
  | suppliedAt (input : Supplied ctx) (expected : Tm I u s) : ReadOperands reader ctx m .suppliedAt
  | suppliedInfer (input : Supplied ctx) : ReadOperands reader ctx m .suppliedInfer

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

abbrev Sealed.term {reader : Reader I u} {ctx : Ctx I u s} {m : Mode} {r : ReadId}
    {input : ReadOperands reader ctx m r} (reading : Sealed input) : Tm I u s := reading.goal.claim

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

abbrev ReadClause (r : ReadId) := ReadProgram r .start

@[expose] def readClause : (r : ReadId) → ReadClause r
  | .written => .admissible (.reads (.typed .assemble))
  | .suppliedAt => .expected (.typed .assemble)
  | .suppliedInfer => .infer (.typed .assemble)

variable {reader : Reader I u} {ctx : Ctx I u s} {m : Mode}

private def ReadEvidence (r : ReadId) : ReadStage → Type
  | .start | .admitted => Unit
  | .atType | .checked => (goal : Goal I u s) × Tm I u s × Origin reader goal.claim r

private def runRead : {r : ReadId} → {stage : ReadStage} → ReadProgram r stage →
    (input : ReadOperands reader ctx m r) → ReadEvidence (reader := reader) (s := s) r stage → Work (Sealed input)
  | _, _, .admissible next, .written tree expected, _ => runRead next (.written tree expected) ()
  | _, _, .reads next, .written tree expected, _ => do
    let ⟨term, inferred, origins⟩ ← reader.fixed ctx tree expected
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

def ReadInterpreter.fixed : ReadInterpreter := ⟨fun clause input => runRead clause input ()⟩

@[expose] def evalRead (r : ReadId) (input : ReadOperands reader ctx m r) : Work (Sealed input) :=
  ReadInterpreter.fixed.casesOn fun run => run (readClause r) input

@[expose] def readWritten (reader : Reader I u) (ctx : Ctx I u s) {m : Mode}
    (tree : reader.Tree s m) (expected : Option (Tm I u s)) :=
  evalRead .written (.written (ctx := ctx) tree expected)

@[expose] def readSuppliedAt (reader : Reader I u) {ctx : Ctx I u s} (m : Mode)
    (input : Supplied ctx) (expected : Tm I u s) :=
  evalRead .suppliedAt (.suppliedAt (reader := reader) (m := m) input expected)

@[expose] def readSuppliedInfer (reader : Reader I u) {ctx : Ctx I u s} (m : Mode)
    (input : Supplied ctx) :=
  evalRead .suppliedInfer (.suppliedInfer (reader := reader) (m := m) input)

end ArtaEngine.Rules
