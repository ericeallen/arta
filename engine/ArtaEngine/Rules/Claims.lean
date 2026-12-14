module
public import ArtaEngine.Rules.Parts

/-!
# Intermediate Claim and Rule-Stage Frames

Staged evidence records threaded between premises of the proof rules in `Derivation.lean` (for
`Have`, `Suppose`, `Choose`, and `Let`). Each structure inherits the previous stage with `extends`
(embedding the parent record as its first field) so later premises retain earlier readings,
contexts, and universe levels. -/

public section
set_option genSizeOf false
namespace ArtaEngine.Rules
open Core
variable {I : Frozen} {u : Nat} {s : Scope}

/-- A stated surface tree elaborated and checked as a proposition (`Sort 0`). -/
structure ReadClaim (p : Profile I u) (ctx : Ctx I u s) (tree : p.reader.Tree s .stated) where
  prop : Tm I u s
  claim : Written p ctx tree (some prop)

/-- Elaborates a stated claim `tree` in `ctx` with expected type `Sort 0` (`Prop`). -/
def statedClaim (p : Profile I u) (ctx : Ctx I u s) (tree : p.reader.Tree s .stated) :
    Work (ReadClaim p ctx tree) := do
  let prop ← Tm.build (.sort .zero)
  return ⟨prop, ← readWritten p.reader ctx tree (some prop)⟩

/-- A `ReadClaim` extended with the context `inner` where binder `b` assumes that claim. -/
structure Hypothesis (p : Profile I u) (ctx : Ctx I u s) (b : Binder) (tree : p.reader.Tree s .stated)
    extends ReadClaim p ctx tree where
  inner : Ctx I u (b.id :: s)

/-- Extends `Hypothesis` after exposing a Pi-typed goal as `(b : exposedDomain) → body`. -/
structure OpenHypothesis (p : Profile I u) (ctx : Ctx I u s) (b : Binder) (tree : p.reader.Tree s .stated)
    extends Hypothesis p ctx b tree where
  exposedDomain : Tm I u s
  body : Goal I u (b.id :: s)

/-- A witness domain tree read for `chooseStep` together with its certified universe `level`. -/
structure WitnessDomain (p : Profile I u) (ctx : Ctx I u s) (tree : p.reader.Tree s .stated) where
  read : Written p ctx tree none
  level : Level u

/-- Extends `WitnessDomain` with the context `inner` introducing the witness variable `x`. -/
structure WitnessFrame (p : Profile I u) (ctx : Ctx I u s) (x : Binder) (tree : p.reader.Tree s .stated)
    extends WitnessDomain p ctx tree where
  inner : Ctx I u (x.id :: s)

/-- Extends `WitnessFrame` with the witness property `fact` read in scope `x.id :: s`. -/
structure WitnessProperty (p : Profile I u) (ctx : Ctx I u s) (x : Binder)
    (domain : p.reader.Tree s .stated) (property : p.reader.Tree (x.id :: s) .stated)
    extends WitnessFrame p ctx x domain where
  fact : ReadClaim p inner property

/-- Complete pre-continuation frame for `chooseStep`, holding the continuation context
`h :: x :: s`, weakened target goal, predicate `λ x => P x`, and existential goal `∃ x, P x`. -/
structure ChoiceFrame (p : Profile I u) (ctx : Ctx I u s) (x h : Binder)
    (domain : p.reader.Tree s .stated) (property : p.reader.Tree (x.id :: s) .stated)
    extends WitnessProperty p ctx x domain property where
  continuation : Ctx I u (h.id :: x.id :: s)
  target : Goal I u (h.id :: x.id :: s)
  predicate : Tm I u s
  existence : Goal I u s

/-- Frame for `letDef` after reading the defined value and introducing `x := v` into `inner`. -/
structure DefinitionFrame (p : Profile I u) (ctx : Ctx I u s) (x : Binder) (tree : p.reader.Tree s .stated) where
  read : Written p ctx tree none
  inner : Ctx I u (x.id :: s)

/-- Extends `DefinitionFrame` with the certified defining equation `h : x = v`, its reflexivity
proof, and the continuation context and target goal. -/
structure EquationFrame (p : Profile I u) (ctx : Ctx I u s) (x h : Binder) (tree : p.reader.Tree s .stated)
    extends DefinitionFrame p ctx x tree where
  level : Level u
  equation : Tm I u (x.id :: s)
  reflexivity : Tm I u (x.id :: s)
  continuation : Ctx I u (h.id :: x.id :: s)
  target : Goal I u (h.id :: x.id :: s)

/-- Certifies `Eq.refl x : x = v` inside `frame.inner` (where `x` is defined as `v`), introduces
that equation as fresh hypothesis `h`, and verifies that `Language.markedFor` links `h` to `x`. -/
def definitionEquation {p : Profile I u} {ctx : Ctx I u s} {x : Binder} {tree : p.reader.Tree s .stated}
    (frame : DefinitionFrame p ctx x tree) (h : Binder) (goal : Goal I u s) : Work (EquationFrame p ctx x h tree) := do
  let level ← p.reader.sortOf ctx frame.read.type
  let domain ← frame.read.type.weaken x.id
  let var ← Tm.build (.var (.here (x := x.id) (s := s)))
  let eqn ← applyRule `Eq #[level] #[domain, var, ← frame.read.term.weaken x.id]
  let refl ← applyRule `Eq.refl #[level] #[domain, var]
  -- `x` is a local `let`-definition equal to `frame.read.term` in `frame.inner`, so
  -- `Eq.refl x` type-checks.
  p.reader.checkType frame.inner refl eqn
  let inner ← assumeFact p frame.inner h eqn
  unless (← p.language.markedFor inner ⟨h.id, .here⟩) == some x.id do refuse "definition equation has the wrong owner"
  return ⟨frame, level, eqn, refl, inner, ← (← goal.weaken x.id).weaken h.id⟩

end ArtaEngine.Rules
