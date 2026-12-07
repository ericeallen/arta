module
public import ArtaEngine.Rules.Parts

public section
set_option genSizeOf false
namespace ArtaEngine.Rules
open Core
variable {I : Frozen} {u : Nat} {s : Scope}

structure ReadClaim (p : Profile I u) (ctx : Ctx I u s) (tree : p.reader.Tree s .stated) where
  prop : Tm I u s
  claim : Written p ctx tree (some prop)

def statedClaim (p : Profile I u) (ctx : Ctx I u s) (tree : p.reader.Tree s .stated) :
    Work (ReadClaim p ctx tree) := do
  let prop ← Tm.build (.sort .zero)
  return ⟨prop, ← readWritten p.reader ctx tree (some prop)⟩

structure Hypothesis (p : Profile I u) (ctx : Ctx I u s) (b : Binder) (tree : p.reader.Tree s .stated)
    extends ReadClaim p ctx tree where
  inner : Ctx I u (b.id :: s)

structure OpenHypothesis (p : Profile I u) (ctx : Ctx I u s) (b : Binder) (tree : p.reader.Tree s .stated)
    extends Hypothesis p ctx b tree where
  exposedDomain : Tm I u s
  body : Goal I u (b.id :: s)

structure WitnessDomain (p : Profile I u) (ctx : Ctx I u s) (tree : p.reader.Tree s .stated) where
  read : Written p ctx tree none
  level : Level u

structure WitnessFrame (p : Profile I u) (ctx : Ctx I u s) (x : Binder) (tree : p.reader.Tree s .stated)
    extends WitnessDomain p ctx tree where
  inner : Ctx I u (x.id :: s)

structure WitnessProperty (p : Profile I u) (ctx : Ctx I u s) (x : Binder)
    (domain : p.reader.Tree s .stated) (property : p.reader.Tree (x.id :: s) .stated)
    extends WitnessFrame p ctx x domain where
  fact : ReadClaim p inner property

structure ChoiceFrame (p : Profile I u) (ctx : Ctx I u s) (x h : Binder)
    (domain : p.reader.Tree s .stated) (property : p.reader.Tree (x.id :: s) .stated)
    extends WitnessProperty p ctx x domain property where
  continuation : Ctx I u (h.id :: x.id :: s)
  target : Goal I u (h.id :: x.id :: s)
  predicate : Tm I u s
  existence : Goal I u s

structure DefinitionFrame (p : Profile I u) (ctx : Ctx I u s) (x : Binder) (tree : p.reader.Tree s .stated) where
  read : Written p ctx tree none
  inner : Ctx I u (x.id :: s)

structure EquationFrame (p : Profile I u) (ctx : Ctx I u s) (x h : Binder) (tree : p.reader.Tree s .stated)
    extends DefinitionFrame p ctx x tree where
  level : Level u
  equation : Tm I u (x.id :: s)
  reflexivity : Tm I u (x.id :: s)
  continuation : Ctx I u (h.id :: x.id :: s)
  target : Goal I u (h.id :: x.id :: s)

def definitionEquation {p : Profile I u} {ctx : Ctx I u s} {x : Binder} {tree : p.reader.Tree s .stated}
    (frame : DefinitionFrame p ctx x tree) (h : Binder) (goal : Goal I u s) : Work (EquationFrame p ctx x h tree) := do
  let level ← p.reader.sortOf ctx frame.read.type
  let domain ← frame.read.type.weaken x.id
  let var ← Tm.build (.var (.here (x := x.id) (s := s)))
  let eqn ← applyRule `Eq #[level] #[domain, var, ← frame.read.term.weaken x.id]
  let refl ← applyRule `Eq.refl #[level] #[domain, var]
  p.reader.checkType frame.inner refl eqn
  let inner ← assumeFact p frame.inner h eqn
  unless (← p.language.markedFor inner ⟨h.id, .here⟩) == some x.id do refuse "definition equation has the wrong owner"
  return ⟨frame, level, eqn, refl, inner, ← (← goal.weaken x.id).weaken h.id⟩

end ArtaEngine.Rules
