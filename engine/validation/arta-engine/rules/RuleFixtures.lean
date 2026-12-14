module
public import ArtaEngine.Rules.Signature
import all ArtaEngine.Rules.Signature

public section
namespace RuleFixtures
open ArtaEngine.Core ArtaEngine.Rules

private partial def spine {I u s} (term : Tm I u s) (args : List (Tm I u s)) :
    Work (Tm I u s × Array (Tm I u s)) := do
  match ← term.view with
  | .app f a => spine f (a :: args)
  | _ => return (term, args.toArray)

private def append {I s} (a b : Occurrences I s) : Work (Occurrences I s) := do
  Work.spend (b.locals.size + b.globals.size)
  return ⟨a.locals ++ b.locals, a.globals ++ b.globals⟩

private def underBinder {I s b} (uses : Occurrences I (b :: s)) : Work (Occurrences I s) := do
  let mut refs := #[]
  let outer? : {id : BinderId} → At id (b :: s) → Option (LocalRef s)
    | _, .here => none
    | id, .there outer => some ⟨id, outer⟩
  for ref in uses.locals do
    Work.spend
    if let some outer := outer? ref.pos then refs := refs.push outer
  return ⟨refs, uses.globals⟩

def references {I u s} (term : Tm I u s) : Work (Occurrences I s) :=
  term.fold (C := Occurrences I) fun layer => do
    match layer with
    | .var (b := id) pos => return ⟨#[⟨id, pos⟩], #[]⟩
    | .const g _ => return ⟨#[], #[g]⟩
    | .sort _ | .lit _ => return ⟨#[], #[]⟩
    | .proj g _ base => return ⟨base.locals, base.globals.push g⟩
    | .app f a => append f a
    | .bind _ _ _ d b => append d (← underBinder b)
    | .letE _ _ _ t v b => append (← append t v) (← underBinder b)

/-- Only the tests import private constructors. Individual fixtures register
their own globals, prepared arguments and returned leaf. -/
def data (I : Frozen) (u : Nat) (visibleBinder : Option Binder := none) : RuleData I u where
  spine := fun e => spine e []
  support := references
  declarations := pure #[]
  dependencies := fun _ => pure #[]
  constructorOf := fun _ => pure none
  eliminator := fun _ => pure none
  visibility := fun _ _ => refuse "fixture has no application head"
  application := fun _ _ _ => refuse "fixture has no prepared application"
  filler := fun _ _ _ => refuse "fixture has no data filler"
  visible := fun {s} _ name => pure (visibleBinder.any fun b => s.contains b.id && b.name == some name)
  localHint := fun _ _ => pure ({}, false)
  theory := fun _ => refuse "fixture has no registered closer"
  returned := fun _ => refuse "fixture has no returned proof"

end RuleFixtures
