import ArtaReader.InheritedStructures

namespace Arta.InheritedStructures.Controls
open Lean Meta

universe u

structure Box (α : Type u) where
  value : α

class Tagged (n : Nat) (tag : Bool) where
  number : Nat

-- The stated fact determines the receiver without relying on projection inversion.
inductive Given {α : Type u} (a : α) : Prop where
  | intro

@[inherits_structure, instance_reducible]
def nested (box : Box (Box Nat)) (_ : Given box) : Tagged box.value.value true := ⟨7⟩

@[inherits_structure, instance_reducible]
def applied (box : Box (Nat → Nat)) (_ : Given box) : Tagged (box.value 0) true := ⟨7⟩

@[inherits_structure, instance_reducible]
def mixed (box : Box (Nat → Box Nat)) (_ : Given box) : Tagged (box.value 0).value true := ⟨7⟩

-- Both the arrow and the list have children. Neither should consume the fixed tag.
@[inherits_structure, instance_reducible]
def multiple (box : Box (Type → List Nat → Nat)) (_ : Given box) :
    Tagged (box.value (Nat → Nat) [1]) true := ⟨7⟩

run_meta do
  let entries := (registry.getState (← getEnv)).entries
  for name in #[``nested, ``applied, ``mixed, ``multiple] do
    let some entry := entries.find? (·.name == name)
      | throwError "missing constructor {name}"
    unless entry.resultKeys == #[.const ``Tagged 2, .star, .const ``Bool.true 0] do
      throwError "unexpected projection path for {name}: {entry.resultKeys}"

private def fromStated : Elab.Tactic.TacticM Unit :=
  Elab.Tactic.closeMainGoalUsing `fromStated fun target _ => do
    let some result ← synthesizeFromStated? target
      | throwError "no inherited instance for {target}"
    return result

example (_h : Given (⟨⟨7⟩⟩ : Box (Box Nat))) : Tagged 7 true := by
  run_tac fromStated

example (_h : Given (⟨fun _ => 7⟩ : Box (Nat → Nat))) : Tagged 7 true := by
  run_tac fromStated

example (_h : Given (⟨fun _ => ⟨7⟩⟩ : Box (Nat → Box Nat))) : Tagged 7 true := by
  run_tac fromStated

-- The index walks both premises before ordinary synthesis has fixed the output box.
class Chooses (box : outParam (Box Nat)) where
  proof : True

instance : Chooses ⟨7⟩ := ⟨trivial⟩

class Selected where
  number : Nat

instance {box : Box Nat} [Chooses box] [t : Tagged box.value false] : Selected := ⟨t.number⟩

@[inherits_structure, instance_reducible]
def fixed (_ : True) : Tagged 7 false := ⟨7⟩

example [Tagged 7 false] : Selected := inferInstance

example (_h : True) : Selected := by
  run_tac fromStated

end Arta.InheritedStructures.Controls
