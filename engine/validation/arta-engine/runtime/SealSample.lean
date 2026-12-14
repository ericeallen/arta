module

public section
namespace SealSample

inductive Mark where | seen (count : Nat) | empty
inductive Other where | private ready (count : Nat) | empty

-- Nested auxiliaries belong to Tree, the first member. Only Grove is registered.
mutual
  inductive Tree where | tip | grove (children : List Grove)
  inductive Grove where | private tree (child : Tree)
end

-- Each proposition fixes the function's type in the owner. Its client mentions
-- just the function under test, even when its signature mentions a constructor.
def acceptsRec (_ : type_of% @Tree.rec.{0}) : Prop := True
def acceptsNestedRec (_ : type_of% @Tree.rec_1.{0}) : Prop := True
def acceptsBelow (_ : type_of% @Tree.below_1.{0}) : Prop := True
def acceptsBRec (_ : type_of% @Tree.brecOn_1.{0}) : Prop := True
def acceptsGo (_ : type_of% @Tree.brecOn_1.go.{0}) : Prop := True

private def Other.marker : Unit := ()
private def checkOther (m : Other) : Unit := Other.casesOn m (fun _ => ()) ()
-- A friend of Mark may not build an Other through its owner's private helper.
private def forgeOther (n : Nat) : Other := .ready n
private def Other.flag : Bool → Nat
  | true => 1
  | false => 0

def present : Other → Bool
  | .ready _ => true
  | .empty => false

structure Box where
  private token : Unit
  visible : Unit

-- Pin the expression shapes that the ownership checker sees after elaboration.
private def namedField.match_1 : Box → Unit := Box.token
def tokenReflexive (b : Box) : Prop := b.token = b.token
private theorem rawField.match_1 (b : Box) : tokenReflexive b := by
  delta tokenReflexive Box.token
  rfl

private def outer.match_1 (m : Other) : Unit :=
  present.match_1 (fun _ => Unit) m (fun _ => ()) (fun _ => ())

end SealSample
