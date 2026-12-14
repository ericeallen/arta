import Lean.Elab.Command

open Lean Elab Command

axiom KernelTest.outline : True

inductive ProofLibrary.Color where
  | red | blue

def ProofLibrary.color := ProofLibrary.Color.blue

-- The wire distinguishes the numeric slot index from the string component "1".
run_cmd liftCoreM do
  let addProof (name value : Name) := addDecl (.thmDecl {
    name, levelParams := [], type := mkConst `True, value := mkConst value })
  let slot := Name.num `KernelTest._aux 1
  addProof `ProofLibrary.fact `True.intro
  addProof `ProofLibrary.unused `True.intro
  addProof (slot.str "base") `ProofLibrary.fact
  addProof (slot.str "step") (slot.str "base")
  addProof (slot.str "unused") `True.intro
  addProof `ProofLibrary.unusedWrapper (slot.str "unused")
  addProof `KernelTest.witness (slot.str "step")
  addProof `KernelTest.otherWitness (slot.str "base")
  let secondSlot := (Name.num `KernelTest._aux 2).str "fact"
  addProof secondSlot `True.intro
  addProof `KernelTest.helperWitness secondSlot
  let group := [`ProofLibrary.groupLeft, `ProofLibrary.groupRight]
  for (name, value) in group.zip [`True.intro, `ProofLibrary.unused] do
    addDecl (.thmDecl { name, levelParams := [], type := mkConst `True, value := mkConst value, all := group })
  addProof `KernelTest.groupWitness `ProofLibrary.groupLeft
  addProof `Arta.unregistered `True.intro
