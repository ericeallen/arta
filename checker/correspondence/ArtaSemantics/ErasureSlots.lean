import ArtaSemantics.Corr

/-! Justification erasure preserves the source's block slots and sentence positions. -/
namespace ArtaSemantics
namespace Justifications

/-- A slot's block with its justification terms erased. -/
def slots (values : List (Option Text)) : List (Option Text) :=
  values.map (Option.map Text.eraseJustifications)

@[simp] theorem discharge_block (value : Discharge) :
    (discharge value).block? = value.block?.map Text.eraseJustifications := by
  cases value <;> rfl

@[simp] theorem optObligation_slots (value : Option Obligation) :
    Obligation.slots? (optObligation value) = slots (Obligation.slots? value) := by
  rcases value with _ | ⟨reasons, value⟩
  · rfl
  · simp [optObligation, obligation, Obligation.slots?, slots]

@[simp] theorem optEnding_slots (value : Option Ending) :
    Ending.slots? (optEnding value) = slots (Ending.slots? value) := by
  rcases value with _ | value
  · rfl
  · cases value with
    | desired => rfl
    | completing what => rfl
    | contradiction against ob =>
      rcases ob with ⟨reasons, value⟩
      simp [optEnding, ending, obligation, Ending.slots?, slots]

@[simp] theorem obligation_slots (value : Obligation) :
    Obligation.slots? (some (obligation value)) = slots (Obligation.slots? (some value)) :=
  optObligation_slots (some value)

@[simp] theorem ending_slots (value : Ending) :
    Ending.slots? (some (ending value)) = slots (Ending.slots? (some value)) :=
  optEnding_slots (some value)

@[simp] theorem links_slots (values : List Link) :
    (links values).map (·.discharge.block?) = slots (values.map (·.discharge.block?)) := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    rcases value with ⟨relation, statement, witness, ⟨reasons, value⟩⟩
    simpa [links, link, obligation, Link.discharge, slots] using
      congrArg (List.cons ((discharge value).block?)) ih

mutual
@[simp] theorem chain_slots : ∀ (value : Chain), (chain value).slots = slots value.slots
  | .mk under values ending? cs => by
    simp [chain, Chain.slots, slots, links_slots, optEnding_slots, consequences_slots]

@[simp] theorem consequences_slots : ∀ (values : List Consequence),
    Consequence.slotsAll (consequences values) = slots (Consequence.slotsAll values)
  | [] => rfl
  | .mk reasons value :: values => by
    simp [consequences, consequence, Consequence.slotsAll, slots, chain_slots,
      consequences_slots values]
end

@[simp] theorem move_slots (value : Move) : (move value).slots = slots value.slots := by
  cases value with
  | claim value => exact chain_slots value
  | suppose value mode =>
    cases mode <;> simp [move, supposition, Move.slots, slots]
  | split value =>
    cases value <;> simp [move, split, Move.slots, slots, Text.eraseJustifications]
  | close value ob =>
    simp [move, Move.slots, slots]
  | _ => simp [move, Move.slots, slots, Text.eraseJustifications]

/-- The slots have the same indices and blocks, up to their justification terms. -/
@[simp] theorem sentence_slots (value : Sentence) :
    (sentence value).slots = slots value.slots := by
  cases value
  simp [sentence, Sentence.slots, slots, move_slots, consequences_slots]

end Justifications

namespace Renaming

/-- Variable transport preserves each block slot, transporting its body recursively. -/
def slots (f : Nat → Nat) (values : List (Option Text)) : List (Option Text) :=
  values.map (Option.map (Text.rename f))

@[simp] theorem discharge_block (f : Nat → Nat) (value : Discharge) :
    (value.rename f).block? = value.block?.map (Text.rename f) := by
  cases value <;> rfl

@[simp] theorem optObligation_slots (f : Nat → Nat) (value : Option Obligation) :
    Obligation.slots? (Obligation.rename? f value) = slots f (Obligation.slots? value) := by
  rcases value with _ | ⟨reasons, value⟩
  · rfl
  · simp [Obligation.rename?, Obligation.rename, Obligation.slots?, slots]

@[simp] theorem optEnding_slots (f : Nat → Nat) (value : Option Ending) :
    Ending.slots? (Ending.rename? f value) = slots f (Ending.slots? value) := by
  rcases value with _ | value
  · rfl
  · cases value with
    | desired => rfl
    | completing what => rfl
    | contradiction against ob =>
      rcases ob with ⟨reasons, value⟩
      simp [Ending.rename?, Ending.rename, Obligation.rename, Ending.slots?, slots]

@[simp] theorem obligation_slots (f : Nat → Nat) (value : Obligation) :
    Obligation.slots? (some (value.rename f)) = slots f (Obligation.slots? (some value)) :=
  optObligation_slots f (some value)

@[simp] theorem ending_slots (f : Nat → Nat) (value : Ending) :
    Ending.slots? (some (value.rename f)) = slots f (Ending.slots? (some value)) :=
  optEnding_slots f (some value)

@[simp] theorem links_slots (f : Nat → Nat) (values : List Link) :
    (Link.renameAll f values).map (·.discharge.block?) =
      slots f (values.map (·.discharge.block?)) := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    rcases value with ⟨relation, statement, witness, ⟨reasons, value⟩⟩
    simpa [Link.renameAll, Link.rename, Obligation.rename, Link.discharge, slots] using
      congrArg (List.cons ((value.rename f).block?)) ih

mutual
@[simp] theorem chain_slots (f : Nat → Nat) :
    ∀ value : Chain, (value.rename f).slots = slots f value.slots
  | .mk under values ending? cs => by
    simp [Chain.rename, Chain.slots, slots, links_slots, optEnding_slots, consequences_slots]

@[simp] theorem consequences_slots (f : Nat → Nat) : ∀ values : List Consequence,
    Consequence.slotsAll (Consequence.renameAll f values) = slots f (Consequence.slotsAll values)
  | [] => rfl
  | .mk reasons value :: values => by
    simp [Consequence.renameAll, Consequence.rename, Consequence.slotsAll, slots, chain_slots,
      consequences_slots f values]
end

@[simp] theorem move_slots (f : Nat → Nat) (value : Move) :
    (value.rename f).slots = slots f value.slots := by
  cases value with
  | claim value => exact chain_slots f value
  | suppose value mode =>
    cases mode <;> simp [Move.rename, Supposition.rename, Move.slots, slots]
  | split value =>
    cases value <;> simp [Move.rename, Split.rename, Move.slots, slots]
  | close value ob => simp [Move.rename, Move.slots, slots]
  | _ => simp [Move.rename, Move.slots, slots]

/-- A transported sentence retains every slot index and transports the corresponding block. -/
@[simp] theorem sentence_slots (f : Nat → Nat) (value : Sentence) :
    (value.rename f).slots = slots f value.slots := by
  cases value
  simp [Sentence.rename, Sentence.slots, slots, move_slots, consequences_slots]

end Renaming

end ArtaSemantics
