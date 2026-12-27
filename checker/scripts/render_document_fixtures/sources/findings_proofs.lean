import ArtaReader

namespace FindingsProofs

arta_book

Theorem notedInline
  Note that 0 = 0
    := rfl
  Then 0 = 0
Proof
  Then 0 = 0, as desired
    := rfl

Theorem notedDeeperBy
  Note that 0 = 0
    := by
      rfl
  Then 0 = 0
Proof
  Then 0 = 0, as desired
    := rfl

Theorem sameLineLet
  Note that let y := 0
            y = 0
    := rfl
  Then 0 = 0
Proof
  Then 0 = 0, as desired
    := rfl

Theorem parenLet
  Note that (let y := 0
             y = 0)
    := rfl
  Then 0 = 0
Proof
  Then 0 = 0, as desired
    := rfl

Theorem indentedAside
  Note that 0 = 0
    := by
  -- indented aside
      rfl
  Then 0 = 0
Proof
  Then 0 = 0, as desired
    := rfl

Theorem columnZeroAside
  Note that 0 = 0
    := by
-- column zero aside
      rfl
  Then 0 = 0
Proof
  Then 0 = 0, as desired
    := rfl

set_option arta.formula.proofs false in
Theorem optionHave
  Let n ∈ Nat
  Then have h : n = n := by
         rfl
       n = n
Proof
  Then n = n, as desired
    := rfl

Theorem gaps
  -- before first
  Let n ∈ Nat
  -- middle
  Then n = n -- conclusion note
  -- between conclusion and proof
Proof
  Then n = n, as desired
    := rfl -- closing note

Theorem alignedAside
  0 = 0 ∧ 0 = 0
Proof
  We have 0 = 0
    := by
    -- aligned aside
      exact rfl
  Then 0 = 0 ∧ 0 = 0, as desired
    := ⟨this, this⟩

Theorem columnZeroProofAside
  0 = 0 ∧ 0 = 0
Proof
  We have 0 = 0
    := by
      exact rfl
-- column zero proof aside
  Then 0 = 0 ∧ 0 = 0, as desired
    := ⟨this, this⟩

end FindingsProofs
