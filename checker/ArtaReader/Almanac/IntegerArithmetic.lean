import ArtaReader

/-!
# Integer arithmetic

A theory chunk: linear arithmetic over ℕ and ℤ, with
`%`, `/` and `∣` by literals, decided by `omega`, `grind`'s integer solver and `simp +arith`.
Lean's own library proves it (`Init.Omega`); it is not in ArtaReader's core (decision 1), so a book
that does not import this chunk cannot close `m + n = n + m` by `omega`. The lemmas of ℕ, ℤ and
`Fin` that `omega`'s proofs use outside `Init.Omega` are named here, from `omega`'s source
(`Lean.Elab.Tactic.Omega`); a book that cites one of them by hand imports Lean's library of that
type instead.
-/

namespace Arta.Almanac.IntegerArithmetic

arta_chunk

arta_theory "integer arithmetic"
  procedures omega
  modules Init.Omega, Init.Data.Int.Linear, Init.Data.Nat.Simproc, Init.Grind.ToInt,
    Init.Grind.ToIntLemmas, Init.GrindInstances.ToInt, Init.Grind.Offset
  lemmas Int.natCast_ediv, Int.ediv_neg, Int.ediv_zero, Int.emod_def, Int.emod_eq_zero_of_dvd,
    Int.emod_lt_of_pos, Int.emod_nonneg, Int.emod_pos_of_not_dvd, Int.lt_mul_ediv_self_add,
    Int.mul_ediv_self_le, Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.natCast_succ,
    Int.negSucc_eq, Int.sub_eq_zero_of_eq, Int.add_one_le_of_lt, Int.le_max_left,
    Int.le_max_right, Int.le_natAbs, Int.lt_or_gt_of_ne, Int.max_def, Int.min_def,
    Int.min_le_left, Int.min_le_right, Int.natCast_nonneg, Int.ne_of_gt, Int.sub_nonneg_of_le,
    Int.toNat_eq_max, Int.pow_succ, Nat.le_of_not_lt, Nat.lt_or_gt_of_ne, Nat.emod_pos_of_not_dvd,
    Nat.mod_eq_zero_of_dvd, Fin.val_add_one_le_of_gt, Fin.val_add_one_le_of_lt, Fin.val_congr,
    Fin.val_le_of_ge, Fin.val_le_of_le, BitVec.isLt, List.decidableBAll

end Arta.Almanac.IntegerArithmetic
