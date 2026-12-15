-- Modified from https://github.com/openai/math (adc7f1241b42e322a6451854ab7e4b4c146bf78a) for Arta Lean.
import ArtaReader
import ArtaReader.Almanac.FiniteSums

import ArtaReader.Almanac.Combinatorics
import ArtaReader.Almanac.FiniteSets
import ArtaReader.Almanac.IntegerArithmetic

namespace OAI

arta_book

noncomputable section
open scoped Classical

namespace Paper320

structure Tournament (k : ℕ) extends Digraph (Fin k) where
  loopless : ∀ i, ¬ Adj i i
  edge_compl : ∀ {i j}, i ≠ j → (Adj i j ↔ ¬ Adj j i)

structure RegularTournament (M : ℕ) extends Tournament (2 * M^2 + 1) where
  outdegree : ∀ i, (Finset.univ.filter (Adj i)).card = M^2

structure GoodLabeling {k : ℕ} (T : Tournament k) (r : ℕ) where
  label : Fin k → Fin k → Fin r
  good : ∀ I : Finset (Fin k), I.card = 16 → ∀ m : Fin k → Fin r,
    ∃ i ∈ I, ∃ j ∈ I, T.Adj i j ∧ label i j ≠ m j

namespace Tournament
variable {k : ℕ} (T : Tournament k)

Lemma ne_of_adj
  Let i, j : Fin k.
  Suppose T.Adj i j.
  Then i ≠ j.
Proof
  Suppose for a contradiction that i = j
  By Tournament.loopless, ¬ T.Adj i i
    := T.loopless i
  Because i = j, T.Adj i i, a contradiction
    := (congrArg (T.Adj i) ‹i = j›).mpr ‹T.Adj i j›

Lemma not_adj_reverse
  Let i, j : Fin k.
  Suppose T.Adj i j.
  Then ¬ T.Adj j i.
Proof
  By ne_of_adj, i ≠ j
    := T.ne_of_adj ‹T.Adj i j›
  Because i ≠ j, ¬ T.Adj j i, as desired using Tournament.edge_compl
    := (T.edge_compl ‹i ≠ j›).mp ‹T.Adj i j›

Lemma adj_or_reverse
  Let i, j : Fin k.
  Suppose i ≠ j.
  Then T.Adj i j ∨ T.Adj j i.
Proof
  We consider the cases T.Adj j i and ¬ T.Adj j i
    := Classical.em (T.Adj j i)
  Case T.Adj j i
    Then T.Adj i j ∨ T.Adj j i, as desired
      := Or.inr this
  Case ¬ T.Adj j i
    By Tournament.edge_compl, T.Adj i j
      := (T.edge_compl ‹i ≠ j›).mpr this
    Then T.Adj i j ∨ T.Adj j i, as desired
      := Or.inl this

Lemma internal_sink_unique
  Let I : Finset (Fin k).
  Let i, j : Fin k.
  Suppose i ∈ I.
  Suppose j ∈ I.
  Suppose ∀ v ∈ I, ¬ T.Adj i v.
  Suppose ∀ v ∈ I, ¬ T.Adj j v.
  Then i = j.
Proof
  Suppose for a contradiction that i ≠ j
  Because i ≠ j, T.Adj i j ∨ T.Adj j i using adj_or_reverse
    := T.adj_or_reverse ‹i ≠ j›
  We consider the cases T.Adj i j and T.Adj j i
    := this
  Case T.Adj i j
    Then ¬ T.Adj i j, a contradiction
      := ‹∀ v ∈ I, ¬ T.Adj i v› j ‹j ∈ I›
  Case T.Adj j i
    Then ¬ T.Adj j i, a contradiction
      := ‹∀ v ∈ I, ¬ T.Adj j v› i ‹i ∈ I›

end Tournament

namespace GoodLabeling
variable {k r : ℕ} {T : Tournament k} (A : GoodLabeling T r)

Lemma good_implies_card_lt_sixteen
  Let I : Finset (Fin k).
  Let m : Fin k → Fin r.
  Suppose ∀ i ∈ I, ∀ j ∈ I, T.Adj i j → A.label i j = m j.
  Then I.card < 16.
Proof
  Suppose for a contradiction that ¬ I.card < 16
  Note 16 ≤ I.card
    := by omega
  By Arta.Almanac.FiniteSums.subset_of_card_le, choose J such that J ⊆ I ∧ J.card = 16, and call this sixteenVertices
    := Arta.Almanac.FiniteSums.subset_of_card_le this
  By GoodLabeling.good and sixteenVertices, choose i such that
      i ∈ J ∧ ∃ j ∈ J, T.Adj i j ∧ A.label i j ≠ m j, and call this firstVertex
    := A.good J sixteenVertices.2 m
  By firstVertex, choose j such that j ∈ J ∧ T.Adj i j ∧ A.label i j ≠ m j, and call this secondVertex
    := firstVertex.2
  By sixteenVertices and firstVertex, i ∈ I
    := sixteenVertices.1 firstVertex.1
  By sixteenVertices and secondVertex, j ∈ I
    := sixteenVertices.1 secondVertex.1
  By secondVertex, A.label i j = m j, a contradiction
    := ‹∀ i ∈ I, ∀ j ∈ I, T.Adj i j → A.label i j = m j›
      i ‹i ∈ I› j ‹j ∈ I› secondVertex.2.1

end GoodLabeling
end Paper320

end

end OAI
