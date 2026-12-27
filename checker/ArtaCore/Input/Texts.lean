import ArtaCore.Syntax

/-!
Hand-built core trees for the five Axler sources. The trees preserve the source prose.
Chains and equation references are computed; contradiction partners are
structured witnesses inside justifications. `Locations.lean` maps every node
to its source sentence. Acceptance is by independent checking against the
frozen interfaces, not by this hand-built source correspondence alone.

General closer implementations and their library theories are in Closers.lean.
Frozen.lean holds only the imported mathematical interface seeds.
-/
namespace ArtaCore.Input
open Lean

private def plain : Reason := {}
private def hence : Reason := { hence := true }
private def closed : Reason := { facts := .only #[], results := .only #[] }
private def byResult (result : Name) : Reason := { results := .only #[result] }
private def byFact (fact : Name) : Reason := { facts := .only #[.label fact] }
private def onlyFacts (facts : Array Name) : Reason :=
  { facts := .only (facts.map Reference.label), results := .only #[] }
private def term (text : String) : Justification := .term text
private def leaf (name : Name) (premises : Array String := #[]) : Justification :=
  .closer name premises
private def claim (name : Name) (formula : Written) (proof : Justification)
    (rest : Proof) (reason : Reason := plain) : Proof :=
  .have false reason name formula proof rest
private def finish (formula : Written) (proof : Justification)
    (reason : Reason := plain) : Proof := .show reason formula proof

/-- The listing of `zero_smul` from line 4, including chain and equation-operation translations. -/
def zeroSmul : Proof :=
  .let `v (.carrier "V") <|
  claim `h1 (.chainFormula #["0 • v = (0 + 0) • v", "= 0 • v + 0 • v"]) (.block <|
    claim `link1 "0 • v = (0 + 0) • v" (leaf `rw #["ScalarField.additive_identity (0 : F)"]) <|
    claim `link2 (.chain `link1 "= 0 • v + 0 • v")
      (term "VectorSpace.distributivity_over_scalars 0 0 v") <|
    finish "0 • v = 0 • v + 0 • v"
      (leaf `trans #["link1", "link2"]) (onlyFacts #[`link1, `link2])) <|
  claim `operation "0 • v + -(0 • v) = (0 • v + 0 • v) + -(0 • v)"
    (.operation "fun y : V ↦ y + -(0 • v)") <|
  claim `h2 "0 • v + -(0 • v) = (0 • v + 0 • v) + -(0 • v)"
    (term "operation") (reason := byFact `operation) <|
  .suffices closed "0 = 0 • v" (term "Eq.symm") <|
  finish "0 = 0 • v" (leaf `rw #["inverse_equation (F := F) (V := V)", "VectorSpace.associativity (F := F) (V := V)", "inverse_equation (F := F) (V := V)", "VectorSpace.additive_identity (F := F) (V := V)", "h2"]) hence

/-- The listing of `scalar_neg_smul` from line 5. The result citation 1.32 resolves to neg_one_smul. -/
def scalarNegSmul : Proof :=
  claim `h1 "-a = (-1) ⋅ a" (leaf `ring) <|
  claim `h2 "(-a) • x = ((-1) ⋅ a) • x"
    (term "congrArg (fun b : F ↦ b • x) h1") (reason := hence) <|
  claim `h3 "((-1) ⋅ a) • x = (-1) • (a • x)"
    (term "VectorSpace.scalar_associativity (-1) a x") <|
  finish "(-a) • x = -(a • x)" (leaf `rw #["h2", "h3", "neg_one_smul (F := F) (a • x)"])
    (byResult `Corpus.Axler.neg_one_smul)

/-- The listing of `linear_map_zero` from line 5. The let z replaces the old generated
definition equation. -/
def linearMapZero : Proof :=
  .letDef `z "T 0" <|
  claim `h1 "z = T (0 + 0)" (leaf `rw #["VectorSpace.additive_identity (F := F) (0 : V)"]) <|
  claim `h2 "z = z + z" (leaf `rw #["LinearMap.additivity T 0 0", "h1"]) <|
  claim `h3 "z + -z = (z + z) + -z"
    (term "congrArg (fun y : W ↦ y + -z) h2") <|
  finish "T 0 = 0" (leaf `rw #["inverse_equation (F := F) (V := W)", "VectorSpace.associativity (F := F) (V := W)", "inverse_equation (F := F) (V := W)", "VectorSpace.additive_identity (F := F) (V := W)", "Eq.symm h3"]) hence

private def representationFormula : String :=
  "∀ i : Fin (n + 1), ∃ a : Fin (n + 1) → F, a i ≠ 0 ∧ (∀ j, i.val < j.val → a j = 0) ∧ ∀ z : F, v i z = ∑ j, a j ⋅ z ^ j.val"

private def representationBody : Proof :=
  .let `i "Fin (n + 1)" <|
  .choose plain `b "Fin (i.val + 1) → F" `hB
    "b (Fin.last i.val) ≠ 0 ∧ ∀ z : F, v i z = ∑ j, b j ⋅ z ^ j.val"
    (term "hDegree i") <|
  .letDef `a "padFinite b (n + 1)" <|
  claim `hPadEq "a i = b (Fin.last i.val)"
    (term "padFinite_value (a := b) (j := Fin.last i.val) rfl")
    (reason := byResult `Arta.Almanac.FiniteSets.padFinite_value) <|
  claim `hCoeffNZ "a i ≠ 0" (leaf `rw #["hPadEq", "hB.1"])
    (reason := hence) <|
  claim `hUpper "∀ j : Fin (n + 1), i.val < j.val → a j = 0" (.block <|
    .let `j "Fin (n + 1)" <|
    .suppose `hLT "i.val < j.val" <|
    finish "a j = 0" (term "padFinite_zero (a := b) (i := j) (Nat.succ_le_of_lt hLT)")
      (byResult `Arta.Almanac.FiniteSets.padFinite_zero)) <|
  claim `hValues "∀ z : F, v i z = ∑ j, a j ⋅ z ^ j.val" (.block <|
    .let `z (.carrier "F") <|
    finish "v i z = ∑ j, a j ⋅ z ^ j.val" (leaf `rw #["hB.2 z", "Eq.symm (sum_padFinite (a := b) (n := n + 1) (f := fun k ↦ z ^ k) (Nat.succ_le_of_lt i.isLt))"])
      (byResult `Arta.Almanac.FiniteSums.sum_padFinite)) <|
  finish "∃ a : Fin (n + 1) → F, a i ≠ 0 ∧ (∀ j, i.val < j.val → a j = 0) ∧ ∀ z : F, v i z = ∑ j, a j ⋅ z ^ j.val"
    (.tuple #[.term "a", .justification (.tuple #[.term "hCoeffNZ",
      .justification (.tuple #[.term "hUpper", .term "hValues"])])])

private def zeroPolynomialBody : Proof :=
  .let `z (.carrier "F") <|
  claim `hEval "(∑ i, c i • v i) z = 0"
    (term "congrFun hSum z") <|
  claim `hSumMap "(∑ i, c i ⋅ v i z) = (∑ i, c i • v i) z"
    (term "Eq.symm (sum_map Finset.univ (f := fun p : F → F ↦ p z) (fun i ↦ c i • v i) rfl (fun _ _ ↦ rfl))")
    (reason := byResult `Arta.Almanac.FiniteSums.sum_map) <|
  claim `hWeightedZero "(∑ i, c i ⋅ v i z) = 0"
    (term "Eq.trans hSumMap hEval") (reason := hence) <|
  claim `hExpand "∀ i : Fin (n + 1), c i ⋅ v i z = c i ⋅ ∑ j, A i j ⋅ z ^ j.val" (.block <|
    .let `i "Fin (n + 1)" <|
    finish "c i ⋅ v i z = c i ⋅ ∑ j, A i j ⋅ z ^ j.val"
      (leaf `rw #["(hA i).2.2 z"])) <|
  claim `hExpandedZero "(∑ i, c i ⋅ ∑ j, A i j ⋅ z ^ j.val) = 0"
    (leaf `rw #["Eq.symm (sum_equal (S := Finset.univ) (fun i _ ↦ hExpand i))", "hWeightedZero"])
    (reason := byResult `Arta.Almanac.FiniteSums.sum_equal) <|
  claim `hInterchange "(∑ j, d j ⋅ z ^ j.val) = ∑ i, c i ⋅ ∑ j, A i j ⋅ z ^ j.val"
    (term "Eq.symm (weighted_sum_interchange (c := c) (h := A) (v := fun j ↦ z ^ j.val))")
    (reason := byResult `Arta.Almanac.FiniteSums.weighted_sum_interchange) <|
  finish "(∑ j, d j ⋅ z ^ j.val) = 0"
    (term "Eq.trans hInterchange hExpandedZero") hence

/-- Proof by contradiction at a goal `G`, as the surface elaborates it: suffices
`¬¬G`, citing the library's classical result `¬¬G → G`, then suppose `¬G`. -/
private def byContradiction (goal : String) (label : Name) (negation : String) (rest : Proof) : Proof :=
  .suffices { facts := .only #[], results := .only #[`of_not_not] } (.text s!"¬¬({goal})")
    (.term "of_not_not") (.suppose label negation rest)

private def awayFromGreatestBody : Proof :=
  .let `i "Fin (n + 1)" <|
  .suppose `hNE "i ≠ k" <|
  .cases #[] `Or.elim #["i.val < k.val", "¬ i.val < k.val"]
    (some (closed, term "Classical.em (i.val < k.val)"))
    #[(`inl, #[`hLT],
      claim `hAI "A i k = 0" (term "(hA i).2.1 k hLT") <|
      finish "c i ⋅ A i k = 0" (leaf `«simp only» #["hAI", "MulZeroClass.mul_zero (c i)"])),
      (`inr, #[`hNotLT],
      claim `hCiZero "c i = 0" (.block <|
        byContradiction "c i = 0" `hNotZero "c i ≠ 0" <|
        claim `hLE "i ≤ k" (term "hK.2 i hNotZero") <|
        claim `hValEq "i.val = k.val" (leaf `omega #["hNotLT", "hLE"]) <|
        claim `hIndexEq "i = k" (term "Fin.ext hValEq") <|
        finish "False" (.contradiction (.label `hNE) false #[] #[]) (byFact `hIndexEq)) <|
      finish "c i ⋅ A i k = 0" (leaf `«simp only» #["hCiZero", "MulZeroClass.zero_mul (A i k)"]))]

private def noNonzeroCoefficientBody : Proof :=
  .suppose `hExists "∃ i : Fin (n + 1), c i ≠ 0" <|
  .letDef `nonzero "fun i : Fin (n + 1) ↦ c i ≠ 0" <|
  .choose (byResult `Arta.Almanac.FiniteSets.greatest_finite_index)
    `k "Fin (n + 1)" `hK "c k ≠ 0 ∧ ∀ i, c i ≠ 0 → i ≤ k"
    (term "greatest_finite_index (P := nonzero) hExists") <|
  claim `hAway "∀ i : Fin (n + 1), i ≠ k → c i ⋅ A i k = 0"
    (.block awayFromGreatestBody) <|
  claim `hSingle "d k = c k ⋅ A k k"
    (term "sum_at_single (f := fun i ↦ c i ⋅ A i k) hAway")
    (reason := byResult `Arta.Almanac.FiniteSums.sum_at_single) <|
  claim `hProductZero "c k ⋅ A k k = 0" (leaf `rw #["Eq.symm hSingle", "hDZero k"]) <|
  claim `hDisjunction "c k = 0 ∨ A k k = 0"
    (term "Iff.mp (product_zero (c k) (A k k)) hProductZero")
    (reason := byResult `Arta.Almanac.RealOrComplex.product_zero) <|
  .cases #[] `Or.elim #["c k = 0", "A k k = 0"] (some (plain, term "hDisjunction"))
    #[(`inl, #[`hCaseZero],
      finish "False" (.contradiction (.label `hK) false #[] #[false]) (byFact `hCaseZero)),
      (`inr, #[`hCaseZero],
      claim `hNonzero "A k k ≠ 0" (term "(hA k).1") <|
      finish "False" (.contradiction (.label `hCaseZero) true #[] #[]) (byFact `hNonzero))]

/-- The listing of `ordered_degrees_independent` from line 6. The three contradiction
respellings use explicit pairs. -/
def orderedDegreesIndependent : Proof :=
  claim `representations representationFormula (.block representationBody) <|
  claim `choicePointwise representationFormula (term "representations")
    (reason := byFact `representations) <|
  .choose { facts := .only #[.label `choicePointwise], results := .only #[`Arta.Rule.eachChoice] }
    `A "Fin (n + 1) → Fin (n + 1) → F" `hA
    "∀ i, A i i ≠ 0 ∧ (∀ j, i.val < j.val → A i j = 0) ∧ ∀ z : F, v i z = ∑ j, A i j ⋅ z ^ j.val"
    (term "Arta.Rule.eachChoice choicePointwise") <|
  .let `c "Fin (n + 1) → F" <|
  .suppose `hSum "∑ i, c i • v i = 0" <|
  .letDef `d "fun j : Fin (n + 1) ↦ ∑ i, c i ⋅ A i j" <|
  claim `hDPolynomial "∀ z : F, (∑ j, d j ⋅ z ^ j.val) = 0"
    (.block zeroPolynomialBody) <|
  claim `hDZero "∀ j, d j = 0" (term "zero_polynomial_coefficients (a := d) hDPolynomial")
    (reason := { results := .only #[`Corpus.Axler.zero_polynomial_coefficients] }) <|
  claim `hNoNonzero "¬ ∃ i : Fin (n + 1), c i ≠ 0"
    (.block noNonzeroCoefficientBody) <|
  .let `i "Fin (n + 1)" <|
  byContradiction "c i = 0" `hNotZero "c i ≠ 0" <|
  claim `hExists "∃ j : Fin (n + 1), c j ≠ 0"
    (.tuple #[.term "i", .term "hNotZero"]) <|
  finish "False" (.contradiction (.label `hNoNonzero) false #[] #[]) (byFact `hExists)

/-- The listing of `pythagoras` from line 6. The casted chain precedes the real-valued conclusion. -/
def pythagoras : Proof :=
  claim `h1 "⟪u, v⟫ = 0" (term "hOrth") <|
  claim `h2 "⟪v, u⟫ = 0" (leaf `rw #["inner_conjugate_symmetry (F := F) (V := V)", "h1", "conjugate_zero (F := F)"]) <|
  claim `h3 (.chainFormula #["‖u + v‖ ^ 2 = ⟪u + v, u + v⟫", "= (⟪u, u⟫ + ⟪u, v⟫) + (⟪v, u⟫ + ⟪v, v⟫)", "= ‖u‖ ^ 2 + ‖v‖ ^ 2"]) (.block <|
    claim `link1 "‖u + v‖ ^ 2 = ⟪u + v, u + v⟫"
      (term "norm_sq_eq_inner _") <|
    claim `link2 (.chain `link1 "= (⟪u, u⟫ + ⟪u, v⟫) + (⟪v, u⟫ + ⟪v, v⟫)")
      (leaf `rw #["inner_add_first (F := F) (V := V)", "(inner_basic (F := F) (V := V)).2.2.2.1", "(inner_basic (F := F) (V := V)).2.2.2.1"]) <|
    claim `link3 (.chain `link2 "= ‖u‖ ^ 2 + ‖v‖ ^ 2")
      (leaf `«simp only» #["h1", "h2", "Eq.symm (norm_sq_eq_inner u)", "Eq.symm (norm_sq_eq_inner v)", "(fun a : F ↦ AddZeroClass.add_zero a)", "(fun a : F ↦ AddZeroClass.zero_add a)"]) <|
    finish (.chainFormula #["‖u + v‖ ^ 2 = ⟪u + v, u + v⟫", "= (⟪u, u⟫ + ⟪u, v⟫) + (⟪v, u⟫ + ⟪v, v⟫)", "= ‖u‖ ^ 2 + ‖v‖ ^ 2"])
      (leaf `trans #["link1", "link2", "link3"]) (onlyFacts #[`link1, `link2, `link3])) <|
  finish "‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2" (leaf `rw #["Eq.symm (propext (real_cast_injective (F := F) (‖u + v‖ ^ 2) (‖u‖ ^ 2 + ‖v‖ ^ 2)))", "real_cast_power (F := F) (‖u + v‖) 2", "real_cast_sum (F := F) (‖u‖ ^ 2) (‖v‖ ^ 2)", "real_cast_power (F := F) (‖u‖) 2", "real_cast_power (F := F) (‖v‖) 2", "h3"]) hence

end ArtaCore.Input
