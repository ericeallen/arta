import ArtaReader

/-!
# The counterparts of Axler's results in the library

Each line names, by the number of Axler's result, the library constants that state it or
generalize it (`ArtaReader.Counterparts`): no proof of that result or of one before it may use them,
directly or through a chunk theorem's proof. `arta-lean dev citations Corpus.Axler` checks it, every
chapter in scope. A result the book states without a number of its own is declared at the number
it follows, and one within a proof at the number before that result.

A result that the book states only in an exercise has no line here. A chunk theorem declared here
stands for the result it states, and the check does not look into its proof.

The whole-book root imports the Mathlib modules containing these declarations for the audit.
Names here are full declaration names: exported short names such as `norm_one` are not resolved.
-/

namespace Corpus.Axler

arta_book source Axler2024

arta_counterparts 1.27 neg_eq_of_add_eq_zero_right eq_neg_of_add_eq_zero_left
arta_counterparts 1.30 zero_smul
arta_counterparts 1.31 smul_zero
arta_counterparts 1.32 neg_one_smul neg_smul sub_smul sub_self sub_add_cancel smul_sub
arta_counterparts 1.40 Submodule.iSup_eq_span
arta_counterparts 1.46 Submodule.disjoint_def
arta_counterparts 2.6 Submodule.span_le Submodule.subset_span
arta_counterparts 2.10 Polynomial.as_sum_range_C_mul_X_pow
arta_counterparts 2.11 Polynomial.degree_X_sub_C
arta_counterparts 2.12 Polynomial.degreeLT_eq_span_X_pow Polynomial.degreeLE_eq_span_X_pow
arta_counterparts 2.19 linearIndependent_iff_notMem_span LinearIndependent.ne_zero
arta_counterparts 2.22 linearIndependent_le_span linearIndependent_le_span'
arta_counterparts 2.25 FiniteDimensional.finiteDimensional_submodule
arta_counterparts 2.27 Pi.basisFun_apply
arta_counterparts 2.30 exists_linearIndependent
arta_counterparts 2.33 Submodule.exists_isCompl
arta_counterparts 2.34 mk_eq_mk_of_basis
arta_counterparts 2.35 Module.finrank_eq_card_basis Submodule.finrank_eq_zero
arta_counterparts 2.36 Module.finrank_self finrank_euclideanSpace_fin
    Submodule.finrank_lt_finrank_of_lt Polynomial.degreeLT.basis_val
arta_counterparts 2.37 Submodule.finrank_le
arta_counterparts 2.38 LinearIndependent.span_eq_top_of_card_eq_finrank
    LinearIndependent.span_eq_top_of_card_eq_finrank'
arta_counterparts 2.39 Submodule.eq_top_of_finrank_eq Submodule.eq_of_le_of_finrank_eq
arta_counterparts 2.42 linearIndependent_of_top_le_span_of_card_eq_finrank
arta_counterparts 2.43 Submodule.finrank_sup_add_finrank_inf_eq
arta_counterparts 3.4 Module.Basis.constr_basis
arta_counterparts 3.10 map_zero LinearMap.map_zero
arta_counterparts 3.15 LinearMap.ker_eq_bot LinearMap.ker_eq_bot' injective_iff_map_eq_zero
arta_counterparts 3.21 LinearMap.finrank_range_add_finrank_ker
arta_counterparts 3.22 LinearMap.finrank_le_finrank_of_injective
arta_counterparts 3.24 LinearMap.finrank_range_le
arta_counterparts 3.40 Module.finrank_matrix
arta_counterparts 3.41 Matrix.mul_apply Matrix.toLpLin_apply
arta_counterparts 3.43 LinearMap.toMatrix_comp Matrix.toLin'_mul
arta_counterparts 3.46 Matrix.mul_apply'
arta_counterparts 3.50 Matrix.mulVec_eq_sum Matrix.mul_apply_eq_vecMul Matrix.vecMul_eq_sum
arta_counterparts 3.57 Matrix.rank_transpose
arta_counterparts 3.63 LinearEquiv.ofBijective
arta_counterparts 3.65 LinearMap.injective_iff_surjective_of_finrank_eq_finrank
arta_counterparts 3.68 LinearMap.comp_eq_id_comm
arta_counterparts 3.70 FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq
    LinearEquiv.finrank_map_eq
arta_counterparts 3.71 Matrix.toLpLin_eq_toLin LinearMap.toMatrix_toLin
    Matrix.toLin_toMatrix
arta_counterparts 3.72 Module.finrank_linearMap LinearMap.finiteDimensional
    LinearMap.finiteDimensional' Module.Finite.linearMap
arta_counterparts 3.73 Module.Basis.repr_sum_self
arta_counterparts 3.75 LinearMap.toMatrix_apply
arta_counterparts 3.76 LinearMap.toMatrix_mulVec_repr
arta_counterparts 3.78 Matrix.rank_eq_finrank_range_toLin
arta_counterparts 3.79 Matrix.one_apply LinearMap.toMatrix_id
arta_counterparts 3.80 Matrix.inv_eq_right_inv Matrix.inv_eq_left_inv
    Matrix.linearIndependent_cols_of_isUnit
arta_counterparts 3.82 Module.Basis.toMatrix_mul_toMatrix_flip
arta_counterparts 3.84 basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
arta_counterparts 3.92 Module.finrank_pi_fintype Module.finrank_pi
arta_counterparts 3.93 iSupIndep_iff_dfinsupp_lsum_injective
arta_counterparts 3.101 leftAddCoset_eq_iff Submodule.Quotient.eq
arta_counterparts 3.102 Submodule.Quotient.mk_add Submodule.Quotient.mk_smul
arta_counterparts 3.103 Submodule.Quotient.mk_zero
arta_counterparts 3.104 Submodule.mkQ_apply
arta_counterparts 3.105 Submodule.finrank_quotient_add_finrank Submodule.finrank_quotient
arta_counterparts 3.106 Submodule.liftQ_apply
arta_counterparts 3.107 Submodule.ker_liftQ_eq_bot Submodule.range_liftQ
arta_counterparts 3.111 Subspace.dual_finrank_eq Module.finrank_linearMap_self
arta_counterparts 3.112 Module.Basis.dualBasis Module.Basis.dualBasis_apply_self
arta_counterparts 3.114 Module.Basis.sum_repr
arta_counterparts 3.116 Module.Basis.coe_dualBasis
arta_counterparts 3.118 LinearMap.dualMap LinearMap.dualMap_apply' LinearMap.dualMap_apply
arta_counterparts 3.120 LinearMap.dualMap_comp_dualMap
arta_counterparts 3.121 Submodule.dualAnnihilator Submodule.mem_dualAnnihilator
arta_counterparts 3.125 Subspace.finrank_add_finrank_dualAnnihilator_eq
arta_counterparts 3.127 Submodule.dualAnnihilator_eq_bot_iff
    Submodule.dualAnnihilator_eq_bot_iff' Submodule.dualAnnihilator_eq_top_iff
arta_counterparts 3.128 LinearMap.ker_dualMap_eq_dualAnnihilator_range
arta_counterparts 3.129 LinearMap.dualMap_injective_iff
arta_counterparts 3.130 LinearMap.finrank_range_dualMap_eq_finrank_range
    LinearMap.range_dualMap_eq_dualAnnihilator_ker
arta_counterparts 3.131 LinearMap.dualMap_surjective_iff
arta_counterparts 3.132 LinearMap.toMatrix_transpose
arta_counterparts 4.1 Complex.re_add_im
arta_counterparts 4.2 Complex.norm_def norm_eq_zero
arta_counterparts 4.3 Complex.conj_eq_iff_real RCLike.conj_eq_iff_real
arta_counterparts 4.4 Complex.add_conj Complex.sub_conj Complex.mul_conj Complex.mul_conj'
    Complex.conj_conj Complex.abs_re_le_norm Complex.abs_im_le_norm Complex.norm_conj
    Complex.norm_mul Complex.norm_add_le' norm_add_le Complex.norm_of_nonneg NormOneClass.norm_one norm_zero
    norm_pos_iff norm_pow norm_div norm_sum_le norm_mul RCLike.conj_conj RCLike.mul_conj
    RCLike.add_conj RCLike.re_le_norm RCLike.norm_conj norm_inv
-- Chunk theorems that state a result of the book in the chunk's terms: each stands for that
-- result, and the check does not look into its proof, the library's general lemma, which states a
-- later result too (`norm_eq_zero` 6.9, `norm_add_le` 6.17).
arta_counterparts 4.2 Arta.Almanac.RealOrComplex.scalar_norm_zero
arta_counterparts 4.4 Arta.Almanac.Complex.absolute_triangle
arta_counterparts 4.6 Polynomial.mul_divByMonic_eq_iff_isRoot Polynomial.dvd_iff_isRoot
arta_counterparts 4.8 Polynomial.card_roots' Polynomial.card_roots Polynomial.funext
    Polynomial.eq_of_infinite_eval_eq Polynomial.degree_mul Polynomial.eq_zero_of_infinite_isRoot
    Polynomial.degree_prod
arta_counterparts 4.9 Polynomial.div_modByMonic_unique EuclideanDomain.div_add_mod
    Polynomial.natDegree_comp
arta_counterparts 4.12 Complex.exists_root IsAlgClosed.exists_root
arta_counterparts 4.13 IsAlgClosed.splits Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
arta_counterparts 4.15 quadratic_eq_zero_iff
arta_counterparts 4.16 Irreducible.degree_le_two
arta_counterparts 5.2 LinearMap.restrict_apply
arta_counterparts 5.5 Module.End.HasEigenvalue
arta_counterparts 5.7 Module.End.hasEigenvalue_iff_mem_spectrum
arta_counterparts 5.8 Module.End.HasEigenvector
arta_counterparts 5.11 Module.End.eigenvectors_linearIndependent
    Module.End.eigenvectors_linearIndependent'
arta_counterparts 5.13 Module.End.iterate_succ pow_succ'
arta_counterparts 5.14 Polynomial.aeval_eq_sum_range Polynomial.aeval_eq_sum_range'
    Polynomial.aeval_X_pow Polynomial.aeval_X Polynomial.aeval_C
arta_counterparts 5.15 Polynomial.aeval_add
arta_counterparts 5.17 Polynomial.aeval_mul
arta_counterparts 5.19 Module.End.exists_eigenvalue
arta_counterparts 5.21 Polynomial.Monic.mul
arta_counterparts 5.22 minpoly.unique minpoly.min
arta_counterparts 5.24 minpoly.monic minpoly.aeval
arta_counterparts 5.27 Module.End.hasEigenvalue_iff_isRoot
arta_counterparts 5.29 minpoly.dvd
arta_counterparts 5.38 Matrix.BlockTriangular
arta_counterparts 5.41 Polynomial.Splits.of_dvd
arta_counterparts 5.48 Matrix.IsDiag
arta_counterparts 5.52 Module.End.mem_eigenspace_iff Module.End.hasEigenvalue_iff
arta_counterparts 5.54 Module.End.eigenspaces_iSupIndep
arta_counterparts 5.58 Module.End.finite_hasEigenvalue
arta_counterparts 5.67 eigenvalue_mem_ball
arta_counterparts 5.71 Commute
arta_counterparts 5.74 LinearMap.toMatrix_mul
arta_counterparts 5.75 Module.End.mapsTo_genEigenspace_of_comm
arta_counterparts 5.78 Submodule.projectionOnto_apply_left Submodule.projectionOnto_apply_right
arta_counterparts 5.81 RCLike.nonneg_iff
arta_counterparts 6.2 inner_self_nonneg inner_self_eq_zero inner_add_right inner_smul_right
    inner_conj_symm RCLike.conj_ofNat map_intCast InnerProductSpace.Core
arta_counterparts 6.3 EuclideanSpace.inner_eq_star_dotProduct PiLp.inner_apply
arta_counterparts 6.4 PiLp.ext
arta_counterparts 6.6 inner_zero_left inner_zero_right inner_add_left inner_smul_left
    inner_sub_right inner_sum inner_sub_left sum_inner
arta_counterparts 6.7 norm_eq_sqrt_re_inner inner_self_eq_norm_sq_to_K
arta_counterparts 6.9 norm_eq_zero norm_smul
arta_counterparts 6.12 norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    norm_add_sq_eq_norm_sq_add_norm_sq_real
arta_counterparts 6.14 norm_inner_le_norm abs_real_inner_le_norm norm_inner_eq_norm_iff
arta_counterparts 6.17 norm_add_le sameRay_iff_norm_add
arta_counterparts 6.21 parallelogram_law_with_norm
arta_counterparts 6.25 Orthonormal.linearIndependent
arta_counterparts 6.26 Orthonormal.sum_inner_products_le
arta_counterparts 6.27 EuclideanSpace.orthonormal_single EuclideanSpace.basisFun_apply
arta_counterparts 6.28 basisOfOrthonormalOfCardEqFinrank Orthonormal.inner_left_sum
arta_counterparts 6.30 OrthonormalBasis.sum_repr OrthonormalBasis.sum_inner_mul_inner
    OrthonormalBasis.sum_sq_norm_inner_right
arta_counterparts 6.32 InnerProductSpace.gramSchmidt_def
    InnerProductSpace.gramSchmidtNormed_orthonormal InnerProductSpace.span_gramSchmidtNormed
arta_counterparts 6.35 _root_.exists_orthonormalBasis
arta_counterparts 6.36 Orthonormal.exists_orthonormalBasis_extension
arta_counterparts 6.42 InnerProductSpace.toDual_apply_apply
arta_counterparts 6.46 Submodule.mem_orthogonal Submodule.mem_orthogonal'
arta_counterparts 6.48 Submodule.inf_orthogonal_eq_bot Submodule.bot_orthogonal_eq_top
    Submodule.top_orthogonal_eq_bot Submodule.orthogonal_le
arta_counterparts 6.49 Submodule.isCompl_orthogonal_of_hasOrthogonalProjection
arta_counterparts 6.51 Submodule.finrank_add_finrank_orthogonal
arta_counterparts 6.52 Submodule.orthogonal_orthogonal
arta_counterparts 6.54 Submodule.orthogonal_eq_bot_iff
arta_counterparts 6.57 Submodule.orthogonalProjection_mem_subspace_eq_self
    Submodule.starProjection_orthogonal_val
arta_counterparts 6.61 Submodule.norm_eq_iInf_iff_inner_eq_zero
arta_counterparts 7.1 LinearMap.adjoint_inner_left LinearMap.adjoint_inner_right
    LinearMap.eq_adjoint_iff
arta_counterparts 7.4 LinearMap.adjoint
arta_counterparts 7.5 LinearMap.adjoint_adjoint LinearMap.adjoint_comp
arta_counterparts 7.7 Matrix.conjTranspose_apply
arta_counterparts 7.9 LinearMap.toMatrix_adjoint Matrix.toEuclideanLin_conjTranspose_eq_adjoint
    Matrix.conjTranspose_mul Matrix.conjTranspose_conjTranspose Matrix.conjTranspose_nonsing_inv
arta_counterparts 7.10 _root_.IsSelfAdjoint LinearMap.IsSymmetric
    LinearMap.isSymmetric_iff_isSelfAdjoint
arta_counterparts 7.12 LinearMap.IsSymmetric.conj_eigenvalue_eq_self
arta_counterparts 7.13 inner_map_self_eq_zero
arta_counterparts 7.14 LinearMap.isSymmetric_iff_inner_map_self_real
arta_counterparts 7.16 LinearMap.IsSymmetric.inner_map_self_eq_zero
arta_counterparts 7.18 IsStarNormal
arta_counterparts 7.21 ContinuousLinearMap.IsStarNormal.ker_adjoint_eq_ker
arta_counterparts 7.29 LinearMap.IsSymmetric.eigenvectorBasis
    LinearMap.IsSymmetric.apply_eigenvectorBasis
arta_counterparts 7.34 LinearMap.IsPositive
arta_counterparts 7.44 LinearIsometry LinearIsometry.injective
arta_counterparts 7.45 Orthonormal.equiv LinearIsometryEquiv.ofSurjective
arta_counterparts 7.49 ContinuousLinearMap.norm_map_iff_adjoint_comp_self
    ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self
    ContinuousLinearMap.isometry_iff_adjoint_comp_self
arta_counterparts 7.51 unitary LinearIsometryEquiv LinearIsometry.toLinearIsometryEquiv
arta_counterparts 7.53 Unitary.mem_iff Matrix.mem_unitaryGroup_iff
    ContinuousLinearMap.inner_map_map_of_mem_unitary
arta_counterparts 7.54 spectrum.subset_circle_of_unitary
arta_counterparts 7.56 Matrix.unitaryGroup OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_orthogonal
arta_counterparts 7.57 Matrix.mem_unitaryGroup_iff' InnerProductSpace.gramSchmidt_def''
arta_counterparts 7.61 Matrix.PosSemidef.posDef_iff_isUnit
arta_counterparts 7.62 Matrix.PosDef
arta_counterparts 7.64 LinearMap.isPositive_adjoint_comp_self LinearMap.ker_adjoint_comp_self
    LinearMap.finrank_range_adjoint
arta_counterparts 7.65 LinearMap.IsPositive.nonneg_eigenvalues LinearMap.singularValues
    LinearMap.singularValues_antitone LinearMap.sq_singularValues_fin
    LinearMap.singularValues_pos_iff_lt_finrank_range LinearMap.support_singularValues
arta_counterparts 7.68 LinearMap.injective_iff_forall_lt_finrank_singularValues_pos
    LinearMap.card_support_singularValues
arta_counterparts 7.69 LinearMap.IsSymmetric.eigenvectorBasis
    LinearMap.IsSymmetric.apply_eigenvectorBasis
arta_counterparts 7.86 ContinuousLinearMap.opNorm ContinuousLinearMap.sSup_unit_ball_eq_norm
arta_counterparts 7.87 ContinuousLinearMap.opNorm_nonneg ContinuousLinearMap.opNorm_zero_iff
    ContinuousLinearMap.opNorm_smul_le ContinuousLinearMap.opNorm_add_le
arta_counterparts 7.88 ContinuousLinearMap.sSup_sphere_eq_norm
    ContinuousLinearMap.opNorm_le_bound ContinuousLinearMap.opNorm_eq_of_bounds
arta_counterparts 7.89 ContinuousLinearMap.le_opNorm
arta_counterparts 7.91 ContinuousLinearMap.adjoint
arta_counterparts 7.95 Metric.mem_ball
arta_counterparts 7.102 mem_parallelepiped_iff
arta_counterparts 7.104 image_parallelepiped
-- The book does not tie volume to one orthonormal basis: a box may lie along any (7.105). After 7.109
-- it asks whether the boxes along another basis give the same volume, and says that analysis shows it
-- for reasonably nice sets (p. 292). The chunk's `orthogonal_image`, that a rotation keeps volume, is
-- the library's proof of the fact behind that answer, by the change of variables for linear maps,
-- which is 7.111's counterpart.
arta_counterparts 7.109 Arta.Almanac.Volume.orthogonal_image
arta_counterparts 7.111 MeasureTheory.Measure.addHaar_image_linearMap
arta_counterparts 8.1 LinearMap.ker_le_ker_comp
arta_counterparts 8.2 Module.End.ker_pow_constant
arta_counterparts 8.3 Module.End.ker_pow_eq_ker_pow_finrank_of_le
    Module.End.ker_pow_le_ker_pow_finrank
arta_counterparts 8.4 LinearMap.isCompl_iSup_ker_pow_iInf_range_pow
arta_counterparts 8.8 Module.End.HasGenEigenvector
    Module.End.genEigenspace_le_genEigenspace_finrank
arta_counterparts 8.9 Commute.add_pow Nat.choose_zero_right
    Module.End.iSup_maxGenEigenspace_eq_top
arta_counterparts 8.11 Module.End.disjoint_genEigenspace
arta_counterparts 8.12 Module.End.independent_maxGenEigenspace
arta_counterparts 8.14 _root_.IsNilpotent
arta_counterparts 8.19 Module.End.genEigenspace
arta_counterparts 8.20 Module.End.genEigenspace_eq_genEigenspace_finrank_of_le
    Module.End.maxGenEigenspace_eq
arta_counterparts 8.22 Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap
    Module.End.independent_maxGenEigenspace
arta_counterparts 8.23 LinearMap.finrank_maxGenEigenspace_eq
arta_counterparts 8.26 LinearMap.charpoly
arta_counterparts 8.28 LinearMap.charpoly_natDegree Module.End.hasEigenvalue_iff_isRoot_charpoly
arta_counterparts 8.29 LinearMap.aeval_self_charpoly
arta_counterparts 8.30 LinearMap.minpoly_dvd_charpoly
arta_counterparts 8.35 Matrix.blockDiagonal'
arta_counterparts 8.39 IsAlgClosed.exists_pow_nat_eq Complex.cpow_nat_inv_pow smul_pow
arta_counterparts 8.47 Matrix.trace
arta_counterparts 8.49 Matrix.trace_mul_comm
arta_counterparts 8.50 Matrix.trace_mul_cycle LinearMap.trace_conj
arta_counterparts 8.51 LinearMap.trace LinearMap.trace_eq_matrix_trace
arta_counterparts 8.52 Matrix.trace_eq_sum_roots_charpoly
arta_counterparts 8.55 LinearMap.trace_eq_sum_inner
arta_counterparts 8.56 LinearMap.trace_mul_comm
arta_counterparts 9.4 LinearMap.toMatrix₂ LinearMap.toMatrix₂_apply Matrix.toLinearMap₂
    LinearMap.toMatrix₂_toLinearMap₂ Matrix.toLinearMap₂_toMatrix₂
arta_counterparts 9.5 LinearMap.toMatrix₂ Module.finrank_linearMap
arta_counterparts 9.6 LinearMap.toMatrix₂_compl₂ LinearMap.toMatrix₂_comp
arta_counterparts 9.7 LinearMap.toMatrix₂_mul_basis_toMatrix
arta_counterparts 9.9 LinearMap.IsSymm LinearMap.BilinForm.IsSymm
arta_counterparts 9.11 Matrix.IsSymm
arta_counterparts 9.12 LinearMap.BilinForm.exists_orthogonal_basis
    LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm
arta_counterparts 9.14 LinearMap.IsAlt LinearMap.BilinForm.IsAlt
arta_counterparts 9.16 LinearMap.isAlt_iff_eq_neg_flip LinearMap.BilinForm.IsAlt.neg_eq
arta_counterparts 9.18 LinearMap.BilinMap.toQuadraticMap QuadraticMap
arta_counterparts 9.20 Matrix.toQuadraticForm'
arta_counterparts 9.21 QuadraticMap.associated QuadraticMap.exists_companion
arta_counterparts 9.23 QuadraticForm.equivalent_weightedSumSquares
arta_counterparts 9.25 MultilinearMap
arta_counterparts 9.27 AlternatingMap AlternatingMap.map_eq_zero_of_eq
arta_counterparts 9.28 AlternatingMap.map_linearDependent
arta_counterparts 9.30 AlternatingMap.map_swap
arta_counterparts 9.32 Equiv.Perm.sign Equiv.Perm.signAux
arta_counterparts 9.33 Equiv.Perm.sign_one
arta_counterparts 9.34 Equiv.Perm.sign_swap Equiv.Perm.sign_mul Equiv.Perm.signAux_swap
    Equiv.Perm.swap_induction_on'
arta_counterparts 9.35 AlternatingMap.map_perm MultilinearMap.map_sum
    MultilinearMap.map_smul_univ
arta_counterparts 9.36 Module.Basis.det_apply AlternatingMap.eq_smul_basis_det
arta_counterparts 9.37 Module.Basis.det
arta_counterparts 9.39 AlternatingMap.map_basis_ne_zero_iff
arta_counterparts 9.40 AlternatingMap.compLinearMap AlternatingMap.compLinearMap_apply
arta_counterparts 9.41 LinearMap.det Module.Basis.det_comp
arta_counterparts 9.42 LinearMap.det_id LinearMap.det_smul
arta_counterparts 9.43 LinearMap.toMatrix_toLin Matrix.toLin' Matrix.det LinearMap.det_toLin'
arta_counterparts 9.44 Matrix.det_one
arta_counterparts 9.45 Matrix.det_updateCol_add Matrix.det_updateCol_smul
    Matrix.det_zero_of_column_eq
arta_counterparts 9.46 Matrix.det_apply
arta_counterparts 9.48 Matrix.det_of_isUpperTriangular
arta_counterparts 9.49 LinearMap.det_comp Matrix.det_mul
arta_counterparts 9.50 LinearMap.isUnit_iff_isUnit_det Matrix.isUnit_iff_isUnit_det
arta_counterparts 9.51 Module.End.hasEigenvalue_iff_isRoot_charpoly
arta_counterparts 9.52 LinearMap.det_conj
arta_counterparts 9.53 LinearMap.det_toMatrix
arta_counterparts 9.55 Matrix.det_eq_prod_roots_charpoly
arta_counterparts 9.56 Matrix.det_transpose LinearMap.det_dualMap Matrix.det_conjTranspose
arta_counterparts 9.57 Matrix.det_zero_of_row_eq Matrix.det_permute Matrix.det_updateRow_smul
    Matrix.det_updateCol_add_smul_self Matrix.det_updateRow_add_smul_self
arta_counterparts 9.58 Matrix.det_of_mem_unitary
arta_counterparts 9.59 Matrix.PosSemidef.det_nonneg LinearMap.IsSymmetric.det_eq_prod_eigenvalues
arta_counterparts 9.63 LinearMap.eval_charpoly Matrix.eval_charpoly LinearMap.charpoly_monic
    LinearMap.charpoly_natDegree RingHom.map_det
arta_counterparts 9.64 Matrix.aeval_self_charpoly Equiv.Perm.one_lt_card_support_of_ne_one
    Polynomial.natDegree_prod_le Polynomial.prod_X_sub_C_coeff_card_pred
arta_counterparts 9.65 Matrix.trace_eq_neg_charpoly_coeff Matrix.det_eq_sign_charpoly_coeff
    LinearMap.det_eq_sign_charpoly_coeff
arta_counterparts 9.66 Polynomial.natDegree_prod_of_monic
arta_counterparts 9.67 Matrix.det_vandermonde Matrix.toLinearMap₂
    LinearMap.toMatrix₂_toLinearMap₂ Matrix.toLinearMap₂_toMatrix₂
arta_counterparts 9.70 LinearMap.toMatrix₂ Module.finrank_linearMap
arta_counterparts 9.71 TensorProduct TensorProduct.tmul TensorProduct.dualDistrib_apply
arta_counterparts 9.72 Module.finrank_tensorProduct
arta_counterparts 9.73 TensorProduct.add_tmul TensorProduct.tmul_add TensorProduct.smul_tmul'
    TensorProduct.tmul_smul TensorProduct.smul_tmul
arta_counterparts 9.74 Module.Basis.tensorProduct Module.Basis.tensorProduct_apply
    LinearIndependent.tmul_of_isDomain
arta_counterparts 9.79 TensorProduct.lift TensorProduct.lift.tmul TensorProduct.ext'
    TensorProduct.mk TensorProduct.mk_apply
arta_counterparts 9.80 TensorProduct.instInnerProductSpace TensorProduct.inner_def
arta_counterparts 9.82 TensorProduct.inner_tmul
arta_counterparts 9.83 OrthonormalBasis.tensorProduct OrthonormalBasis.tensorProduct_apply

end Corpus.Axler
