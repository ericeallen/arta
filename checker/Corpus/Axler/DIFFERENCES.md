# Where the Axler books differ from the printed book

The files in this folder put the definitions and the numbered results of Sheldon Axler's
*Linear Algebra Done Right*, fourth edition ([August 16, 2026](https://linear.axler.net/)), into
Arta Lean. A check decides whether each proof proves the statement above it. It does not compare a
statement, or the course of a proof, with the printed book
([Definition, §8.5](../../../docs/definition/8-checking.md)).

This page lists the differences that we know of. It comes from a comparison of every numbered
definition, notation and result with the book, made in December 2026. AI agents made the
comparison, with the book open. No person has gone through all of it. A number that is not on this
page says here what it says in the book, as far as we know. Page numbers are the book's.

## Definitions that say something else

* **Volume** (7.109, p. 292). The book calls its definition "nonrigorous but intuitive": the volume
  of Ω is "approximately the sum of the volumes of a collection of disjoint boxes that approximate
  Ω". Here the volume of Ω is an infimum. Cover Ω with countably many open boxes along one
  orthonormal basis, and add their volumes; the volume of Ω is the infimum of these sums over all
  such covers and all orthonormal bases. Analysis calls it Lebesgue outer measure. It agrees with
  the book's volume on the "reasonably nice" sets that the book has in mind. On other sets it can
  differ from what finitely many boxes give: the rational numbers in [0, 1] have volume 0, although
  finitely many intervals that cover them have total length at least 1. The book asks on p. 292
  whether another orthonormal basis gives another volume; `volume_basis_infimum` proves that it
  does not. 7.111 (p. 293) and 9.61 (p. 363) use this volume and hold for every set Ω.
* **Volume of a box** (7.108, p. 291). The number stands on `boxVolume`, the product of the edge
  lengths. That a box has this volume, which is the book's definition, is the theorem `volume_box`.
* **Powers of an operator** (5.13, p. 137). The numbered definition only gives `T ^ m` a second
  name. What the book says is in the two theorems after it: `opPower_zero`, T ^ 0 = I, and
  `opPower_successor`, T ^ (n + 1) = T ⋅ T ^ n.
* **Pseudoinverse** (6.68, p. 221). The book defines T† by a formula, with the inverse of the
  restriction of T to (null T)⊥. Here T† is the only linear map from W to V such that, for every w,
  T†w is in (null T)⊥ and T(T†w) is the orthogonal projection of w on range T.
* **Adjoint and orthogonal projection** (7.1, p. 228; 6.55, p. 214). Each is defined as a linear map
  at once, and the proof that it exists shows the linearity. The book shows it later, in 7.4 and
  6.57(a).
* **Sign of a permutation** (9.32, p. 349). The definition counts the pairs of positions whose
  entries are out of order. The book counts the pairs of numbers that appear out of order. The two
  counts are equal.
* **Rows and columns are lists.** In the book a row is a 1-by-n matrix, and a column and ℳ(v) are
  matrices with one column (3.44, p. 74; 3.73, p. 88). Here all three are lists of scalars. So the
  products in 3.46 and 3.48 (p. 75), 3.50 (p. 76) and 3.76 (p. 89) are two functions of their own,
  `row_column` and `matrix_vec`, with the formula of 3.41 (p. 73).
* **The field of an inner product space** (6.4, p. 184). The definition begins
  `Let F : outParam RealOrComplex`. These are Lean's words for "F is ℝ or ℂ, and V determines
  which", which the book takes for granted.

## What is not here

* **Twelve numbers have no heading.**
  * The complex numbers and their arithmetic come from the library: 1.1 (p. 2), 1.3 (p. 3) and 1.5
    (p. 4). 1.3 is the only result among the twelve, and the library proves it.
  * A list of length n in V is a function from `Fin n` to V, and its entries are counted from 0, so
    the book's v₁ is `v 0`: 1.8 (p. 5).
  * The operations on Fⁿ and on F^S are Lean's operations on functions: 1.15 (p. 7), 1.17 and 1.18
    (p. 9), 1.24 (p. 13). That these are vector spaces is the instance `functionVectorSpace` in
    [Spaces.lean](Spaces.lean); no theorem says it.
  * 1.19 (p. 12) is inside 1.20.
  * 1.21 (p. 12), 1.22 (p. 13) and 2.1 (p. 28) only introduce words or a way of writing.
* **Definitions that are theorems here.** 1.13 (p. 6), 3.34 and 3.36 (p. 71), and addition and scalar
  multiplication in 3.87 (p. 96). Lean defines these operations, and the theorem gives the book's
  formula.
* **Four numbers are sentences that begin with "Throughout"**: 1.6 (p. 4), 1.10 (p. 6), 1.29
  (p. 15) and 6.5 (p. 185).
* **Parts of four definitions.** The second sentence of 2.17 (p. 33) is proved inside 2.19. The
  second sentence of 8.23 (p. 310) is 8.20. The sign ⊕ of 1.41 (p. 21) is not used: a direct sum is
  a sum with the words "is a direct sum". Only 7.21(c) (p. 237) writes out what they mean: each v is
  u + w for exactly one pair of u in null T and w in range T. The third sentence of 9.25 (p. 346), on
  "a multilinear form" with no degree named, is missing, and no result needs it.
* **Examples, equations and exercises.** Of the 141 examples, 4.3 (p. 120) is here, and 3.3 (p. 52)
  and 6.3 (p. 184) in part. Of the 82 numbered equations, 7.85 is a theorem here, and 5.56, 5.68,
  5.70 and 5.77 label a sentence of a proof. The exercises are left out; where a proof needs the
  fact of an exercise, the file proves it without a number. Text without a number is here only where
  a proof needs it.

## Values where the book gives none

A function in Lean has a value everywhere. Where the book defines something only under a condition,
the definition here also gives the value without it. No numbered result depends on such a value.

* **0**, as a number, a map, a matrix, a list of functionals or a polynomial:
  * dim U (2.35, p. 44), unless U is finite-dimensional;
  * ℳ(T) and ℳ(v) (3.31, p. 69; 3.73, p. 88) and the dual basis (3.112, p. 106), unless the lists
    are bases;
  * T⁻¹ and A⁻¹ (3.61, p. 82; 3.80(b), p. 91), unless T or A is invertible;
  * p(T) (5.14, p. 137), unless p is a polynomial;
  * the minimal polynomial (5.24, p. 145), T† (6.68, p. 221), T* (7.1, p. 228), ‖T‖ (7.86, p. 280),
    the characteristic polynomial (8.26, p. 311), tr T (8.51, p. 327) and det T (9.41, p. 354),
    unless V is finite-dimensional;
  * the projection on U (6.55, p. 214), unless U is a finite-dimensional subspace;
  * √T (7.40, p. 253), unless V is finite-dimensional and T is positive;
  * the inner product on V ⊗ W (9.82, p. 377), unless V and W are finite-dimensional.
* **−∞**: the degree of a function that is not a polynomial (2.11(c), p. 31).
* **∅**: the ellipsoid (7.96, p. 287), unless the list is an orthonormal basis and the numbers are
  positive.
* **The empty list**: the singular values (7.65, p. 271), unless V is finite-dimensional.
* **∞**: the volume (7.109, p. 292), unless V is finite-dimensional.

Five definitions take such a value from another one and do not say so. The negative power of an
operator that is not invertible is 0 when m ≥ 1 (5.13(c), p. 137, by 3.61). The matrix of an operator
for a list that is not a basis is 0 (5.35, p. 154, by 3.31), and the Gershgorin disks of such a list
are {0} (5.66, p. 170). The multiplicity is 0 if G(λ, T) is not finite-dimensional (8.23, p. 310, by
2.35). The characteristic polynomial of 9.63 (p. 363) is 0 unless V is finite-dimensional (by 9.41).

## Statements that say more

These ask for less than the book does. Under the book's conditions they say what it says.

* 1.36 (p. 19) and 1.41 (p. 21): the sum of any sets, and when it is direct. 3.99 (p. 99): V/U for any
  subset U.
* 2.7 (p. 29), 2.9 (p. 30), 2.13 (p. 31), 2.26 (p. 39), 2.35 (p. 44) and 6.27 (p. 199): stated for a
  subset U of V, where the book speaks of V.
* 3.39 (p. 72), 3.79 (p. 90) and 3.133 (p. 114): also for matrices with no rows or no columns. 9.24 and
  9.25 (p. 346), 9.27 (p. 347), 9.31 (p. 348), 9.40 (p. 354) and 9.43 (p. 355): also for m = 0 or n = 0.
* 7.98 (p. 288): the image of a set under any function.
* 7.102 (p. 289) and 9.4 (p. 334): for any list, where the book asks for a basis.
* 8.8 (p. 300) and 8.23 (p. 310): for any scalar, where the book asks for an eigenvalue.
* 9.40 (p. 354): for any m-linear form, where the book asks for an alternating one.
* 9.16 and 9.17 (p. 340), 9.21 (p. 342), 9.28 (p. 347), 9.30 (p. 348), 9.35 (p. 350) and 9.73
  (p. 372): without the assumption of Chapter 9 that the spaces are finite-dimensional and nonzero.
  9.29 (p. 347): V may be {0}, and the statement is an equivalence.

The other theorems state the standing assumptions of their chapter, such as "V ≠ {0}". The
definitions leave them out, so that 8.44 (p. 322), for example, also covers V = {0}.

## Proofs that take another way

Most proofs follow the book's. Where the book leaves a proof, or a part of it, to the reader, the file
writes it out: 3.6, 3.8, 3.35, 3.38, 3.40, 3.86, 3.89, 3.103, 3.120(a) and (b), 4.4, 7.57, 9.57(a) to
(c), 9.80, and 9.87 to 9.92. It also proves the steps that the book asks the reader to verify, as in
7.38. Four proofs take another way for more than one step.

* 3.76 (p. 89), ℳ(Tv) = ℳ(T)ℳ(v). The proof expands Tv in the basis of W and compares coefficients.
  The book uses the linearity of ℳ, then 3.75 and 3.50.
* 7.68(b) (p. 272). The proof counts the singular values that are 0. By 7.65 and 7.64(b) their
  number is dim null T, and 3.21 gives the rest. The book uses the spectral theorem and 7.64(d).
* 7.80 (p. 277). The proof compares A and BDC* entry by entry. The book shows AC = BD, and then that
  ACC* and A agree on the span of the columns of C and on its orthogonal complement.
* 8.11 (p. 302), the middle of the proof. Here (T − αI)^(m−1)v is an eigenvector, and two powers
  commute. The book expands a power of a sum by the binomial theorem.

In the following proofs one step has another reason than in the book. Proofs that only take their
cases or halves in another order are not listed.

* Chapter 2. 2.19 (p. 33): the second half is by 2.6; the book replaces a vector by means of 2.20.
* Chapter 3. 3.51(b) (p. 76) compares entries; the book follows its proof of (a) by means of two
  exercises. T is injective in 3.68 (p. 85) because Tu = Tv gives S(Tu) = S(Tv), in 3.70 (p. 86) by
  2.28, and in 3.71 (p. 87) by the uniqueness in 3.4; the book shows that the null space is {0}.
  3.78 (p. 90) is by 3.76, 3.50 and 3.75; the book cites Exercise 10 of Section 3B.
* Chapter 4. In 4.16 (p. 128) the coefficients of the quotient are real by a theorem of the Almanac,
  `real_polynomial_restriction`; the book shows it with 4.8.
* Chapter 5. 5.40 (p. 156) uses that the spans are invariant (5.39); the book moves the factors past
  each other. 5.44 (p. 159) and 5.62 (p. 169) split off the first factor; the book splits off the
  last. In the first half of 5.62, the proof shows only that the minimal polynomial divides
  (z − λ₁)⋯(z − λₘ), by 5.29, and this is enough; the book says that the two are equal. 5.47
  (p. 160) is by 5.27(b), and the book cites 4.13. 5.67 (p. 171) takes the coordinates of Tw from
  3.76; the book computes them in 5.69.
* Chapter 6. In 6.14 (p. 189) and 6.17 (p. 190), that a multiple gives equality is computed; the
  book reads it from the steps of the inequality. 6.38 (p. 204) is by 5.27(b), and the book cites
  4.13. 6.58 (p. 216) is by 6.54, and the book cites 6.49.
* Chapter 7. In 7.16 (p. 235) the complex case computes the identity of 7.13 again; the book cites
  7.13. 7.27 (p. 244) removes the first quadratic factor; the book removes the last. In 7.38
  (p. 252), (b) implies (c) by one theorem for both fields; the book cites 7.29 and 7.31. In 7.55
  (p. 262), (b) implies (a) by 7.49; the book cites 7.53. In the second half of 7.63 (p. 267), S is
  invertible because Sv = 0 gives Bv = 0, while ⟨Bv, v⟩ > 0 for v ≠ 0, and AS⁻¹ is unitary because
  it preserves norms; the book cites Exercise 11 of Section 3D, and multiplies out (AS⁻¹)*(AS⁻¹). In
  7.93 (p. 286), T*T is the square of the operator that takes each eₖ to sₖeₖ because S*S = I; the
  book computes T*T with 7.77.
* Chapter 8. In 8.50 (p. 327), that C(C⁻¹B) is B is by 3.81, twice; the book multiplies C by C⁻¹.
* Chapter 9. In 9.5 (p. 335), β ↦ ℳ(β) is an isomorphism by 3.63, because it has an inverse
  function; the book says that the inverse is linear. In 9.12 (p. 337), ρ is symmetric because ρ and
  the form (u, w) ↦ ρ(w, u) have the same matrix; the book computes a double sum. In 9.49(b)
  (p. 357), the operator of AB is the product of the operators of A and B by 3.48 and 3.50; the book
  cites 3.43. In the second half of 9.50 (p. 357), α is chosen with α(v, e₂, …, eₙ) = 1, and Tv ≠ 0
  because Tv, Te₂, …, Teₙ is linearly independent (9.39); the book uses 9.39 for
  α(v, e₂, …, eₙ) ≠ 0. 9.53 (p. 359) compares two operators on the standard basis, without 9.54.
  9.55 (p. 359) and 9.62 (p. 363) are by 5.47 and 8.31, and the book cites 8.37. In 9.56(a)
  (p. 360), that α is the determinant follows from the definition of det T (9.41); the book cites
  9.37. 9.59 and 9.60 (p. 362) are by 9.48 and 9.53, and the book cites Example 9.42. The
  orthonormal basis in 9.59 comes from 7.38, and in the book from 7.29 or 7.31. 9.64 (p. 364) gives
  the book's argument for ℝ and uses it for both fields. 9.67 (p. 366) has the book's matrices A, B
  and C, and not the linear maps that they come from. 9.70 (p. 371) shows that the map to matrices
  is injective and surjective; the book writes its inverse. 9.79 (p. 375) uses that bilinear maps
  that agree on bases are equal; the book computes a double sum.

## Two sentences of the book

* 9.61 (p. 363). The book says that the result "follows immediately from 7.111 and 9.60". 7.111
  assumes that T is invertible. The other case is proved here first, as
  `singular_image_volume_zero`: the image of every set then has volume 0.
* 9.82 (p. 377). The book speaks of "the unique function" with ⟨v ⊗ w, u ⊗ x⟩ = ⟨v, u⟩⟨w, x⟩. This
  equation says nothing about tensors that are not of the form v ⊗ w. What 9.80 (p. 376) proves is
  that only one *inner product* has the property, and the definition here says that.

## How the signs are written

The later text does not use the names of some numbered definitions. It writes what they stand for. So
it is with `Fn` (1.11), `matrices` (3.39), `quotient_space` (3.99), `polynomial_product` (5.16),
`imageSet` (7.98), `permutations` (9.31), and the notations 9.3, 9.24, 9.25, 9.68, 9.84 and 9.85.

| The book | These files |
|---|---|
| Fⁿ (1.11), F^{m,n} (3.39) | `Fin n → F`, `Fin m → Fin n → F` |
| λv, λμ | `μ • v`, `a ⋅ b`; the letter λ belongs to Lean |
| R ⊆ C, R ⊆ F (1.1, 1.6) | "we think of ℝ as a subfield of ℂ", "of F" |
| −∞ < m (2.11) | "we think of ℕ as an ordered submonoid of ℕ ∪ {-∞}" |
| ℒ(V, W) (3.2) | `LinearMap V W` |
| V ⊕ W for subspaces (1.41) | `sum_space ![V, W]`, with "`![V, W]` is a direct sum" |
| v + U (3.95), V/U (3.99) | `translate v U`, `V / U` |
| vector spaces V₁, …, V_m (3.87, 9.84) | `X ∈ SetFamily (Fin m)`, where each `X k` is a vector space |
| the map Γ (3.93) | `sumMap U` |
| v + null T, V/(null T), its map π, the space range T (3.106, 3.107) | `nullCoset T v`, `NullQuotientType T`, `nullQuotientMap T`, `RangeType T` |
| \|z\| (4.2) | `complexAbsolute z` in 4.2 to 4.4, afterwards the library's `‖z‖` |
| pq (5.16) | `p ⋅ q` |
| T(Ω) (7.98) | `T '' Ω` |
| T − λI, restricted to G(λ, T) (8.22) | `generalizedRestriction T μ` |
| perm m (9.31) | `Permutation m` |
| the characteristic polynomial (8.26; 9.63) | `characteristicPolynomial`; `determinantCharacteristicPolynomial`. Over ℂ they are equal, by 9.62. |
