import Corpus.Axler.Ch1B

open Arta.Almanac.RealOrComplex hiding RCLike
open Arta.Almanac.Field

namespace Citations

open Corpus.Axler

arta_book

Throughout, let F be ℝ or ℂ
Throughout, let V be a vector space over F

Theorem 9.1 base (a base fact)
  0 = 0
Proof
  Then 0 = 0, as desired
    := rfl

Theorem 9.2 follow
  0 = 0
Proof
  By 9.1, 0 = 0, as desired
    := base

Theorem 9.3 external
  Let v ∈ V
  Then there is a unique u ∈ V such that v + u = 0
Proof
  By 1.27, there is a unique u ∈ V such that v + u = 0, as desired
    := additive_inverse_unique v

end Citations
