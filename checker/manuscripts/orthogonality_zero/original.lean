Theorem 6.11 orthogonality_zero (orthogonality and zero)
  the following hold:
    (a) ∀ v : V, 0 is orthogonal to v;
    (b) ∀ v : V, v is orthogonal to v ↔ v = 0.
Proof of (a)
  Let v ∈ V
  By 6.6, 0 is orthogonal to v, as desired
    := inner_basic.2.1 v
Proof of (b)
  Let v ∈ V
  By inner_definite, v is orthogonal to v ↔ v = 0, as desired
    := inner_definite v
