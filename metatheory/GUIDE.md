# Reading the theorems

Suppose a derivation shows Γ ⊢ p ⇐ G ⇝ e. Soundness tells us what type the assembled term e has. The outline theorem tells us which subterm justifies each sentence of p and which dependencies it can claim. The scope notes explain how the library registers universe instances in `Language` and which checks on equations and core constants fall outside `Setup`. The checker must also validate any equation marks in a `WellFormed` starting telescope. [Abstract syntax](generated/syntax.md) · [Inference rules](generated/rules.md) · [Scope notes](METATHEORY-LIMITS.md)

## T1⁺. Soundness

```lean
theorem T1_P (s : Setup H L Sg U) (wf : H.WF Sg U Γ) (goal : H.IsProp Sg U Γ G)
    (d : Derivation H L Sg U (Γ ⊢ p ⇐ G ⇝ e)) : H ⟦Sg; U; Γ ⊢ e : G⟧
```

If Γ is well formed, G is a proposition in Γ, and p checks against G with term e, then e has type G in Γ. The host H supplies typing and equality. `Setup` gives the conditions on the signature Σ and its builtins at U, the number of universe parameters of the item. [Host assumptions and setup](generated/host.md)

The simultaneous induction types proofs and obligations (`T1_P`, `T1_O`), justifications (`T1_J`), arguments (`T1_A`) and tuple components (`T1_component`). The last three can produce data as well as proofs. The sixth clause, `T1_I`, gives each immediate proof or obligation of a proof node a well-formed telescope and a propositional goal. In Cases, for example, the clause applies under the binders of each arm. [Soundness clauses](Arta/Soundness.lean) · [Cases rule](generated/rules.md#cases)

## T2. The outline theorem

```lean
theorem T2 (s : Setup H L Sg U) (wf : H.WF Sg U Γ)
    (proposition : H.IsProp Sg U Γ G) (d : Derivation H L Sg U (Γ ⊢ p ⇐ G ⇝ e)) :
    Outline.OutlineTheorem ⟨_, d⟩
```

The root pairs the judgment Γ ⊢ p ⇐ G ⇝ e with its derivation d. A position π starts at the root and follows zero or more proof or obligation premises to a node n. Its path determines a location in the assembled term. Show and a proof block can share that location with their child. [Positions](Arta/OutlinePositions.lean) · [Term locations](Arta/OutlineLocation.lean)

```lean
def OutlineTheorem (root : Node H L Sg U) : Prop :=
  (∀ {n}, (π : Position root n) → PositionSound π) ∧
  (∀ {n}, (π : Position root n) → ReasonMet n ∧ ContinuationUsed n.derivation) ∧
  (∀ {n}, (π : Position root n) → ∀ {call},
    ObligationOwnsCloser H L Sg U n.derivation call → CloserBounds n call)
```

**(a) A typed subterm.** At every position of a valid root, the telescope is well formed and the claim is a proposition. Up to erasure of equation marks, the telescope extends the root telescope by the binders on the path. Opening those binders in the selected subterm gives the term recorded at π, which has the type of the claim there. [PositionSound](Arta/Outline.lean)

**(b) Use of reasons.** The term of each obligation meets its stated reason. The continuation of an argument-mode Have uses its fact, and the continuation of a Choose uses its witness or the fact about it. [When a reason is met](generated/definitions.md#languagemet)

**(c) Bounds on closers.** Let K be the local facts free in the elaborated bracketed inputs and R the result constants outside Σ₀ that occur in those inputs. Every member of K and every member of R occurs in the closer’s term. Each free fact in that term belongs to K or is carried by the restricted telescope. Each result constant in the term belongs to one of three dependency closures. The first starts from R, the second from Σ₀ and the constants mentioned by the goal or restricted telescope, and the third from the closer’s theory. Lean calls the ownership relation `ObligationOwnsCloser`. A call inside a nested proof block belongs to an obligation inside that block. [Bracketed inputs](generated/definitions.md#closerinstance) · [Closer rule](generated/rules.md#j-closer) · [Closer ownership](Arta/OutlineCloser.lean)

`T2_a` uses the P, O and I clauses of soundness. `T2_b` and `T2_c` hold for a derivation directly. `Arta.T2` combines the three conclusions at every position of a valid root proof. [Theorem statements](Arta/Metatheory.lean)
