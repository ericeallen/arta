# Scope of the mechanized metatheory

From v0.1.0 through v0.4.2, typing could add a mark to a definition that telescope formation required to be unmarked, so no host could satisfy `Setup` and the host conclusions of T1⁺ and T2 were vacuous. With mark erasure limited to assumptions, the [example](ArtaHostTest/Witness.lean) applies both theorems in a host that types every scoped term at every scoped type, leaving open whether Lean satisfies the contract. No verdict rests on the theorems: Lean's kernel checks every accepted theorem.

T1⁺ and T2 concern derivations over an abstract host. In `Language`, the library registers single-constructor types and eliminators one universe instance at a time. `Setup` leaves checks on equation lists and core membership to the library. `WellFormed` permits arbitrary equation marks on assumptions, so the checker must validate those marks in the starting telescope. [Host and setup](generated/host.md) · [Inference rules](generated/rules.md)

## Terms, marks and reading

Free variables and constants have numeric names. Beneath a host binder, a de Bruijn index counts intervening binders. This gives alpha-equivalent terms the same representation. The printer opens schematic bodies at a fresh display name and gives the binders of closed builtin types fresh names. Host terms themselves erase argument visibility. J-App gets the explicit positions from the particular head, so two heads with the same host type may have different written arguments. [Term](Arta/Term.lean) · [Language and reading](Arta/Syntax.lean)

The host treats typing and equality as invariant under erasure of equation marks on assumptions. Scoping also requires a typed term and its type to have no dangling indices. H6 types each successful read. Validity (X1) then gives a well-formed telescope and a sort for any expected type. When FullHost identifies a non-instance proof argument in a stated reading, the argument must be a local fact of exactly the required formula. Resolving instance-implicit arguments from the offered instances remains a condition on the reader. [Host assumptions](generated/host.md)

A written input carries a string, with its raw or stated parse-tree check supplied by the language or host. A supplied term instead carries a typing premise. The surface elaborator chooses the application form when a closer argument is present and expands proofs by contradiction into core constructs. The core checks the form it receives. [Abstract syntax](generated/syntax.md)

## Universe scope and registered instances

Each item has a universe context U, the number of parameters it declares. In a host judgment Σ; U; Γ ⊢ a : A, every parameter in a sort or constant instance of a or A has index less than U (H1). A use of a declaration must supply the right number of levels, all in scope at the use site. For example, an item with U = 0 may use Eq at level zero. The signature checks Eq itself under its own universe parameter. The same scope condition applies to unfolding a transparent constant, to a closer’s term in its restricted signature, and to the instances interpreted by a FullHost realization. [Host assumptions](generated/host.md) · [Declaration formation](generated/definitions.md#sigwellformed)

In the optional FullHost extension, H7 governs declaration blocks and H8 transports judgments between well-formed signatures. If two legal instances of one source constant are definitionally equal, a realization must give them definitionally equal images in the target. In Lean this applies, for example, to instances at `0` and `max 0 0`. [Realization](generated/definitions.md#realization)

J-Tuple and Split check the declarations of a registered type and its constructor at the universe instance exposed by weak-head reduction. The library must ensure that the two declarations share a unit and that the constructor belongs to Σ₀. Cases requires a registered eliminator at the instance used, allowing alpha-renaming of its binders. A use of any of these rules at a new instance requires another registration. The library can register every instance used in a finite collection of derivations. `Setup` supplies the builtin declarations at every level in scope. [Registration and rule premises](generated/definitions.md)

## Equations and the core signature

`Setup` requires Σ to contain the builtin declarations, the named core constants and the constants in every closer theory. For each data constant f, `Language` supplies a finite list eqn(f). The library must check that every name in eqn(f) denotes a declared result that mentions f. It must also ensure that the four rule constants `note`, `suffices`, `choose` and `take` belong to Σ₀, the closure of the data constants and the core. [Setup](Arta/Rules.lean)

## Equation marks at the root

LetDef constructs a fresh fact marked for the new definition and gives it the appropriate equality type. At the root, `WellFormed` permits arbitrary equation marks on assumptions. A citation can therefore use a fact marked for x even when its formula is unrelated to x. For example, in `x : ℕ := 0, h : P`, marking h for x makes the term h meet a citation of x. For each root mark, the checker must find the earlier definition x : A := d that it names and verify that the mark is on a fact stating x = d at A. [Telescope marks](Arta/Term.lean) · [Reason checking](Arta/Syntax.lean)

## Generation and the host implementation

Appendix A of *The Core Semantics of Arta* states X2(c). The Lean field `X2_spine` uses `GenerationHeadType` to select the head and `HasBinders` to require a declared binder for each argument. Applying the theorems to Lean requires its judgments to satisfy the host contracts. [Generation heads and binders](generated/definitions.md#generationheadtype) · [Host assumptions](generated/host.md#host)

Checking the host assumptions against Lean4Lean’s declarative formalization exposed a defect in universe scope. A constant could receive the right number of universe levels even when a level mentioned an undeclared parameter. The repaired host checks each supplied level in the item's universe context, both at lookup and when unfolding a transparent constant. [Universe-scope regressions](Arta/FidelityRegression.lean)

Unique typing for Lean remains open. It would imply H4b, which lets a definitionally equal term inherit the type of its equal. Telescope strengthening (X3) also remains open. In Section 2.5 of Lean4Lean, unique typing is Conjecture 7 and strengthening is Conjecture 10, with the typed form in Corollary 11(2). [Carneiro, *Lean4Lean*](https://doi.org/10.4230/LIPIcs.TYPES.2025.2)

The equality judgment hides its common type. Conversion (H4a) and transitivity (H4_trans) in this form, and beta reduction from a typed application (H4_beta), remain conditional.

X4 requires a closed subsequence of a well-formed signature to be well formed. This remains open for Lean even when opaque entries have bodyless interfaces. The proposition clause of X2(a), application generation X2(c) and substitution into a let type X5 also remain assumptions. [Status for Lean](generated/host.md#status-for-lean)

The metatheory is mechanized in Lean. Metacircular verification, with these proofs written in Arta and checked by Arta's engine, remains a future goal.
