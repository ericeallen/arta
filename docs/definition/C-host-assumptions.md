# Appendix C Host assumptions

<!--
SPDX-FileCopyrightText: 2026 Eric Allen
SPDX-License-Identifier: CC-BY-4.0
-->

*Normative. The formal statements are printed verbatim from `host.md` in the private metatheory
at commit 59b079d45, with the Marks rows reprinted after the correction to assumption marks.
The realizations of `definitions.md` follow FullHost, whose clause H8 uses
them.*

The rules of Chapter 5 consult the source checker, and the theorems of Chapter 9 conclude in the
verifier. This appendix states what each is assumed to satisfy, clause by clause, each with its
label and its meaning.

Σ; U; Γ ⊢ a : A denotes typing and Σ; U; Γ ⊢ a ≡ b denotes typed equality, for the source checker in Judgments and FullJudgments and for the verifier in Host and FullHost. U counts the universe parameters of the item. WFtel(Σ; U; Γ) checks its telescope at U. WFsig(Σ) checks each declaration under its own universe parameters. Γ, Δ concatenates telescopes and `⧺` concatenates lists. In Sound, J ⟦…⟧ names the source checker and H ⟦…⟧ names the verifier, relating them in each well-formed signature.

## Judgments

Arta supplies the judgments a derivation can cite as premises.

| Label | Field | Statement | Meaning |
| --- | --- | --- | --- |
| Typing | `typing` | `TermRelation` | Typing. Arta assigns a type to a term in the stated signature and telescope. |
| Conversion | `equal` | `TermRelation` | Conversion. Arta derives equality at this site. |
| Classification | `classify` | `Signature → Nat → Telescope → Term → Classification` | Classification. Determine the role of a type at this source site. |
| Classification | `proposition_iff` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (A : Term), classify Σ U Γ A = proposition ↔ (Σ; U; Γ ⊢ A : Prop)` | Classification. Exactly the types checked at Prop have proposition role. |
| Classification | `data_sort` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (A : Term) (u : Level), classify Σ U Γ A = data(u) → Σ; U; Γ ⊢ A : Sort u` | Classification. A data result supplies the sort checked for the domain. |
| H5 | `whnf` | `Signature → Nat → Term → Term` | H5. Compute weak-head normal form in the signature of the item. |
| H5 | `H5` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a A : Term), (Σ; U; Γ ⊢ a : A) → Σ; U; Γ ⊢ a ≡ whnf[Σ; U](a)` | H5. A typed term is equal to its weak-head normal form. |
| Use | `uses` | `Signature → Nat → Telescope → Term → Uses` | Use. Reasons, brackets, closers and continuations share the checker's credit computation. |
| Use | `uses_exact` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (e : Term) (ref : Credit.Reference), credited(ref, uses(Σ; U; Γ; e)) ↔ Occurs(typing, whnf; Σ; U; Γ; e; ref)` | Use. Exactly the live occurrences at permitted positions receive credit. |
| H6 | `ReaderState` | `Type` | H6. The reader carries the elaboration state of the library. |
| H6 | `OpenNames` | `Type` | H6. The reader receives the names open at the input. |
| H6 | `read` | `Signature → Nat → ReaderState → OpenNames → Telescope → String → Option Term → Option Term` | H6. Read a written term in context, optionally at an expected type. |
| H6 | `H6_expected` | `∀ (Σ : Signature) (U : Nat) (L : ReaderState) (N : OpenNames) (Γ : Telescope) (s : String) (A e : Term), read(Σ; U; L; N; Γ; s, some A) = some e → Σ; U; Γ ⊢ e : A` | H6. A successful reading at A has type A. |
| H6 | `H6_infer` | `∀ (Σ : Signature) (U : Nat) (L : ReaderState) (N : OpenNames) (Γ : Telescope) (s : String) (e : Term), read(Σ; U; L; N; Γ; s, none) = some e → ∃ (A : Term), Σ; U; Γ ⊢ e : A` | H6. A successful reading without an expected type has some type. |
| H6 | `statedTree` | `Signature → OpenNames → Telescope → String → Prop` | H6. This parse tree is admissible as a stated term. |

## FullJudgments

FullJudgments strengthens the contract on the admission of proof arguments.

| Label | Field | Statement | Meaning |
| --- | --- | --- | --- |
| H6 | `nonInstanceProofArgument` | `Term → Term → Term → Prop` | H6. Identify a proof argument p : P of e outside instance-implicit positions. |
| H6 | `H6_proofArgument` | `∀ (Σ : Signature) (N : OpenNames) (Γ : Telescope) (s : String) (U : Nat) (L : ReaderState) (expected : Option Term) (e p P : Term), statedTree(Σ; N; Γ; s) → read(Σ; U; L; N; Γ; s, expected) = some e → nonInstanceProofArgument e p P → ∃ (h : Name), p = h ∧ (∃ entry ∈ Γ, entry.name = h ∧ entry.type = P ∧ entry.value = none ∧ (Σ; U; Γ ⊢ P : Prop) ∧ h free in e)` | H6. Such an argument of a stated reading is a fact of Γ at its exact formula and occurs in the result. |

## Host

Typing and conversion in the verifier. Its contracts describe the target type theory.

| Label | Field | Statement | Meaning |
| --- | --- | --- | --- |
| Typing | `typing` | `TermRelation` | Typing. The verifier assigns a type to a term. |
| Conversion | `equal` | `TermRelation` | Conversion. The verifier judges two terms definitionally equal. |
| Marks | `marks_type` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a A : Term) (Γ' : Telescope), [Entry.unmark e \| e ∈ Γ] = [Entry.unmark e \| e ∈ Γ'] → (Σ; U; Γ ⊢ a : A) ↔ (Σ; U; Γ' ⊢ a : A)` | Marks. Erasing equation marks on assumptions preserves host typing. |
| Marks | `marks_equal` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a b : Term) (Γ' : Telescope), [Entry.unmark e \| e ∈ Γ] = [Entry.unmark e \| e ∈ Γ'] → (Σ; U; Γ ⊢ a ≡ b) ↔ (Σ; U; Γ' ⊢ a ≡ b)` | Marks. Erasing equation marks on assumptions preserves host equality. |
| P0 | `P0_const` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (c : Name) (us : List Level) (A : Term), WFsig(Σ) → WFtel(Σ; U; Γ) → Declared(Σ; U; c; us; A) → Σ; U; Γ ⊢ c.⟨us⟩ : A` | P0. A declared constant has its instantiated type in a well-formed telescope. |
| P0 | `P0_var` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (e : Entry) (x : Name), WFtel(Σ; U; Γ) → e ∈ Γ → e.name = x → Σ; U; Γ ⊢ x : e.type` | P0. A local name has the type recorded in its telescope entry. |
| P0 | `P0_app` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (f A B a : Term), (Σ; U; Γ ⊢ f : Π y : A · B) → (Σ; U; Γ ⊢ a : A) → Σ; U; Γ ⊢ f a : B[a/y]` | P0. Application substitutes the argument in the codomain. |
| P0 | `P0_lam` | `∀ (Σ : Signature) (U : Nat) (e B : Term) (Γ : Telescope) (x : Name) (A : Term), x fresh for Γ → (Σ; U; Γ, x : A ⊢ e : B) → Σ; U; Γ ⊢ λ x : A · e : Π x : A · B` | P0. Abstracting a fresh name gives a function at the corresponding product type. |
| P0 | `P0_let` | `∀ (Σ : Signature) (U : Nat) (e B : Term) (Γ : Telescope) (x : Name) (A a : Term), x fresh for Γ → (Σ; U; Γ, x : A := a ⊢ e : B) → Σ; U; Γ ⊢ let x : A := a in e : let x : A := a in B` | P0. A local definition in the telescope can be discharged by a let. |
| P0 | `P0_piProp` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (A : Term) (u : Level) (x : Name) (B : Term), x fresh for Γ → (Σ; U; Γ ⊢ A : Sort u) → (Σ; U; Γ, x : A ⊢ B : Prop) → Σ; U; Γ ⊢ Π x : A · B : Prop` | P0. A dependent product with propositional codomain is a proposition. |
| H1 | `H1_free` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a A : Term) (x : Name), (Σ; U; Γ ⊢ a : A) → x free in a → x ∈ names(Γ)` | H1. Every free name of a typed term belongs to its telescope. |
| H1 | `H1_const` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a A : Term) (c : Name), (Σ; U; Γ ⊢ a : A) → c occurs as a constant in a → SigContains(Σ, c)` | H1. Every constant of a typed term belongs to its signature. |
| H1 | `H1_bound` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a A : Term), (Σ; U; Γ ⊢ a : A) → locallyClosedAt(0, a) ∧ locallyClosedAt(0, A)` | H1. A typed term and its type have no dangling bound indices. |
| H1 | `H1_level` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a A : Term), (Σ; U; Γ ⊢ a : A) → levelsWF(U, a) ∧ levelsWF(U, A)` | H1. Every universe parameter in the term and its type belongs to the item's context U. |
| H2 | `H2_type` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a A : Term) (Γ' : Telescope), (Σ; U; Γ ⊢ a : A) → WFtel(Σ; U; Γ') → Sublist(Γ, Γ') → Σ; U; Γ' ⊢ a : A` | H2. Extending a well-formed telescope preserves typing. |
| H2 | `H2_equal` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a b : Term) (Γ' : Telescope), (Σ; U; Γ ⊢ a ≡ b) → WFtel(Σ; U; Γ') → Sublist(Γ, Γ') → Σ; U; Γ' ⊢ a ≡ b` | H2. Extending a well-formed telescope preserves equality. |
| H2 | `H2_sigType` | `∀ (S Σ : Signature) (U : Nat) (Γ : Telescope) (a A : Term), WFsig(S) → WFsig(Σ) → Sublist(S, Σ) → (S; U; Γ ⊢ a : A) → Σ; U; Γ ⊢ a : A` | H2. Extending a well-formed signature in declaration order preserves typing. |
| H3 | `H3_type` | `∀ (Σ : Signature) (U : Nat) (Δ : Telescope) (e B : Term) (Γ : Telescope) (a A : Term) (x : Name), (Σ; U; Γ, x : A, Δ ⊢ e : B) → (Σ; U; Γ ⊢ a : A) → Σ; U; Γ, Δ[a/x] ⊢ e[a/x] : B[a/x]` | H3. Substituting a typed term for a variable preserves typing. |
| H3 | `H3_equal` | `∀ (Σ : Signature) (U : Nat) (Δ : Telescope) (e f : Term) (Γ : Telescope) (a A : Term) (x : Name), (Σ; U; Γ, x : A, Δ ⊢ e ≡ f) → (Σ; U; Γ ⊢ a : A) → Σ; U; Γ, Δ[a/x] ⊢ e[a/x] ≡ f[a/x]` | H3. Substituting a typed term for a variable preserves equality. |
| H3 | `H3_wf` | `∀ (Σ : Signature) (U : Nat) (Δ Γ : Telescope) (a A : Term) (x : Name), WFtel(Σ; U; Γ, x : A, Δ) → (Σ; U; Γ ⊢ a : A) → WFtel(Σ; U; Γ, Δ[a/x])` | H3. Substituting a typed term for a variable preserves telescope formation. |
| H4 | `equal_typed` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a b : Term), (Σ; U; Γ ⊢ a ≡ b) → ∃ (A : Term), (Σ; U; Γ ⊢ a : A) ∧ (Σ; U; Γ ⊢ b : A)` | H4. Equal terms have a common type. |
| H4 | `H4_refl` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a A : Term), (Σ; U; Γ ⊢ a : A) → Σ; U; Γ ⊢ a ≡ a` | H4. Every typed term is equal to itself. |
| H4 | `H4_symm` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a b : Term), (Σ; U; Γ ⊢ a ≡ b) → Σ; U; Γ ⊢ b ≡ a` | H4. Host equality is symmetric. |
| H4 | `H4_trans` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a b c : Term), (Σ; U; Γ ⊢ a ≡ b) → (Σ; U; Γ ⊢ b ≡ c) → Σ; U; Γ ⊢ a ≡ c` | H4. Host equality is transitive. |
| H4 | `H4_beta` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (A b a T : Term), (Σ; U; Γ ⊢ (λ y : A · b) a : T) → Σ; U; Γ ⊢ (λ y : A · b) a ≡ b[a/y]` | H4. A typed application of a lambda equals its substituted body. |
| H4 | `H4_let` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (A a b T : Term), (Σ; U; Γ ⊢ let y : A := a in b : T) → Σ; U; Γ ⊢ let y : A := a in b ≡ b[a/y]` | H4. A typed let equals its body with the definition substituted. |
| H4 | `H4_local` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (e : Entry) (x : Name) (a : Term), WFtel(Σ; U; Γ) → e ∈ Γ → e.name = x → e.value = some a → Σ; U; Γ ⊢ x ≡ a` | H4. A local definition equals its definiens. |
| H4 | `H4_const` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (d : Declaration) (a : Term) (us : List Level), WFsig(Σ) → WFtel(Σ; U; Γ) → d ∈ Σ → value(d) = some a → \|us\| = d.universeParams → (∀ l ∈ us, levelWF(U, l)) → Σ; U; Γ ⊢ d.name.⟨us⟩ ≡ instantiateLevels(us, a)` | H4. A transparent constant equals its body at the chosen universe instance. |
| H4 | `H4_congr` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a T b : Term) (C : TermContext), (Σ; U; Γ ⊢ C[a] : T) → (Σ; U; Γ, binders(C) ⊢ a ≡ b) → Σ; U; Γ ⊢ C[a] ≡ C[b]` | H4. Replacing an equal subterm in a typed one-hole context preserves equality. |
| H4a | `H4a` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a A B : Term), (Σ; U; Γ ⊢ a : A) → (Σ; U; Γ ⊢ A ≡ B) → Σ; U; Γ ⊢ a : B` | H4a. A term can be typed at a definitionally equal type. |
| H4b | `H4b` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a A b : Term), (Σ; U; Γ ⊢ a : A) → (Σ; U; Γ ⊢ a ≡ b) → Σ; U; Γ ⊢ b : A` | H4b. A definitionally equal term has the same type. |
| X1 | `X1` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a A : Term), (Σ; U; Γ ⊢ a : A) → WFtel(Σ; U; Γ) ∧ (∃ (u : Level), Σ; U; Γ ⊢ A : Sort u)` | X1. Typing implies telescope formation and a well-sorted type. |
| X2(a) | `X2_pi` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (A B T : Term) (x : Name), (Σ; U; Γ ⊢ Π y : A · B : T) → x fresh for Γ → ¬(x free in A) → ¬(x free in B) → (∃ (u : Level), Σ; U; Γ ⊢ A : Sort u) ∧ (∃ (v : Level), Σ; U; Γ, x : A ⊢ B[x/y] : Sort v) ∧ (T = Prop → Σ; U; Γ, x : A ⊢ B[x/y] : Prop)` | X2(a). Invert a product at a fresh name, retaining a propositional codomain when the product has type Prop. |
| X2(b) | `X2_let` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (A a B : Term) (x : Name), (Σ; U; Γ ⊢ let y : A := a in B : Prop) → x fresh for Γ → ¬(x free in B) → (Σ; U; Γ ⊢ a : A) ∧ (Σ; U; Γ, x : A := a ⊢ B[x/y] : Prop)` | X2(b). Invert a propositional let at a fresh name to type its value and opened body. |
| X2(c) | `X2_spine` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (head T : Term) (as : List Term) (R : Term), GenerationHeadType(Σ; U; Γ; head; T) → HasBinders(\|as\|, T) → (Σ; U; Γ ⊢ head as… : R) → ∀ i < \|as\|, ∀ (A B : Term), productPrefix(T, take(i, as)) = some (Π y : A · B) → Σ; U; Γ ⊢ asᵢ : A` | X2(c). Each argument of an eligible head has the domain obtained after the preceding arguments. |
| X3 | `X3_type` | `∀ (Σ : Signature) (U : Nat) (Δ : Telescope) (e B : Term) (x : Name) (Γ : Telescope) (A : Term), (Σ; U; Γ, x : A, Δ ⊢ e : B) → ¬(x free in e) → ¬(x free in B) → (∀ d ∈ Δ, ¬(mentions(d, x))) → Σ; U; Γ, Δ ⊢ e : B` | X3. Drop an assumption absent from the term, its type and the remaining entries. |
| X4 | `X4` | `∀ (Σ S : Signature), WFsig(Σ) → Sublist(S, Σ) → ClosedIn(Σ, S) → WFsig(S)` | X4. A closed subsequence of a well-formed signature is well formed. |
| X5 | `X5` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (A a T R b : Term), (Σ; U; Γ ⊢ let y : A := a in T : R) → (Σ; U; Γ ⊢ b : A) → (Σ; U; Γ ⊢ b ≡ a) → Σ; U; Γ ⊢ T[a/y] ≡ T[b/y]` | X5. Replacing the value of a typed let by an equal typed value gives equal body instances. |

## FullHost

FullHost adds equality clauses for signature weakening and telescope strengthening. H7 covers declaration blocks and H8 covers realizations.

| Label | Field | Statement | Meaning |
| --- | --- | --- | --- |
| H2 | `H2_sigEqual` | `∀ (S Σ : Signature) (U : Nat) (Γ : Telescope) (a b : Term), WFsig(S) → WFsig(Σ) → Sublist(S, Σ) → (S; U; Γ ⊢ a ≡ b) → Σ; U; Γ ⊢ a ≡ b` | H2. Extending a well-formed signature in declaration order preserves equality. |
| X3 | `X3_equal` | `∀ (Σ : Signature) (U : Nat) (Δ : Telescope) (e f : Term) (x : Name) (Γ : Telescope) (A : Term), (Σ; U; Γ, x : A, Δ ⊢ e ≡ f) → ¬(x free in e) → ¬(x free in f) → (∀ d ∈ Δ, ¬(mentions(d, x))) → Σ; U; Γ, Δ ⊢ e ≡ f` | X3. Drop an assumption absent from both sides of an equality and the remaining entries. |
| H7 | `acceptsBlock` | `Signature → Declaration → Signature → Signature → Prop` | H7. The host accepts a type declaration together with its constructors and other declarations. |
| H7 | `H7` | `∀ (Σ : Signature) (typeDeclaration : Declaration) (constructors other : Signature), acceptsBlock Σ typeDeclaration constructors other → WFsig(Σ ⧺ [typeDeclaration] ⧺ constructors ⧺ other) ∧ (∀ d ∈ constructors, d.unit = typeDeclaration.unit ∧ d.universeParams = typeDeclaration.universeParams)` | H7. An accepted block gives a well-formed extension whose constructors share its unit and universe arity. |
| H8 | `realizationUnits` | `Signature → List Name` | H8. Identify declaration units fixed by realizations. |
| H8 | `realizationFixed` | `Signature → List Name` | H8. Identify individual constants fixed by realizations. |
| H8 | `H8_type` | `∀ (S E : Signature) (U : Nat) (σ : Name → List Level → Term) (Γ : Telescope) (a A : Term), WFsig(S) → WFsig(E) → Realization(typing, equal, S, E, U, realizationUnits S, realizationFixed S, σ) → (S; U; Γ ⊢ a : A) → E; U; RealizedTelescope(σ, Γ) ⊢ realize(σ, a) : realize(σ, A)` | H8. A realization between well-formed signatures transports typing. |
| H8 | `H8_equal` | `∀ (S E : Signature) (U : Nat) (σ : Name → List Level → Term) (Γ : Telescope) (a b : Term), WFsig(S) → WFsig(E) → Realization(typing, equal, S, E, U, realizationUnits S, realizationFixed S, σ) → (S; U; Γ ⊢ a ≡ b) → E; U; RealizedTelescope(σ, Γ) ⊢ realize(σ, a) ≡ realize(σ, b)` | H8. A realization between well-formed signatures transports equality. |

## Realizations in FullHost

### Realization

The identities required of a realization are supplied as sets of units and fixed constants (the three axioms and the rule constants).

```text
Realization (typing : Signature → Nat → Telescope → Term → Term → Prop) (equal : Signature → Nat
    → Telescope → Term → Term → Prop) (S : Signature) (E : Signature) (U : Nat) (units : List
    Name) (fixed : List Name) (σ : Name → List Level → Term)
closed : ∀ d ∈ S, ∀ (us : List Level), |us| = d.universeParams → (∀ l ∈ us, levelWF(U, l)) →
    locallyClosedAt(0, σ d.name us) ∧ (∀ (x : Name), ¬(x free in σ d.name us))
typed : ∀ d ∈ S, ∀ (us : List Level), |us| = d.universeParams → (∀ l ∈ us, levelWF(U, l)) → E;
    U; [] ⊢ σ d.name us : realize(σ, instantiateLevels(us, d.type))
transparent : ∀ d ∈ S, ∀ (a : Term) (us : List Level), |us| = d.universeParams → (∀ l ∈ us,
    levelWF(U, l)) → value(d) = some a → E; U; [] ⊢ σ d.name us ≡ realize(σ,
    instantiateLevels(us, a))
identity : ∀ d ∈ S, ∀ (us : List Level), |us| = d.universeParams → (∀ l ∈ us, levelWF(U, l)) →
    d.unit ∈ units ∨ d.name ∈ fixed → σ d.name us = d.name.⟨us⟩
-- Equal instances of the same source declaration have equal images in the target. In Lean this
-- includes instances at pointwise equivalent universe levels.
congruent : ∀ d ∈ S, ∀ (us vs : List Level), |us| = d.universeParams → |vs| = d.universeParams →
    (∀ l ∈ us, levelWF(U, l)) → (∀ l ∈ vs, levelWF(U, l)) → (S; U; [] ⊢ d.name.⟨us⟩ ≡
    d.name.⟨vs⟩) → E; U; [] ⊢ σ d.name us ≡ σ d.name vs
```

### RealizedTelescope

Interpret every type and definiens in Γ through the realization σ.

```text
RealizedTelescope (σ : Name → List Level → Term) (Γ : Telescope) :=
  [{e with type := realize(σ, e.type), value := map(λ t · realize(σ, t), e.value)} | e ∈ Γ]
```

### Term.realize

Interpretation of constants leaves local binding syntax intact.

```text
Term.realize (σ : Name → List Level → Term) (t : Term) :=
  case t of
    | c.⟨us⟩ ↦ σ c us
    | f a ↦ realize(σ, f) realize(σ, a)
    | Π y : A · B ↦ Π y : realize(σ, A) · realize(σ, B)
    | λ y : A · b ↦ λ y : realize(σ, A) · realize(σ, b)
    | let y : A := a in b ↦ let y : realize(σ, A) := realize(σ, a) in realize(σ, b)
    | t ↦ t
```

## Sound

In a well-formed signature each Arta premise used by preservation has a meaning in the verifier. The released exposure premises give a weak-head form even when only the target typing of a goal has been derived.

| Label | Field | Statement | Meaning |
| --- | --- | --- | --- |
| Preservation | `typing` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a A : Term), WFsig(Σ) → (J ⟦Σ; U; Γ ⊢ a : A⟧) → H ⟦Σ; U; Γ ⊢ a : A⟧` | Preservation. A source typing derivation gives a verifier typing derivation. |
| Agreement | `equal` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a b : Term), WFsig(Σ) → (J ⟦Σ; U; Γ ⊢ a ≡ b⟧) → H ⟦Σ; U; Γ ⊢ a ≡ b⟧` | Agreement. Source conversion implies verifier conversion. |
| Exposure | `exposure` | `∀ (Σ : Signature) (U : Nat) (Γ : Telescope) (a A : Term), WFsig(Σ) → (H ⟦Σ; U; Γ ⊢ a : A⟧) → H ⟦Σ; U; Γ ⊢ a ≡ whnf[Σ; U](a)⟧` | Exposure. A verifier-typed term is convertible to the weak-head form used by a source rule. |

## Setup

The signature must be well formed and closed and contain the required constants and closer theories.

```text
Setup (H : Host) {J : Judgments} (L : Language J) (Σ : Signature) (U : Nat)
wellFormed : WFsig(Σ)
closed : SigClosed(Σ)
ruleConstants : ∀ (b : Builtin) (u : Level), levelWF(U, u) → Declared(Σ; U; Builtin.name(b); if
    b = Exists ∨ b = choose ∨ b = take ∨ b = Eq ∨ b = Eq.refl then [u] else []; Builtin.type(b,
    u))
theories : ∀ (κ : Name) (Θ : List Name), L.closerTheory κ = some Θ → ∀ c ∈ Θ, SigContains(Σ, c)
coreSubset : ∀ c ∈ L.core, SigContains(Σ, c)
```

## Reading and setup

- **Binding and order.** P0 and X2 spell out freshness when opening binders. H1 also excludes dangling indices in terms and their types. H2 extends a telescope or signature by retaining its entries unchanged and in order. H5 applies beneath an exposed binder. Weak-head reduction can stop before a binder reachable by definitional equality.
- **H6.** A successful read gives a typing judgment by H6_expected or H6_infer. In a well-formed signature, preservation followed by X1 proves Interpretation.H6_wf, which gives a well-formed telescope and a sort for any expected type. The contract also requires the reader to resolve instance-implicit arguments from the instances offered by the library. The reader enforces this clause separately.
- **Written input.** Raw permits only declared node kinds and identifiers bound in the input, local to Γ, or resolved through open names to a non-eliminator constant of Σ. Stated further excludes facts, results and references. The language requires every stated parse tree to be raw (no theorem depends on that obligation); the parse-tree checks themselves remain parameters of the model.
- **Proof arguments.** FullJudgments supplies nonInstanceProofArgument. For each argument it identifies in a stated reading, H6_proofArgument requires a local fact at the argument’s exact formula that occurs free in the result.
- **Host and FullHost.** T1⁺ uses the verifier contracts in Host. FullHost adds the equality clauses for signature weakening and telescope strengthening, H7 for declaration blocks and H8 for transport through realizations.

**Scope notes**

- **Registered instances.** In Language, the library registers single-constructor types and eliminators one universe instance at a time. J-Tuple and Split check the type and constructor declarations at the exposed instance. The library must ensure that they share a declaration unit and that the constructor belongs to Σ₀. Cases requires an eliminator registered at the instance it uses.
- **Core and equations.** Setup requires Σ to declare the four rule constants. The library must ensure that all four belong to Σ₀ and that every name in eqn(f) denotes a declared result that mentions f.
- **Root marks.** Judgments.RootContext requires the checker to verify that each mark in the starting telescope names an earlier definition x : A := d and is on a fact of type Eq A x d. LetDef constructs such a fact when it introduces x.

## Status for Lean

Checking the host assumptions against Lean4Lean’s declarative formalization exposed a defect in universe scope. A constant can receive the right number of levels even when one mentions an undeclared parameter. Lookup and transparent unfolding now require every supplied level to be in scope at the use site.

Unique typing, which would give H4b, remains open for Lean, as does telescope strengthening (X3). Carneiro’s [*Lean4Lean*](https://doi.org/10.4230/LIPIcs.TYPES.2025.2) (TYPES 2025, §2.5) gives unique typing as Conjecture 7 and strengthening as Conjecture 10, with the typed form in Corollary 11(2).

The equality judgment hides its common type. Conversion (H4a) and transitivity (H4_trans) in this form, and beta reduction from a typed application (H4_beta), remain conditional. X4 also remains open for closed subsignatures with bodyless opaque entries. The Prop clause of X2(a), application generation X2(c) and substitution into a let type X5 remain assumptions. H6 is a reader contract. Kernel checks address typing and scoping, while proof arguments and instance selection require reader checks.
