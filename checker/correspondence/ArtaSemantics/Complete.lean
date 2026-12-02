import ArtaSemantics.Soundness

/-!
# Completeness of an artifact

A property of its own. `Corr` accepts a draft as a discharge, since correspondence is of the text and the term,
not of whether every justification is written: an unjustified sentence's draft is a valid term
that corresponds. `Complete` is the judgment that it is written: read against the proof by the
table, every obligation of every step is discharged by a written justification, `:= j` or a
block, itself complete, and never by a draft or by nothing.

The checker decides it when asked (`checkDerivation … (complete := true)`), refusing a draft
wherever an obligation has one, and its acceptance implies both judgments
(`checkDerivation_complete`). It reads both off one derivation, but the conjunction does not say
so: each judgment is stated over its own reading of the table, and a text with two readings
could in principle correspond by one and be complete by the other.

What a row does not record as the text's discharge, neither judgment reads. Writing this judgment
found one row that did not: `Matches.defineBy` gave its obligation no discharge, so the text's own
`:= j` of `Define x : τ by x v = e := j` was compared with nothing, and a draft there was
complete. The skeleton now records what the construction requires and its proof
(`Skeleton.defineBy`'s `obligation?`), and the row discharges it as the text says.
-/

namespace ArtaSemantics

mutual

/-- That an obligation `φ` is discharged by a written justification, as its proof records it: a
justification `:= j` that is the proof's leaf, or a block complete for the proof; or a
contradiction found by inspection, or a cited contradiction independently replayed against its
exact proof. A draft and `.implied` are not written. -/
inductive Written (J : Judgments) (sig : Signature) (aux : Auxiliaries) :
    Replayable → Context → Term → Discharge → Skeleton → Prop where
  /-- `:= j`, the proof's leaf. -/
  | term {R : Replayable} {Γ : Context} {φ j : Term} :
      Written J sig aux R Γ φ (.term j) (.leaf j)
  /-- A block, complete for the proof. -/
  | block {R : Replayable} {Γ : Context} {φ : Term} {body : Text} {proof : Skeleton} :
      CompleteAt J sig aux R Γ φ body proof → Written J sig aux R Γ φ (.block body) proof
  /-- Found by inspection, evident. -/
  | inspection {R : Replayable} {Γ : Context} {φ j : Term} :
      J.evident Γ φ → Written J sig aux R Γ φ .inspection (.leaf j)
  | citedContradiction {R : Replayable} {Γ : Context} {φ j : Term} {against : List Cited} :
      CitedContradiction J sig Γ against φ j → Written J sig aux R Γ φ (.citedContradiction against) (.leaf j)

/-- That a text is complete for a proof, a replay at its beginning naming what `R` holds: read
by a row of the table at each step, every obligation the text discharges is discharged by a
written justification, and the rest of the text, every continuation, is complete in turn. An
obligation the text does not discharge, as a chain's whole, whose links are discharged one by
one, asks nothing. -/
inductive CompleteAt (J : Judgments) (sig : Signature) (aux : Auxiliaries) :
    Replayable → Context → Term → Text → Skeleton → Prop where
  /-- A step, its row, its obligations written, and its continuations complete. -/
  | step {R : Replayable} {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} {s : Step} :
      Matches J sig aux R Γ G text proof s →
      (∀ o ∈ s.obligations, ∀ d, o.discharge? = some d →
        Written J sig aux (R.block s) o.ctx o.statement d o.proof) →
      (∀ c ∈ s.continuations, CompleteAt J sig aux (R.into s c) c.ctx c.goal c.text c.proof) →
      CompleteAt J sig aux R Γ G text proof

end

/-- That the text of a proof is complete for it, as a whole: at its beginning, no block has been
completed for a replay to name. -/
abbrev Complete (J : Judgments) (sig : Signature) (aux : Auxiliaries) (Γ : Context) (G : Term)
    (text : Text) (proof : Skeleton) : Prop :=
  CompleteAt J sig aux {} Γ G text proof

namespace Checker

variable {J : Judgments} {sig : Signature} {aux : Auxiliaries}

/-- The check of an obligation's discharge, refusing drafts, is sound for `Written`, given that the
recursive call is sound for `Complete`. -/
theorem dischargeCheck_written {recur : Recur} (sound : RecurSound J recur (CompleteAt J sig aux))
    {R : Replayable} {o : Obligated} {block? : Option Derivation} :
    Sound J (dischargeCheck sig recur true R o block?)
      (∀ d, o.discharge? = some d → Written J sig aux R o.ctx o.statement d o.proof) := by
  unfold dischargeCheck
  split
  · exact pass_sound fun d some => by
      rw [‹o.discharge? = none›] at some
      cases some
  · have discharge := ‹o.discharge? = _›
    split
    · exact require_sound.mono fun same d some => by
        rw [discharge] at some
        cases some
        rw [‹o.proof = _›, same]
        exact .term
    · exact none_sound
  · exact none_sound
  · have discharge := ‹o.discharge? = _›
    exact (sound _ _ _ _ _ _).mono fun complete d' some => by
      rw [discharge] at some
      cases some
      exact .block complete
  · exact none_sound
  · exact none_sound
  · have discharge := ‹o.discharge? = _›
    split
    · exact trust_sound.mono fun evident d some => by
        rw [discharge] at some
        cases some
        rw [‹o.proof = _›]
        exact .inspection evident
    · exact none_sound
  · have discharge := ‹o.discharge? = _›
    split
    · exact citedContradictionCheck_sound.mono fun evident d some => by
        rw [discharge] at some
        cases some
        rw [‹o.proof = _›]
        exact .citedContradiction evident
    · exact none_sound

/-- The check of each obligation's discharge, refusing drafts, is sound for each being written. -/
theorem dischargesCheck_written {recur : Recur}
    (sound : RecurSound J recur (CompleteAt J sig aux)) {R : Replayable} :
    ∀ (os : List Obligated) (blocks : List (Option Derivation)),
      Sound J (dischargesCheck sig recur true R os blocks)
        (∀ o ∈ os, ∀ d, o.discharge? = some d →
          Written J sig aux R o.ctx o.statement d o.proof)
  | [], _ => pass_sound fun _ mem => nomatch mem
  | o :: os, blocks =>
    (both_sound (dischargeCheck_written sound) (dischargesCheck_written sound os blocks.tail)).mono
      fun ⟨first, rest⟩ o' mem => by
        cases List.mem_cons.1 mem with
        | inl same => exact same ▸ first
        | inr later => exact rest o' later

/-- The check of what every step asserts, refusing drafts, is sound for `Complete.step`'s premises
but its row. -/
theorem stepCheck_complete {recur : Recur} (sound : RecurSound J recur (CompleteAt J sig aux))
    {R : Replayable} {s : Step} {blocks : List (Option Derivation)}
    {reasons : List (List ReasonWitness)} {continuations : List Derivation} :
    Sound J (stepCheck recur true sig aux R s blocks reasons continuations)
      ((∀ o ∈ s.obligations, ∀ d, o.discharge? = some d →
          Written J sig aux (R.block s) o.ctx o.statement d o.proof) ∧
        (∀ c ∈ s.continuations, CompleteAt J sig aux (R.into s c) c.ctx c.goal c.text c.proof)) :=
  (both_sound (all_sound (P := fun _ => True) fun _ _ => convClaim_sound.mono fun _ => trivial)
    (both_sound (dischargesCheck_written sound _ _)
      (both_sound (obligationReasonsCheck_sound (J := J) _ _)
        (both_sound (require_sound (J := J)) (continuationsCheck_sound sound _ _))))).mono
    fun ⟨_, written, _, _, complete⟩ => ⟨written, complete⟩

/-- The checker, refusing drafts, is sound for `Complete` at any fuel. -/
theorem checkWith_complete :
    ∀ fuel, RecurSound J (checkWith sig aux true fuel) (CompleteAt J sig aux)
  | 0, _, _, _, _, _, _ => none_sound
  | fuel + 1, R, Γ, G, text, proof, .step row blocks reasons continuations => by
    dsimp only [checkWith]
    split
    · exact (both_sound (checkRow_sound row _ _ ‹checkRow _ _ _ _ _ _ _ _ = _›)
        (stepCheck_complete (checkWith_complete fuel))).mono
        fun ⟨row, written, continuations⟩ => .step row written continuations
    · exact none_sound

end Checker

open Checker

/-- **Completeness, decided.** If the checker accepts a derivation refusing drafts, on trusted
claims each of which holds under `J`, the text corresponds to the proof and is complete for it. -/
theorem checkDerivation_complete {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} {d : Derivation}
    {claims : List TrustedClaim}
    (accepted : checkDerivation sig aux Γ G text proof d (complete := true) = some claims)
    (holds : ∀ c ∈ claims, c.Holds J) :
    Corr J sig aux Γ G text proof ∧ Complete J sig aux Γ G text proof :=
  ⟨checkDerivation_sound accepted holds,
    checkWith_complete d.depth {} Γ G text proof d claims accepted holds⟩

/-- **Completeness of a certificate, decided.** If the checker accepts a certificate refusing
drafts, and each assertion it returns holds under `J`, the certificate's text corresponds to its
proof and is complete for it. -/
theorem Certificate.check_complete {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {cert : Certificate} {assertions : List Assertion}
    (accepted : cert.check sig aux (complete := true) = some assertions)
    (holds : ∀ a ∈ assertions, a.claim.Holds J) :
    Corr J sig aux cert.context cert.goal cert.text cert.skeleton ∧
      Complete J sig aux cert.context cert.goal cert.text cert.skeleton := by
  refine ⟨Certificate.check_sound accepted holds, ?_⟩
  unfold Certificate.check at accepted
  split at accepted
  · split at accepted
    · split at accepted
      · rename_i covers
        cases accepted
        exact (checkDerivation_complete ‹checkDerivation _ _ _ _ _ _ _ _ = _› fun c mem => by
          obtain ⟨a, asserted, same⟩ := covers.1 c mem
          exact same ▸ holds a asserted).2
      · cases accepted
    · cases accepted
  · cases accepted

end ArtaSemantics
