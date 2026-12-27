import ArtaSemantics.PrinterInjective
import ArtaSemantics.JustificationErasure

/-!
# The source determines the core text up to its justifications

A justification `:= j` enters the certificate by position: the emitter sets `j` to the leaf the skeleton has at that
obligation, and the checker accepts no other (`Discharges.term`, `dischargeCheck`). The round trip
therefore never elaborates the written justification again: it treats the formula after `:=` as a
wildcard, compared by position alone, and every other formula as before, its text elaborated in
its slot. `Text.print_determined` assumes every formula's text gives the core's term, so it does
not cover that comparison. This module proves the lemma that does:

> **P1** (`Text.print_determined_upToJustifications`). If a source agrees with `t₁.print` and
> `t₂.print` under an elaboration functional on every formula that does not follow `:=`, those
> formulas wildcards, then `t₁` and `t₂` are the same text but for their justifications:
> `t₁.eraseJustifications = t₂.eraseJustifications`.

With `Discharges.term`, which reads a justification only as the leaf it must equal, it says that
the source determines the core text up to what no reader reads.

The proof: printing commutes with replacing every justification by one constant term
(`Text.print_eraseJustifications`), where on tokens the replacement masks each formula that follows
`:=` (`mask`); two prints that agree with one source agree once masked; and the printer is
injective (`Text.print_injective`). Only `Print.discharge` writes `:=`, always before the
justification's formula, so every other part of a print is unchanged by the mask (`NoAssign`).
-/

namespace ArtaSemantics

/-! ## Masking the formula after `:=` -/

/-- Whether a token is `:=`. -/
def Tok.isAssign {φ : Type} : Tok φ → Bool
  | .punct p => p == .assign
  | _ => false

namespace Justifications

open Print

/-- A token after `:=`, masked: a formula becomes `erased`, any other token is kept. -/
def maskToken : Token → Token
  | .formula _ => .formula erased
  | t => t

/-- Tokens with each formula after `:=` masked, `after` saying whether the token before them was
`:=`. -/
def mask : Bool → List Token → List Token
  | _, [] => []
  | after, t :: ts => (if after then maskToken t else t) :: mask t.isAssign ts

/-- A list of tokens with no `:=`. -/
def NoAssign (l : List Token) : Prop := ∀ t ∈ l, t.isAssign = false

@[simp] theorem noAssign_nil : NoAssign [] := fun _ mem => nomatch mem

@[simp] theorem noAssign_cons {t : Token} {l : List Token} :
    NoAssign (t :: l) ↔ t.isAssign = false ∧ NoAssign l := by
  simp [NoAssign]

@[simp] theorem noAssign_append {l m : List Token} :
    NoAssign (l ++ m) ↔ NoAssign l ∧ NoAssign m := by
  simp only [NoAssign, List.mem_append]
  exact ⟨fun h => ⟨fun t mem => h t (.inl mem), fun t mem => h t (.inr mem)⟩,
    fun ⟨hl, hm⟩ t mem => mem.elim (hl t) (hm t)⟩

theorem noAssign_flatMap {α : Type} {f : α → List Token} (each : ∀ a, NoAssign (f a)) :
    ∀ (xs : List α), NoAssign (xs.flatMap f)
  | [] => by simp
  | x :: xs => by simpa using ⟨each x, noAssign_flatMap each xs⟩

theorem noAssign_andList {α : Type} {item : α → List Token} (each : ∀ a, NoAssign (item a)) :
    ∀ (xs : List α), NoAssign (andList item xs)
  | [] => by simp [andList, Tok.isAssign]
  | [x] => by simpa [andList, Tok.isAssign] using each x
  | x :: y :: zs => by
    simpa [andList, Tok.isAssign] using ⟨each x, noAssign_andList each (y :: zs)⟩

theorem noAssign_opt {α : Type} {slot : α → List Token} (each : ∀ a, NoAssign (slot a)) :
    ∀ (o : Option α), NoAssign (opt slot o)
  | none => by simp [opt]
  | some a => each a

/-- What `mask` does to tokens with no `:=`, followed by anything: nothing. -/
theorem mask_noAssign {l : List Token} (h : NoAssign l) (r : List Token) :
    mask false (l ++ r) = l ++ mask false r := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [noAssign_cons] at h
    simp only [List.cons_append, mask, Bool.false_eq_true, ↓reduceIte, h.1, ih h.2]

/-! ### The parts of a print with no `:=`

Every part of the printer but the ones that hold an obligation. -/

theorem andNames_noAssign : ∀ (ns : List Lean.Name), NoAssign (andNames ns)
  | [] => by simp [andNames]
  | [_] => by simp [andNames, Tok.isAssign]
  | _ :: m :: ns => by simpa [andNames, Tok.isAssign] using andNames_noAssign (m :: ns)

theorem name_noAssign (n : Lean.Name) : NoAssign (name n) := by simp [name, Tok.isAssign]

theorem formula_noAssign (t : Term) : NoAssign (formula t) := by simp [formula, Tok.isAssign]

theorem cited_noAssign (c : Cited) : NoAssign (cited c) := by
  cases c with
  | inductionHypotheses f? => cases f? <;> simp [cited, Tok.isAssign]
  | definitionOf ns => simpa [cited, Tok.isAssign] using noAssign_andList name_noAssign ns
  | _ => simp [cited, Tok.isAssign]

theorem operand_noAssign (o : Option Cited) : NoAssign (operand o) := by
  cases o with
  | none => simp [operand, Tok.isAssign]
  | some c => exact cited_noAssign c

theorem place_noAssign (p : Option Lean.Name) : NoAssign (place p) := by
  cases p <;> simp [place, Tok.isAssign]

theorem reason_noAssign (cite : Phrase) (r : Reason) : NoAssign (reason cite r) := by
  cases r with
  | extensionality => simp [reason, Tok.isAssign]
  | word w => simp [reason, Tok.isAssign]
  | fact p => simp [reason, Tok.isAssign]
  | cited xs => simpa [reason, Tok.isAssign] using noAssign_andList cited_noAssign xs
  | derived op vs os on =>
    simpa [reason, Tok.isAssign] using ⟨noAssign_andList name_noAssign vs,
      noAssign_andList formula_noAssign os, noAssign_andList operand_noAssign on⟩
  | unfolding ns ps? =>
    cases ps? with
    | none => simpa [reason, Tok.isAssign] using andNames_noAssign ns
    | some ps =>
      simpa [reason, Tok.isAssign] using ⟨andNames_noAssign ns,
        noAssign_andList place_noAssign ps⟩

theorem reasons_noAssign (rs : List Reason) : NoAssign (reasons rs) :=
  noAssign_flatMap (reason_noAssign .by) rs

theorem ownReasons_noAssign (rs : List Reason) : NoAssign (ownReasons rs) :=
  noAssign_flatMap (reason_noAssign .using) rs

theorem label_noAssign (l : Label) : NoAssign (label l) := by
  cases l <;> simp [label, Tok.isAssign]

theorem binderTypes_noAssign (τs : BinderTypes) : NoAssign (binderTypes τs) := by
  cases τs with
  | each τs => simpa [binderTypes, Tok.isAssign] using noAssign_andList formula_noAssign τs
  | noun c plural holes =>
    simpa [binderTypes, Tok.isAssign] using noAssign_andList formula_noAssign holes
  | _ => simp [binderTypes, Tok.isAssign]

theorem binders_noAssign (xs : Binders) : NoAssign (binders xs) := by
  simp only [binders, List.append_assoc, noAssign_append]
  refine ⟨noAssign_andList name_noAssign _, binderTypes_noAssign _, ?_, ?_, ?_, ?_⟩ <;>
    exact noAssign_opt (by intro; simp [Tok.isAssign]) _

theorem under_noAssign (xs : Binders) : NoAssign (under xs) := by
  unfold under
  split
  · simp
  · simpa [Tok.isAssign] using binders_noAssign xs

theorem generalized_noAssign (xs : Binders) : NoAssign (generalized xs) := by
  unfold generalized
  split
  · simp
  · simpa [Tok.isAssign] using binders_noAssign xs

theorem completed_noAssign (c : Completed) : NoAssign (completed c) := by
  cases c <;> simp [completed, Tok.isAssign, label_noAssign]

theorem aim_noAssign (a : Aim) : NoAssign (aim a) := by
  cases a <;> simp [aim, Tok.isAssign, label_noAssign]

theorem pattern_noAssign (c? : Option Lean.Name) (ns : List Lean.Name) :
    NoAssign (pattern c? ns) := by
  have names : NoAssign (ns.map Tok.name) := by
    intro t mem
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 mem
    rfl
  cases c? with
  | none =>
    cases ns with
    | nil => simp [pattern]
    | cons n ns =>
      have names' : NoAssign (ns.map Tok.name) := fun t mem => names t (.tail _ mem)
      simpa [pattern, Tok.isAssign] using names'
  | some c => simpa [pattern, Tok.isAssign] using names


theorem selector_noAssign (s : CaseSelector) : NoAssign (selector s) := by
  cases s with
  | each remaining => cases remaining <;> simp [selector, Tok.isAssign]
  | named ps => simpa [selector, Tok.isAssign] using noAssign_andList formula_noAssign ps
  | constructors head patterns =>
    simpa [selector, Tok.isAssign] using
      noAssign_andList (fun p => pattern_noAssign (some p.1) p.2) (head :: patterns)

theorem frame_noAssign (f : Frame) : NoAssign (frame f) := by
  cases f with
  | label l => exact label_noAssign l
  | aim a => exact aim_noAssign a
  | scope s => exact selector_noAssign s
  | aside | conditionImplication => simp [frame, Tok.isAssign]
  | inductionHypothesis c => cases c <;> simp [frame, inductionClause, Tok.isAssign]

theorem frames_noAssign (fs : List Frame) : NoAssign (frames fs) :=
  noAssign_flatMap frame_noAssign fs

theorem lead_noAssign (l : Option String) : NoAssign (lead l) := by
  cases l <;> simp [lead, Tok.isAssign]

theorem witness_noAssign (w : Option (Lean.Name × Term)) : NoAssign (witness w) := by
  cases w <;> simp [witness, Tok.isAssign]

theorem relation_noAssign (r : Option Relation) : NoAssign (relation r) := by
  cases r <;> simp [relation, Tok.isAssign]

theorem motiveCase_noAssign (c : MotiveCase) : NoAssign (motiveCase c) := by
  cases c <;> simp [motiveCase, Tok.isAssign]

theorem block_isAssign (b : Lean.Name) (parenthesized : Bool) :
    (block b parenthesized).isAssign = false := by
  unfold block
  split <;> rfl

theorem replay_noAssign (r : Replay) : NoAssign (replay r) := by
  cases r with
  | similarly => simp [replay, Tok.isAssign]
  | symmetry => simp [replay, Tok.isAssign]
  | asIn b p => exact noAssign_cons.2 ⟨rfl, noAssign_cons.2 ⟨block_isAssign b p, noAssign_nil⟩⟩
  | argumentFor b p =>
    exact noAssign_cons.2 ⟨rfl, noAssign_cons.2 ⟨block_isAssign b p, noAssign_nil⟩⟩

theorem stated_noAssign (st : List (Term × Lean.Name)) : NoAssign (stated st) := by
  cases st with
  | nil => simp [stated, Tok.isAssign]
  | cons p ps =>
    simpa [stated, Tok.isAssign] using ⟨noAssign_andList formula_noAssign _,
      noAssign_andList name_noAssign _⟩

theorem labelName_noAssign (l : Label) : NoAssign (labelName l) := by
  cases l <;> simp [labelName, labelName.label', Tok.isAssign]

theorem called_noAssign (l? : Option Label) : NoAssign (called l?) := by
  cases l? with
  | none => simp [called]
  | some l => simpa [called, Tok.isAssign] using labelName_noAssign l

theorem premises_noAssign (ps : List (Option Label × Term)) : NoAssign (premises ps) := by
  cases ps with
  | nil => simp [premises]
  | cons p ps =>
    simpa [premises, Tok.isAssign] using noAssign_andList (fun (q : Option Label × Term) => by
      simpa [premise, Tok.isAssign] using called_noAssign q.1) (p :: ps)

theorem furtherTargets_noAssign (ts : List Term) : NoAssign (furtherTargets ts) :=
  noAssign_flatMap (fun _ => by simp [Tok.isAssign]) ts

theorem inducted_noAssign (x : Inducted) : NoAssign (inducted x) := by
  cases x with
  | named n => simp [inducted, Tok.isAssign]
  | derivations js => simpa [inducted, Tok.isAssign] using noAssign_andList formula_noAssign js
  | principle y ys c =>
    simpa [inducted, Tok.isAssign] using ⟨furtherTargets_noAssign ys, cited_noAssign c⟩


theorem shownEnding_noAssign (e : ShownEnding) : NoAssign (shownEnding e) := by
  cases e <;> simp [shownEnding, Tok.isAssign]

/-! ### Printing commutes with erasing justifications -/

theorem isNothing_iff (ob : Obligation) : ob.isNothing = true ↔ ob = .mk [] .implied := by
  constructor
  · intro h
    unfold Obligation.isNothing at h
    split at h <;> simp_all
  · rintro rfl
    rfl

theorem restatesByDefinition_iff (ob : Obligation) :
    ob.restatesByDefinition = true ↔ ob = .mk [.word .definition] .implied := by
  constructor
  · intro h
    unfold Obligation.restatesByDefinition at h
    split at h <;> simp_all
  · rintro rfl
    rfl

theorem obligation_isNothing (ob : Obligation) : (obligation ob).isNothing = ob.isNothing := by
  apply Bool.eq_iff_iff.2
  rw [isNothing_iff, isNothing_iff]
  rcases ob with ⟨rs, d⟩
  cases d <;> simp [obligation, discharge]

theorem obligation_restatesByDefinition (ob : Obligation) :
    (obligation ob).restatesByDefinition = ob.restatesByDefinition := by
  apply Bool.eq_iff_iff.2
  rw [restatesByDefinition_iff, restatesByDefinition_iff]
  rcases ob with ⟨rs, d⟩
  cases d <;> simp [obligation, discharge]

/-- `mask` over a token that is not `:=`. -/
theorem mask_cons {t : Token} (h : t.isAssign = false) (r : List Token) :
    mask false (t :: r) = t :: mask false r := by
  simp [mask, h]

mutual

theorem text_mask : ∀ (t : List Sentence) (r : List Token),
    mask false (Print.text t ++ r) = Print.text (text t) ++ mask false r
  | [], _ => rfl
  | s :: ss, r => by
    simp only [Print.text, text, List.append_assoc]
    rw [sentence_mask s, text_mask ss]
termination_by structural t _ => t

theorem sentence_mask : ∀ (s : Sentence) (r : List Token),
    mask false (Print.sentence s ++ r) = Print.sentence (sentence s) ++ mask false r
  | .mk fs l rs m cs, r => by
    simp only [Print.sentence, sentence, List.append_assoc, List.cons_append, List.nil_append]
    rw [mask_noAssign (frames_noAssign fs), mask_noAssign (lead_noAssign l),
      mask_noAssign (reasons_noAssign rs), move_mask m, consequences_mask cs, mask_cons rfl]
termination_by structural s _ => s

theorem discharge_mask : ∀ (d : Discharge) (r : List Token),
    mask false (Print.discharge d ++ r) = Print.discharge (discharge d) ++ mask false r
  | .term _, r => by simp [Print.discharge, discharge, mask, Tok.isAssign, maskToken]
  | .block body, r => by
    simp only [Print.discharge, discharge, List.cons_append, List.append_assoc,
      List.nil_append]
    rw [mask_cons rfl, text_mask body, mask_cons rfl]
  | .draft, r => mask_cons rfl r
  | .implied, r => mask_cons rfl r
  | .inspection, r => mask_cons rfl r
  | .citedContradiction against, r => by
    simp only [Print.discharge, discharge, List.cons_append]
    rw [mask_cons rfl, mask_noAssign (noAssign_andList cited_noAssign _)]
termination_by structural d _ => d

theorem obligation_mask : ∀ (ob : Obligation) (r : List Token),
    mask false (Print.obligation ob ++ r) = Print.obligation (obligation ob) ++ mask false r
  | .mk rs d, r => by
    simp only [Print.obligation, obligation, List.append_assoc]
    rw [mask_noAssign (ownReasons_noAssign rs), discharge_mask d]
termination_by structural ob _ => ob

theorem optObligation_mask : ∀ (ob? : Option Obligation) (r : List Token),
    mask false (Print.optObligation ob? ++ r) =
      Print.optObligation (optObligation ob?) ++ mask false r
  | none, _ => rfl
  | some ob, r => obligation_mask ob r
termination_by structural ob? _ => ob?

theorem link_mask : ∀ (l : Link) (r : List Token),
    mask false (Print.link l ++ r) = Print.link (link l) ++ mask false r
  | .mk rel st w (.mk rs d), r => by
    simp only [Print.link, link, obligation, List.append_assoc, List.cons_append]
    rw [mask_noAssign (relation_noAssign rel), mask_cons rfl,
      mask_noAssign (ownReasons_noAssign rs), mask_noAssign (witness_noAssign w),
      discharge_mask d]
termination_by structural l _ => l

theorem links_mask : ∀ (ls : List Link) (r : List Token),
    mask false (Print.links ls ++ r) = Print.links (links ls) ++ mask false r
  | [], _ => rfl
  | l :: ls, r => by
    simp only [Print.links, links, List.append_assoc]
    rw [link_mask l, links_mask ls]
termination_by structural ls _ => ls

theorem ending_mask : ∀ (e : Ending) (r : List Token),
    mask false (Print.ending e ++ r) = Print.ending (ending e) ++ mask false r
  | .desired, r => mask_cons rfl r
  | .contradiction [] ob, r => by
    simp only [Print.ending, ending, List.cons_append]
    rw [mask_cons rfl, obligation_mask ob]
  | .contradiction (x :: xs) ob, r => by
    simp only [Print.ending, ending, List.cons_append, List.append_assoc]
    rw [mask_cons rfl, mask_noAssign (noAssign_andList cited_noAssign _), obligation_mask ob]
  | .completing what, r => by
    simp only [Print.ending, ending, List.cons_append]
    rw [mask_cons rfl, mask_noAssign (completed_noAssign what)]
termination_by structural e _ => e

theorem optEnding_mask : ∀ (e? : Option Ending) (r : List Token),
    mask false (Print.optEnding e? ++ r) = Print.optEnding (optEnding e?) ++ mask false r
  | none, _ => rfl
  | some e, r => ending_mask e r
termination_by structural e? _ => e?

theorem closing_mask : ∀ (e : Ending) (r : List Token),
    mask false (Print.closing e ++ r) = Print.closing (ending e) ++ mask false r
  | .desired, r => mask_cons rfl r
  | .contradiction xs ob, r => by
    simp only [Print.closing, ending, List.cons_append, List.append_assoc]
    rw [mask_cons rfl, mask_noAssign (noAssign_andList cited_noAssign _), obligation_mask ob]
  | .completing what, r => by
    simp only [Print.closing, ending, List.cons_append]
    rw [mask_cons rfl, mask_noAssign (completed_noAssign what)]
termination_by structural e _ => e

theorem chain_mask : ∀ (c : Chain) (r : List Token),
    mask false (Print.chain c ++ r) = Print.chain (chain c) ++ mask false r
  | .mk xs ls e? cs, r => by
    simp only [Print.chain, chain, List.append_assoc]
    rw [mask_noAssign (under_noAssign xs), links_mask ls, optEnding_mask e?, nested_mask cs]
termination_by structural c _ => c

theorem nested_mask : ∀ (cs : List Consequence) (r : List Token),
    mask false (Print.nested cs ++ r) = Print.nested (consequences cs) ++ mask false r
  | [], _ => rfl
  | c :: cs, r => by
    simp only [Print.nested, consequences, List.cons_append, List.append_assoc,
      List.nil_append]
    rw [mask_cons rfl, consequence_mask c, consequences_mask cs, mask_cons rfl]
termination_by structural cs _ => cs

theorem consequence_mask : ∀ (c : Consequence) (r : List Token),
    mask false (Print.consequence c ++ r) = Print.consequence (consequence c) ++ mask false r
  | .mk rs c, r => by
    simp only [Print.consequence, consequence, List.cons_append, List.append_assoc]
    rw [mask_cons rfl, mask_noAssign (reasons_noAssign rs), chain_mask c]
termination_by structural c _ => c

theorem consequences_mask : ∀ (cs : List Consequence) (r : List Token),
    mask false (Print.consequences cs ++ r) =
      Print.consequences (consequences cs) ++ mask false r
  | [], _ => rfl
  | c :: cs, r => by
    simp only [Print.consequences, consequences, List.append_assoc]
    rw [consequence_mask c, consequences_mask cs]
termination_by structural cs _ => cs

theorem split_mask : ∀ (s : Split) (r : List Token),
    mask false (Print.split s ++ r) = Print.split (split s) ++ mask false r
  | .listed ps ob, r => by
    simp only [Print.split, split, List.cons_append, List.append_assoc]
    rw [mask_cons rfl, mask_noAssign (noAssign_andList formula_noAssign ps), obligation_mask ob]
  | .case c? ns l? ps body, r => by
    simp only [Print.split, split, List.cons_append, List.append_assoc, List.nil_append]
    rw [mask_cons rfl, mask_noAssign (pattern_noAssign c? ns), mask_noAssign (called_noAssign l?),
      mask_noAssign (premises_noAssign ps), mask_cons rfl, text_mask body, mask_cons rfl]
  | .motiveCase c body, r => by
    simp only [Print.split, split, List.cons_append, List.append_assoc, List.nil_append]
    rw [mask_cons rfl, mask_noAssign (motiveCase_noAssign c), mask_cons rfl, text_mask body,
      mask_cons rfl]
  | .induction x p g, r => by
    apply mask_noAssign
    cases p with
    | structural => simpa [Print.split, Tok.isAssign] using generalized_noAssign g
    | along rel name? =>
      simp only [Print.split, noAssign_append]
      refine ⟨?_, generalized_noAssign g⟩
      cases name? <;> split <;> simp [Print.inductionValue, Tok.isAssign]
    | named c ys =>
      simpa [Print.split, Tok.isAssign] using
        ⟨furtherTargets_noAssign ys, cited_noAssign c, generalized_noAssign g⟩
  | .cases x p?, r => by
    apply mask_noAssign
    simpa [Print.split, Tok.isAssign] using
      noAssign_opt (fun c => by simpa [Tok.isAssign] using cited_noAssign c) p?
  | .simultaneous x claims, r => by
    apply mask_noAssign
    simpa [Print.split, Tok.isAssign] using ⟨inducted_noAssign x,
      noAssign_flatMap (fun (c : Char × Term) => by simp [claimOf, Tok.isAssign]) claims⟩
  | .excludedMiddle p q, r => by
    apply mask_noAssign
    simpa [Print.split, Tok.isAssign] using noAssign_andList formula_noAssign [p, q]
  | .computed e, r => mask_noAssign (by simp [Print.split, Tok.isAssign]) r
  | .statedMotive k state start last, r => mask_noAssign (by simp [Print.split, Tok.isAssign]) r
termination_by structural s _ => s

theorem move_mask : ∀ (m : Move) (r : List Token),
    mask false (Print.move m ++ r) = Print.move (move m) ++ mask false r
  | .claim c, r => chain_mask c r
  | .bind xs none, r => by
    simp only [Print.move, move, optObligation, List.cons_append]
    rw [mask_cons rfl, mask_noAssign (binders_noAssign xs)]
  | .bind xs (some ob), r => by
    simp only [Print.move, move, optObligation, List.cons_append, List.append_assoc]
    rw [mask_cons rfl, mask_noAssign (binders_noAssign xs), obligation_mask ob]
  | .bindEach indices xs pointwise ob, r => by
    simp only [Print.move, move, List.cons_append, List.nil_append, List.append_assoc]
    rw [mask_cons rfl, mask_noAssign (binders_noAssign indices), mask_cons rfl,
      mask_noAssign (binders_noAssign xs), mask_cons rfl, mask_cons rfl, obligation_mask ob]
  | .suffices q ob true, r => by
    simp only [Print.move, move, obligation_isNothing, List.cons_append, List.nil_append]
    rw [mask_cons rfl, mask_cons rfl]
    split
    · rfl
    · rw [obligation_mask ob]
  | .suffices q ob false, r => by
    simp only [Print.move, move, obligation_restatesByDefinition]
    split
    · exact mask_noAssign (by simp [Tok.isAssign]) r
    · simp only [List.cons_append, List.nil_append]
      rw [mask_cons rfl, mask_cons rfl, obligation_mask ob]
  | .witness ts ob?, r => by
    simp only [Print.move, move, List.cons_append, List.append_assoc]
    rw [mask_cons rfl, mask_noAssign (noAssign_andList formula_noAssign ts),
      optObligation_mask ob?]
  | .define x τ? t ob?, r => by
    simp only [Print.move, move, List.cons_append, List.append_assoc, List.nil_append]
    rw [mask_cons rfl, mask_cons rfl,
      mask_noAssign (noAssign_opt (fun τ => by simp [Tok.isAssign]) τ?), mask_cons rfl,
      mask_cons rfl, optObligation_mask ob?]
  | .defineBy x τ spec ob, r => by
    simp only [Print.move, move, obligation_isNothing, List.append_assoc]
    rw [mask_noAssign (by simp [Tok.isAssign] :
      NoAssign [.phrase .define, .name x, .punct .colon, .formula τ, .phrase .by, .formula spec])]
    split
    · rfl
    · rw [obligation_mask ob]
  | .defineUnique x τ spec ob, r => by
    simp only [Print.move, move, List.append_assoc]
    rw [mask_noAssign (by simp [Tok.isAssign] : NoAssign
      [.phrase .define, .name x, .relation .mem, .formula τ, .phrase .suchThat, .formula spec]),
      obligation_mask ob]
  | .suppose p .plain, r => mask_noAssign (by simp [Print.move, Tok.isAssign]) r
  | .suppose p (.named h), r => mask_noAssign (by simp [Print.move, Tok.isAssign]) r
  | .suppose p (.case ob name?), r => by
    have noAssign : NoAssign (Print.called (name?.map Label.fact)) := by
      cases name? <;> simp [Print.called, Print.labelName, Tok.isAssign]
    simp only [Print.move, move, supposition, List.cons_append, List.nil_append, List.append_assoc]
    rw [mask_cons rfl, mask_cons rfl, mask_noAssign noAssign, obligation_mask ob]
  | .suppose p .byContradiction, r => mask_noAssign (by simp [Print.move, Tok.isAssign]) r
  | .suppose p (.withoutLoss ob), r => by
    simp only [Print.move, move, supposition, List.cons_append]
    rw [mask_cons rfl, mask_cons rfl, obligation_mask ob]
  | .suppose p (.direction first), r => by
    cases first <;> exact mask_noAssign (by simp [Print.move, Tok.isAssign]) r
  | .suppose p (.condition l), r => mask_noAssign (by
      simpa [Print.move, Tok.isAssign] using label_noAssign l) r
  | .substitute ps ob?, r => by
    simp only [Print.move, move, List.cons_append, List.append_assoc]
    rw [mask_cons rfl, mask_noAssign (noAssign_andList (fun (p : Term × Term) => by
      simp [substitution, Tok.isAssign]) ps), optObligation_mask ob?]
  | .split s, r => split_mask s r
  | .close e ob?, r => by
    simp only [Print.move, move, List.append_assoc]
    rw [closing_mask e, optObligation_mask ob?]
  | .similarly lead st ψ e?, r => by
    simp only [Print.move, move, List.append_assoc, List.cons_append]
    rw [mask_noAssign (replay_noAssign lead), mask_noAssign (stated_noAssign st), mask_cons rfl,
      optEnding_mask e?]
  | .ifDesired xs ob, r => by
    simp only [Print.move, move, List.cons_append, List.append_assoc]
    rw [mask_cons rfl, mask_noAssign (binders_noAssign xs), mask_cons rfl, obligation_mask ob]
  | .shown labels e?, r => mask_noAssign (by
      simpa [Print.move, Tok.isAssign] using ⟨noAssign_andList label_noAssign labels,
        noAssign_opt shownEnding_noAssign e?⟩) r
  | .block body, r => by
    simp only [Print.move, move, List.cons_append, List.append_assoc, List.nil_append]
    rw [mask_cons rfl, text_mask body, mask_cons rfl]
termination_by structural m _ => m

end

end Justifications

/-- **Printing commutes with erasing justifications**: the print of a text with its justifications
erased is its print with each formula after `:=` masked. -/
theorem Text.print_eraseJustifications (t : Text) :
    t.eraseJustifications.print = Justifications.mask false t.print := by
  have h := Justifications.text_mask t []
  simp only [List.append_nil, Justifications.mask] at h
  exact h.symm

/-! ## The round trip with justifications by position -/

/-- Each token of a source agrees with the printed token in its place, and there are as many, as
`Tok.AgreeAll` says, but for a formula after the source's `:=`, which agrees with any formula:
the round trip with justifications by position. `after` says whether the source's token before
was `:=`. -/
def Tok.AgreeAllUpToJustifications {φ ψ : Type} (R : φ → ψ → Prop) :
    Bool → List (Tok φ) → List (Tok ψ) → Prop
  | _, [], [] => True
  | after, a :: as, b :: bs =>
    a.erase = b.erase ∧
      (after = false → ∀ x y, a.formula? = some x → b.formula? = some y → R x y) ∧
      AgreeAllUpToJustifications R a.isAssign as bs
  | _, _, _ => False

/-- Agreement implies agreement up to justifications. -/
theorem Tok.AgreeAll.upToJustifications {φ ψ : Type} {R : φ → ψ → Prop} :
    ∀ {as : List (Tok φ)} {bs : List (Tok ψ)} (after : Bool), Tok.AgreeAll R as bs →
      Tok.AgreeAllUpToJustifications R after as bs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, _, ⟨⟨erased, formulas⟩, rest⟩ =>
    ⟨erased, fun _ => formulas, Tok.AgreeAll.upToJustifications _ rest⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => nomatch h

theorem Tok.isAssign_of_erase {φ ψ : Type} {a : Tok φ} {b : Tok ψ} (h : a.erase = b.erase) :
    a.isAssign = b.isAssign := by
  cases a <;> cases b <;> simp [Tok.erase] at h <;> (try subst h) <;> rfl

/-- Two printed tokens that erase alike are alike once masked. -/
theorem Justifications.maskToken_of_erase {a b : Token} (h : a.erase = b.erase) :
    maskToken a = maskToken b := by
  cases a <;> cases b <;> simp_all [Tok.erase, maskToken]

/-- Two printed tokens that agree with one source token, under a functional `R`, are the same. -/
theorem Tok.eq_of_erase_formulas {φ : Type} {R : φ → Term → Prop}
    (functional : ∀ x a b, R x a → R x b → a = b) {x : Tok φ} {a b : Token}
    (ea : x.erase = a.erase) (fa : ∀ f g, x.formula? = some f → a.formula? = some g → R f g)
    (eb : x.erase = b.erase) (fb : ∀ f g, x.formula? = some f → b.formula? = some g → R f g) :
    a = b :=
  Tok.Agrees.unique functional ⟨ea, fa⟩ ⟨eb, fb⟩

/-- Two prints that agree with one source up to justifications are alike once masked. -/
theorem Justifications.mask_eq_of_agree {φ : Type} (R : φ → Term → Prop)
    (functional : ∀ x a b, R x a → R x b → a = b) :
    ∀ (source : List (Tok φ)) (after : Bool) (p₁ p₂ : List Token),
      Tok.AgreeAllUpToJustifications R after source p₁ →
      Tok.AgreeAllUpToJustifications R after source p₂ → mask after p₁ = mask after p₂
  | [], _, [], [], _, _ => rfl
  | x :: source, after, a :: p₁, b :: p₂, ⟨ea, fa, h₁⟩, ⟨eb, fb, h₂⟩ => by
    have next₁ : a.isAssign = x.isAssign := (Tok.isAssign_of_erase ea).symm
    have next₂ : b.isAssign = x.isAssign := (Tok.isAssign_of_erase eb).symm
    simp only [mask, next₁, next₂, mask_eq_of_agree R functional source x.isAssign p₁ p₂ h₁ h₂,
      List.cons.injEq, and_true]
    cases after with
    | false => exact Tok.eq_of_erase_formulas functional ea (fa rfl) eb (fb rfl)
    | true => exact maskToken_of_erase (ea.symm.trans eb)
  | [], _, [], _ :: _, _, h | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _
  | _ :: _, _, _ :: _, [], _, h => nomatch h

/-- **P1: the source determines the core text up to its justifications.** If each token of a
source agrees with the printed core text's, every formula but one after `:=` under an elaboration
`R` that gives at most one term for a text, and each formula after `:=` a wildcard, the source
determines the core text but for its justifications. So the round trip, which compares a
justification by its position only, reads one core text from the source up to what no reader
reads: a justification is read only as the leaf the skeleton has at its obligation
(`Discharges.term`), which the checker requires it to be. -/
theorem Text.print_determined_upToJustifications {φ : Type} (R : φ → Term → Prop)
    (functional : ∀ x a b, R x a → R x b → a = b) (source : List (Tok φ)) {t₁ t₂ : Text}
    (h₁ : Tok.AgreeAllUpToJustifications R false source t₁.print)
    (h₂ : Tok.AgreeAllUpToJustifications R false source t₂.print) :
    t₁.eraseJustifications = t₂.eraseJustifications := by
  apply Text.print_injective
  rw [Text.print_eraseJustifications, Text.print_eraseJustifications]
  exact Justifications.mask_eq_of_agree R functional source false _ _ h₁ h₂

end ArtaSemantics
