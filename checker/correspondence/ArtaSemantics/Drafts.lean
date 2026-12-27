import ArtaSemantics.Completeness

/-!
# Texts without drafts

A text in which no discharge is a draft (`Text.drafted`, read syntactically, every sentence and
every block) that corresponds to its proof corresponds and is complete by one reading
(`CorrAt.corrComplete`), so that the checker refusing drafts accepts it
(`checkDerivation_accepts_undrafted`): `arta check`, asked for completeness, never fails a
text that corresponds and has no draft.
-/

namespace ArtaSemantics

mutual

/-- Whether a discharge is a draft, or a block with one. -/
def Discharge.drafted : Discharge → Bool
  | .term _ => false
  | .block body => Text.drafted body
  | .draft => true
  | .implied => false
  | .inspection => false
  | .citedContradiction _ => false

/-- Whether an obligation's discharge has a draft. -/
def Obligation.drafted : Obligation → Bool
  | .mk _ d => d.drafted

/-- Whether an obligation, if any, has a draft. -/
def Obligation.drafted? : Option Obligation → Bool
  | some ob => ob.drafted
  | none => false

/-- Whether an ending has a draft. -/
def Ending.drafted : Ending → Bool
  | .desired => false
  | .contradiction _ ob => ob.drafted
  | .completing _ => false

/-- Whether an ending, if any, has a draft. -/
def Ending.drafted? : Option Ending → Bool
  | some e => e.drafted
  | none => false

/-- Whether a link has a draft. -/
def Link.drafted : Link → Bool
  | .mk _ _ _ ob => ob.drafted

/-- Whether some link has a draft. -/
def Link.draftedAny : List Link → Bool
  | [] => false
  | l :: ls => l.drafted || Link.draftedAny ls

/-- Whether a claim has a draft. -/
def Chain.drafted : Chain → Bool
  | .mk _ links ending? cs =>
    Link.draftedAny links || Ending.drafted? ending? || Consequence.draftedAny cs

/-- Whether a consequence has a draft. -/
def Consequence.drafted : Consequence → Bool
  | .mk _ chain => chain.drafted

/-- Whether some consequence has a draft. -/
def Consequence.draftedAny : List Consequence → Bool
  | [] => false
  | c :: cs => c.drafted || Consequence.draftedAny cs

/-- Whether a supposition has a draft. -/
def Supposition.drafted : Supposition → Bool
  | .case ob _ | .withoutLoss ob => ob.drafted
  | _ => false

/-- Whether a split has a draft. -/
def Split.drafted : Split → Bool
  | .listed _ ob => ob.drafted
  | .case _ _ _ _ body | .motiveCase _ body => Text.drafted body
  | _ => false

/-- Whether a move has a draft. -/
def Move.drafted : Move → Bool
  | .claim c => c.drafted
  | .bind _ ob? => Obligation.drafted? ob?
  | .bindEach _ _ _ ob => ob.drafted
  | .suffices _ ob _ => ob.drafted
  | .witness _ ob? => Obligation.drafted? ob?
  | .define _ _ _ ob? => Obligation.drafted? ob?
  | .defineBy _ _ _ ob => ob.drafted
  | .defineUnique _ _ _ ob => ob.drafted
  | .suppose _ mode => mode.drafted
  | .substitute _ ob? => Obligation.drafted? ob?
  | .split s => s.drafted
  | .close e ob? => e.drafted || Obligation.drafted? ob?
  | .similarly _ _ _ ending? => Ending.drafted? ending?
  | .ifDesired _ ob => ob.drafted
  | .shown .. => false
  | .block body => Text.drafted body

/-- Whether a sentence has a draft. -/
def Sentence.drafted : Sentence → Bool
  | .mk _ _ _ m cs => m.drafted || Consequence.draftedAny cs

/-- Whether a text has a draft: a discharge of some sentence or block that is a draft. -/
def Text.drafted : Text → Bool
  | [] => false
  | s :: ss => s.drafted || Text.drafted ss

end

/-- A split on a proposition by the excluded middle has no obligation, so no draft. -/
theorem Split.drafted_of_proposition {s : Split} {p : Term × Term} (on : s.proposition? = some p) :
    s.drafted = false := by
  cases s <;> first | rfl | simp [Split.proposition?] at on

/-- Interpreting a link's formulas preserves its written discharge and its draft status. -/
@[simp] theorem Link.drafted_instantiate (xs : Binders) (first : Nat) :
    ∀ link : Link, (link.instantiate xs first).drafted = link.drafted
  | .mk _ _ _ (.mk _ _) => rfl

/-- Interpreting a chain's formulas creates or removes no draft. -/
@[simp] theorem Link.draftedAny_instantiate (xs : Binders) (first : Nat) :
    ∀ links : List Link,
      Link.draftedAny (links.map (Link.instantiate xs first)) = Link.draftedAny links
  | [] => rfl
  | link :: links => by
    simp only [List.map_cons, Link.draftedAny, Link.drafted_instantiate,
      Link.draftedAny_instantiate xs first links]

mutual

theorem Discharge.drafted_rename (f : Nat → Nat) :
    ∀ d : Discharge, (d.rename f).drafted = d.drafted
  | .term _ => rfl
  | .block body => by
    simp only [Discharge.rename, Discharge.drafted, Text.drafted_rename f body]
  | .draft => rfl
  | .implied => rfl
  | .inspection => rfl
  | .citedContradiction _ => rfl

theorem Obligation.drafted_rename (f : Nat → Nat) :
    ∀ ob : Obligation, (ob.rename f).drafted = ob.drafted
  | .mk _ d => by simp only [Obligation.rename, Obligation.drafted, Discharge.drafted_rename f d]

theorem Obligation.drafted?_rename (f : Nat → Nat) :
    ∀ ob? : Option Obligation, Obligation.drafted? (Obligation.rename? f ob?) =
      Obligation.drafted? ob?
  | some ob => by
    simp only [Obligation.rename?, Obligation.drafted?, Obligation.drafted_rename f ob]
  | none => rfl

theorem Ending.drafted_rename (f : Nat → Nat) : ∀ e : Ending, (e.rename f).drafted = e.drafted
  | .desired => rfl
  | .contradiction _ ob => by
    simp only [Ending.rename, Ending.drafted, Obligation.drafted_rename f ob]
  | .completing _ => rfl

theorem Ending.drafted?_rename (f : Nat → Nat) :
    ∀ e? : Option Ending, Ending.drafted? (Ending.rename? f e?) = Ending.drafted? e?
  | some e => by simp only [Ending.rename?, Ending.drafted?, Ending.drafted_rename f e]
  | none => rfl

theorem Link.drafted_rename (f : Nat → Nat) : ∀ l : Link, (l.rename f).drafted = l.drafted
  | .mk _ _ _ ob => by simp only [Link.rename, Link.drafted, Obligation.drafted_rename f ob]

theorem Link.draftedAny_rename (f : Nat → Nat) :
    ∀ ls : List Link, Link.draftedAny (Link.renameAll f ls) = Link.draftedAny ls
  | [] => rfl
  | l :: ls => by
    simp only [Link.renameAll, Link.draftedAny, Link.drafted_rename f l,
      Link.draftedAny_rename f ls]

theorem Chain.drafted_rename (f : Nat → Nat) : ∀ c : Chain, (c.rename f).drafted = c.drafted
  | .mk _ links ending? cs => by
    simp only [Chain.rename, Chain.drafted, Link.draftedAny_rename f links,
      Ending.drafted?_rename f ending?, Consequence.draftedAny_rename f cs]

theorem Consequence.drafted_rename (f : Nat → Nat) :
    ∀ c : Consequence, (c.rename f).drafted = c.drafted
  | .mk _ chain => by
    simp only [Consequence.rename, Consequence.drafted, Chain.drafted_rename f chain]

theorem Consequence.draftedAny_rename (f : Nat → Nat) :
    ∀ cs : List Consequence,
      Consequence.draftedAny (Consequence.renameAll f cs) = Consequence.draftedAny cs
  | [] => rfl
  | c :: cs => by
    simp only [Consequence.renameAll, Consequence.draftedAny, Consequence.drafted_rename f c,
      Consequence.draftedAny_rename f cs]

theorem Supposition.undrafted_of_hypothesisName {m : Supposition} {n : Lean.Name}
    (h : m.hypothesisName? = some n) : m.drafted = false := by
  cases m <;> simp_all [Supposition.hypothesisName?, Supposition.drafted]

/-- A supposition of a condition has no draft: it is labeled, or written as its formula. -/
theorem Supposition.undrafted_of_conditionIndex {m : Supposition} {conditions : List Term}
    {supposed : Term} {k : Nat} (h : m.conditionIndex? conditions supposed = some k) :
    m.drafted = false := by
  cases m <;> simp_all [Supposition.conditionIndex?, Supposition.drafted]

theorem Supposition.drafted_rename (f : Nat → Nat) :
    ∀ m : Supposition, (m.rename f).drafted = m.drafted
  | .plain => rfl
  | .named _ => rfl
  | .case ob _ => by
    simp only [Supposition.rename, Supposition.drafted, Obligation.drafted_rename f ob]
  | .byContradiction => rfl
  | .withoutLoss ob => by
    simp only [Supposition.rename, Supposition.drafted, Obligation.drafted_rename f ob]
  | .direction _ => rfl
  | .condition _ => rfl

theorem Split.drafted_rename (f : Nat → Nat) : ∀ s : Split, (s.rename f).drafted = s.drafted
  | .induction .. => rfl
  | .cases .. => rfl
  | .listed _ ob => by
    simp only [Split.rename, Split.drafted, Obligation.drafted_rename f ob]
  | .excludedMiddle .. => rfl
  | .computed .. => rfl
  | .simultaneous .. => rfl
  | .statedMotive .. => rfl
  | .case _ _ _ _ body => by simp only [Split.rename, Split.drafted, Text.drafted_rename f body]
  | .motiveCase _ body => by simp only [Split.rename, Split.drafted, Text.drafted_rename f body]

theorem Move.drafted_rename (f : Nat → Nat) : ∀ m : Move, (m.rename f).drafted = m.drafted
  | .claim c => by simp only [Move.rename, Move.drafted, Chain.drafted_rename f c]
  | .bind _ ob? => by simp only [Move.rename, Move.drafted, Obligation.drafted?_rename f ob?]
  | .bindEach _ _ _ ob => by simp only [Move.rename, Move.drafted, Obligation.drafted_rename f ob]
  | .suffices _ ob _ => by simp only [Move.rename, Move.drafted, Obligation.drafted_rename f ob]
  | .witness _ ob? => by
    simp only [Move.rename, Move.drafted, Obligation.drafted?_rename f ob?]
  | .define _ _ _ ob? => by
    simp only [Move.rename, Move.drafted, Obligation.drafted?_rename f ob?]
  | .defineBy _ _ _ ob => by
    simp only [Move.rename, Move.drafted, Obligation.drafted_rename f ob]
  | .defineUnique _ _ _ ob => by
    simp only [Move.rename, Move.drafted, Obligation.drafted_rename f ob]
  | .suppose _ mode => by
    simp only [Move.rename, Move.drafted, Supposition.drafted_rename f mode]
  | .substitute _ ob? => by
    simp only [Move.rename, Move.drafted, Obligation.drafted?_rename f ob?]
  | .split s => by simp only [Move.rename, Move.drafted, Split.drafted_rename f s]
  | .close e ob? => by
    simp only [Move.rename, Move.drafted, Ending.drafted_rename f e,
      Obligation.drafted?_rename f ob?]
  | .similarly _ _ _ ending? => by
    simp only [Move.rename, Move.drafted, Ending.drafted?_rename f ending?]
  | .ifDesired _ ob => by
    simp only [Move.rename, Move.drafted, Obligation.drafted_rename f ob]
  | .shown .. => rfl
  | .block body => by simp only [Move.rename, Move.drafted, Text.drafted_rename f body]

theorem Sentence.drafted_rename (f : Nat → Nat) :
    ∀ s : Sentence, (s.rename f).drafted = s.drafted
  | .mk _ _ _ m cs => by
    simp only [Sentence.rename, Sentence.drafted, Move.drafted_rename f m,
      Consequence.draftedAny_rename f cs]

/-- Renaming a text's variables leaves its drafts where they were. -/
theorem Text.drafted_rename (f : Nat → Nat) :
    ∀ t : Text, Text.drafted (Text.rename f t) = Text.drafted t
  | [] => rfl
  | s :: ss => by
    simp only [Text.rename, Text.drafted, Sentence.drafted_rename f s, Text.drafted_rename f ss]

end

mutual

theorem Discharge.drafted_erase :
    ∀ d : Discharge, (Justifications.discharge d).drafted = d.drafted
  | .term _ => rfl
  | .block body => by
    simp only [Justifications.discharge, Discharge.drafted, Text.drafted_erase body]
  | .draft => rfl
  | .implied => rfl
  | .inspection => rfl
  | .citedContradiction _ => rfl

theorem Obligation.drafted_erase :
    ∀ ob : Obligation, (Justifications.obligation ob).drafted = ob.drafted
  | .mk _ d => by simp only [Justifications.obligation, Obligation.drafted, Discharge.drafted_erase d]

theorem Obligation.drafted?_erase :
    ∀ ob? : Option Obligation, Obligation.drafted? (Justifications.optObligation ob?) =
      Obligation.drafted? ob?
  | some ob => by
    simp only [Justifications.optObligation, Obligation.drafted?, Obligation.drafted_erase ob]
  | none => rfl

theorem Ending.drafted_erase : ∀ e : Ending, (Justifications.ending e).drafted = e.drafted
  | .desired => rfl
  | .contradiction _ ob => by
    simp only [Justifications.ending, Ending.drafted, Obligation.drafted_erase ob]
  | .completing _ => rfl

theorem Ending.drafted?_erase :
    ∀ e? : Option Ending, Ending.drafted? (Justifications.optEnding e?) = Ending.drafted? e?
  | some e => by simp only [Justifications.optEnding, Ending.drafted?, Ending.drafted_erase e]
  | none => rfl

theorem Link.drafted_erase : ∀ l : Link, (Justifications.link l).drafted = l.drafted
  | .mk _ _ _ ob => by simp only [Justifications.link, Link.drafted, Obligation.drafted_erase ob]

theorem Link.draftedAny_erase :
    ∀ ls : List Link, Link.draftedAny (Justifications.links ls) = Link.draftedAny ls
  | [] => rfl
  | l :: ls => by
    simp only [Justifications.links, Link.draftedAny, Link.drafted_erase l,
      Link.draftedAny_erase ls]

theorem Chain.drafted_erase : ∀ c : Chain, (Justifications.chain c).drafted = c.drafted
  | .mk _ links ending? cs => by
    simp only [Justifications.chain, Chain.drafted, Link.draftedAny_erase links,
      Ending.drafted?_erase ending?, Consequence.draftedAny_erase cs]

theorem Consequence.drafted_erase :
    ∀ c : Consequence, (Justifications.consequence c).drafted = c.drafted
  | .mk _ chain => by
    simp only [Justifications.consequence, Consequence.drafted, Chain.drafted_erase chain]

theorem Consequence.draftedAny_erase :
    ∀ cs : List Consequence,
      Consequence.draftedAny (Justifications.consequences cs) = Consequence.draftedAny cs
  | [] => rfl
  | c :: cs => by
    simp only [Justifications.consequences, Consequence.draftedAny, Consequence.drafted_erase c,
      Consequence.draftedAny_erase cs]


theorem Supposition.drafted_erase :
    ∀ m : Supposition, (Justifications.supposition m).drafted = m.drafted
  | .plain => rfl
  | .named _ => rfl
  | .case ob _ => by
    simp only [Justifications.supposition, Supposition.drafted, Obligation.drafted_erase ob]
  | .byContradiction => rfl
  | .withoutLoss ob => by
    simp only [Justifications.supposition, Supposition.drafted, Obligation.drafted_erase ob]
  | .direction _ => rfl
  | .condition _ => rfl

theorem Split.drafted_erase : ∀ s : Split, (Justifications.split s).drafted = s.drafted
  | .induction .. => rfl
  | .cases .. => rfl
  | .listed _ ob => by
    simp only [Justifications.split, Split.drafted, Obligation.drafted_erase ob]
  | .excludedMiddle .. => rfl
  | .computed .. => rfl
  | .simultaneous .. => rfl
  | .statedMotive .. => rfl
  | .case _ _ _ _ body => by simp only [Justifications.split, Split.drafted, Text.drafted_erase body]
  | .motiveCase _ body => by
    simp only [Justifications.split, Split.drafted, Text.drafted_erase body]

theorem Move.drafted_erase : ∀ m : Move, (Justifications.move m).drafted = m.drafted
  | .claim c => by simp only [Justifications.move, Move.drafted, Chain.drafted_erase c]
  | .bind _ ob? => by simp only [Justifications.move, Move.drafted, Obligation.drafted?_erase ob?]
  | .bindEach _ _ _ ob => by simp only [Justifications.move, Move.drafted, Obligation.drafted_erase ob]
  | .suffices _ ob _ => by simp only [Justifications.move, Move.drafted, Obligation.drafted_erase ob]
  | .witness _ ob? => by
    simp only [Justifications.move, Move.drafted, Obligation.drafted?_erase ob?]
  | .define _ _ _ ob? => by
    simp only [Justifications.move, Move.drafted, Obligation.drafted?_erase ob?]
  | .defineBy _ _ _ ob => by
    simp only [Justifications.move, Move.drafted, Obligation.drafted_erase ob]
  | .defineUnique _ _ _ ob => by
    simp only [Justifications.move, Move.drafted, Obligation.drafted_erase ob]
  | .suppose _ mode => by
    simp only [Justifications.move, Move.drafted, Supposition.drafted_erase mode]
  | .substitute _ ob? => by
    simp only [Justifications.move, Move.drafted, Obligation.drafted?_erase ob?]
  | .split s => by simp only [Justifications.move, Move.drafted, Split.drafted_erase s]
  | .close e ob? => by
    simp only [Justifications.move, Move.drafted, Ending.drafted_erase e,
      Obligation.drafted?_erase ob?]
  | .similarly _ _ _ ending? => by
    simp only [Justifications.move, Move.drafted, Ending.drafted?_erase ending?]
  | .ifDesired _ ob => by
    simp only [Justifications.move, Move.drafted, Obligation.drafted_erase ob]
  | .shown .. => rfl
  | .block body => by simp only [Justifications.move, Move.drafted, Text.drafted_erase body]

theorem Sentence.drafted_erase :
    ∀ s : Sentence, (Justifications.sentence s).drafted = s.drafted
  | .mk _ _ _ m cs => by
    simp only [Justifications.sentence, Sentence.drafted, Move.drafted_erase m,
      Consequence.draftedAny_erase cs]

/-- Erasing justification terms leaves every draft where it was. -/
theorem Text.drafted_erase :
    ∀ t : Text, Text.drafted (Justifications.text t) = Text.drafted t
  | [] => rfl
  | s :: ss => by
    simp only [Justifications.text, Text.drafted, Sentence.drafted_erase s, Text.drafted_erase ss]

end

/-- Equal non-justification text has exactly the same drafts. -/
theorem Text.drafted_of_erase_eq {a b : Text}
    (same : a.eraseJustifications = b.eraseJustifications) : a.drafted = b.drafted := by
  rw [← Text.drafted_erase a, ← Text.drafted_erase b]
  exact congrArg Text.drafted same

/-! ## Where a step's reads come from -/

/-- Whether a block's sentences have a draft. -/
def Block.drafted (b : Block) : Bool := b.text.drafted

/-- Whether a block a replay may name has a draft. -/
def Replayable.drafted (R : Replayable) : Bool :=
  R.previous?.any Block.drafted || R.labeled.any Block.drafted

/-- Whether a continuation's text, or a block it hands on, has a draft. -/
def Continuation.drafted (c : Continuation) : Bool :=
  c.text.drafted || c.previous?.any Block.drafted || c.labeled.any Block.drafted

/-- Administrative induction provenance preserves all draft indicators. -/
theorem inheritCaseInduction_undrafted (Γ : Context) (routes : List ReboundRoute)
    (index : Nat) (branches : List Branch) (conts : List Continuation) :
    (∀ c ∈ inheritCaseInduction Γ routes index branches conts, c.drafted = false) ↔
      ∀ c ∈ conts, c.drafted = false :=
  inheritCaseInduction_all Γ routes (fun c => c.drafted = false)
    (fun _ _ => Iff.rfl) index branches conts

/-- Administrative induction provenance leaves each case's text unchanged. -/
theorem inheritCaseInduction_text_undrafted (Γ : Context) (routes : List ReboundRoute)
    (index : Nat) (branches : List Branch) (conts : List Continuation) :
    (∀ c ∈ inheritCaseInduction Γ routes index branches conts, c.text.drafted = false) ↔
      ∀ c ∈ conts, c.text.drafted = false :=
  inheritCaseInduction_all Γ routes (fun c => c.text.drafted = false)
    (fun _ _ => Iff.rfl) index branches conts

/-- Changing only a case body's justification leaves preserves its draft status. -/
theorem CaseContinuations.undrafted {view : Context → Context → Prop} :
    ∀ {originals actuals : List Continuation}, CaseContinuations view originals actuals →
      (∀ c ∈ originals, c.drafted = false) → ∀ c ∈ actuals, c.drafted = false
  | _, _, .nil, _, _, mem => by cases mem
  | _, _, .cons (original := original) samePlace same viewed rest, undrafted, c, mem => by
    rcases List.mem_cons.1 mem with rfl | later
    · have first := undrafted original (List.mem_cons_self ..)
      have body := Text.drafted_of_erase_eq same
      simpa only [Continuation.drafted, ← body] using first
    · exact rest.undrafted (fun c mem => undrafted c (List.mem_cons_of_mem _ mem)) c later

/-- Undrafted actual case bodies cover the original source bodies after justification erasure. -/
theorem CaseContinuations.covered {view : Context → Context → Prop} :
    ∀ {originals actuals : List Continuation}, CaseContinuations view originals actuals →
      (∀ c ∈ actuals, c.text.drafted = false) → ∀ c ∈ originals, c.text.drafted = false
  | _, _, .nil, _, _, mem => by cases mem
  | _, _, .cons (original := original) samePlace same viewed rest, covered, c, mem => by
    rcases List.mem_cons.1 mem with rfl | later
    · exact (Text.drafted_of_erase_eq same).trans (covered _ (List.mem_cons_self ..))
    · exact rest.covered (fun c mem => covered c (List.mem_cons_of_mem _ mem)) c later

/-- Exact variable transport and branch-local proof terms preserve every draft marker. -/
theorem CaseTextView.drafted {original actual : Continuation} (view : CaseTextView original actual) :
    original.text.drafted = actual.text.drafted ∧ original.drafted = actual.drafted := by
  obtain ⟨mapping, same, renamed, _⟩ := view
  have text : original.text.drafted = actual.text.drafted :=
    (Text.drafted_rename (VariableRenaming.apply mapping) original.text).symm.trans
      (Text.drafted_of_erase_eq renamed)
  refine ⟨text, ?_⟩
  rw [same]
  simp only [Continuation.drafted, ← text]

theorem CaseTextViews.undrafted :
    ∀ {originals actuals : List Continuation}, CaseTextViews originals actuals →
      (∀ c ∈ originals, c.drafted = false) → ∀ c ∈ actuals, c.drafted = false
  | _, _, .nil, _, _, mem => by cases mem
  | _, _, .cons view rest, undrafted, c, mem => by
    rcases List.mem_cons.1 mem with rfl | later
    · exact view.drafted.2.symm.trans (undrafted _ (List.mem_cons_self ..))
    · exact rest.undrafted (fun c mem => undrafted c (List.mem_cons_of_mem _ mem)) c later

theorem CaseTextViews.covered :
    ∀ {originals actuals : List Continuation}, CaseTextViews originals actuals →
      (∀ c ∈ actuals, c.text.drafted = false) → ∀ c ∈ originals, c.text.drafted = false
  | _, _, .nil, _, _, mem => by cases mem
  | _, _, .cons view rest, covered, c, mem => by
    rcases List.mem_cons.1 mem with rfl | later
    · exact view.drafted.1.trans (covered _ (List.mem_cons_self ..))
    · exact rest.covered (fun c mem => covered c (List.mem_cons_of_mem _ mem)) c later

/-- That a step reads no draft of the text: no obligation's discharge is one, nor has one, and no
continuation's text or block has one. -/
def Step.Undrafted (s : Step) : Prop :=
  (∀ o ∈ s.obligations, ∀ d, o.discharge? = some d → d.drafted = false) ∧
    ∀ c ∈ s.continuations, c.drafted = false

theorem Step.Undrafted.append {s t : Step} (hs : s.Undrafted) (ht : t.Undrafted) :
    (s.append t).Undrafted :=
  ⟨fun o mem => (List.mem_append.1 mem).elim (hs.1 o) (ht.1 o),
    fun c mem => (List.mem_append.1 mem).elim (hs.2 c) (ht.2 c)⟩

theorem Replayable.drafted_into {R : Replayable} {s : Step} {c : Continuation}
    (hR : R.drafted = false) (hc : c.drafted = false) : (R.into s c).drafted = false := by
  simp only [Replayable.drafted, Continuation.drafted, Replayable.into, Bool.or_eq_false_iff,
    List.any_append] at *
  exact ⟨hc.1.2, hc.2, hR.2⟩

@[simp] theorem Text.drafted_nil : Text.drafted [] = false := rfl

@[simp] theorem Text.drafted_cons (s : Sentence) (t : Text) :
    Text.drafted (s :: t) = (s.drafted || t.drafted) := rfl

@[simp] theorem Text.drafted_append : ∀ (a b : Text), Text.drafted (a ++ b) =
    (a.drafted || b.drafted)
  | [], _ => by simp
  | s :: a, b => by simp [Text.drafted_append a b, Bool.or_assoc]

theorem Text.drafted_take {t : Text} (h : t.drafted = false) (n : Nat) :
    Text.drafted (t.take n) = false := by
  rw [← List.take_append_drop n t, Text.drafted_append, Bool.or_eq_false_iff] at h
  exact h.1

theorem Text.drafted_drop {t : Text} (h : t.drafted = false) (n : Nat) :
    Text.drafted (t.drop n) = false := by
  rw [← List.take_append_drop n t, Text.drafted_append, Bool.or_eq_false_iff] at h
  exact h.2

theorem Text.drafted_of_mem : ∀ {t : Text} {s : Sentence}, t.drafted = false → s ∈ t →
    s.drafted = false
  | _ :: _, _, h, .head _ => by simp at h; exact h.1
  | _ :: _, _, h, .tail _ mem => by simp at h; exact Text.drafted_of_mem h.2 mem

theorem Text.drafted_of_getElem? {t : Text} {i : Nat} {s : Sentence} (h : t.drafted = false)
    (found : t[i]? = some s) : s.drafted = false :=
  Text.drafted_of_mem h (List.mem_of_getElem? found)

theorem Step.Undrafted.empty : ({} : Step).Undrafted :=
  ⟨(fun _ mem => nomatch mem), (fun _ mem => nomatch mem)⟩

/-- A sentence's drafts are its move's and its consequences', whatever frames and lead word it
has. -/
theorem Sentence.drafted_mk (frames : List Frame) (lead? : Option String) (reasons : List Reason)
    (m : Move) (cs : List Consequence) :
    (Sentence.mk frames lead? reasons m cs).drafted = (m.drafted || Consequence.draftedAny cs) :=
  rfl

theorem linkStep_undrafted {Γ : Context} {extra : List Reason} {slot : Nat} {link : Link}
    {recorded : Term} {proof : Skeleton} {s : Step}
    (found : linkStep Γ extra slot link recorded proof = some s)
    (h : link.drafted = false) : s.Undrafted := by
  unfold linkStep at found
  split at found
  · cases found
    refine ⟨fun o mem d hd => ?_, (fun _ mem => nomatch mem)⟩
    simp only [List.mem_singleton] at mem
    subst mem
    cases hd
    exact h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 found
    refine ⟨fun o mem d hd => ?_, (fun _ mem => nomatch mem)⟩
    simp only [List.mem_singleton] at mem
    subst mem
    cases hd
    exact h
  · cases found

theorem linksStep_undrafted {Γ : Context} :
    ∀ {slot : Nat} {links : List Link} {leaves : List (Term × Skeleton)} {s : Step},
      linksStep Γ slot links leaves = some s → Link.draftedAny links = false → s.Undrafted
  | _, [], [], _, found, _ => by cases found; exact Step.Undrafted.empty
  | _, link :: links, (recorded, proof) :: leaves, s, found, h => by
    simp only [Link.draftedAny, Bool.or_eq_false_iff] at h
    unfold linksStep at found
    split at found
    · rename_i first rest firstFound restFound
      cases found
      exact (linkStep_undrafted firstFound h.1).append (linksStep_undrafted restFound h.2)
    · cases found
  | _, [], _ :: _, _, found, _ => by cases found
  | _, _ :: _, [], _, found, _ => by cases found

theorem CasesAssign.undrafted {J : Judgments} {mode : PremiseMode}
    {view : Context → Context → Prop} {Γ : Context} {items : Text} (hi : items.drafted = false) :
    ∀ {used : CaseUses} {branches : List Branch} {conts : List Continuation} {views : List (Context × Context)},
      CasesAssign J mode view Γ items used branches conts views → ∀ c ∈ conts, c.drafted = false
  | _, _, _, _, .nil _ => (fun _ mem => nomatch mem)
  | _, _, _, _, .given found _ _ _ _ rest => fun c mem => by
    cases List.mem_cons.1 mem with
    | inl same =>
      subst same
      have := Text.drafted_of_getElem? hi found
      simp only [caseSentence, moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted,
        Consequence.draftedAny, Bool.or_false] at this
      simp [Continuation.drafted, this]
    | inr later => exact CasesAssign.undrafted hi rest c later
  | _, _, _, _, .each found _ _ rest => fun c mem => by
    cases List.mem_cons.1 mem with
    | inl same =>
      subst same
      have := Text.drafted_of_getElem? hi found
      simpa [Continuation.drafted, Sentence.drafted_mk] using this
    | inr later => exact CasesAssign.undrafted hi rest c later
  | _, _, _, _, .named found _ _ _ _ rest => fun c mem => by
    cases List.mem_cons.1 mem with
    | inl same =>
      subst same
      have := Text.drafted_of_getElem? hi found
      simpa [Continuation.drafted, Sentence.drafted_mk] using this
    | inr later => exact CasesAssign.undrafted hi rest c later
  | _, _, _, _, .omitted _ _ _ rest => CasesAssign.undrafted hi rest
  | _, _, _, _, .givenBody found _ _ _ same _ rest => fun c mem => by
    cases List.mem_cons.1 mem with
    | inl identical =>
      subst identical
      have := Text.drafted_of_getElem? hi found
      simp only [caseSentence, moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted,
        Consequence.draftedAny, Bool.or_false] at this
      simp [Continuation.drafted, Text.drafted_of_erase_eq same, this]
    | inr later => exact CasesAssign.undrafted hi rest c later
  | _, _, _, _, .eachBody found _ same _ rest => fun c mem => by
    cases List.mem_cons.1 mem with
    | inl identical =>
      subst identical
      have := Text.drafted_of_getElem? hi found
      simpa [Continuation.drafted, Text.drafted_of_erase_eq same, Sentence.drafted_mk] using this
    | inr later => exact CasesAssign.undrafted hi rest c later

  | _, _, _, _, .namedBody found _ _ _ same _ rest => fun c mem => by
    cases List.mem_cons.1 mem with
    | inl identical =>
      subst identical
      have := Text.drafted_of_getElem? hi found
      simpa [Continuation.drafted, Text.drafted_of_erase_eq same, Sentence.drafted_mk] using this
    | inr later => exact CasesAssign.undrafted hi rest c later

theorem PartsAssign.undrafted :
    ∀ {previous? : Option Block} {labeled : List Block} {Γ : Context} {G : Term} {c : Char}
      {s : Sentence} {more : Text} {proof : Skeleton} {conts : List Continuation},
      PartsAssign previous? labeled Γ G c s more proof conts → s.drafted = false →
      more.drafted = false → previous?.any Block.drafted = false →
      labeled.any Block.drafted = false → ∀ c ∈ conts, c.drafted = false
  | _, _, _, _, _, _, _, _, _,
      .split (frames := frames) (lead := lead) (reasons := reasons) (m := m)
      (cs := cs) (partText := partText) (rest := rest) _ more assign, hs, hm, hp, hl => by
    subst more
    simp only [Text.drafted_append, Text.drafted_cons, Bool.or_eq_false_iff] at hm
    have part : Text.drafted (.mk frames lead reasons m cs :: partText) = false := by
      simp only [Text.drafted_cons, Bool.or_eq_false_iff]
      exact ⟨by simpa [Sentence.drafted_mk] using hs, hm.1⟩
    intro c' mem
    cases List.mem_cons.1 mem with
    | inl same =>
      subst same
      simp only [Continuation.drafted, Bool.or_eq_false_iff]
      exact ⟨⟨part, hp⟩, hl⟩
    | inr later =>
      exact PartsAssign.undrafted assign hm.2.1 hm.2.2 (by simpa [Block.drafted] using part)
        (by simpa [Block.drafted, part] using hl) c' later
  | _, _, _, _, _, _, _, _, _, .last _, hs, hm, hp, hl => fun c' mem => by
    simp only [List.mem_singleton] at mem
    subst mem
    simp only [Continuation.drafted, Text.drafted_cons, Bool.or_eq_false_iff]
    exact ⟨⟨⟨by simpa [Sentence.drafted_mk] using hs, hm⟩, hp⟩, hl⟩

theorem disjunctCase_undrafted {Γ : Context} {names : List Lean.Name} {binds : List Bind}
    {goal : Term} {text : Text} {proof : Skeleton} {place : Place} {previous? : Option Block}
    (ht : text.drafted = false) (hp : previous?.any Block.drafted = false) :
    (disjunctCase Γ names binds goal text proof place previous?).Undrafted := by
  refine ⟨(fun _ mem => nomatch mem), fun c mem => ?_⟩
  simp only [disjunctCase, List.mem_singleton] at mem
  subst mem
  simp [Continuation.drafted, ht, hp]

theorem NamedCases.undrafted {J : Judgments} {Γ : Context} {disjuncts : List Term}
    {branches : List Branch} {given : List Nat} {sentence : Sentence} {place : Place}
    {previous? : Option Block} (hs : sentence.drafted = false)
    (hp : previous?.any Block.drafted = false) :
    ∀ {taken : List Nat} {patterns : List Term} {taken' : List Nat} {s : Step},
      NamedCases J Γ disjuncts branches given sentence place previous? taken patterns taken' s →
      s.Undrafted
  | _, _, _, _, .nil => Step.Undrafted.empty
  | _, _, _, _, .cons _ _ _ _ _ _ rest =>
    (disjunctCase_undrafted (by simp [hs]) hp).append (NamedCases.undrafted hs hp rest)

theorem EachCase.undrafted {Γ : Context} {branches : List Branch} {sentence : Sentence}
    {place : Place} {previous? : Option Block} (hs : sentence.drafted = false)
    (hp : previous?.any Block.drafted = false) :
    ∀ {ks : List Nat} {s : Step}, EachCase Γ branches sentence place previous? ks s →
      s.Undrafted
  | _, _, .nil => Step.Undrafted.empty
  | _, _, .cons _ _ rest =>
    (disjunctCase_undrafted (by simp [hs]) hp).append (EachCase.undrafted hs hp rest)

theorem DisjunctItems.undrafted {J : Judgments} {Γ : Context} {disjuncts : List Term}
    {branches : List Branch} {given : List Nat} :
    ∀ {taken : List Nat} {first : Bool} {previous? : Option Block} {items : Text} {s : Step},
      DisjunctItems J Γ disjuncts branches given taken first previous? items s →
      items.drafted = false → previous?.any Block.drafted = false → s.Undrafted
  | _, _, _, _, _, .nil _, _, _ => Step.Undrafted.empty
  | _, _, _, _, _, .case (body := body) _ _ _ _ _ _ rest, hi, hp => by
    simp only [Text.drafted_cons, moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted,
      Consequence.draftedAny, Bool.or_false, Bool.or_eq_false_iff] at hi
    exact ((Step.Undrafted.append ⟨fun _ mem => by simp at mem, fun _ mem => by simp at mem⟩
      (disjunctCase_undrafted hi.1 hp)).append
      (DisjunctItems.undrafted rest hi.2 (by simp [Block.drafted, hi.1])))
  | _, _, _, _, _, .named _ cases rest, hi, hp => by
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at hi
    exact (NamedCases.undrafted (by simpa [Sentence.drafted_mk] using hi.1) hp cases).append
      (DisjunctItems.undrafted rest hi.2 rfl)
  | _, _, _, _, _, .each _ _ cases rest, hi, hp => by
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at hi
    exact (EachCase.undrafted (by simpa [Sentence.drafted_mk] using hi.1) hp cases).append
      (DisjunctItems.undrafted rest hi.2 rfl)

theorem Replayable.named?_undrafted {R : Replayable} {lead : Replay} {b : Block}
    (hR : R.drafted = false) (found : R.named? lead = some b) : b.drafted = false := by
  simp only [Replayable.drafted, Bool.or_eq_false_iff, List.any_eq_false] at hR
  cases lead with
  | similarly | symmetry =>
    simp only [Replayable.named?] at found
    simpa [found] using hR.1
  | asIn l _ | argumentFor l _ =>
    simp only [Replayable.named?] at found
    simpa using hR.2 b (List.mem_of_find?_eq_some found)

theorem replayStep?_undrafted {R : Replayable} {Γ : Context} {lead : Replay}
    {stated : List (Term × Lean.Name)} {lets : List (Lean.Name × Term × Term)} {target : Term}
    {replay : Skeleton} {s : Step} {body? : Option Text}
    (found : replayStep? R Γ lead stated lets target replay body? = some s)
    (hR : R.drafted = false) : s.Undrafted := by
  unfold replayStep? at found
  split at found
  · rename_i b pairs named _
    split at found
    · dsimp only at found
      split at found
      · rename_i same
        cases found
        refine ⟨(fun _ mem => nomatch mem), fun c mem => ?_⟩
        simp only [List.mem_singleton] at mem
        subst mem
        have original := Replayable.named?_undrafted hR named
        simp only [Block.drafted] at original
        have actual := Text.drafted_of_erase_eq same
        simp [Continuation.drafted, actual, Text.drafted_rename, original]
      · cases found
    · cases found
  · cases found

theorem Sentence.splitConsequence_undrafted {s first next : Sentence}
    (split : s.splitConsequence = some (first, next)) (hs : s.drafted = false) :
    first.drafted = false ∧ next.drafted = false := by
  rcases s with ⟨frames, lead, reasons, m, cs⟩
  rcases cs with _ | ⟨⟨cReasons, chain⟩, cs⟩
  · cases split
  · simp only [Sentence.splitConsequence, Option.some.injEq, Prod.mk.injEq] at split
    obtain ⟨rfl, rfl⟩ := split
    simp only [Sentence.drafted_mk, Consequence.draftedAny, Consequence.drafted,
      Bool.or_eq_false_iff, Bool.or_false, Move.drafted] at hs ⊢
    exact ⟨hs.1, hs.2⟩

theorem introduceRest_undrafted {xs : Binders} {v : Term} {more : List Lean.Name} {text : Text}
    (h : text.drafted = false) : (introduceRest xs v more text).drafted = false := by
  unfold introduceRest
  split
  · split
    · simp [moveSentence, Sentence.drafted_mk, Move.drafted, Supposition.drafted,
        Consequence.draftedAny, h]
    · exact h
  · simp [moveSentence, Sentence.drafted_mk, Move.drafted, Obligation.drafted?,
      Consequence.draftedAny, h]

theorem withoutUniquenessAim_undrafted {text : Text} (h : text.drafted = false) :
    text.withoutUniquenessAim.drafted = false := by
  unfold Text.withoutUniquenessAim
  split
  · simpa [Sentence.drafted_mk] using h
  · exact h

/-- A step with no obligation, whose continuations are those given. -/
theorem Step.Undrafted.of_continuations {s : Step} (none : s.obligations = [])
    (each : ∀ c ∈ s.continuations, c.drafted = false) : s.Undrafted :=
  ⟨(fun o mem => by rw [none] at mem; cases mem), each⟩

theorem Option.any_toList {α : Type} {o : Option α} {f : α → Bool} :
    o.toList.any f = o.any f := by
  cases o <;> simp

/-- The block a claim's link opens, of a link with no draft, has none. -/
theorem Link.block?_undrafted {Γ : Context} {label? : Option Lean.Name} {link : Link}
    (h : link.drafted = false) : (link.block? Γ label?).any Block.drafted = false := by
  unfold Link.block?
  split
  · simpa [Block.drafted, Link.drafted, Obligation.drafted, Discharge.drafted] using h
  · rfl

/-- Each bound's obligation is discharged by the sentence's one discharge. -/
theorem boundObligations_discharge {Γ : Context} {bounds : List (Term × Skeleton)}
    {ob? : Option Obligation} {o : Obligated} {d : Discharge}
    (mem : o ∈ boundObligations Γ bounds ob?) (hd : o.discharge? = some d) :
    d.drafted = Obligation.drafted? ob? := by
  rcases ob? with _ | ⟨rs, d'⟩
  · simp [boundObligations] at mem
  · simp only [boundObligations, List.mem_map] at mem
    obtain ⟨⟨b, p⟩, _, rfl⟩ := mem
    cases hd
    rfl

/-- A sentence with bounds reads its discharge, through the first bound's obligation. -/
theorem boundObligations_covered {Γ : Context} {bounds : List (Term × Skeleton)}
    {ob? : Option Obligation} (bounded : bounds.isEmpty = ob?.isNone)
    (h : ∀ o ∈ boundObligations Γ bounds ob?, ∀ d, o.discharge? = some d → d.drafted = false) :
    Obligation.drafted? ob? = false := by
  rcases ob? with _ | ⟨rs, d⟩
  · rfl
  · rcases bounds with _ | ⟨⟨b, p⟩, bounds⟩
    · simp at bounded
    · exact h _ (List.mem_cons_self ..) d rfl

/-- A link under a claim's binders, with no draft, reads none. -/
theorem underLinkStep_undrafted {Γ : Context} {xs : Binders} {binds : List Bind}
    {reasons : List Reason} {link : Link} {conclusion : Term} {proof : Skeleton} {s : Step}
    (found : underLinkStep Γ xs binds reasons link conclusion proof = some s)
    (h : link.drafted = false) : s.Undrafted := by
  unfold underLinkStep at found
  obtain ⟨base, baseFound, rfl⟩ := Option.map_eq_some_iff.1 found
  have hb := linkStep_undrafted baseFound (by simpa only [Link.drafted_instantiate] using h)
  refine ⟨fun o mem d hd => ?_, hb.2⟩
  obtain ⟨original, originalMem, rfl⟩ := List.mem_map.1 mem
  exact hb.1 original originalMem d hd

/-- A claim's body, of a move with no draft where what a replay may name has none, reads no
draft, nor does the block a replay after it may name, nor the ending it leaves. -/
theorem claimBody?_undrafted {R : Replayable} {Γ : Context} {body? : Option Text} {m : Move}
    {claim : Term} {proof : Skeleton} {b : ClaimBody}
    (h : claimBody? R Γ body? m claim proof = some b) (hm : m.drafted = false)
    (hR : R.drafted = false) :
    b.step.Undrafted ∧ b.block?.any Block.drafted = false ∧ Ending.drafted? b.ending? = false := by
  unfold claimBody? at h
  split at h
  · simp only [Move.drafted, Chain.drafted, Link.draftedAny, Consequence.draftedAny,
      Bool.or_false, Bool.or_eq_false_iff] at hm
    split at h
    · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
      have hs := linkStep_undrafted found hm.1
      exact ⟨⟨hs.1, hs.2⟩, Link.block?_undrafted hm.1, hm.2⟩
    · split at h
      · split at h
        · split at h
          · split at h
            · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
              have hs := underLinkStep_undrafted found hm.1
              simp only [Ending.drafted?, Ending.drafted, Obligation.drafted] at hm
              refine ⟨⟨fun o mem d hd => ?_, hs.2⟩, rfl, rfl⟩
              simp only [List.mem_append, List.mem_singleton] at mem
              rcases mem with mem | rfl
              · exact hs.1 o mem d hd
              · cases hd
                exact hm.2
            · cases h
          · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
            have hs := underLinkStep_undrafted found hm.1
            exact ⟨⟨hs.1, hs.2⟩, rfl, hm.2⟩
        · cases h
      · cases h
  · simp only [Move.drafted, Chain.drafted, Consequence.draftedAny, Bool.or_false,
      Bool.or_eq_false_iff] at hm
    split at h
    · split at h
      · obtain ⟨ls, found, rfl⟩ := Option.map_eq_some_iff.1 h
        refine ⟨(linksStep_undrafted found hm.1).append ⟨fun o mem d hd => ?_,
          fun _ mem => by simp at mem⟩, rfl, hm.2⟩
        simp only [List.mem_singleton] at mem
        subst mem
        cases hd
      · cases h
    · split at h
      · split at h
        · obtain ⟨ls, found, rfl⟩ := Option.map_eq_some_iff.1 h
          refine ⟨(linksStep_undrafted found (by simpa only [Link.draftedAny_instantiate] using
            hm.1)).append ⟨fun o mem d hd => ?_, fun _ mem => by simp at mem⟩, rfl, hm.2⟩
          simp only [List.mem_singleton] at mem
          subst mem
          cases hd
        · cases h
      · cases h
  · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨(replayStep?_undrafted found hR).append
      ⟨fun _ mem => by simp at mem, fun _ mem => by simp at mem⟩, rfl, hm⟩
  · cases h

/-- A body that closes the goal leaves no ending with a draft. -/
theorem ClaimBody.closes_drafted {b : ClaimBody} (h : b.closes = true) :
    Ending.drafted? b.ending? = false := by
  unfold ClaimBody.closes at h
  split at h <;> simp_all [Ending.drafted?, Ending.drafted]

/-- What a step has whose fact is named, of a step with no draft, has none. -/
theorem Step.labelFact_undrafted {aux : Auxiliaries} {name : Lean.Name} {s s' : Step}
    (h : s.labelFact aux name = some s') (hs : s.Undrafted) : s'.Undrafted := by
  obtain ⟨obls, c, conts, _, c', conts', text', _, previous', labeled'⟩ := Step.labelFact_shape h
  refine ⟨fun o mem => hs.1 o (obls ▸ mem), fun x mem => ?_⟩
  rw [conts'] at mem
  simp only [List.mem_singleton] at mem
  subst mem
  have hc := hs.2 c (by simp [conts])
  simp only [Continuation.drafted, Bool.or_eq_false_iff] at hc
  simp only [Continuation.drafted, text', previous', labeled', List.any_append,
    Bool.or_eq_false_iff]
  cases hp : c.previous? <;> simp_all [Block.drafted]

set_option linter.unusedSimpArgs false in
/-- Each row of the table, reading a text with no draft where what a replay may name has none,
reads no draft: no obligation's discharge, and no continuation's text or block. The rows whose
step is their sentence's own parts share one simp set, each using some of it. -/
theorem Matches.undrafted {J : Judgments} {sig : Signature} {aux : Auxiliaries} {R : Replayable}
    {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} {s : Step}
    (m : Matches J sig aux R Γ G text proof s) (ht : text.drafted = false)
    (hR : R.drafted = false) : s.Undrafted := by
  have hRp : R.previous?.any Block.drafted = false := by
    simp only [Replayable.drafted, Bool.or_eq_false_iff] at hR; exact hR.1
  induction m
  case caseTexts matching chosen ih =>
    obtain ⟨_, obligations, _, _, views⟩ := Step.caseTexts?_shape chosen
    have original := ih ht
    exact ⟨by simpa only [obligations] using original.1, views.undrafted original.2⟩
  case copyUse matching chosen same ih =>
    obtain ⟨_, obligations, continuations, _⟩ := Step.copyUse_shape chosen
    simpa only [Step.Undrafted, obligations, continuations] using ih ht
  case prepared =>
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem
    subst mem
    simp [Continuation.drafted, ht, hRp]
  case claimNote found _ =>
    simp only [Text.drafted_cons, Sentence.drafted_mk, Consequence.draftedAny, Bool.or_false,
      Bool.or_eq_false_iff] at ht
    obtain ⟨hb, hblock, _⟩ := claimBody?_undrafted found ht.1 hR
    refine hb.append (Step.Undrafted.of_continuations rfl ?_)
    intro c mem
    simp only [List.mem_singleton] at mem
    subst mem
    simp [Continuation.drafted, ht.2, hblock]
  case claimCloses found _ | claimClosesSymm found _ | claimClosesWith found _ _ =>
    simp only [Text.drafted_cons, Text.drafted_nil, Sentence.drafted_mk, Consequence.draftedAny,
      Bool.or_false] at ht
    exact (claimBody?_undrafted found ht hR).1.append
      ⟨fun _ mem => by simp at mem, fun _ mem => by simp at mem⟩
  case claimContradiction found ending =>
    simp only [Text.drafted_cons, Text.drafted_nil, Sentence.drafted_mk, Consequence.draftedAny,
      Bool.or_false] at ht
    obtain ⟨hb, _, hend⟩ := claimBody?_undrafted found ht hR
    rw [ending] at hend
    simp only [Ending.drafted?, Ending.drafted, Obligation.drafted] at hend
    refine hb.append ⟨fun o mem d hd => ?_, fun _ mem => by simp at mem⟩
    simp only [List.mem_singleton] at mem
    subst mem
    cases hd
    exact hend
  case reason matching _ _ ih =>
    have hs := ih ht
    refine ⟨fun o mem d hd => ?_, hs.2⟩
    obtain ⟨o', mem', same, _⟩ := Step.addReason_obligation mem
    exact hs.1 o' mem' d (same ▸ hd)
  case labeled matching labelled _ ih =>
    exact Step.labelFact_undrafted labelled (ih ht)
  case aside matching _ _ ih =>
    exact ih ht
  case reasoned matching _ _ _ ih =>
    have hs := ih ht
    refine ⟨fun o mem d hd => ?_, fun c mem => ?_⟩
    · obtain ⟨o', mem', same, _⟩ := Step.reasonedBy_obligation mem
      exact hs.1 o' mem' d (same ▸ hd)
    · simp only [Step.reasonedBy, List.mem_map] at mem
      obtain ⟨c', mem', rfl⟩ := mem
      exact hs.2 c' mem'
  case substituteBundleInline =>
    simp [Text.drafted_cons, moveSentence, Sentence.drafted_mk, Move.drafted,
      Obligation.drafted, Discharge.drafted, Consequence.draftedAny] at ht
    refine ⟨fun o mem d hd => ?_, fun c mem => ?_⟩
    · simp only [List.mem_singleton] at mem
      subst mem
      cases hd
      rfl
    · simp only [List.mem_singleton] at mem
      subst mem
      simpa [Continuation.drafted] using ht.2
  case substituteBundle =>
    simp [Text.drafted_cons, moveSentence, Sentence.drafted_mk, Move.drafted,
      Obligation.drafted, Discharge.drafted, Consequence.draftedAny] at ht
    refine ⟨fun o mem d hd => ?_, fun c mem => ?_⟩
    · simp only [List.mem_singleton] at mem
      subst mem
      cases hd
      rfl
    · simp only [List.mem_singleton] at mem
      subst mem
      simp [Continuation.drafted, Text.drafted_cons, moveSentence, Sentence.drafted_mk,
        Move.drafted, Obligation.drafted?, Consequence.draftedAny, ht]
  case substituteMoreKnown =>
    simp [Text.drafted_cons, moveSentence, Sentence.drafted_mk, Move.drafted,
      Obligation.drafted?, Consequence.draftedAny] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem
    subst mem
    simp [Continuation.drafted, Text.drafted_cons, moveSentence, Sentence.drafted_mk,
      Move.drafted, Obligation.drafted?, Consequence.draftedAny, ht]
  all_goals
    first
    | (simp only [Text.drafted_cons, Text.drafted_append, Sentence.drafted_mk, Move.drafted,
        Chain.drafted, Link.draftedAny, Link.drafted, Ending.drafted?, Ending.drafted,
        Consequence.draftedAny, Consequence.drafted, Obligation.drafted, Obligation.drafted?,
        Supposition.drafted, Split.drafted, moveSentence, claimSentence, caseSentence,
        Bool.or_eq_false_iff, Bool.or_false, Bool.false_or] at ht
       constructor <;> intro x mem <;>
         simp_all [Step.append, Continuation.drafted, Block.drafted, Text.drafted_take,
           Text.drafted_drop]
       done)
    | skip
  case introduce =>
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Obligation.drafted?,
      Consequence.draftedAny] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simp [Continuation.drafted, introduceRest_undrafted ht]
  case introduceSuch | introduceSuchDep =>
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Obligation.drafted?,
      Consequence.draftedAny] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simp [Continuation.drafted, introduceRest_undrafted ht]
  case defineBy =>
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Obligation.drafted,
      Consequence.draftedAny] at ht
    refine ⟨fun o mem d hd => ?_, fun c mem => ?_⟩
    · simp only [List.mem_cons] at mem
      rcases mem with rfl | mem
      · cases hd
      · simp only [List.mem_map] at mem
        obtain ⟨⟨φ', proof'⟩, -, rfl⟩ := mem
        cases hd
        exact ht.1
    · simp only [List.mem_singleton] at mem; subst mem; simp [Continuation.drafted, ht.2]
  case witness =>
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Consequence.draftedAny] at ht
    refine ⟨fun o mem d hd => (boundObligations_discharge mem hd).trans ht.1, fun c mem => ?_⟩
    simp only [List.mem_singleton] at mem; subst mem
    simp [Continuation.drafted, ht.2]
  case witnessBounds =>
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Obligation.drafted?,
      Obligation.drafted, Discharge.drafted, Consequence.draftedAny] at ht
    refine ⟨fun o mem d hd => ?_, fun c mem => ?_⟩
    · simp only [boundObligationsAt, List.mem_map] at mem
      obtain ⟨⟨⟨bound, proof⟩, actual⟩, _, rfl⟩ := mem
      cases hd
      rfl
    · simp only [List.mem_singleton] at mem
      subst mem
      simp [Continuation.drafted, ht]
  case witnessUniqueBounded =>
    have whole := ‹@Eq (List Sentence) _ _›
    subst whole
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Obligation.drafted?,
      Obligation.drafted, Consequence.draftedAny] at ht
    refine ⟨fun o mem d hd => ?_, fun c mem => ?_⟩
    · simp only [List.mem_singleton] at mem; subst mem; cases hd; exact ht.1
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · simp [Continuation.drafted, ht.2.1]
      · simp [Continuation.drafted, withoutUniquenessAim_undrafted ht.2.2]
  case witnessUnique =>
    have whole := ‹@Eq (List Sentence) _ _›
    subst whole
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Obligation.drafted?,
      Consequence.draftedAny] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp [Continuation.drafted, ht.1]
    · simp [Continuation.drafted, withoutUniquenessAim_undrafted ht.2]
  case iff | iffLabeled | iffForwardLabeled | iffBothLabeled =>
    have whole := ‹@Eq (List Sentence) _ _›
    subst whole
    have undrafted : ∀ mode : Supposition, mode.isConverse = true → mode.drafted = false := by
      intro mode
      cases mode <;> simp [Supposition.isConverse, Supposition.drafted]
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, undrafted _ ‹_›,
      Supposition.drafted, Consequence.draftedAny] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp [Continuation.drafted, ht.1]
    · simp [Continuation.drafted, ht.2]
  case parts =>
    rename_i assign
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    exact Step.Undrafted.of_continuations rfl
      (PartsAssign.undrafted assign ht.1 ht.2 hRp rfl)
  case completes =>
    rename_i whole
    subst whole
    simp only [Text.drafted_append, Bool.or_eq_false_iff] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simp [Continuation.drafted, ht.1, hRp]
  case consequence =>
    rename_i split
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    have parts := Sentence.splitConsequence_undrafted split ht.1
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simp [Continuation.drafted, parts.1, parts.2, ht.2, hRp]
  case cases =>
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    exact Step.Undrafted.of_continuations rfl
      ((inheritCaseInduction_undrafted ..).2
        (CasesAssign.undrafted ht.2 ‹CasesAssign _ _ _ _ _ _ _ _ _›))
  case induction =>
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    exact Step.Undrafted.of_continuations rfl
      ((inheritCaseInduction_undrafted ..).2
        (CasesAssign.undrafted ht.2 ‹CasesAssign _ _ _ _ _ _ _ _ _›))
  case inversion =>
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    exact Step.Undrafted.of_continuations rfl
      ((inheritCaseInduction_undrafted ..).2
        (CasesAssign.undrafted ht.2 ‹CasesAssign _ _ _ _ _ _ _ _ _›))
  case computation =>
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    exact Step.Undrafted.of_continuations rfl
      ((inheritCaseInduction_undrafted ..).2
        (CasesAssign.undrafted ht.2 ‹CasesAssign _ _ _ _ _ _ _ _ _›))
  case simultaneous =>
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    exact Step.Undrafted.of_continuations rfl
      ((inheritCaseInduction_undrafted ..).2
        (CasesAssign.undrafted ht.2 ‹CasesAssign _ _ _ _ _ _ _ _ _›))
  case simultaneousParts =>
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    exact Step.Undrafted.of_continuations rfl
      (CasesAssign.undrafted ht.2 ‹CasesAssign _ _ _ _ _ _ _ _ _›)
  case disjunction =>
    rename_i _ items
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted, Obligation.drafted?,
      Obligation.drafted, Consequence.draftedAny] at ht
    refine Step.Undrafted.append ⟨fun o mem d hd => ?_, fun c mem => by cases mem⟩
      (DisjunctItems.undrafted items ht.2 rfl)
    simp only [List.mem_singleton] at mem; subst mem; cases hd; exact ht.1
  case disjunctionOf =>
    rename_i _ _ items
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    exact Step.Undrafted.append ⟨fun _ mem => by simp at mem, fun _ mem => by simp at mem⟩
      (DisjunctItems.undrafted items ht.2 rfl)
  case propositionCases =>
    rename_i _ items
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    exact Step.Undrafted.append ⟨fun _ mem => by simp at mem, fun _ mem => by simp at mem⟩
      (DisjunctItems.undrafted items ht.2 rfl)
  case disjunctionViewed =>
    have items := (show DisjunctItems _ _ _ _ _ _ _ _ _ _ from ‹_›)
    have views := (show CaseContinuations _ _ _ from ‹_›)
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted, Obligation.drafted?,
      Obligation.drafted, Consequence.draftedAny] at ht
    have original := DisjunctItems.undrafted items ht.2 rfl
    refine Step.Undrafted.append ⟨fun o mem d hd => ?_, fun c mem => by cases mem⟩
      ⟨original.1, views.undrafted original.2⟩
    simp only [List.mem_singleton] at mem; subst mem; cases hd; exact ht.1
  case disjunctionOfViewed =>
    have items := (show DisjunctItems _ _ _ _ _ _ _ _ _ _ from ‹_›)
    have views := (show CaseContinuations _ _ _ from ‹_›)
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    have original := DisjunctItems.undrafted items ht.2 rfl
    exact Step.Undrafted.append ⟨fun _ mem => by simp at mem, fun _ mem => by simp at mem⟩
      ⟨original.1, views.undrafted original.2⟩
  case propositionCasesViewed =>
    have items := (show DisjunctItems _ _ _ _ _ _ _ _ _ _ from ‹_›)
    have views := (show CaseContinuations _ _ _ from ‹_›)
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    have original := DisjunctItems.undrafted items ht.2 rfl
    exact Step.Undrafted.append ⟨fun _ mem => by simp at mem, fun _ mem => by simp at mem⟩
      ⟨original.1, views.undrafted original.2⟩
  case unfoldingCases =>
    simp only [Text.drafted_cons, moveSentence, Sentence.drafted_mk, Move.drafted,
      Bool.or_eq_false_iff] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simp [Continuation.drafted, moveSentence, Sentence.drafted_mk, Move.drafted,
      Consequence.draftedAny, ht.1.1, ht.2]
  case unfoldingBeforeView =>
    simp only [Text.drafted_cons, moveSentence, Sentence.drafted_mk, Move.drafted,
      Bool.or_eq_false_iff] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simp [Continuation.drafted, hRp, moveSentence, Sentence.drafted_mk, Move.drafted,
      Consequence.draftedAny, ht.1.1, ht.2]
  case partTail =>
    rename_i head whole
    subst whole
    simp only [Text.drafted_cons, Text.drafted_append, Bool.or_eq_false_iff] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp [Continuation.drafted, ht.1.1, ht.1.2, hRp]
    · simp [Continuation.drafted, Block.drafted, ht.1.1, ht.1.2, ht.2]
  case aimPart =>
    rename_i whole
    subst whole
    simp only [Text.drafted_cons, Text.drafted_append, Bool.or_eq_false_iff] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp [Continuation.drafted, Sentence.drafted_mk, ht.1.1, ht.1.2, hRp]
      simpa [Sentence.drafted_mk] using ht.1.1
    · simp [Continuation.drafted, ht.2]
  case aimClaim =>
    rename_i whole
    subst whole
    simp only [Text.drafted_cons, Text.drafted_append, Bool.or_eq_false_iff] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp [Continuation.drafted, Sentence.drafted_mk, ht.1.2, hRp]
      simpa [Sentence.drafted_mk] using ht.1.1
    · simp [Continuation.drafted, ht.2]
  case aimOtherDirection =>
    have whole := ‹@Eq (List Sentence) _ _›
    subst whole
    simp only [Text.drafted_cons, Text.drafted_append, Bool.or_eq_false_iff] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp [Continuation.drafted, Sentence.drafted_mk, ht.1.2, hRp]
      simpa [Sentence.drafted_mk] using ht.1.1
    · simp [Continuation.drafted, ht.2]
  case aimRestate =>
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simp [Continuation.drafted, ht.2, hRp]
    simpa [Sentence.drafted_mk] using ht.1
  case aimNothing =>
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simp [Continuation.drafted, ht.2, hRp]
    simpa [Sentence.drafted_mk] using ht.1
  case lead =>
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simp [Continuation.drafted, ht.2, hRp]
    simpa [Sentence.drafted_mk] using ht.1
  case conditionSuppose =>
    have whole := ‹@Eq (List Sentence) _ _›
    subst whole
    simp only [Text.drafted_cons, Text.drafted_append, Bool.or_eq_false_iff] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp [Continuation.drafted, ht.1.2]
    · simp [Continuation.drafted, ht.2]
  case conditionsClosed => exact ⟨fun _ mem => by simp at mem, fun _ mem => by simp at mem⟩
  case obtain =>
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simpa [Continuation.drafted, hRp] using ht
  case obtainDeferred =>
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simpa [Continuation.drafted, hRp] using ht
  case asConjunction | aimAsConjunction =>
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simpa [Continuation.drafted, hRp] using ht
  case iffConverse | iffConverseLabeled =>
    have whole := ‹@Eq (List Sentence) _ _›
    subst whole
    simp only [Text.drafted_cons, Text.drafted_append, Bool.or_eq_false_iff] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · simp [Continuation.drafted, ht.1.2]
    · simp [Continuation.drafted, ht.2]
  case unmarkedCloses =>
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simpa [Continuation.drafted, Text.drafted_cons, Sentence.drafted_mk, Move.drafted,
      Chain.drafted, Ending.drafted?, Ending.drafted, hRp] using ht
  case completingClaim =>
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simpa [Continuation.drafted, Text.drafted_cons, Sentence.drafted_mk, Move.drafted,
      Chain.drafted, Ending.drafted?, Ending.drafted, hRp] using ht
  case impliedClaim =>
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simpa [Continuation.drafted, Text.drafted_cons, Sentence.drafted_mk, Move.drafted,
      Chain.drafted, Ending.drafted?, Ending.drafted, hRp] using ht
  case impliedCompleting =>
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simpa [Continuation.drafted, Text.drafted_cons, Sentence.drafted_mk, Move.drafted,
      Chain.drafted, Ending.drafted?, Ending.drafted, hRp] using ht
  case aimCondition =>
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simp [Continuation.drafted, ht.2, hRp]
    simpa [Sentence.drafted_mk] using ht.1
  case inductionClause =>
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_singleton] at mem; subst mem
    simp [Continuation.drafted, ht.2, hRp]
    simpa [Sentence.drafted_mk] using ht.1
  case statedMotive =>
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted,
      Consequence.draftedAny] at ht
    refine Step.Undrafted.of_continuations rfl fun c mem => ?_
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [Continuation.drafted, ht]

/-! ## A text with no draft -/

mutual

/-- A discharge that corresponds and is not, and has no, draft, is written. -/
theorem Discharges.dischargesWritten {J : Judgments} {sig : Signature} {aux : Auxiliaries} :
    ∀ {R : Replayable} {Γ : Context} {φ : Term} {d : Discharge} {proof : Skeleton},
      Discharges J sig aux R Γ φ d proof → d.drafted = false → R.drafted = false →
      DischargesWritten J sig aux R Γ φ d proof
  | _, _, _, _, _, .term, _, _ => .term
  | _, _, _, _, _, .draft, h, _ => nomatch h
  | _, _, _, _, _, .block corr, h, hR => .block (corr.corrComplete h hR)
  | _, _, _, _, _, .inspection evident, _, _ => .inspection evident
  | _, _, _, _, _, .citedContradiction evident, _, _ => .citedContradiction evident

/-- A text with no draft that corresponds, where no block a replay may name has a draft,
corresponds and is complete by the same reading. -/
theorem CorrAt.corrComplete {J : Judgments} {sig : Signature} {aux : Auxiliaries} :
    ∀ {R : Replayable} {Γ : Context} {G : Term} {text : Text} {proof : Skeleton},
      CorrAt J sig aux R Γ G text proof → text.drafted = false → R.drafted = false →
      CorrCompleteAt J sig aux R Γ G text proof
  | _, _, _, _, _, .step m statements discharged reasons uses continuations, ht, hR =>
    have read := m.undrafted ht hR
    .step m statements
      (fun o mem d found =>
        (discharged o mem d found).dischargesWritten (read.1 o mem d found) hR)
      reasons uses
      (fun c mem =>
        have hc := read.2 c mem
        (continuations c mem).corrComplete
          (by simp only [Continuation.drafted, Bool.or_eq_false_iff] at hc; exact hc.1.1)
          (Replayable.drafted_into hR hc))

end

/-- A proof's text with no draft that corresponds is complete, by the same reading. -/
theorem Corr.complete_of_undrafted {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} (corr : Corr J sig aux Γ G text proof)
    (undrafted : text.drafted = false) : CorrComplete J sig aux Γ G text proof :=
  CorrAt.corrComplete corr undrafted rfl

/-- **Completeness of the checker refusing drafts, for a text with none.** If a proof's text has no
draft and corresponds to the proof under `J`, the checker refusing drafts accepts some derivation,
on trusted claims each of which holds under `J`. -/
theorem checkDerivation_accepts_undrafted {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {Γ : Context} {G : Term} {text : Text} {proof : Skeleton}
    (corr : Corr J sig aux Γ G text proof) (undrafted : text.drafted = false) :
    ∃ d claims, checkDerivation sig aux Γ G text proof d (complete := true) = some claims ∧
      ∀ c ∈ claims, c.Holds J :=
  checkDerivation_accepts_complete (corr.complete_of_undrafted undrafted)

/-- **The same on a certificate.** -/
theorem Certificate.check_accepts_undrafted {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {cert : Certificate} (how : TrustedClaim → Discharger)
    (suits : ∀ c, (⟨c, how c⟩ : Assertion).wellFormed = true)
    (corr : Corr J sig aux cert.context cert.goal cert.text cert.skeleton)
    (undrafted : cert.text.drafted = false) :
    ∃ (d : Derivation) (assertions : List Assertion),
      { cert with version := 1, derivation := d, assertions }.check sig aux (complete := true) =
        some assertions ∧ ∀ a ∈ assertions, a.claim.Holds J :=
  Certificate.check_accepts_complete how suits (corr.complete_of_undrafted undrafted)

end ArtaSemantics

namespace ArtaSemantics

/-! ## Every reading reads the whole text

Each row reads every discharge of the sentences it consumes and hands the rest of the text on,
so that a step's obligations and continuations cover its text (`Matches.covered`). An item that
speaks of no case would be the exception, its sentence read nowhere, and the relation refuses
it. So a complete text has no draft (`CompleteAt.undrafted`), and a text that
corresponds and is complete, by any two readings, corresponds and is complete by one. -/

/-- What a step reads has no draft: no obligation's discharge, and no continuation's text. -/
def Step.ReadUndrafted (s : Step) : Prop :=
  (∀ o ∈ s.obligations, ∀ d, o.discharge? = some d → d.drafted = false) ∧
    ∀ c ∈ s.continuations, c.text.drafted = false

theorem Step.ReadUndrafted.left {s t : Step} (h : (s.append t).ReadUndrafted) : s.ReadUndrafted :=
  ⟨fun o mem => h.1 o (List.mem_append_left _ mem),
    fun c mem => h.2 c (List.mem_append_left _ mem)⟩

theorem Step.ReadUndrafted.right {s t : Step} (h : (s.append t).ReadUndrafted) :
    t.ReadUndrafted :=
  ⟨fun o mem => h.1 o (List.mem_append_right _ mem),
    fun c mem => h.2 c (List.mem_append_right _ mem)⟩

theorem linkStep_covered {Γ : Context} {extra : List Reason} {slot : Nat} {link : Link}
    {recorded : Term} {proof : Skeleton} {s : Step}
    (found : linkStep Γ extra slot link recorded proof = some s)
    (h : s.ReadUndrafted) : link.drafted = false := by
  unfold linkStep at found
  split at found
  · cases found
    exact h.1 _ (List.mem_singleton_self _) _ rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 found
    exact h.1 _ (List.mem_singleton_self _) _ rfl
  · cases found

theorem linksStep_covered {Γ : Context} :
    ∀ {slot : Nat} {links : List Link} {leaves : List (Term × Skeleton)} {s : Step},
      linksStep Γ slot links leaves = some s → s.ReadUndrafted → Link.draftedAny links = false
  | _, [], [], _, _, _ => rfl
  | _, link :: links, (recorded, proof) :: leaves, s, found, h => by
    unfold linksStep at found
    split at found
    · rename_i first rest firstFound restFound
      cases found
      simp only [Link.draftedAny, Bool.or_eq_false_iff]
      exact ⟨linkStep_covered firstFound h.left, linksStep_covered restFound h.right⟩
    · cases found
  | _, [], _ :: _, _, found, _ => by cases found
  | _, _ :: _, [], _, found, _ => by cases found

/-- A text whose every item a step reads has no draft has none. -/
theorem Text.drafted_of_items {t : Text} (h : ∀ i < t.length, ∀ s, t[i]? = some s →
    s.drafted = false) : t.drafted = false := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    simp only [Text.drafted_cons, Bool.or_eq_false_iff]
    exact ⟨h 0 (by simp) x rfl, ih fun i lt s found => h (i + 1) (by simp; omega) s found⟩

theorem CasesAssign.covered {J : Judgments} {mode : PremiseMode}
    {view : Context → Context → Prop} {Γ : Context} {items : Text} :
    ∀ {used : CaseUses} {branches : List Branch} {conts : List Continuation} {views : List (Context × Context)},
      CasesAssign J mode view Γ items used branches conts views →
      (∀ c ∈ conts, c.text.drafted = false) →
      (∀ i ∈ used, ∀ s, items[i]? = some s → s.drafted = false) → items.drafted = false
  | _, _, _, _, .nil all, _, hu => Text.drafted_of_items fun i lt => hu i (all.1 i lt)
  | _, _, _, _, .given (i := i) found _ _ _ _ rest, hc, hu =>
    CasesAssign.covered rest (fun c mem => hc c (List.mem_cons_of_mem _ mem)) fun i' mem s f => by
      cases List.mem_cons.1 mem with
      | inl same =>
        subst same
        rw [found] at f
        cases f
        have := hc _ (List.mem_cons_self ..)
        simpa [caseSentence, moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted,
          Consequence.draftedAny] using this
      | inr later => exact hu i' later s f
  | _, _, _, _, .each (i := i) found _ _ rest, hc, hu =>
    CasesAssign.covered rest (fun c mem => hc c (List.mem_cons_of_mem _ mem)) fun i' mem s f => by
      cases List.mem_cons.1 mem with
      | inl same =>
        subst same
        rw [found] at f
        cases f
        have := hc _ (List.mem_cons_self ..)
        simpa [Sentence.drafted_mk] using this
      | inr later => exact hu i' later s f
  | _, _, _, _, .named (i := i) found _ _ _ _ rest, hc, hu =>
    CasesAssign.covered rest (fun c mem => hc c (List.mem_cons_of_mem _ mem)) fun i' mem s f => by
      cases List.mem_cons.1 mem with
      | inl same =>
        subst same
        rw [found] at f
        cases f
        have := hc _ (List.mem_cons_self ..)
        simpa [Sentence.drafted_mk] using this
      | inr later => exact hu i' later s f
  | _, _, _, _, .omitted _ _ _ rest, hc, hu => CasesAssign.covered rest hc hu
  | _, _, _, _, .givenBody (i := i) found _ _ _ same _ rest, hc, hu =>
    CasesAssign.covered rest (fun c mem => hc c (List.mem_cons_of_mem _ mem)) fun i' mem s f => by
      cases List.mem_cons.1 mem with
      | inl identical =>
        subst identical
        rw [found] at f
        cases f
        have := hc _ (List.mem_cons_self ..)
        simpa [Continuation.drafted, Text.drafted_of_erase_eq same, caseSentence, moveSentence,
          Sentence.drafted_mk, Move.drafted, Split.drafted, Consequence.draftedAny] using this
      | inr later => exact hu i' later s f
  | _, _, _, _, .eachBody (i := i) found _ same _ rest, hc, hu =>
    CasesAssign.covered rest (fun c mem => hc c (List.mem_cons_of_mem _ mem)) fun i' mem s f => by
      cases List.mem_cons.1 mem with
      | inl identical =>
        subst identical
        rw [found] at f
        cases f
        have := hc _ (List.mem_cons_self ..)
        simpa [Continuation.drafted, Text.drafted_of_erase_eq same, Sentence.drafted_mk] using this
      | inr later => exact hu i' later s f

  | _, _, _, _, .namedBody (i := i) found _ _ _ same _ rest, hc, hu =>
    CasesAssign.covered rest (fun c mem => hc c (List.mem_cons_of_mem _ mem)) fun i' mem s f => by
      cases List.mem_cons.1 mem with
      | inl identical =>
        subst identical
        rw [found] at f
        cases f
        have := hc _ (List.mem_cons_self ..)
        simpa [Continuation.drafted, Text.drafted_of_erase_eq same, Sentence.drafted_mk] using this
      | inr later => exact hu i' later s f

theorem PartsAssign.covered :
    ∀ {previous? : Option Block} {labeled : List Block} {Γ : Context} {G : Term} {c : Char}
      {s : Sentence} {more : Text} {proof : Skeleton} {conts : List Continuation},
      PartsAssign previous? labeled Γ G c s more proof conts →
      (∀ c ∈ conts, c.text.drafted = false) → s.drafted = false ∧ more.drafted = false
  | _, _, _, _, _, _, _, _, _, .split (frames := frames) (lead := lead) (reasons := reasons)
      (m := m) (cs := cs) (partText := partText) _ more assign, hc => by
    subst more
    have first := hc _ (List.mem_cons_self ..)
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at first
    obtain ⟨next, rest⟩ := PartsAssign.covered assign fun c mem => hc c (List.mem_cons_of_mem _ mem)
    refine ⟨by simpa [Sentence.drafted_mk] using first.1, ?_⟩
    simp [first.2, next, rest]
  | _, _, _, _, _, _, _, _, _, .last _, hc => by
    have first := hc _ (List.mem_singleton_self _)
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at first
    exact ⟨by simpa [Sentence.drafted_mk] using first.1, first.2⟩

theorem disjunctCase_covered {Γ : Context} {names : List Lean.Name} {binds : List Bind}
    {goal : Term} {text : Text} {proof : Skeleton} {place : Place} {previous? : Option Block}
    (h : ∀ c ∈ (disjunctCase Γ names binds goal text proof place previous?).continuations,
      c.text.drafted = false) : text.drafted = false :=
  h _ (List.mem_singleton_self _)

theorem NamedCases.covered {J : Judgments} {Γ : Context} {disjuncts : List Term}
    {branches : List Branch} {given : List Nat} {sentence : Sentence} {place : Place}
    {previous? : Option Block} :
    ∀ {taken : List Nat} {patterns : List Term} {taken' : List Nat} {s : Step},
      NamedCases J Γ disjuncts branches given sentence place previous? taken patterns taken' s →
      patterns ≠ [] → (∀ c ∈ s.continuations, c.text.drafted = false) →
      sentence.drafted = false
  | _, _, _, _, .nil, nonempty, _ => absurd rfl nonempty
  | _, _, _, _, .cons _ _ _ _ _ _ _, _, hc => by
    have := disjunctCase_covered fun c mem => hc c (List.mem_append_left _ mem)
    simpa using this

theorem EachCase.covered {Γ : Context} {branches : List Branch} {sentence : Sentence}
    {place : Place} {previous? : Option Block} :
    ∀ {ks : List Nat} {s : Step}, EachCase Γ branches sentence place previous? ks s → ks ≠ [] →
      (∀ c ∈ s.continuations, c.text.drafted = false) → sentence.drafted = false
  | _, _, .nil, nonempty, _ => absurd rfl nonempty
  | _, _, .cons _ _ _, _, hc => by
    have := disjunctCase_covered fun c mem => hc c (List.mem_append_left _ mem)
    simpa using this

theorem DisjunctItems.covered {J : Judgments} {Γ : Context} {disjuncts : List Term}
    {branches : List Branch} {given : List Nat} :
    ∀ {taken : List Nat} {first : Bool} {previous? : Option Block} {items : Text} {s : Step},
      DisjunctItems J Γ disjuncts branches given taken first previous? items s →
      (∀ c ∈ s.continuations, c.text.drafted = false) → items.drafted = false
  | _, _, _, _, _, .nil _, _ => rfl
  | _, _, _, _, _, .case _ _ _ _ _ _ rest, hc => by
    have body := disjunctCase_covered fun c mem =>
      hc c (List.mem_append_left _ (List.mem_append_right _ mem))
    have more := DisjunctItems.covered rest fun c mem => hc c (List.mem_append_right _ mem)
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted, Consequence.draftedAny,
      body, more]
  | _, _, _, _, _, .named nonempty cases rest, hc => by
    have item := NamedCases.covered cases nonempty fun c mem =>
      hc c (List.mem_append_left _ mem)
    have more := DisjunctItems.covered rest fun c mem => hc c (List.mem_append_right _ mem)
    simp only [Text.drafted_cons, Bool.or_eq_false_iff]
    exact ⟨by simpa [Sentence.drafted_mk] using item, more⟩
  | _, _, _, _, _, .each _ nonempty cases rest, hc => by
    have item := EachCase.covered cases nonempty fun c mem => hc c (List.mem_append_left _ mem)
    have more := DisjunctItems.covered rest fun c mem => hc c (List.mem_append_right _ mem)
    simp only [Text.drafted_cons, Bool.or_eq_false_iff]
    exact ⟨by simpa [Sentence.drafted_mk] using item, more⟩

theorem Sentence.splitConsequence_covered {s first next : Sentence}
    (split : s.splitConsequence = some (first, next)) (hf : first.drafted = false)
    (hn : next.drafted = false) : s.drafted = false := by
  rcases s with ⟨frames, lead, reasons, m, cs⟩
  rcases cs with _ | ⟨⟨cReasons, chain⟩, cs⟩
  · cases split
  · simp only [Sentence.splitConsequence, Option.some.injEq, Prod.mk.injEq] at split
    obtain ⟨rfl, rfl⟩ := split
    simp only [Sentence.drafted_mk, Consequence.draftedAny, Consequence.drafted,
      Bool.or_eq_false_iff, Bool.or_false, Move.drafted] at hf hn ⊢
    exact ⟨hf, hn⟩

theorem introduceRest_drafted {xs : Binders} {v : Term} {more : List Lean.Name} {text : Text} :
    (introduceRest xs v more text).drafted = text.drafted := by
  unfold introduceRest
  split
  · split
    · simp [moveSentence, Sentence.drafted_mk, Move.drafted, Supposition.drafted,
        Consequence.draftedAny]
    · rfl
  · simp [moveSentence, Sentence.drafted_mk, Move.drafted, Obligation.drafted?,
      Consequence.draftedAny]

theorem withoutUniquenessAim_drafted {text : Text} :
    text.withoutUniquenessAim.drafted = text.drafted := by
  unfold Text.withoutUniquenessAim
  split
  · simp [Sentence.drafted_mk]
  · rfl

theorem underLinkStep_covered {Γ : Context} {xs : Binders} {binds : List Bind}
    {reasons : List Reason} {link : Link} {conclusion : Term} {proof : Skeleton} {s : Step}
    (found : underLinkStep Γ xs binds reasons link conclusion proof = some s)
    (h : s.ReadUndrafted) : link.drafted = false := by
  unfold underLinkStep at found
  obtain ⟨base, baseFound, rfl⟩ := Option.map_eq_some_iff.1 found
  have hb : base.ReadUndrafted :=
    ⟨fun o mem d hd => h.1 _ (List.mem_map_of_mem mem) d hd, h.2⟩
  simpa only [Link.drafted_instantiate] using linkStep_covered baseFound hb

/-- What a claim's body reads covers its move, but for the ending it leaves. -/
theorem claimBody?_covered {R : Replayable} {Γ : Context} {body? : Option Text} {m : Move}
    {claim : Term} {proof : Skeleton} {b : ClaimBody}
    (h : claimBody? R Γ body? m claim proof = some b) (hb : b.step.ReadUndrafted) :
    m.drafted = Ending.drafted? b.ending? := by
  unfold claimBody? at h
  split at h
  · split at h
    · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
      have hl := linkStep_covered found hb
      simp [Move.drafted, Chain.drafted, Link.draftedAny, Consequence.draftedAny, hl]
    · split at h
      · split at h
        · split at h
          · split at h
            · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
              have hl := underLinkStep_covered found
                ⟨fun o mem d hd => hb.1 o (List.mem_append_left _ mem) d hd, hb.2⟩
              have ha := hb.1 _ (List.mem_append_right _ (List.mem_singleton_self _)) _ rfl
              simp [Move.drafted, Chain.drafted, Link.draftedAny, Consequence.draftedAny,
                Ending.drafted?, Ending.drafted, Obligation.drafted, hl, ha]
            · cases h
          · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
            have hl := underLinkStep_covered found hb
            simp [Move.drafted, Chain.drafted, Link.draftedAny, Consequence.draftedAny, hl]
        · cases h
      · cases h
  · split at h
    · split at h
      · obtain ⟨ls, found, rfl⟩ := Option.map_eq_some_iff.1 h
        have hl := linksStep_covered found hb.left
        simp only [Move.drafted, Chain.drafted, Consequence.draftedAny, Bool.or_false]
        rw [hl, Bool.false_or]
      · cases h
    · split at h
      · split at h
        · obtain ⟨ls, found, rfl⟩ := Option.map_eq_some_iff.1 h
          have hl := linksStep_covered found hb.left
          simp only [Link.draftedAny_instantiate] at hl
          simp only [Move.drafted, Chain.drafted, Consequence.draftedAny, Bool.or_false]
          rw [hl, Bool.false_or]
        · cases h
      · cases h
  · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl
  · cases h

set_option linter.unusedSimpArgs false in
/-- Each row reads the whole of the text it relates: if no obligation's discharge it reads has a
draft, and no continuation's text, the text has none. The rows whose step is their sentence's own
parts share one simp set, each using some of it. -/
theorem Matches.covered {J : Judgments} {sig : Signature} {aux : Auxiliaries} {R : Replayable}
    {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} {s : Step}
    (m : Matches J sig aux R Γ G text proof s) (h : s.ReadUndrafted) : text.drafted = false := by
  induction m
  case caseTexts matching chosen ih =>
    obtain ⟨_, obligations, _, _, views⟩ := Step.caseTexts?_shape chosen
    apply ih
    exact ⟨by simpa only [obligations] using h.1, views.covered h.2⟩
  case copyUse matching chosen same ih =>
    obtain ⟨_, obligations, continuations, _⟩ := Step.copyUse_shape chosen
    apply ih
    simpa only [Step.ReadUndrafted, obligations, continuations] using h
  case claimNote found ending =>
    have hm := claimBody?_covered found h.left
    rw [ending] at hm
    have hr := h.2 _ (List.mem_append_right _ (List.mem_singleton_self _))
    simp only [Text.drafted_cons, Sentence.drafted_mk, Consequence.draftedAny, Bool.or_false,
      hm, Ending.drafted?, Bool.false_or]
    exact hr
  case claimCloses found closes | claimClosesSymm found closes | claimClosesWith found closes _ =>
    have hm := claimBody?_covered found h.left
    rw [ClaimBody.closes_drafted closes] at hm
    simp [Sentence.drafted_mk, Consequence.draftedAny, hm]
  case claimContradiction found ending =>
    have hm := claimBody?_covered found h.left
    have hd := h.1 _ (List.mem_append_right _ (List.mem_singleton_self _)) _ rfl
    rw [ending] at hm
    simp only [Ending.drafted?, Ending.drafted, Obligation.drafted] at hm
    simp [Sentence.drafted_mk, Consequence.draftedAny, hm, hd]
  case reason matching _ _ ih =>
    apply ih
    refine ⟨fun o' mem' d hd => ?_, h.2⟩
    obtain ⟨o, mem, same⟩ := Step.addReason_obligation' mem'
    exact h.1 o mem d (same ▸ hd)
  case labeled matching labelled _ ih =>
    apply ih
    obtain ⟨obls, c, conts, _, c', conts', text', -⟩ := Step.labelFact_shape labelled
    refine ⟨fun o mem => h.1 o (obls ▸ mem), fun x mem => ?_⟩
    rw [conts] at mem
    simp only [List.mem_singleton] at mem
    subst mem
    rw [← text']
    exact h.2 c' (by simp [conts'])
  case aside matching _ _ ih =>
    exact ih h
  case reasoned matching _ _ _ ih =>
    apply ih
    refine ⟨fun o' mem' d hd => ?_, fun c mem => ?_⟩
    · obtain ⟨o, mem, same⟩ := Step.reasonedBy_obligation' mem'
      exact h.1 o mem d (same ▸ hd)
    · exact h.2 { c with ctx := c.ctx.erase _ } (List.mem_map_of_mem mem)
  all_goals
    first
    | (simp only [Step.ReadUndrafted, Step.append, List.mem_append, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false, false_or, forall_eq_or_imp, forall_eq,
        Option.some.injEq] at h
       simp_all [Text.drafted_cons, Text.drafted_append, Sentence.drafted_mk, Move.drafted,
        Chain.drafted, Link.draftedAny, Link.drafted, Ending.drafted?, Ending.drafted,
        Consequence.draftedAny, Consequence.drafted, Obligation.drafted, Obligation.drafted?,
        Supposition.drafted, Split.drafted, moveSentence, claimSentence, caseSentence,
        introduceRest_drafted, withoutUniquenessAim_drafted]
       done)
    | skip
  case iff | iffLabeled | iffForwardLabeled | iffBothLabeled =>
    have undrafted : ∀ mode : Supposition, mode.isConverse = true → mode.drafted = false := by
      intro mode
      cases mode <;> simp [Supposition.isConverse, Supposition.drafted]
    have hm := undrafted _ ‹_›
    simp only [Step.ReadUndrafted, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false, false_or, forall_eq_or_imp, forall_eq] at h
    simp_all [Text.drafted_cons, Text.drafted_append, Sentence.drafted_mk, Move.drafted,
      Supposition.drafted, Consequence.draftedAny, moveSentence]
  case conditionSuppose =>
    have hm := Supposition.undrafted_of_conditionIndex ‹Supposition.conditionIndex? _ _ _ = some _›
    simp only [Step.ReadUndrafted, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false, false_or, forall_eq_or_imp, forall_eq] at h
    simp_all [Text.drafted_cons, Text.drafted_append, Sentence.drafted_mk, Move.drafted,
      Consequence.draftedAny, Continuation.drafted, moveSentence]
  case witness =>
    have hob := boundObligations_covered ‹List.isEmpty _ = Option.isNone _› h.1
    have hr := h.2 _ (List.mem_singleton_self _)
    simp_all [moveSentence, Sentence.drafted_mk, Move.drafted, Consequence.draftedAny]
  case witnessBounds =>
    have hr := h.2 _ (List.mem_singleton_self _)
    simp_all [moveSentence, Sentence.drafted_mk, Move.drafted, Obligation.drafted?,
      Obligation.drafted, Discharge.drafted, Consequence.draftedAny]
  case suppose named | supposeDep named =>
    have hm := Supposition.undrafted_of_hypothesisName named
    have hr := h.2 _ (List.mem_singleton_self _)
    simp_all [moveSentence, Sentence.drafted_mk, Move.drafted, Consequence.draftedAny]
  case sufficesExtensionality =>
    have hr := h.2 _ (List.mem_singleton_self _)
    simp_all [moveSentence, Sentence.drafted_mk, Move.drafted, Obligation.drafted,
      Discharge.drafted, Consequence.draftedAny]
  case sufficesByDefinition =>
    have hr := h.2 _ (List.mem_singleton_self _)
    simp_all [moveSentence, Sentence.drafted_mk, Move.drafted, Obligation.drafted,
      Discharge.drafted, Consequence.draftedAny]
  case sufficesDefinition =>
    have hr := h.2 _ (List.mem_singleton_self _)
    simp_all [moveSentence, Sentence.drafted_mk, Move.drafted, Obligation.drafted,
      Discharge.drafted, Consequence.draftedAny]
  case remainsConjunct =>
    have hr := h.2 _ (List.mem_singleton_self _)
    simp_all [moveSentence, Sentence.drafted_mk, Move.drafted, Obligation.drafted,
      Discharge.drafted, Consequence.draftedAny]
  case defineBy =>
    rename_i d obligation? _ _ implied
    have hr := h.2 _ (List.mem_singleton_self _)
    have hd : d.drafted = false := by
      cases obligation? with
      | none => rw [implied rfl]; rfl
      | some p => exact h.1 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _ rfl
    simp_all [moveSentence, Sentence.drafted_mk, Move.drafted, Obligation.drafted,
      Consequence.draftedAny]
  case supposeContrary =>
    rename_i mode
    have hr := h.2 _ (List.mem_singleton_self _)
    rcases mode with rfl | rfl <;>
      simp_all [moveSentence, Sentence.drafted_mk, Move.drafted, Supposition.drafted,
        Consequence.draftedAny]
  case parts =>
    rename_i assign
    obtain ⟨first, more⟩ := PartsAssign.covered assign h.2
    simp [first, more]
  case consequence =>
    rename_i split
    have hr := h.2 _ (List.mem_singleton_self _)
    simp only [Text.drafted_cons, Bool.or_eq_false_iff] at hr ⊢
    exact ⟨Sentence.splitConsequence_covered split hr.1 hr.2.1, hr.2.2⟩
  case cases =>
    have hi := CasesAssign.covered ‹CasesAssign _ _ _ _ _ _ _ _ _›
      ((inheritCaseInduction_text_undrafted ..).1 h.2) fun _ mem => (List.not_mem_nil mem).elim
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted, Obligation.drafted?,
      Consequence.draftedAny, hi]
  case induction =>
    have hi := CasesAssign.covered ‹CasesAssign _ _ _ _ _ _ _ _ _›
      ((inheritCaseInduction_text_undrafted ..).1 h.2) fun _ mem => (List.not_mem_nil mem).elim
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted,
      Consequence.draftedAny, hi]
  case inversion =>
    have hi := CasesAssign.covered ‹CasesAssign _ _ _ _ _ _ _ _ _›
      ((inheritCaseInduction_text_undrafted ..).1 h.2) fun _ mem => (List.not_mem_nil mem).elim
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted, Obligation.drafted?,
      Consequence.draftedAny, hi]
  case computation =>
    have hi := CasesAssign.covered ‹CasesAssign _ _ _ _ _ _ _ _ _›
      ((inheritCaseInduction_text_undrafted ..).1 h.2) fun _ mem => (List.not_mem_nil mem).elim
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted, Obligation.drafted?,
      Consequence.draftedAny, hi]
  case simultaneous =>
    have hi := CasesAssign.covered ‹CasesAssign _ _ _ _ _ _ _ _ _›
      ((inheritCaseInduction_text_undrafted ..).1 h.2) fun _ mem => (List.not_mem_nil mem).elim
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted, Obligation.drafted?,
      Consequence.draftedAny, hi]
  case simultaneousParts =>
    have hi := CasesAssign.covered ‹CasesAssign _ _ _ _ _ _ _ _ _› h.2 fun _ mem => (List.not_mem_nil mem).elim
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted, Obligation.drafted?,
      Consequence.draftedAny, hi]
  case disjunction =>
    rename_i _ items
    have hi := DisjunctItems.covered items h.right.2
    have hd := h.left.1 _ (List.mem_singleton_self _) _ rfl
    simp_all [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted,
      Obligation.drafted?, Obligation.drafted, Consequence.draftedAny]
  case disjunctionOf =>
    rename_i _ _ items
    have hi := DisjunctItems.covered items h.right.2
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted, Obligation.drafted?,
      Consequence.draftedAny, hi]
  case propositionCases =>
    rename_i on _ _ items
    have hi := DisjunctItems.covered items h.right.2
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted_of_proposition on,
      Consequence.draftedAny, hi]
  case disjunctionViewed =>
    have items := (show DisjunctItems _ _ _ _ _ _ _ _ _ _ from ‹_›)
    have views := (show CaseContinuations _ _ _ from ‹_›)
    have hi := DisjunctItems.covered items (views.covered h.right.2)
    have hd := h.left.1 _ (List.mem_singleton_self _) _ rfl
    simp_all [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted,
      Obligation.drafted?, Obligation.drafted, Consequence.draftedAny]
  case disjunctionOfViewed =>
    have items := (show DisjunctItems _ _ _ _ _ _ _ _ _ _ from ‹_›)
    have views := (show CaseContinuations _ _ _ from ‹_›)
    have hi := DisjunctItems.covered items (views.covered h.right.2)
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted, Obligation.drafted?,
      Consequence.draftedAny, hi]
  case propositionCasesViewed =>
    have on := (show Split.proposition? _ = _ from ‹_›)
    have items := (show DisjunctItems _ _ _ _ _ _ _ _ _ _ from ‹_›)
    have views := (show CaseContinuations _ _ _ from ‹_›)
    have hi := DisjunctItems.covered items (views.covered h.right.2)
    simp [moveSentence, Sentence.drafted_mk, Move.drafted, Split.drafted_of_proposition on,
      Consequence.draftedAny, hi]
mutual

/-- A written discharge has no draft. -/
theorem Written.undrafted {J : Judgments} {sig : Signature} {aux : Auxiliaries} :
    ∀ {R : Replayable} {Γ : Context} {φ : Term} {d : Discharge} {proof : Skeleton},
      Written J sig aux R Γ φ d proof → d.drafted = false
  | _, _, _, _, _, .term => rfl
  | _, _, _, _, _, .block complete => complete.undrafted
  | _, _, _, _, _, .inspection _ => rfl
  | _, _, _, _, _, .citedContradiction _ => rfl

/-- A complete text has no draft: every reading reads the whole text, and reads no draft in it. -/
theorem CompleteAt.undrafted {J : Judgments} {sig : Signature} {aux : Auxiliaries} :
    ∀ {R : Replayable} {Γ : Context} {G : Term} {text : Text} {proof : Skeleton},
      CompleteAt J sig aux R Γ G text proof → text.drafted = false
  | _, _, _, _, _, .step m written continuations =>
    m.covered ⟨fun o mem d found => (written o mem d found).undrafted,
      fun c mem => (continuations c mem).undrafted⟩

end

/-- **Correspondence and completeness read off one derivation.** A proof's text that corresponds
and is complete, each by its own reading, corresponds and is complete by one: a complete text has
no draft, and a corresponding text with none is complete by its own reading. -/
theorem Corr.corrComplete_of_complete {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} (corr : Corr J sig aux Γ G text proof)
    (complete : Complete J sig aux Γ G text proof) : CorrComplete J sig aux Γ G text proof :=
  corr.complete_of_undrafted complete.undrafted

/-- **Completeness of the checker refusing drafts.** If a proof's text corresponds to the proof and
is complete for it, under `J`, the checker refusing drafts accepts some derivation, on trusted
claims each of which holds under `J`. -/
theorem checkDerivation_accepts_of_complete {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {Γ : Context} {G : Term} {text : Text} {proof : Skeleton}
    (corr : Corr J sig aux Γ G text proof) (complete : Complete J sig aux Γ G text proof) :
    ∃ d claims, checkDerivation sig aux Γ G text proof d (complete := true) = some claims ∧
      ∀ c ∈ claims, c.Holds J :=
  checkDerivation_accepts_complete (corr.corrComplete_of_complete complete)

/-- **The same on a certificate.** -/
theorem Certificate.check_accepts_of_complete {J : Judgments} {sig : Signature}
    {aux : Auxiliaries} {cert : Certificate} (how : TrustedClaim → Discharger)
    (suits : ∀ c, (⟨c, how c⟩ : Assertion).wellFormed = true)
    (corr : Corr J sig aux cert.context cert.goal cert.text cert.skeleton)
    (complete : Complete J sig aux cert.context cert.goal cert.text cert.skeleton) :
    ∃ (d : Derivation) (assertions : List Assertion),
      { cert with version := 1, derivation := d, assertions }.check sig aux (complete := true) =
        some assertions ∧ ∀ a ∈ assertions, a.claim.Holds J :=
  Certificate.check_accepts_complete how suits (corr.corrComplete_of_complete complete)

end ArtaSemantics
