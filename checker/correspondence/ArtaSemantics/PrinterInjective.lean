import ArtaSemantics.Printer

/-!
# The printer is injective

Two core texts that print alike are the same text (`Text.print_injective`), so that the round
trip, which requires the printed core text to be the source, pins down the core text the checker
read.
With formulas carried as their source text, matched to the core's terms by an elaboration that
gives one term for a text, the source determines the core text (`Text.print_determined`).

The proof decodes a print from its front. A sentence ends with `stop`, which nothing within it
prints outside a block, and a block is bracketed, so that a sentence is a prefix code; within a
sentence, each part's first token says which part it is, every list is closed by a comma, and an
optional part, absent, leaves the next token one that would not begin it. Each lemma below states
that for one part: its print, followed by a continuation that does not begin what the part could
still continue with, determines the part and the continuation. The parts that hold sentences,
through blocks, are proved together, by structural recursion on the core text.

## Adding a form

A form the core gains is a clause of the printer, beginning with a phrase of its own, and here
three local changes: its phrase in its part's class (`Phrase.moveKind` for a move,
`Phrase.splitKind` for a split, `opensReason` for a reason); its constructor in the `rcases`
patterns of its part's lemmas (`move_head` and `move_unique`, `split_head` and `split_unique`,
`reason_pf`); and its own case there, which decodes its slots in turn. Every other case refutes
it by its first token, by `simp` or by the kind lemma (`kind_eq`, `split_kind_eq`), so that no
other case changes. A slot that may be absent needs what follows it to begin with a token that
would not begin it.
-/

namespace ArtaSemantics

namespace Print

/-! ## Decoding from the front -/

/-- `r` is empty or begins with a token outside `C`. -/
def NotBegins (C : Token → Bool) (r : List Token) : Prop :=
  ∀ t r', r = t :: r' → C t = false

/-- `r` begins with a token in `C`. -/
def Begins (C : Token → Bool) (r : List Token) : Prop :=
  ∃ t r', r = t :: r' ∧ C t = true

/-- `p` is a prefix code: a print followed by anything determines the value printed and what
follows it. -/
def PrefixFree {α : Type} (p : α → List Token) : Prop :=
  ∀ a b r s, p a ++ r = p b ++ s → a = b ∧ r = s

/-- Nothing begins with no token. -/
theorem NotBegins.nil {C : Token → Bool} : NotBegins C [] := fun _ _ h => nomatch h

/-- A continuation begins with its first token. -/
theorem NotBegins.cons {C : Token → Bool} {t : Token} {r : List Token} (h : C t = false) :
    NotBegins C (t :: r) := by
  intro t' r' e
  cases e
  exact h

/-- A print that begins with a token of `D`, none of which is in `C`, does not begin with one of
`C`, whatever follows it. -/
theorem NotBegins.append_of_begins {C D : Token → Bool} {x : List Token} (r : List Token)
    (hx : Begins D x) (hDC : ∀ t, D t = true → C t = false) : NotBegins C (x ++ r) := by
  obtain ⟨t, x', rfl, ht⟩ := hx
  exact .cons (hDC t ht)

/-- A continuation that begins with a token of `D` does not begin with one of `C`, if none of
`D` is in `C`. -/
theorem NotBegins.of_begins {C D : Token → Bool} {r : List Token} (hr : Begins D r)
    (hDC : ∀ t, D t = true → C t = false) : NotBegins C r := by
  simpa using NotBegins.append_of_begins (x := r) [] hr hDC

/-- An optional slot that prints nothing or a print that begins with `D`, followed by a
continuation that does not begin with `C`, does not begin with `C`, if no token of `D` is. -/
theorem NotBegins.opt_append {α : Type} {C D : Token → Bool} {p : α → List Token}
    (hp : ∀ a, Begins D (p a)) (hDC : ∀ t, D t = true → C t = false) (a : Option α)
    {r : List Token} (hr : NotBegins C r) : NotBegins C (opt p a ++ r) := by
  cases a with
  | none => simpa [opt] using hr
  | some a => exact .append_of_begins r (hp a) hDC

/-- A continuation that begins with no token of `D` begins with none of `C ⊆ D`. -/
theorem NotBegins.mono {C D : Token → Bool} (hCD : ∀ t, C t = true → D t = true) {r : List Token}
    (hr : NotBegins D r) : NotBegins C r := fun t r' e => by
  have hd := hr t r' e
  cases hc : C t
  · rfl
  · simp [hCD t hc] at hd

/-- A print that begins with a token of `C` does, whatever follows it. -/
theorem Begins.append {C : Token → Bool} {x : List Token} (r : List Token) (hx : Begins C x) :
    Begins C (x ++ r) := by
  obtain ⟨t, x', rfl, ht⟩ := hx
  exact ⟨t, x' ++ r, rfl, ht⟩

/-- A print that begins with a token of `C` begins with one of any class containing `C`. -/
theorem Begins.mono {C D : Token → Bool} {x : List Token} (hx : Begins C x)
    (h : ∀ t, C t = true → D t = true) : Begins D x := by
  obtain ⟨t, x', rfl, ht⟩ := hx
  exact ⟨t, x', rfl, h t ht⟩

/-- A list of prefix codes, each beginning with a token of `C`, followed by a continuation that
does not begin with one, is decoded uniquely. -/
theorem flat_unique {α : Type} {p : α → List Token} {C : Token → Bool} (hp : PrefixFree p)
    (hC : ∀ a, Begins C (p a)) :
    ∀ (xs ys : List α) (r s : List Token), NotBegins C r → NotBegins C s →
      xs.flatMap p ++ r = ys.flatMap p ++ s → xs = ys ∧ r = s
  | [], [], r, s, _, _, h => by simpa using h
  | [], y :: ys, r, s, hr, _, h => by
    obtain ⟨t, rest, e, ht⟩ := hC y
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_assoc, e,
      List.cons_append] at h
    exact absurd (hr _ _ h) (by simp [ht])
  | x :: xs, [], r, s, _, hs, h => by
    obtain ⟨t, rest, e, ht⟩ := hC x
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, List.append_assoc, e,
      List.cons_append] at h
    exact absurd (hs _ _ h.symm) (by simp [ht])
  | x :: xs, y :: ys, r, s, hr, hs, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, rest⟩ := hp x y _ _ h
    obtain ⟨rfl, rfl⟩ := flat_unique hp hC xs ys r s hr hs rest
    exact ⟨rfl, rfl⟩

/-- An optional prefix code, each print beginning with a token of `C`, followed by a
continuation that does not begin with one, is decoded uniquely. -/
theorem opt_unique {α : Type} {p : α → List Token} {C : Token → Bool} (hp : PrefixFree p)
    (hC : ∀ a, Begins C (p a)) :
    ∀ (a b : Option α) (r s : List Token), NotBegins C r → NotBegins C s →
      opt p a ++ r = opt p b ++ s → a = b ∧ r = s
  | none, none, r, s, _, _, h => by simpa [opt] using h
  | none, some b, r, s, hr, _, h => by
    obtain ⟨t, rest, e, ht⟩ := hC b
    simp only [opt, List.nil_append, e, List.cons_append] at h
    exact absurd (hr _ _ h) (by simp [ht])
  | some a, none, r, s, _, hs, h => by
    obtain ⟨t, rest, e, ht⟩ := hC a
    simp only [opt, List.nil_append, e, List.cons_append] at h
    exact absurd (hs _ _ h.symm) (by simp [ht])
  | some a, some b, r, s, _, _, h => by
    obtain ⟨rfl, rfl⟩ := hp a b r s h
    exact ⟨rfl, rfl⟩

/-- A one-token print, injective, is a prefix code. -/
theorem single_pf {α : Type} {f : α → Token} (hf : ∀ a b, f a = f b → a = b) :
    PrefixFree (fun a => [f a]) := by
  intro a b r s h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  exact ⟨hf a b h.1, h.2⟩

/-- A name is a prefix code. -/
theorem name_pf : PrefixFree name := single_pf (f := Tok.name) fun _ _ h => by cases h; rfl

/-- A formula is a prefix code. -/
theorem formula_pf : PrefixFree formula := single_pf (f := Tok.formula) fun _ _ h => by cases h; rfl

/-! ## Lists -/

/-- A list's separator: `and` between items, or the comma that closes it. -/
def isSeparator (t : Token) : Bool := t == .punct .comma || t == .phrase .and

/-- A list closed by a comma and joined by `and`, of items each decoded uniquely when followed by
a separator, none of which begins with a comma or `and`, is a prefix code. -/
theorem andList_pf' {α : Type} {item : α → List Token}
    (hp : ∀ a b r s, Begins isSeparator r → Begins isSeparator s → item a ++ r = item b ++ s →
      a = b ∧ r = s)
    (hhead : ∀ a, Begins (fun t => t != .punct .comma && t != .phrase .and) (item a)) :
    PrefixFree (andList item) := by
  have head : ∀ a (r : List Token), ∃ t rest, item a ++ r = t :: rest ∧ t ≠ .punct .comma ∧
      t ≠ .phrase .and := fun a r => by
    obtain ⟨t, rest, e, ht⟩ := hhead a
    exact ⟨t, rest ++ r, by simp [e], by simpa using ht⟩
  intro xs
  induction xs with
  | nil =>
    intro ys r s h
    match ys, h with
    | [], h => simpa [andList] using h
    | [y], h =>
      obtain ⟨t, rest, e, ht, -⟩ := head y (.punct .comma :: s)
      simp only [andList, List.cons_append, List.nil_append, List.append_assoc, e,
        List.cons.injEq] at h
      exact absurd h.1.symm ht
    | y :: y' :: ys, h =>
      obtain ⟨t, rest, e, ht, -⟩ := head y (.phrase .and :: (andList item (y' :: ys) ++ s))
      simp only [andList, List.cons_append, List.nil_append, List.append_assoc, e,
        List.cons.injEq] at h
      exact absurd h.1.symm ht
  | cons x xs ih =>
    intro ys r s h
    match xs, ys, h, ih with
    | [], [], h, _ =>
      obtain ⟨t, rest, e, ht, -⟩ := head x (.punct .comma :: r)
      simp only [andList, List.cons_append, List.nil_append, List.append_assoc, e,
        List.cons.injEq] at h
      exact absurd h.1 ht
    | [], [y], h, _ =>
      simp only [andList, List.append_assoc, List.cons_append, List.nil_append] at h
      obtain ⟨rfl, rest⟩ := hp x y _ _ ⟨_, _, rfl, rfl⟩ ⟨_, _, rfl, rfl⟩ h
      simp only [List.cons.injEq, true_and] at rest
      exact ⟨rfl, rest⟩
    | [], y :: y' :: ys, h, _ =>
      simp only [andList, List.append_assoc, List.cons_append, List.nil_append] at h
      obtain ⟨-, h⟩ := hp x y _ _ ⟨_, _, rfl, rfl⟩ ⟨_, _, rfl, rfl⟩ h
      simp at h
    | x' :: xs, [], h, _ =>
      obtain ⟨t, rest, e, ht, -⟩ := head x (.phrase .and :: (andList item (x' :: xs) ++ r))
      simp only [andList, List.cons_append, List.nil_append, List.append_assoc, e,
        List.cons.injEq] at h
      exact absurd h.1 ht
    | x' :: xs, [y], h, _ =>
      simp only [andList, List.append_assoc, List.cons_append, List.nil_append] at h
      obtain ⟨-, h⟩ := hp x y _ _ ⟨_, _, rfl, rfl⟩ ⟨_, _, rfl, rfl⟩ h
      simp at h
    | x' :: xs, y :: y' :: ys, h, ih =>
      simp only [andList, List.append_assoc, List.cons_append] at h
      obtain ⟨rfl, rest⟩ := hp x y _ _ ⟨_, _, rfl, rfl⟩ ⟨_, _, rfl, rfl⟩ h
      simp only [List.cons.injEq, true_and] at rest
      obtain ⟨e, rfl⟩ := ih (y' :: ys) r s rest
      exact ⟨by rw [e], rfl⟩

/-- A list closed by a comma and joined by `and`, of prefix codes none of which begins with a
comma or `and`, is a prefix code. -/
theorem andList_pf {α : Type} {item : α → List Token} (hp : PrefixFree item)
    (hhead : ∀ a, Begins (fun t => t != .punct .comma && t != .phrase .and) (item a)) :
    PrefixFree (andList item) :=
  andList_pf' (fun a b r s _ _ h => hp a b r s h) hhead

/-- Names joined by `and`, followed by a token that is neither a name nor `and`, are decoded
uniquely. -/
theorem andNames_unique :
    ∀ (ns ms : List Lean.Name) (r s : List Token),
      NotBegins (fun t => (match t with | .name _ => true | _ => false) || t == .phrase .and) r →
      NotBegins (fun t => (match t with | .name _ => true | _ => false) || t == .phrase .and) s →
      andNames ns ++ r = andNames ms ++ s → ns = ms ∧ r = s
  | [], [], r, s, _, _, h => by simpa [andNames] using h
  | [], [m], r, s, hr, _, h => by
    simp only [andNames, List.nil_append, List.cons_append] at h
    exact absurd (hr _ _ h) (by simp)
  | [], m :: m' :: ms, r, s, hr, _, h => by
    simp only [andNames, List.nil_append, List.cons_append] at h
    exact absurd (hr _ _ h) (by simp)
  | [n], [], r, s, _, hs, h => by
    simp only [andNames, List.nil_append, List.cons_append] at h
    exact absurd (hs _ _ h.symm) (by simp)
  | n :: n' :: ns, [], r, s, _, hs, h => by
    simp only [andNames, List.nil_append, List.cons_append] at h
    exact absurd (hs _ _ h.symm) (by simp)
  | [n], [m], r, s, _, _, h => by
    simp only [andNames, List.cons_append, List.nil_append, List.cons.injEq, Tok.name.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | [n], m :: m' :: ms, r, s, hr, _, h => by
    simp only [andNames, List.cons_append, List.nil_append, List.cons.injEq, Tok.name.injEq] at h
    exact absurd (hr _ _ h.2) (by simp)
  | n :: n' :: ns, [m], r, s, _, hs, h => by
    simp only [andNames, List.cons_append, List.nil_append, List.cons.injEq, Tok.name.injEq] at h
    exact absurd (hs _ _ h.2.symm) (by simp)
  | n :: n' :: ns, m :: m' :: ms, r, s, hr, hs, h => by
    simp only [andNames, List.cons_append, List.cons.injEq, Tok.name.injEq, true_and] at h
    obtain ⟨rfl, rest⟩ := h
    obtain ⟨e, rfl⟩ := andNames_unique (n' :: ns) (m' :: ms) r s hr hs rest
    exact ⟨by rw [e], rfl⟩

/-! ## Token classes

What a print may begin with, by the part it is: what decides, at each point of a sentence, which
part comes next. -/

/-- Whether a token begins a reason. -/
def opensReason : Token → Bool
  | .word _ => true
  | .phrase p => p == .because || p == .by || p == .using || p == .applying || p == .unfolding || p == .byExtensionality
  | _ => false

/-- Whether a token is a name. -/
def isName : Token → Bool
  | .name _ => true
  | _ => false

/-- Whether a token begins a label. -/
def opensLabel : Token → Bool
  | .part _ | .condition _ | .factLabel _ | .display _ | .phrase .stepLabel => true
  | _ => false

/-- The phrases that begin a frame: aims, selectors, a remark, a step's label. -/
def _root_.ArtaSemantics.Phrase.opensFrame : Phrase → Bool
  | .toProveThat | .toProve | .toProveUniqueness | .toProveTheOtherDirection | .toDoThis
  | .inEachCase | .inEachRemainingCase | .inTheCases | .remark | .stepLabel
  | .andTheDesiredResultHoldsFor | .conditionImplication => true
  | _ => false

/-- Whether a token begins a frame. -/
def opensFrame : Token → Bool
  | .part _ | .condition _ | .factLabel _ | .display _ => true
  | .phrase p => p.opensFrame
  | _ => false

/-- Whether a token begins a discharge. -/
def opensDischarge : Token → Bool
  | .punct .assign | .indent | .draft | .implied | .phrase .byInspection |
      .phrase .byCitedContradiction => true
  | _ => false

/-- Whether a token begins an obligation: its first reason, or its discharge. -/
def opensObligation (t : Token) : Bool := opensReason t || opensDischarge t

/-- Whether a token begins a link: its relation, or its statement. -/
def opensLink : Token → Bool
  | .relation _ | .formula _ => true
  | _ => false

/-- The phrases that begin a claim's ending. -/
def _root_.ArtaSemantics.Phrase.opensEnding : Phrase → Bool
  | .asDesired | .aContradiction | .whichContradicts | .completingTheProof => true
  | _ => false

/-- Whether a token begins a claim's ending. -/
def opensEnding : Token → Bool
  | .phrase p => p.opensEnding
  | _ => false

/-- Whether a token is a colon, which begins a binding's type. -/
def isColon (t : Token) : Bool := t == .punct .colon

/-- Whether a token is a relation, which begins a binding's bound. -/
def isRelation : Token → Bool
  | .relation _ => true
  | _ => false

/-- Whether a token is `such that`, which begins a binding's property. -/
def isSuchThat (t : Token) : Bool := t == .phrase .suchThat

/-- Whether a token is `as the type`, which begins a binding's set read as a type. -/
def isAsTheType (t : Token) : Bool := t == .phrase .asTheType

/-- Whether a token is `∧`, which begins the further property after a binding's bound. -/
def isAndFurther (t : Token) : Bool := t == .phrase .andFurther

/-- Whether a token begins a binding's written types: a colon before the one type of all its
names, or `of the types` before each's. -/
def opensTypes (t : Token) : Bool := isColon t || t == .phrase .ofTheTypes || t == .phrase .nounSingular ||
  t == .phrase .nounPlural

/-- Whether a token continues a binding past its names: its types, bound, further property,
property, or set as a type. -/
def bindersTail (t : Token) : Bool :=
  opensTypes t || isRelation t || isAndFurther t || isSuchThat t || isAsTheType t

/-- Whether a token is a lead. -/
def isLead : Token → Bool
  | .lead _ => true
  | _ => false

/-- A list's item may not begin with what joins or closes the list. -/
def opensItem (t : Token) : Bool := t != .punct .comma && t != .phrase .and

/-! ## The parts of a sentence that hold no sentence -/

/-- A name is a list's item. -/
theorem name_head (n : Lean.Name) : Begins opensItem (name n) := ⟨_, _, rfl, rfl⟩

/-- A formula is a list's item. -/
theorem formula_head (t : Term) : Begins opensItem (formula t) := ⟨_, _, rfl, rfl⟩

/-- A list of names is a prefix code. -/
theorem names_pf : PrefixFree (andList name) := andList_pf name_pf name_head

/-- A list of formulas is a prefix code. -/
theorem formulas_pf : PrefixFree (andList formula) := andList_pf formula_pf formula_head

/-- What a reason names begins neither with a comma nor with `and`. -/
theorem cited_head (c : Cited) : Begins opensItem (cited c) := by
  rcases c with n | ns | (_ | f) | t <;> exact ⟨_, _, rfl, rfl⟩

/-- What a reason names is a prefix code. -/
theorem cited_pf : PrefixFree cited := by
  intro a b r s h
  rcases a with n | ns | (_ | f) | t <;> rcases b with m | ms | (_ | g) | u <;>
    simp only [cited, List.cons_append, List.nil_append, List.cons.injEq, Tok.name.injEq,
      Tok.phrase.injEq, Tok.formula.injEq, reduceCtorEq, false_and, Cited.result.injEq,
      Cited.definitionOf.injEq, Cited.inductionHypotheses.injEq, Cited.term.injEq,
      Option.some.injEq, true_and] at h ⊢
  · exact h
  · exact names_pf _ _ _ _ h
  · exact h
  · exact h
  · exact h

/-- A list of what a reason names is a prefix code. -/
theorem citedList_pf : PrefixFree (andList cited) := andList_pf cited_pf cited_head

/-- A fact an operation operates on begins neither with a comma nor with `and`. -/
theorem operand_head (o : Option Cited) : Begins opensItem (operand o) := by
  cases o with
  | none => exact ⟨_, _, rfl, rfl⟩
  | some c => exact cited_head c

/-- A fact an operation operates on is a prefix code. -/
theorem operand_pf : PrefixFree operand := by
  intro a b r s h
  cases a with
  | none =>
    cases b with
    | none => simpa [operand] using h
    | some c =>
      rcases c with n | ns | (_ | f) | t <;> simp [operand, cited] at h
  | some c =>
    cases b with
    | none => rcases c with n | ns | (_ | f) | t <;> simp [operand, cited] at h
    | some c' =>
      obtain ⟨rfl, rfl⟩ := cited_pf c c' r s h
      exact ⟨rfl, rfl⟩

/-- A place an unfolding is made begins neither with a comma nor with `and`. -/
theorem place_head (p : Option Lean.Name) : Begins opensItem (place p) := by
  cases p <;> exact ⟨_, _, rfl, rfl⟩

/-- A place an unfolding is made is a prefix code. -/
theorem place_pf : PrefixFree place := by
  intro a b r s h
  cases a <;> cases b <;> simp_all [place]

/-- A list of facts an operation operates on is a prefix code. -/
theorem operands_pf : PrefixFree (andList operand) := andList_pf operand_pf operand_head

/-- A list of places an unfolding is made is a prefix code. -/
theorem places_pf : PrefixFree (andList place) := andList_pf place_pf place_head

/-- A reason, before its move or after its claim, is a prefix code. -/
theorem reason_pf {cite : Phrase} (hc : cite = .by ∨ cite = .using) : PrefixFree (reason cite) := by
  intro a b r s h
  rcases hc with rfl | rfl <;>
  rcases a with w | p | xs | ⟨op, vs, os, on, selection⟩ | ⟨ns, _ | ps⟩ | _ <;>
    rcases b with w' | p' | xs' | ⟨op', vs', os', on', selection'⟩ | ⟨ns', _ | ps'⟩ | _ <;>
    simp only [reason, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq,
      Tok.phrase.injEq, Tok.formula.injEq, Tok.name.injEq, Tok.selection.injEq, Tok.word.injEq, reduceCtorEq,
      false_and, true_and, Reason.word.injEq, Reason.fact.injEq, Reason.cited.injEq,
      Reason.derived.injEq, Reason.unfolding.injEq] at h ⊢
  all_goals first
    | exact h
    | exact citedList_pf _ _ _ _ h
    | (obtain ⟨rfl, rfl, h₁⟩ := h
       obtain ⟨rfl, h₂⟩ := names_pf _ _ _ _ h₁
       obtain ⟨rfl, h₃⟩ := formulas_pf _ _ _ _ h₂
       simp only [List.cons.injEq, true_and] at h₃
       obtain ⟨rfl, rfl⟩ := operands_pf _ _ _ _ h₃
       simp)
    | (obtain ⟨rfl, h₁⟩ := andNames_unique _ _ _ _ (.cons rfl) (.cons rfl) h
       simp only [List.cons.injEq, true_and, reduceCtorEq, false_and, and_true,
         Option.some.injEq] at h₁ ⊢
       all_goals first | exact h₁ | exact places_pf _ _ _ _ h₁)

/-- A reason begins with a token that begins a reason. -/
theorem reason_head {cite : Phrase} (hc : cite = .by ∨ cite = .using) (x : Reason) :
    Begins opensReason (reason cite x) := by
  rcases hc with rfl | rfl <;> rcases x with w | p | xs | ⟨op, vs, os, on, selection⟩ | ⟨ns, _ | ps⟩ | _ <;>
    exact ⟨_, _, rfl, rfl⟩

/-- A sentence's reasons, followed by what begins no reason, are decoded uniquely. -/
theorem reasons_unique (xs ys : List Reason) (r s : List Token) (hr : NotBegins opensReason r)
    (hs : NotBegins opensReason s) (h : reasons xs ++ r = reasons ys ++ s) : xs = ys ∧ r = s :=
  flat_unique (reason_pf (.inl rfl)) (reason_head (.inl rfl)) xs ys r s hr hs h

/-- An obligation's own reasons, followed by what begins no reason, are decoded uniquely. -/
theorem ownReasons_unique (xs ys : List Reason) (r s : List Token) (hr : NotBegins opensReason r)
    (hs : NotBegins opensReason s) (h : ownReasons xs ++ r = ownReasons ys ++ s) :
    xs = ys ∧ r = s :=
  flat_unique (reason_pf (.inr rfl)) (reason_head (.inr rfl)) xs ys r s hr hs h

/-! ## Labels, bindings, and frames -/

/-- A label begins with a token that begins a label. -/
theorem label_head (l : Label) : Begins opensLabel (label l) := by
  cases l <;> exact ⟨_, _, rfl, rfl⟩

/-- A label is a prefix code. -/
theorem label_pf : PrefixFree label := by
  intro a b r s h
  cases a <;> cases b <;> simp_all [label]

/-- An optional label, followed by what begins none, is decoded uniquely. -/
theorem optLabel_unique (a b : Option Label) (r s : List Token) (hr : NotBegins opensLabel r)
    (hs : NotBegins opensLabel s) (h : opt label a ++ r = opt label b ++ s) : a = b ∧ r = s :=
  opt_unique label_pf label_head a b r s hr hs h

/-- What a naming clause names is a prefix code. -/
theorem labelName_pf : PrefixFree labelName := by
  intro a b r s h
  cases a <;> cases b <;> simp_all [labelName, labelName.label']

/-- A naming clause is a prefix code. -/
theorem calledSome_pf : PrefixFree (fun l => Tok.phrase .andCallThis :: labelName l) := by
  intro a b r s h
  simp only [List.cons_append, List.cons.injEq, true_and] at h
  exact labelName_pf a b r s h

/-- An optional naming clause, followed by what is not one, is decoded uniquely. -/
theorem called_unique (a b : Option Label) (r s : List Token)
    (hr : NotBegins (· == .phrase .andCallThis) r) (hs : NotBegins (· == .phrase .andCallThis) s)
    (h : called a ++ r = called b ++ s) : a = b ∧ r = s := by
  have := opt_unique calledSome_pf (C := (· == .phrase .andCallThis)) (fun _ => ⟨_, _, rfl, rfl⟩)
    a b r s hr hs
  cases a <;> cases b <;> exact this (by simpa [called, opt] using h)

/-- Tags a slot of a binding with the token that begins it. -/
theorem tagged_pf {α : Type} {tag : Token} {f : α → Token} (hf : ∀ a b, f a = f b → a = b) :
    PrefixFree (fun a => [tag, f a]) := by
  intro a b r s h
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  exact ⟨hf a b h.1, h.2⟩

/-- A binding's written types, followed by what begins none, are decoded uniquely. -/
theorem binderTypes_unique (a b : BinderTypes) (r s : List Token) (hr : NotBegins opensTypes r)
    (hs : NotBegins opensTypes s) (h : binderTypes a ++ r = binderTypes b ++ s) :
    a = b ∧ r = s := by
  cases a <;> cases b
  all_goals try cases ‹Bool›
  all_goals try cases ‹Bool›
  all_goals simp only [binderTypes, List.nil_append, List.cons_append, List.cons.injEq,
    Tok.formula.injEq, reduceCtorEq, false_and, true_and, BinderTypes.shared.injEq,
    BinderTypes.each.injEq, BinderTypes.noun.injEq, Tok.name.injEq, Bool.false_eq_true,
    Tok.phrase.injEq, ↓reduceIte] at h ⊢
  all_goals first
    | exact h
    | exact absurd (hr _ _ h) (by simp [opensTypes, isColon])
    | exact absurd (hs _ _ h.symm) (by simp [opensTypes, isColon])
    | exact formulas_pf _ _ _ _ h
    | obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := formulas_pf _ _ _ _ h
      exact ⟨⟨rfl, rfl⟩, rfl⟩

/-- What a binding introduces, followed by what does not continue it, is decoded uniquely: each slot
begins with its own tag, which no later slot and no continuation does. -/
theorem binders_unique (a b : Binders) (r s : List Token) (hr : NotBegins bindersTail r)
    (hs : NotBegins bindersTail s) (h : binders a ++ r = binders b ++ s) : a = b ∧ r = s := by
  obtain ⟨names, types, bound?, further?, property?, asType?⟩ := a
  obtain ⟨names', types', bound?', further?', property?', asType?'⟩ := b
  simp only [binders, List.append_assoc] at h
  have fInj : ∀ a b : Term, Tok.formula a = Tok.formula b → a = b := fun _ _ h => by cases h; rfl
  have pFurther : PrefixFree (fun q : Term => [Tok.phrase Phrase.andFurther, .formula q]) :=
    tagged_pf fInj
  have pProperty : PrefixFree (fun p : Term => [Tok.phrase Phrase.suchThat, .formula p]) :=
    tagged_pf fInj
  have pAs : PrefixFree (fun σ : Term => [Tok.phrase Phrase.asTheType, .formula σ]) :=
    tagged_pf fInj
  have pBound : PrefixFree (fun (b : Relation × Term) => [Tok.relation b.1, .formula b.2]) := by
    intro a b r s h
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Tok.relation.injEq,
      Tok.formula.injEq] at h
    exact ⟨Prod.ext h.1 h.2.1, h.2.2⟩
  -- Each slot begins with its own tag, which no later slot does.
  have tail : ∀ {C : Token → Bool}, (∀ t, C t = true → bindersTail t = true) →
      ∀ (r : List Token), NotBegins bindersTail r → NotBegins C r := fun hC _ hr =>
    NotBegins.mono hC hr
  have hAs : ∀ x (r : List Token), NotBegins bindersTail r → NotBegins isSuchThat
      (opt (fun σ => [Tok.phrase Phrase.asTheType, .formula σ]) x ++ r) := fun x r hr =>
    .opt_append (D := isAsTheType) (fun _ => ⟨_, _, rfl, rfl⟩)
      (fun t ht => by simp_all [isAsTheType, isSuchThat]) x
      (tail (fun t ht => by simp [bindersTail, ht]) r hr)
  have hProperty : ∀ x y (r : List Token), NotBegins bindersTail r → NotBegins isAndFurther
      (opt (fun p => [Tok.phrase Phrase.suchThat, .formula p]) x ++
        (opt (fun σ => [Tok.phrase Phrase.asTheType, .formula σ]) y ++ r)) := fun x y r hr =>
    .opt_append (D := isSuchThat) (fun _ => ⟨_, _, rfl, rfl⟩)
      (fun t ht => by simp_all [isSuchThat, isAndFurther]) x
      (.opt_append (D := isAsTheType) (fun _ => ⟨_, _, rfl, rfl⟩)
        (fun t ht => by simp_all [isAsTheType, isAndFurther]) y
        (tail (fun t ht => by simp [bindersTail, ht]) r hr))
  have hFurther : ∀ w x y (r : List Token), NotBegins bindersTail r → NotBegins isRelation
      (opt (fun q => [Tok.phrase Phrase.andFurther, .formula q]) w ++
        (opt (fun p => [Tok.phrase Phrase.suchThat, .formula p]) x ++
          (opt (fun σ => [Tok.phrase Phrase.asTheType, .formula σ]) y ++ r))) :=
    fun w x y r hr =>
    .opt_append (D := isAndFurther) (fun _ => ⟨_, _, rfl, rfl⟩)
      (fun t ht => by cases t <;> simp_all [isAndFurther, isRelation]) w
      (.opt_append (D := isSuchThat) (fun _ => ⟨_, _, rfl, rfl⟩)
        (fun t ht => by cases t <;> simp_all [isSuchThat, isRelation]) x
        (.opt_append (D := isAsTheType) (fun _ => ⟨_, _, rfl, rfl⟩)
          (fun t ht => by cases t <;> simp_all [isAsTheType, isRelation]) y
          (tail (fun t ht => by simp [bindersTail, ht]) r hr)))
  have hBound : ∀ v w x y (r : List Token), NotBegins bindersTail r → NotBegins opensTypes
      (opt (fun (b : Relation × Term) => [Tok.relation b.1, .formula b.2]) v ++
        (opt (fun q => [Tok.phrase Phrase.andFurther, .formula q]) w ++
          (opt (fun p => [Tok.phrase Phrase.suchThat, .formula p]) x ++
            (opt (fun σ => [Tok.phrase Phrase.asTheType, .formula σ]) y ++ r)))) :=
    fun v w x y r hr =>
    .opt_append (D := isRelation) (fun _ => ⟨_, _, rfl, rfl⟩)
      (fun t ht => by cases t <;> simp_all [opensTypes, isColon, isRelation]) v
      (.opt_append (D := isAndFurther) (fun _ => ⟨_, _, rfl, rfl⟩)
        (fun t ht => by simp_all [opensTypes, isColon, isAndFurther]) w
        (.opt_append (D := isSuchThat) (fun _ => ⟨_, _, rfl, rfl⟩)
          (fun t ht => by simp_all [opensTypes, isColon, isSuchThat]) x
          (.opt_append (D := isAsTheType) (fun _ => ⟨_, _, rfl, rfl⟩)
            (fun t ht => by simp_all [opensTypes, isColon, isAsTheType]) y
            (tail (fun t ht => by simp [bindersTail, ht]) r hr))))
  obtain ⟨rfl, h₁⟩ := names_pf _ _ _ _ h
  obtain ⟨rfl, h₂⟩ := binderTypes_unique _ _ _ _ (hBound _ _ _ _ _ hr) (hBound _ _ _ _ _ hs) h₁
  obtain ⟨rfl, h₃⟩ := opt_unique pBound (C := isRelation) (fun _ => ⟨_, _, rfl, rfl⟩) _ _ _ _
    (hFurther _ _ _ _ hr) (hFurther _ _ _ _ hs) h₂
  obtain ⟨rfl, h₄⟩ := opt_unique pFurther (C := isAndFurther) (fun _ => ⟨_, _, rfl, rfl⟩) _ _ _ _
    (hProperty _ _ _ hr) (hProperty _ _ _ hs) h₃
  obtain ⟨rfl, h₅⟩ := opt_unique pProperty (C := isSuchThat) (fun _ => ⟨_, _, rfl, rfl⟩) _ _ _ _
    (hAs _ _ hr) (hAs _ _ hs) h₄
  obtain ⟨rfl, rfl⟩ := opt_unique pAs (C := isAsTheType) (fun _ => ⟨_, _, rfl, rfl⟩) _ _ _ _
    (tail (fun t ht => by simp [bindersTail, ht]) _ hr)
    (tail (fun t ht => by simp [bindersTail, ht]) _ hs) h₅
  exact ⟨rfl, rfl⟩

/-- What a claim holds under, followed by what is not `if`, is decoded uniquely. -/
theorem under_unique (a b : Binders) (r s : List Token) (hr : NotBegins (· == .phrase .if) r)
    (hs : NotBegins (· == .phrase .if) s) (h : under a ++ r = under b ++ s) : a = b ∧ r = s := by
  have thenTail : ∀ r : List Token, NotBegins bindersTail (.phrase .then :: r) := fun _ =>
    .cons (by simp [bindersTail, opensTypes, isColon, isRelation, isAndFurther, isSuchThat,
      isAsTheType])
  unfold under at h
  split at h <;> split at h
  · rename_i ha hb
    exact ⟨ha.trans hb.symm, by simpa using h⟩
  · simp only [List.nil_append, List.cons_append] at h
    exact absurd (hr _ _ h) (by simp)
  · simp only [List.nil_append, List.cons_append] at h
    exact absurd (hs _ _ h.symm) (by simp)
  · simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h'⟩ := binders_unique _ _ _ _ (thenTail r) (thenTail s) h
    simp only [List.cons.injEq, true_and] at h'
    exact ⟨rfl, h'⟩

/-- What an induction generalizes, followed by what continues neither it nor a binding, is
decoded uniquely. -/
theorem generalized_unique (a b : Binders) (r s : List Token)
    (hr : NotBegins (fun t => t == .phrase .forEvery || bindersTail t) r)
    (hs : NotBegins (fun t => t == .phrase .forEvery || bindersTail t) s)
    (h : generalized a ++ r = generalized b ++ s) : a = b ∧ r = s := by
  have tail : ∀ {r : List Token}, NotBegins (fun t => t == .phrase .forEvery || bindersTail t) r →
      NotBegins bindersTail r := fun hr => NotBegins.mono (fun t ht => by simp [ht]) hr
  unfold generalized at h
  split at h <;> split at h
  · rename_i ha hb
    exact ⟨ha.trans hb.symm, by simpa using h⟩
  · simp only [List.nil_append, List.cons_append] at h
    exact absurd (hr _ _ h) (by simp)
  · simp only [List.nil_append, List.cons_append] at h
    exact absurd (hs _ _ h.symm) (by simp)
  · simp only [List.cons_append, List.cons.injEq, true_and] at h
    exact binders_unique _ _ _ _ (tail hr) (tail hs) h

/-- Whether a token continues what a sentence completes: `of` or `that` after `completing the
proof`, or, after an implication's end, the `, completing the proof` that ends the whole proof
too (`Completed.implicationAndProof`). -/
def continuesCompleted (t : Token) : Bool :=
  t == .phrase .of || t == .phrase .that || t == .phrase .completingTheProof

/-- What a sentence completes, followed by what does not continue it, is decoded uniquely. -/
theorem completed_unique (a b : Completed) (r s : List Token)
    (hr : NotBegins continuesCompleted r) (hs : NotBegins continuesCompleted s)
    (h : completed a ++ r = completed b ++ s) : a = b ∧ r = s := by
  have labelTail : ∀ (l : Label) (r : List Token), ∃ t r', label l ++ r = t :: r' ∧
      opensLabel t = true := fun l r => by
    obtain ⟨t, r', e, ht⟩ := label_head l
    exact ⟨t, r' ++ r, by simp [e], ht⟩
  cases a <;> cases b <;>
    simp only [completed, List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq,
      Tok.phrase.injEq, reduceCtorEq, false_and, true_and, Completed.part.injEq,
      Completed.implication.injEq, Completed.implicationAndProof.injEq, Completed.statement.injEq,
      Tok.formula.injEq] at h ⊢
  all_goals first
    | exact h
    | exact absurd (hr _ _ h) (by simp [continuesCompleted])
    | exact absurd (hs _ _ h.symm) (by simp [continuesCompleted])
    | exact label_pf _ _ _ _ h
    | (obtain ⟨rfl, h'⟩ := label_pf _ _ _ _ h
       simp only [List.cons.injEq, true_and] at h'
       obtain ⟨rfl, h''⟩ := label_pf _ _ _ _ h'
       first
         | exact ⟨⟨rfl, rfl⟩, by simpa using h''⟩
         | exact absurd (hr _ _ h'') (by simp [continuesCompleted])
         | exact absurd (hs _ _ h''.symm) (by simp [continuesCompleted]))
    | (exfalso
       obtain ⟨t, r', e, ht⟩ := labelTail _ _
       first | rw [e] at h | rw [← e] at h
       simp only [List.cons.injEq] at h
       first
         | (rw [← h.1] at ht; simp [opensLabel] at ht)
         | (rw [h.1] at ht; simp [opensLabel] at ht))

/-- A case's pattern, followed by what is neither a name nor `naming`, is decoded uniquely. -/
theorem pattern_unique (c c' : Option Lean.Name) (ns ns' : List Lean.Name) (r s : List Token)
    (hr : NotBegins (fun t => isName t || t == .phrase .naming) r)
    (hs : NotBegins (fun t => isName t || t == .phrase .naming) s)
    (h : pattern c ns ++ r = pattern c' ns' ++ s) : c = c' ∧ ns = ns' ∧ r = s := by
  -- Names in a row, followed by no name, are decoded uniquely.
  have names : ∀ (ns ns' : List Lean.Name) (r s : List Token),
      NotBegins (fun t => isName t || t == .phrase .naming) r →
      NotBegins (fun t => isName t || t == .phrase .naming) s →
      ns.map Tok.name ++ r = ns'.map Tok.name ++ s → ns = ns' ∧ r = s := by
    intro ns
    induction ns with
    | nil =>
      intro ns' r s hr hs h
      cases ns' with
      | nil => simpa using h
      | cons n' ns' =>
        simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
        exact absurd (hr _ _ h) (by simp [isName])
    | cons n ns ih =>
      intro ns' r s hr hs h
      cases ns' with
      | nil =>
        simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
        exact absurd (hs _ _ h.symm) (by simp [isName])
      | cons n' ns' =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq, Tok.name.injEq] at h
        obtain ⟨rfl, h'⟩ := h
        obtain ⟨rfl, rfl⟩ := ih ns' r s hr hs h'
        exact ⟨rfl, rfl⟩
  match c, c', ns, ns', h with
  | none, none, [], [], h => exact ⟨rfl, rfl, by simpa [pattern] using h⟩
  | none, none, [], _ :: _, h =>
    simp only [pattern, List.nil_append, List.cons_append] at h
    exact absurd (hr _ _ h) (by simp)
  | none, none, _ :: _, [], h =>
    simp only [pattern, List.nil_append, List.cons_append] at h
    exact absurd (hs _ _ h.symm) (by simp)
  | none, none, n :: ns, n' :: ns', h =>
    simp only [pattern, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨e, rfl⟩ := names (n :: ns) (n' :: ns') r s hr hs (by simpa using h)
    exact ⟨rfl, e, rfl⟩
  | none, some c', [], ns', h =>
    simp only [pattern, List.nil_append, List.cons_append] at h
    exact absurd (hr _ _ h) (by simp [isName])
  | some c, none, ns, [], h =>
    simp only [pattern, List.nil_append, List.cons_append] at h
    exact absurd (hs _ _ h.symm) (by simp [isName])
  | none, some c', _ :: _, ns', h => simp [pattern] at h
  | some c, none, ns, _ :: _, h => simp [pattern] at h
  | some c, some c', ns, ns', h =>
    simp only [pattern, List.cons_append, List.cons.injEq, Tok.name.injEq] at h
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨rfl, rfl⟩ := names ns ns' r s hr hs h'
    exact ⟨rfl, rfl, rfl⟩

/-- A frame begins with a token that begins a frame. -/
theorem frame_head (f : Frame) : Begins opensFrame (frame f) := by
  rcases f with l | a | s | _ | c | _
  · cases l <;> exact ⟨_, _, rfl, rfl⟩
  · cases a <;> exact ⟨_, _, rfl, rfl⟩
  · rcases s with (_ | _) | ps | ⟨headPattern, rest⟩ <;> exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩

/-- A frame is a prefix code. -/
theorem frame_pf : PrefixFree frame := by
  have patterns : PrefixFree (andList (fun p : Lean.Name × List Lean.Name => pattern (some p.1) p.2)) :=
    andList_pf' (fun a b r s hr hs h => by
      have follows {ts : List Token} (h : Begins isSeparator ts) :
          NotBegins (fun t => isName t || t == .phrase .naming) ts :=
        NotBegins.of_begins h fun t ht => by
          simp only [isSeparator, Bool.or_eq_true, beq_iff_eq] at ht
          rcases ht with rfl | rfl <;> rfl
      obtain ⟨same, fields, tail⟩ := pattern_unique _ _ _ _ r s (follows hr) (follows hs) h
      exact ⟨Prod.ext (Option.some.inj same) fields, tail⟩)
      (fun p => ⟨_, _, rfl, rfl⟩)
  intro a b r s h
  rcases a with (c | f | n | c | k) | (p | (c | f | n | c | k) | _ | _ | _) | ((_ | _) | ps | ⟨headPattern, rest⟩) | _ |
      (t | t) | _ <;>
    rcases b with (c' | f' | n' | c' | k') | (p' | (c' | f' | n' | c' | k') | _ | _ | _) |
      ((_ | _) | ps' | ⟨headPattern2, rest'⟩) | _ | (t' | t') | _ <;>
    simp only [frame, label, aim, selector, inductionClause, List.cons_append, List.nil_append,
      List.cons.injEq,
      Tok.phrase.injEq, Tok.formula.injEq, Tok.part.injEq, Tok.factLabel.injEq,
      Tok.display.injEq, Tok.condition.injEq, reduceCtorEq, false_and, true_and,
      Frame.label.injEq, Frame.aim.injEq, Frame.scope.injEq, Label.part.injEq, Label.fact.injEq,
      Label.display.injEq, Label.condition.injEq, Label.step.injEq, Aim.goal.injEq,
      Aim.label.injEq, CaseSelector.named.injEq, CaseSelector.constructors.injEq, Frame.inductionHypothesis.injEq,
      InductionClause.smallerValuesOf.injEq, InductionClause.value.injEq] at h ⊢
  all_goals first
    | exact h
    | exact formulas_pf _ _ _ _ h
    | (obtain ⟨same, tail⟩ := patterns _ _ _ _ h
       obtain ⟨sameFirst, sameRest⟩ := List.cons.inj same
       exact ⟨⟨sameFirst, sameRest⟩, tail⟩)
    | (cases ps with
        | nil => cases rest' <;> simp [andList, pattern] at h
        | cons p ps => cases ps <;> cases rest' <;> simp [andList, pattern, formula] at h)
    | (cases ps' with
        | nil => cases rest <;> simp [andList, pattern] at h
        | cons p ps => cases ps <;> cases rest <;> simp [andList, pattern, formula] at h)

/-- A sentence's frames, followed by what begins no frame, are decoded uniquely. -/
theorem frames_unique (xs ys : List Frame) (r s : List Token) (hr : NotBegins opensFrame r)
    (hs : NotBegins opensFrame s) (h : frames xs ++ r = frames ys ++ s) : xs = ys ∧ r = s :=
  flat_unique frame_pf frame_head xs ys r s hr hs h

/-- An optional lead, followed by what is no lead, is decoded uniquely. -/
theorem lead_unique (a b : Option String) (r s : List Token) (hr : NotBegins isLead r)
    (hs : NotBegins isLead s) (h : lead a ++ r = lead b ++ s) : a = b ∧ r = s :=
  opt_unique (p := fun w => [Tok.lead w]) (single_pf fun _ _ h => by cases h; rfl)
    (fun _ => ⟨_, _, rfl, rfl⟩) a b r s hr hs (by cases a <;> cases b <;> simpa [lead, opt] using h)

/-- An optional witness, followed by what is not `taking`, is decoded uniquely. -/
theorem witness_unique (a b : Option (Lean.Name × Term)) (r s : List Token)
    (hr : NotBegins (· == .phrase .taking) r) (hs : NotBegins (· == .phrase .taking) s)
    (h : witness a ++ r = witness b ++ s) : a = b ∧ r = s := by
  rcases a with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, u⟩ <;>
    simp only [witness, List.nil_append, List.cons_append, List.cons.injEq, Tok.name.injEq,
      Tok.formula.injEq, true_and, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h ⊢
  · exact h
  · exact absurd (hr _ _ h) (by simp)
  · exact absurd (hs _ _ h.symm) (by simp)
  · exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- A link's optional relation, followed by what is no relation, is decoded uniquely. -/
theorem relation_unique (a b : Option Relation) (r s : List Token) (hr : NotBegins isRelation r)
    (hs : NotBegins isRelation s) (h : relation a ++ r = relation b ++ s) : a = b ∧ r = s :=
  opt_unique (p := fun r => [Tok.relation r]) (single_pf fun _ _ h => by cases h; rfl)
    (fun _ => ⟨_, _, rfl, rfl⟩) a b r s hr hs
    (by cases a <;> cases b <;> simpa [relation, opt] using h)

/-- A case of a stated motive is decoded uniquely: its start is a formula, the value after `j` a
name and `+ 1`. -/
theorem motiveCase_unique (a b : MotiveCase) (r s : List Token)
    (h : motiveCase a ++ r = motiveCase b ++ s) : a = b ∧ r = s := by
  cases a <;> cases b <;> simp_all [motiveCase]

/-- A block a replay names, by its label or number, is one token for one block. -/
theorem block_inj {b b' : Lean.Name} {p p' : Bool} (h : block b p = block b' p') :
    b = b' ∧ p = p' := by
  cases p <;> cases p' <;> simp_all [block]

/-- How a replay names its block is a prefix code. -/
theorem replay_pf : PrefixFree replay := by
  intro a b r s h
  rcases a with _ | _ | ⟨x, p⟩ | ⟨x, p⟩ <;> rcases b with _ | _ | ⟨y, q⟩ | ⟨y, q⟩ <;>
    simp only [replay, List.cons_append, List.cons.injEq, Tok.phrase.injEq, reduceCtorEq,
      false_and, true_and] at h
  all_goals first
    | exact ⟨rfl, h⟩
    | (obtain ⟨e, rfl⟩ := h
       obtain ⟨rfl, rfl⟩ := block_inj e
       exact ⟨rfl, rfl⟩)

/-- Pairs are determined by their first and their second components. -/
theorem map_fst_snd_inj {α β : Type} :
    ∀ {l₁ l₂ : List (α × β)}, l₁.map (·.1) = l₂.map (·.1) → l₁.map (·.2) = l₂.map (·.2) →
      l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | (a, b) :: l₁, (a', b') :: l₂, h, h' => by
    simp only [List.map_cons, List.cons.injEq] at h h'
    rw [h.1, h'.1, map_fst_snd_inj h.2 h'.2]

/-- The substitution a replay states is a prefix code. -/
theorem stated_pf : PrefixFree stated := by
  intro a b r s h
  cases a with
  | nil => cases b <;> simp_all [stated]
  | cons p ps =>
    cases b with
    | nil => simp [stated] at h
    | cons q qs =>
      simp only [stated, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨e₁, h₁⟩ := formulas_pf _ _ _ _ h
      simp only [List.cons.injEq, true_and] at h₁
      obtain ⟨e₂, rfl⟩ := names_pf _ _ _ _ h₁
      exact ⟨map_fst_snd_inj e₁ e₂, rfl⟩

/-- A premise a case states, followed by a separator of its list, is decoded uniquely. -/
theorem premise_pf (a b : Option Label × Term) (r s : List Token) (hr : Begins isSeparator r)
    (hs : Begins isSeparator s) (h : premise a ++ r = premise b ++ s) : a = b ∧ r = s := by
  obtain ⟨l, p⟩ := a
  obtain ⟨l', p'⟩ := b
  simp only [premise, List.cons_append, List.cons.injEq, Tok.formula.injEq] at h
  obtain ⟨rfl, h'⟩ := h
  have notCalled : ∀ {r : List Token}, Begins isSeparator r →
      NotBegins (· == .phrase .andCallThis) r := by
    rintro r ⟨t, r', rfl, ht⟩ t' r'' e
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, -⟩ := e
    simp only [isSeparator, Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht with rfl | rfl <;> rfl
  obtain ⟨rfl, rfl⟩ := called_unique l l' r s (notCalled hr) (notCalled hs) h'
  exact ⟨rfl, rfl⟩

/-- A premise begins neither with a comma nor with `and`. -/
theorem premise_item (p : Option Label × Term) : Begins opensItem (premise p) := by
  obtain ⟨_, p⟩ := p
  exact ⟨_, _, rfl, rfl⟩

/-- The premises a case states, followed by what is not `where`, are decoded uniquely. -/
theorem premises_unique (a b : List (Option Label × Term)) (r s : List Token)
    (hr : NotBegins (· == .phrase .where) r) (hs : NotBegins (· == .phrase .where) s)
    (h : premises a ++ r = premises b ++ s) : a = b ∧ r = s := by
  have pf := andList_pf' premise_pf premise_item
  cases a <;> cases b <;>
    simp only [premises, List.nil_append, List.cons_append, List.cons.injEq, true_and] at h
  · exact ⟨rfl, h⟩
  · exact absurd (hr _ _ h) (by simp)
  · exact absurd (hs _ _ h.symm) (by simp)
  · exact pf _ _ _ _ h

/-- A substitution, `e for x`, is a prefix code. -/
theorem substitution_pf : PrefixFree substitution := by
  intro a b r s h
  obtain ⟨e, x⟩ := a
  obtain ⟨e', x'⟩ := b
  simp only [substitution, List.cons_append, List.nil_append, List.cons.injEq,
    Tok.formula.injEq, true_and] at h
  exact ⟨Prod.ext h.1 h.2.1, h.2.2⟩

/-- A list of substitutions is a prefix code. -/
theorem substitutions_pf : PrefixFree (andList substitution) :=
  andList_pf substitution_pf fun _ => ⟨_, _, rfl, rfl⟩

/-! ## Obligations nothing needs -/

/-- An obligation is nothing at all exactly when it has no reasons and nothing discharges it. -/
theorem isNothing_iff (ob : Obligation) : ob.isNothing = true ↔ ob = .mk [] .implied := by
  obtain ⟨_ | ⟨r, rs⟩, d⟩ := ob <;> cases d <;> simp [Obligation.isNothing]

/-- An obligation is `We show p`'s exactly when it holds by definition, discharged by nothing. -/
theorem restatesByDefinition_iff (ob : Obligation) :
    ob.restatesByDefinition = true ↔ ob = .mk [.word .definition] .implied := by
  obtain ⟨_ | ⟨r, _ | ⟨r', rs⟩⟩, d⟩ := ob <;> cases d <;>
    simp [Obligation.restatesByDefinition]
  all_goals rcases r with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ <;> simp

/-! ## How the recursive parts begin -/

/-- The kinds of moves, by what their prints begin with: a definition's three forms begin alike. -/
inductive MoveKind where
  | claim | bind | bindEach | suffices | witness | define | suppose | substitute | split | close | similarly
  | ifDesired | shown | block
  deriving DecidableEq

/-- The kind of a move. -/
def _root_.ArtaSemantics.Move.kind : Move → MoveKind
  | .claim _ => .claim
  | .bind .. => .bind
  | .bindEach .. => .bindEach
  | .suffices .. => .suffices
  | .witness .. => .witness
  | .define .. | .defineBy .. | .defineUnique .. => .define
  | .suppose .. => .suppose
  | .substitute .. => .substitute
  | .split _ => .split
  | .close .. => .close
  | .similarly .. => .similarly
  | .ifDesired .. => .ifDesired
  | .shown .. => .shown
  | .block .. => .block

/-- The kind of move a print beginning with a phrase is. -/
def _root_.ArtaSemantics.Phrase.moveKind : Phrase → Option MoveKind
  | .if | .asDesired | .aContradiction | .whichContradicts | .completingTheProof => some .claim
  | .let | .choose => some .bind
  | .forEach => some .bindEach
  | .weNeedToShow | .itRemainsToShow | .itSufficesToShow => some .suffices
  | .take => some .witness
  | .define => some .define
  | .suppose | .supposeForAContradictionThat | .withoutLossOfGeneralitySuppose | .firstSuppose
  | .converselySuppose => some .suppose
  | .substituting => some .substitute
  | .weUseInductionOn | .weUseStrongInductionOn | .weConsiderTheCasesOf | .weConsiderHow
  | .weProveTheFollowingSimultaneouslyByInductionOn
  | .weConsiderTheCases | .statedInductionOn | .case | .motiveCase => some .split
  | .thisCompletesTheProof | .thisContradicts | .thisIsTheDesiredResult => some .close
  | .similarly | .bySymmetry | .asIn | .byTheArgumentFor => some .similarly
  | .ifDesired => some .ifDesired
  | .weHaveShownThat => some .shown
  | _ => none

/-- The kind of move a print beginning with a token is, if a move's print can begin with it. -/
def kindOf : Token → Option MoveKind
  | .phrase p => p.moveKind
  | .relation _ | .formula _ | .punct .lparen => some .claim
  | .indent => some .block
  | _ => none

/-- A discharge begins with a token that begins one. -/
theorem discharge_head (d : Discharge) : Begins opensDischarge (discharge d) := by
  cases d <;> exact ⟨_, _, rfl, rfl⟩

/-- An obligation begins with a token that begins one. -/
theorem obligation_head (ob : Obligation) : Begins opensObligation (obligation ob) := by
  obtain ⟨_ | ⟨x, rs⟩, d⟩ := ob
  · exact (discharge_head d).mono fun t ht => by simp [opensObligation, ht]
  · simp only [obligation, ownReasons, List.flatMap_cons, List.append_assoc]
    exact ((reason_head (.inr rfl) x).append _).mono fun t ht => by simp [opensObligation, ht]

/-- An optional obligation prints nothing, or begins with a token that begins one. -/
theorem optObligation_head (ob? : Option Obligation) :
    optObligation ob? = [] ∨ Begins opensObligation (optObligation ob?) := by
  cases ob? with
  | none => exact .inl rfl
  | some ob => exact .inr (obligation_head ob)

/-- A link begins with its relation or its statement. -/
theorem link_head (l : Link) : Begins opensLink (link l) := by
  obtain ⟨_ | r, statement, w, ⟨rs, d⟩⟩ := l <;> exact ⟨_, _, rfl, rfl⟩

/-- A claim's ending begins with a token that begins one. -/
theorem ending_head (e : Ending) : Begins opensEnding (ending e) := by
  rcases e with _ | ⟨_ | ⟨x, xs⟩, ob⟩ | what <;> exact ⟨_, _, rfl, rfl⟩

/-- Whether a token begins a claim: its binders, its first link, its ending, or its own
consequences. -/
def opensChain (t : Token) : Bool :=
  t == .phrase .if || opensLink t || opensEnding t || t == .punct .lparen

/-- A claim prints nothing, or begins with a token that begins a claim. -/
theorem chain_head (c : Chain) : chain c = [] ∨ Begins opensChain (chain c) := by
  obtain ⟨xs, ls, e, cs⟩ := c
  unfold chain
  by_cases hxs : xs = { names := [] }
  · simp only [under, hxs, ite_true, List.nil_append]
    subst hxs
    cases ls with
    | cons l ls =>
      simp only [links, List.append_assoc]
      exact .inr ((link_head l).append _ |>.mono fun t ht => by simp [opensChain, ht])
    | nil =>
      cases e with
      | some e =>
        simp only [links, optEnding, List.nil_append]
        exact .inr ((ending_head e).append _ |>.mono fun t ht => by simp [opensChain, ht])
      | none =>
        cases cs with
        | nil => exact .inl rfl
        | cons c cs => exact .inr ⟨_, _, rfl, by simp [opensChain]⟩
  · simp only [under, hxs, ite_false]
    exact .inr ⟨_, _, rfl, by simp [opensChain]⟩

/-- A token that begins a claim begins a claim's move. -/
theorem kindOf_opensChain {t : Token} (h : opensChain t = true) : kindOf t = some .claim := by
  cases t <;> simp_all [opensChain, opensLink, opensEnding, kindOf]
  rename_i p
  cases p <;> simp_all [Phrase.opensEnding, Phrase.moveKind]

/-- A move prints nothing, as a claim of nothing does, or begins with a token of its kind. -/
theorem move_head (m : Move) :
    (move m = [] ∧ m.kind = .claim) ∨ ∃ t rest, move m = t :: rest ∧ kindOf t = some m.kind := by
  rcases m with c | ⟨xs, _ | ob⟩ | ⟨indices, xs, pointwise, ob⟩ | ⟨q, ob, _ | _⟩ | ⟨ts, tob?⟩ | ⟨x, τ?, t, ob?⟩ |
    ⟨x, τ, spec, ob⟩ | ⟨x, τ, spec, ob⟩ | ⟨p, _ | n | ⟨ob, caseName?⟩ | _ | ob | (_ | _) | l⟩ | ⟨ps, ob⟩ | sp |
    ⟨e, ob?⟩ | ⟨_ | _ | b | b, st, ψ, e?⟩ | ⟨xs, ob⟩ | ⟨ls, e?⟩ | body
  · rcases chain_head c with e | ⟨t, rest, e, ht⟩
    · exact .inl ⟨e, rfl⟩
    · exact .inr ⟨t, rest, e, kindOf_opensChain ht⟩
  all_goals try (exact .inr ⟨_, _, rfl, rfl⟩)
  · unfold move; split <;> exact .inr ⟨_, _, rfl, rfl⟩
  · rcases sp with ⟨x, _ | ⟨r, name?⟩ | c, g⟩ | ⟨x, p?⟩ | ⟨y, cl⟩ | e | ⟨ls, ob⟩ | ⟨st, kn, sta⟩ |
      ⟨c?, ns, l?, ps, body⟩ | k
    all_goals try (exact .inr ⟨_, _, rfl, rfl⟩)
    unfold move split; split <;> exact .inr ⟨_, _, rfl, rfl⟩
  · rcases e with _ | ⟨xs, ob'⟩ | what <;> exact .inr ⟨_, _, rfl, rfl⟩

/-! ## What follows each part of a sentence -/

/-- A sentence's end, or a consequence: what follows a move. -/
def endsMove (t : Token) : Bool := t == .phrase .so || t == .stop

/-- What follows a claim: what follows a move, or the end of a consequence's own consequences. -/
def endsChain (t : Token) : Bool := t == .phrase .so || t == .stop || t == .punct .rparen

/-- A token that begins a move begins no frame, reason, or lead, and ends nothing. -/
theorem kindOf_classes {t : Token} {k : MoveKind} (h : kindOf t = some k) :
    opensFrame t = false ∧ opensReason t = false ∧ isLead t = false ∧ endsChain t = false ∧
      t ≠ .dedent := by
  cases t <;> simp_all [kindOf, opensFrame, opensReason, isLead, endsChain]
  all_goals first
    | (rename_i p; cases p <;> simp_all [Phrase.moveKind, Phrase.opensFrame])
    | (rename_i p; cases p <;> simp_all)

/-- A token that begins a reason begins no frame, lead, move, or claim, and ends nothing. -/
theorem opensReason_classes {t : Token} (h : opensReason t = true) :
    opensFrame t = false ∧ isLead t = false ∧ endsChain t = false ∧ kindOf t = none ∧
      opensChain t = false := by
  cases t <;> simp_all [opensReason, opensFrame, isLead, endsChain, kindOf, opensChain, opensLink,
    opensEnding]
  rename_i p
  cases p <;> simp_all [Phrase.opensFrame, Phrase.moveKind, Phrase.opensEnding]

/-- A token that ends a claim begins nothing. -/
theorem endsChain_classes {t : Token} (h : endsChain t = true) :
    opensFrame t = false ∧ isLead t = false ∧ opensReason t = false ∧ kindOf t = none ∧
      opensChain t = false ∧ opensObligation t = false ∧ bindersTail t = false ∧
      continuesCompleted t = false ∧ opensLink t = false ∧ opensEnding t = false := by
  simp only [endsChain, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> decide

/-- What follows a move begins a consequence or ends the sentence. -/
theorem afterMove (cs : List Consequence) (r : List Token) :
    Begins endsMove (consequences cs ++ .stop :: r) := by
  cases cs with
  | nil => exact ⟨_, _, rfl, rfl⟩
  | cons c cs =>
    obtain ⟨rs, ch⟩ := c
    exact ⟨_, _, rfl, rfl⟩

/-- What follows a move follows a claim. -/
theorem endsMove_endsChain {r : List Token} (h : Begins endsMove r) : Begins endsChain r :=
  h.mono fun t ht => by simp_all [endsMove, endsChain]

/-- What follows a sentence's frames, lead, or reasons, begins with the next of them, its move,
a consequence, or its end. -/
theorem afterLead (rs : List Reason) (m : Move) (cs : List Consequence) (r : List Token) :
    ∃ t r', reasons rs ++ (move m ++ (consequences cs ++ .stop :: r)) = t :: r' ∧
      (opensReason t = true ∨ (kindOf t).isSome = true ∨ endsChain t = true) := by
  cases rs with
  | cons x xs =>
    obtain ⟨t, r', e, ht⟩ := reason_head (.inl rfl) x
    refine ⟨t, r' ++ (reasons xs ++ (move m ++ (consequences cs ++ .stop :: r))), ?_, .inl ht⟩
    simp [reasons, e]
  | nil =>
    simp only [reasons, List.flatMap_nil, List.nil_append]
    rcases move_head m with ⟨e, -⟩ | ⟨t, r', e, ht⟩
    · rw [e, List.nil_append]
      obtain ⟨t, r', e', ht⟩ := endsMove_endsChain (afterMove cs r)
      exact ⟨t, r', e', .inr (.inr ht)⟩
    · refine ⟨t, r' ++ (consequences cs ++ .stop :: r), ?_, .inr (.inl (by simp [ht]))⟩
      simp [e]

/-- What follows a sentence's frames begins no frame. -/
theorem afterFrames (l : Option String) (rs : List Reason) (m : Move) (cs : List Consequence)
    (r : List Token) :
    NotBegins opensFrame
      (lead l ++ (reasons rs ++ (move m ++ (consequences cs ++ .stop :: r)))) := by
  cases l with
  | some w => exact .cons rfl
  | none =>
    simp only [lead, List.nil_append]
    obtain ⟨t, r', e, ht⟩ := afterLead rs m cs r
    rw [e]
    apply NotBegins.cons
    rcases ht with ht | ht | ht
    · exact (opensReason_classes ht).1
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ht
      exact (kindOf_classes hk).1
    · exact (endsChain_classes ht).1

/-- What follows a sentence's lead is no lead. -/
theorem afterLeadNotLead (rs : List Reason) (m : Move) (cs : List Consequence) (r : List Token) :
    NotBegins isLead (reasons rs ++ (move m ++ (consequences cs ++ .stop :: r))) := by
  obtain ⟨t, r', e, ht⟩ := afterLead rs m cs r
  rw [e]
  apply NotBegins.cons
  rcases ht with ht | ht | ht
  · exact (opensReason_classes ht).2.1
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ht
    exact (kindOf_classes hk).2.2.1
  · exact (endsChain_classes ht).2.1

/-- What follows a sentence's reasons begins no reason. -/
theorem afterReasons (m : Move) (cs : List Consequence) (r : List Token) :
    NotBegins opensReason (move m ++ (consequences cs ++ .stop :: r)) := by
  rcases move_head m with ⟨e, -⟩ | ⟨t, r', e, ht⟩
  · rw [e, List.nil_append]
    exact .of_begins (endsMove_endsChain (afterMove cs r)) fun t ht => (endsChain_classes ht).2.2.1
  · rw [e]
    exact .cons (kindOf_classes ht).2.1

/-- A sentence never begins with a block's end. -/
theorem sentence_head (x : Sentence) : Begins (· != .dedent) (sentence x) := by
  obtain ⟨fs, l, rs, m, cs⟩ := x
  simp only [sentence, List.append_assoc]
  cases fs with
  | cons f fs =>
    simp only [frames, List.flatMap_cons, List.append_assoc]
    obtain ⟨t, r', e, ht⟩ := frame_head f
    refine ⟨t, r' ++ (frames fs ++ (lead l ++ (reasons rs ++ (move m ++ (consequences cs ++
      [.stop]))))), by simp [e, frames], ?_⟩
    cases t <;> simp_all [opensFrame]
  | nil =>
    simp only [frames, List.flatMap_nil, List.nil_append]
    cases l with
    | some w => exact ⟨_, _, rfl, rfl⟩
    | none =>
      simp only [lead, List.nil_append]
      obtain ⟨t, r', e, ht⟩ := afterLead rs m cs []
      refine ⟨t, r', e, ?_⟩
      rcases ht with ht | ht | ht
      · cases t <;> simp_all [opensReason]
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ht
        simpa using (kindOf_classes hk).2.2.2.2
      · simp only [endsChain, Bool.or_eq_true, beq_iff_eq] at ht
        rcases ht with (rfl | rfl) | rfl <;> rfl

/-- Two moves that print alike, each followed by what follows a move, are of one kind. -/
theorem kind_eq (a b : Move) (r s : List Token) (hr : Begins endsMove r) (hs : Begins endsMove s)
    (h : move a ++ r = move b ++ s) : a.kind = b.kind := by
  have none_of : ∀ {r : List Token}, Begins endsMove r → ∀ t r', r = t :: r' → kindOf t = none :=
    fun hr t r' e => by
      obtain ⟨u, u', e', hu⟩ := hr
      rw [e'] at e
      simp only [List.cons.injEq] at e
      rw [← e.1]
      simp only [endsMove, Bool.or_eq_true, beq_iff_eq] at hu
      rcases hu with rfl | rfl <;> rfl
  rcases move_head a with ⟨ea, ka⟩ | ⟨t, rest, ea, ka⟩ <;>
    rcases move_head b with ⟨eb, kb⟩ | ⟨t', rest', eb, kb⟩
  · rw [ka, kb]
  · rw [ea, eb, List.nil_append, List.cons_append] at h
    rw [none_of hr _ _ h] at kb
    cases kb
  · rw [ea, eb, List.nil_append, List.cons_append] at h
    rw [none_of hs _ _ h.symm] at ka
    cases ka
  · rw [ea, eb, List.cons_append, List.cons_append, List.cons.injEq] at h
    rw [h.1, kb] at ka
    exact (Option.some.inj ka).symm

/-- What follows a sentence's consequences, or a consequence's own: its end. -/
def endsConsequences (t : Token) : Bool := t == .stop || t == .punct .rparen

/-- A token that begins a discharge begins no reason and is not `taking`. -/
theorem opensDischarge_classes {t : Token} (h : opensDischarge t = true) :
    opensReason t = false ∧ (t == .phrase .taking) = false := by
  cases t <;> simp_all [opensDischarge, opensReason]
  all_goals (rename_i p; cases p <;> simp_all)

/-- A token that begins an obligation continues no binding or completion, and ends no move. -/
theorem opensObligation_not {t : Token} (h : opensObligation t = true) :
    bindersTail t = false ∧ continuesCompleted t = false ∧ endsMove t = false := by
  cases t <;> simp_all [opensObligation, opensReason, opensDischarge, bindersTail, opensTypes,
    isColon, isRelation, isAndFurther, isSuchThat, isAsTheType, continuesCompleted, endsMove]
  all_goals (rename_i p; cases p <;> simp_all)

/-- A token that begins a link is not `if`, and begins no ending. -/
theorem opensLink_classes {t : Token} (h : opensLink t = true) :
    (t == .phrase .if) = false ∧ opensEnding t = false ∧ continuesCompleted t = false := by
  cases t <;> simp_all [opensLink, opensEnding, continuesCompleted]

/-- A token that begins an ending is not `if`, and begins no link. -/
theorem opensEnding_classes {t : Token} (h : opensEnding t = true) :
    (t == .phrase .if) = false ∧ opensLink t = false := by
  cases t <;> simp_all [opensLink, opensEnding]
  all_goals (rename_i p; cases p <;> simp_all [Phrase.opensEnding])

/-- What may follow a claim's ending: its own consequences, or what follows the claim. -/
theorem afterEnding (cs : List Consequence) {r : List Token} (hr : Begins endsChain r) :
    NotBegins (fun t => opensEnding t || continuesCompleted t) (nested cs ++ r) := by
  cases cs with
  | cons c cs => exact .cons rfl
  | nil =>
    simp only [nested, List.nil_append]
    exact .of_begins hr fun t ht => by
      have := endsChain_classes ht
      simp [this.2.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2]

/-- What follows a chain's links begins no link. -/
theorem afterLinks (e : Option Ending) (cs : List Consequence) {r : List Token}
    (hr : Begins endsChain r) : NotBegins opensLink (optEnding e ++ (nested cs ++ r)) := by
  cases e with
  | some e =>
    exact .append_of_begins _ (ending_head e) fun t ht => (opensEnding_classes ht).2
  | none =>
    simp only [optEnding, List.nil_append]
    cases cs with
    | cons c cs => exact .cons rfl
    | nil =>
      simp only [nested, List.nil_append]
      exact .of_begins hr fun t ht => (endsChain_classes ht).2.2.2.2.2.2.2.2.1

/-- What follows a claim's binders is not `if`. -/
theorem afterUnder (ls : List Link) (e : Option Ending) (cs : List Consequence) {r : List Token}
    (hr : Begins endsChain r) :
    NotBegins (· == .phrase .if) (links ls ++ (optEnding e ++ (nested cs ++ r))) := by
  cases ls with
  | cons l ls =>
    simp only [links, List.append_assoc]
    exact .append_of_begins _ (link_head l) fun t ht => (opensLink_classes ht).1
  | nil =>
    simp only [links, List.nil_append]
    cases e with
    | some e =>
      exact .append_of_begins _ (ending_head e) fun t ht => (opensEnding_classes ht).1
    | none =>
      simp only [optEnding, List.nil_append]
      cases cs with
      | cons c cs => exact .cons rfl
      | nil =>
        simp only [nested, List.nil_append]
        exact .of_begins hr fun t ht => by
          simp only [endsChain, Bool.or_eq_true, beq_iff_eq] at ht
          rcases ht with (rfl | rfl) | rfl <;> rfl

/-- What follows a claim does not begin its own consequences. -/
theorem notLparen {r : List Token} (hr : Begins endsChain r) : NotBegins (· == .punct .lparen) r :=
  .of_begins hr fun t ht => by
    simp only [endsChain, Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht with (rfl | rfl) | rfl <;> rfl

/-- What follows a consequence follows a claim. -/
theorem afterConsequence (cs : List Consequence) {r : List Token}
    (hr : Begins endsConsequences r) : Begins endsChain (consequences cs ++ r) := by
  cases cs with
  | cons c cs =>
    obtain ⟨rs, ch⟩ := c
    exact ⟨_, _, rfl, rfl⟩
  | nil =>
    simp only [consequences, List.nil_append]
    exact hr.mono fun t ht => by
      simp only [endsConsequences, Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht with rfl | rfl <;> rfl

/-- What follows a consequence's reasons, its claim, begins no reason. -/
theorem afterConsequenceReasons (c : Chain) {r : List Token} (hr : Begins endsChain r) :
    NotBegins opensReason (chain c ++ r) := by
  rcases chain_head c with e | hc
  · rw [e, List.nil_append]
    exact .of_begins hr fun t ht => (endsChain_classes ht).2.2.1
  · exact .append_of_begins _ hc fun t ht => by
      cases hr' : opensReason t
      · rfl
      · exact absurd ht (by simp [(opensReason_classes hr').2.2.2.2])

/-- What follows an obligation's own reasons, a witness or a discharge, begins no reason. -/
theorem afterOwnReasons (w : Option (Lean.Name × Term)) (d : Discharge) (r : List Token) :
    NotBegins opensReason (witness w ++ (discharge d ++ r)) := by
  cases w with
  | some w => obtain ⟨x, t⟩ := w; exact .cons rfl
  | none =>
    simp only [witness, List.nil_append]
    exact .append_of_begins _ (discharge_head d) fun t ht => (opensDischarge_classes ht).1

/-- An obligation does not continue a binding. -/
theorem afterBinders (ob : Obligation) (r : List Token) :
    NotBegins bindersTail (obligation ob ++ r) :=
  .append_of_begins _ (obligation_head ob) fun _ ht => (opensObligation_not ht).1

/-- What follows a close's ending, an obligation or what follows a move, continues no completion. -/
theorem afterOptObligation (ob? : Option Obligation) {r : List Token} (hr : Begins endsMove r) :
    NotBegins continuesCompleted (optObligation ob? ++ r) := by
  rcases optObligation_head ob? with e | hb
  · rw [e, List.nil_append]
    exact .of_begins hr fun t ht => by
      simp only [endsMove, Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht with rfl | rfl <;> rfl
  · exact .append_of_begins _ hb fun t ht => (opensObligation_not ht).2.1

/-- What follows a move begins with no token of a class without `so` and the end. -/
theorem endsMove_not {C : Token → Bool} (hC : C (.phrase .so) = false) (hC' : C .stop = false)
    {r : List Token} (hr : Begins endsMove r) : NotBegins C r :=
  .of_begins hr fun t ht => by
    simp only [endsMove, Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht with rfl | rfl <;> assumption

/-- What follows a definition's justification, or its absence: nothing begins an obligation. -/
theorem notObligation {r : List Token} (hr : Begins endsMove r) : NotBegins opensObligation r :=
  endsMove_not rfl rfl hr

/-- Whether a token is a part's label, as each claim of a simultaneous induction begins. -/
def isPart : Token → Bool
  | .part _ => true
  | _ => false

/-- A claim of a simultaneous induction is a prefix code. -/
theorem claimOf_pf : PrefixFree claimOf := by
  intro a b r s h
  obtain ⟨c, p⟩ := a
  obtain ⟨c', p'⟩ := b
  simp only [claimOf, List.cons_append, List.nil_append, List.cons.injEq, Tok.part.injEq,
    Tok.formula.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- The further targets of an induction by a cited principle, ended by `using`, are decoded
uniquely: each is `and` and a formula, and `using` is not `and`. -/
theorem furtherTargets_using : ∀ (a b : List Term) (r s : List Token),
    furtherTargets a ++ .phrase .using :: r = furtherTargets b ++ .phrase .using :: s →
      a = b ∧ r = s
  | [], [], r, s, h => by simpa [furtherTargets] using h
  | [], _ :: _, _, _, h => by simp [furtherTargets] at h
  | _ :: _, [], _, _, h => by simp [furtherTargets] at h
  | t :: ts, t' :: ts', r, s, h => by
    simp only [furtherTargets, List.flatMap_cons, List.cons_append, List.nil_append,
      List.cons.injEq, Tok.formula.injEq, true_and] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := furtherTargets_using ts ts' r s h
    exact ⟨rfl, rfl⟩

/-- What a simultaneous induction is on is a prefix code: a name; `the derivations of` and a
list of formulas; or a formula, the further targets, `using` and the principle cited. -/
theorem inducted_pf : PrefixFree inducted := by
  intro a b r s h
  cases a with
  | named n =>
    cases b with
    | named n' =>
      simp only [inducted, List.cons_append, List.nil_append, List.cons.injEq, Tok.name.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    | derivations js' => simp [inducted] at h
    | principle x' ys' c' => simp [inducted] at h
  | derivations js =>
    cases b with
    | named n' => simp [inducted] at h
    | derivations js' =>
      simp only [inducted, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := formulas_pf _ _ _ _ h
      exact ⟨rfl, rfl⟩
    | principle x' ys' c' => simp [inducted] at h
  | principle x ys c =>
    cases b with
    | named n' => simp [inducted] at h
    | derivations js' => simp [inducted] at h
    | principle x' ys' c' =>
      simp only [inducted, List.cons_append, List.append_assoc, List.cons.injEq,
        Tok.formula.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, after⟩ := furtherTargets_using ys ys' _ _ h
      obtain ⟨rfl, rfl⟩ := cited_pf c c' r s after
      exact ⟨rfl, rfl⟩

/-- A claim of a simultaneous induction begins with its label. -/
theorem claimOf_head (a : Char × Term) : Begins isPart (claimOf a) := ⟨_, _, rfl, rfl⟩

/-- The kinds of splits, by what their prints begin with. -/
inductive SplitKind' where
  | induction | casesOf | simultaneous | computed | casesListed | statedMotive | case | motiveCase
  deriving DecidableEq

/-- The kind of a split. -/
def _root_.ArtaSemantics.Split.kind : Split → SplitKind'
  | .induction .. => .induction
  | .cases .. => .casesOf
  | .simultaneous .. => .simultaneous
  | .computed .. => .computed
  | .listed .. | .excludedMiddle .. => .casesListed
  | .statedMotive .. => .statedMotive
  | .case .. => .case
  | .motiveCase .. => .motiveCase

/-- What follows a move is no obligation. -/
theorem endsMove_ne_obligation {r : List Token} (hr : Begins endsMove r) (ob : Obligation)
    (s : List Token) : r ≠ obligation ob ++ s := by
  intro e
  obtain ⟨t, r', rfl, ht⟩ := hr
  obtain ⟨t', rest, e', ht'⟩ := obligation_head ob
  rw [e', List.cons_append, List.cons.injEq] at e
  rw [← e.1] at ht'
  simp [(opensObligation_not ht').2.2] at ht

/-- A label is not a formula. -/
theorem label_ne_formula (l : Label) (p : Term) (r s : List Token) :
    label l ++ r ≠ .formula p :: s := by
  cases l <;> simp [label]

/-- The kind of split a print beginning with a phrase is. -/
def _root_.ArtaSemantics.Phrase.splitKind : Phrase → Option SplitKind'
  | .weUseInductionOn | .weUseStrongInductionOn => some .induction
  | .weConsiderTheCasesOf => some .casesOf
  | .weConsiderHow => some .computed
  | .weProveTheFollowingSimultaneouslyByInductionOn => some .simultaneous
  | .weConsiderTheCases => some .casesListed
  | .statedInductionOn => some .statedMotive
  | .case => some .case
  | .motiveCase => some .motiveCase
  | _ => none

/-- A split begins with a phrase of its kind. -/
theorem split_head (sp : Split) :
    ∃ p rest, split sp = .phrase p :: rest ∧ p.splitKind = some sp.kind := by
  rcases sp with ⟨x, _ | ⟨r, name?⟩ | c, g⟩ | ⟨x, p?⟩ | ⟨y, cl⟩ | e | ⟨ls, ob⟩ | ⟨p, q⟩ |
    ⟨kn, st, a, b⟩ | ⟨c?, ns, l?, ps, body⟩ | ⟨mc, body⟩
  all_goals try (exact ⟨_, _, rfl, rfl⟩)
  unfold split; split <;> exact ⟨_, _, rfl, rfl⟩

/-- Two splits that print alike are of one kind. -/
theorem split_kind_eq (a b : Split) (r s : List Token) (h : split a ++ r = split b ++ s) :
    a.kind = b.kind := by
  obtain ⟨p, rest, ea, ka⟩ := split_head a
  obtain ⟨p', rest', eb, kb⟩ := split_head b
  rw [ea, eb, List.cons_append, List.cons_append, List.cons.injEq, Tok.phrase.injEq] at h
  rw [h.1, kb] at ka
  exact (Option.some.inj ka).symm

/-- What an induction generalizes prints nothing, or begins with `, for every`. -/
theorem generalized_head (g : Binders) :
    generalized g = [] ∨ ∃ rest, generalized g = .phrase .forEvery :: rest := by
  unfold generalized
  split
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

/-- What follows a case's naming clause: its premises or its block, neither of which begins one. -/
theorem afterCaseCalled (ps : List (Option Label × Term)) (rest : List Token) :
    NotBegins (· == .phrase .andCallThis) (premises ps ++ .indent :: rest) := by
  cases ps <;> exact .cons rfl

/-- What follows a case's pattern is neither a name nor `naming`. -/
theorem afterPattern (l? : Option Label) (ps : List (Option Label × Term)) (rest : List Token) :
    NotBegins (fun t => isName t || t == .phrase .naming)
      (called l? ++ (premises ps ++ .indent :: rest)) := by
  cases l? with
  | none => cases ps <;> exact .cons rfl
  | some _ => exact .cons rfl

/-- What a reason names, after a tag, is a prefix code. -/
theorem citedTagged_pf (tag : Phrase) : PrefixFree (fun c => Tok.phrase tag :: cited c) := by
  intro a b r s h
  simp only [List.cons_append, List.cons.injEq, true_and] at h
  exact cited_pf a b r s h

/-- A list of labels is a prefix code. -/
theorem labels_pf : PrefixFree (andList label) :=
  andList_pf label_pf fun l => by cases l <;> exact ⟨_, _, rfl, rfl⟩

/-- Whether a token begins how `We have shown that …` ends. -/
def opensShownEnding (t : Token) : Bool :=
  t == .phrase .completingTheProof || t == .phrase .whichShowsThat

/-- How `We have shown that …` ends begins with a token that begins one. -/
theorem shownEnding_head (e : ShownEnding) : Begins opensShownEnding (shownEnding e) := by
  cases e <;> exact ⟨_, _, rfl, by simp [opensShownEnding]⟩

/-- How `We have shown that …` ends is a prefix code. -/
theorem shownEnding_pf : PrefixFree shownEnding := by
  intro a b r s h
  cases a <;> cases b <;>
    simp only [shownEnding, List.cons_append, List.nil_append, List.cons.injEq, Tok.phrase.injEq,
      Tok.formula.injEq, reduceCtorEq, false_and, true_and, ShownEnding.shows.injEq] at h ⊢
  all_goals first | exact h | exact ⟨trivial, h⟩

mutual

/-- A text, followed by nothing or a block's end, is decoded uniquely. -/
theorem text_unique : ∀ (a b : List Sentence) (r s : List Token),
    NotBegins (· != .dedent) r → NotBegins (· != .dedent) s →
      text a ++ r = text b ++ s → a = b ∧ r = s
  | [], [], r, s, _, _, h => ⟨rfl, by simpa [text] using h⟩
  | [], y :: ys, r, s, hr, _, h => by
    obtain ⟨t, rest, e, ht⟩ := sentence_head y
    simp only [text, List.nil_append, List.append_assoc, e, List.cons_append] at h
    exact absurd (hr _ _ h) (by simp [ht])
  | x :: xs, [], r, s, _, hs, h => by
    obtain ⟨t, rest, e, ht⟩ := sentence_head x
    simp only [text, List.nil_append, List.append_assoc, e, List.cons_append] at h
    exact absurd (hs _ _ h.symm) (by simp [ht])
  | x :: xs, y :: ys, r, s, hr, hs, h => by
    simp only [text, List.append_assoc] at h
    obtain ⟨rfl, h₁⟩ := sentence_pf x y _ _ h
    obtain ⟨rfl, rfl⟩ := text_unique xs ys r s hr hs h₁
    exact ⟨rfl, rfl⟩
termination_by structural a _ _ _ _ _ _ => a

/-- A sentence is a prefix code. -/
theorem sentence_pf : ∀ (a b : Sentence) (r s : List Token),
    sentence a ++ r = sentence b ++ s → a = b ∧ r = s
  | .mk fs l rs m cs, .mk fs' l' rs' m' cs', r, s, h => by
    simp only [sentence, List.append_assoc, List.cons_append, List.nil_append] at h
    obtain ⟨rfl, h₁⟩ := frames_unique fs fs' _ _ (afterFrames l rs m cs r)
      (afterFrames l' rs' m' cs' s) h
    obtain ⟨rfl, h₂⟩ := lead_unique l l' _ _ (afterLeadNotLead rs m cs r)
      (afterLeadNotLead rs' m' cs' s) h₁
    obtain ⟨rfl, h₃⟩ := reasons_unique rs rs' _ _ (afterReasons m cs r) (afterReasons m' cs' s) h₂
    obtain ⟨rfl, h₄⟩ := move_unique m m' _ _ (afterMove cs r) (afterMove cs' s) h₃
    obtain ⟨rfl, h₅⟩ := consequences_unique cs cs' _ _ ⟨_, _, rfl, rfl⟩ ⟨_, _, rfl, rfl⟩ h₄
    simp only [List.cons.injEq, true_and] at h₅
    exact ⟨rfl, h₅⟩
termination_by structural a _ _ _ _ => a

/-- A discharge is a prefix code. -/
theorem discharge_pf : ∀ (a b : Discharge) (r s : List Token),
    discharge a ++ r = discharge b ++ s → a = b ∧ r = s := by
  intro a b r s h
  cases a <;> cases b <;>
    simp only [discharge, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq,
      Tok.formula.injEq, Tok.phrase.injEq, reduceCtorEq, false_and, true_and, Discharge.term.injEq,
      Discharge.block.injEq] at h ⊢
  case term.term => exact h
  case block.block x y =>
    obtain ⟨rfl, h₁⟩ := text_unique x y _ _ (.cons rfl) (.cons rfl) h
    simp only [List.cons.injEq, true_and] at h₁
    exact ⟨rfl, h₁⟩
  case draft.draft => exact h
  case implied.implied => exact h
  case inspection.inspection => exact h
  case citedContradiction.citedContradiction a b =>
    obtain ⟨rfl, rfl⟩ := citedList_pf a b r s h
    exact ⟨rfl, rfl⟩
termination_by structural a _ _ _ _ => a

/-- An obligation is a prefix code. -/
theorem obligation_pf : ∀ (a b : Obligation) (r s : List Token),
    obligation a ++ r = obligation b ++ s → a = b ∧ r = s
  | .mk rs d, .mk rs' d', r, s, h => by
    simp only [obligation, List.append_assoc] at h
    obtain ⟨rfl, h₁⟩ := ownReasons_unique rs rs' _ _
      (by simpa [witness] using afterOwnReasons none d r)
      (by simpa [witness] using afterOwnReasons none d' s) h
    obtain ⟨rfl, rfl⟩ := discharge_pf d d' r s h₁
    exact ⟨rfl, rfl⟩
termination_by structural a _ _ _ _ => a

/-- An optional obligation, followed by what begins none, is decoded uniquely. -/
theorem optObligation_unique : ∀ (a b : Option Obligation) (r s : List Token),
    NotBegins opensObligation r → NotBegins opensObligation s →
      optObligation a ++ r = optObligation b ++ s → a = b ∧ r = s
  | none, none, r, s, _, _, h => ⟨rfl, by simpa [optObligation] using h⟩
  | none, some ob, r, s, hr, _, h => by
    obtain ⟨t, rest, e, ht⟩ := obligation_head ob
    simp only [optObligation, List.nil_append, e, List.cons_append] at h
    exact absurd (hr _ _ h) (by simp [ht])
  | some ob, none, r, s, _, hs, h => by
    obtain ⟨t, rest, e, ht⟩ := obligation_head ob
    simp only [optObligation, List.nil_append, e, List.cons_append] at h
    exact absurd (hs _ _ h.symm) (by simp [ht])
  | some ob, some ob', r, s, _, _, h => by
    obtain ⟨rfl, rfl⟩ := obligation_pf ob ob' r s h
    exact ⟨rfl, rfl⟩
termination_by structural a _ _ _ _ _ _ => a

/-- A link is a prefix code. -/
theorem link_pf : ∀ (a b : Link) (r s : List Token), link a ++ r = link b ++ s → a = b ∧ r = s
  | .mk rel st w (.mk rs d), .mk rel' st' w' (.mk rs' d'), r, s, h => by
    simp only [link, List.append_assoc, List.cons_append] at h
    obtain ⟨rfl, h₁⟩ := relation_unique rel rel' _ _ (.cons rfl) (.cons rfl) h
    simp only [List.cons.injEq, Tok.formula.injEq] at h₁
    obtain ⟨rfl, h₂⟩ := h₁
    obtain ⟨rfl, h₃⟩ := ownReasons_unique rs rs' _ _ (afterOwnReasons w d r)
      (afterOwnReasons w' d' s) h₂
    obtain ⟨rfl, h₄⟩ := witness_unique w w' _ _
      (.append_of_begins _ (discharge_head d) fun t ht => (opensDischarge_classes ht).2)
      (.append_of_begins _ (discharge_head d') fun t ht => (opensDischarge_classes ht).2) h₃
    obtain ⟨rfl, rfl⟩ := discharge_pf d d' r s h₄
    exact ⟨rfl, rfl⟩
termination_by structural a _ _ _ _ => a

/-- A chain's links, followed by what begins no link, are decoded uniquely. -/
theorem links_unique : ∀ (a b : List Link) (r s : List Token),
    NotBegins opensLink r → NotBegins opensLink s → links a ++ r = links b ++ s → a = b ∧ r = s
  | [], [], r, s, _, _, h => ⟨rfl, by simpa [links] using h⟩
  | [], l :: ls, r, s, hr, _, h => by
    obtain ⟨t, rest, e, ht⟩ := link_head l
    simp only [links, List.nil_append, List.append_assoc, e, List.cons_append] at h
    exact absurd (hr _ _ h) (by simp [ht])
  | l :: ls, [], r, s, _, hs, h => by
    obtain ⟨t, rest, e, ht⟩ := link_head l
    simp only [links, List.nil_append, List.append_assoc, e, List.cons_append] at h
    exact absurd (hs _ _ h.symm) (by simp [ht])
  | l :: ls, l' :: ls', r, s, hr, hs, h => by
    simp only [links, List.append_assoc] at h
    obtain ⟨rfl, h₁⟩ := link_pf l l' _ _ h
    obtain ⟨rfl, rfl⟩ := links_unique ls ls' r s hr hs h₁
    exact ⟨rfl, rfl⟩
termination_by structural a _ _ _ _ _ _ => a

/-- A claim's ending, followed by what does not continue it, is decoded uniquely. -/
theorem ending_unique : ∀ (a b : Ending) (r s : List Token),
    NotBegins continuesCompleted r → NotBegins continuesCompleted s →
      ending a ++ r = ending b ++ s → a = b ∧ r = s := by
  intro a b r s hr hs h
  rcases a with _ | ⟨_ | ⟨x, xs⟩, ob⟩ | w <;> rcases b with _ | ⟨_ | ⟨y, ys⟩, ob'⟩ | w' <;>
    simp only [ending, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq,
      Tok.phrase.injEq, reduceCtorEq, false_and, true_and] at h
  all_goals first
    | exact ⟨rfl, h⟩
    | (obtain ⟨rfl, rfl⟩ := obligation_pf _ _ r s h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨e, h₁⟩ := citedList_pf _ _ _ _ h
       obtain ⟨rfl, rfl⟩ := obligation_pf _ _ r s h₁
       exact ⟨by rw [e], rfl⟩)
    | (obtain ⟨rfl, rfl⟩ := completed_unique _ _ r s hr hs h; exact ⟨rfl, rfl⟩)
termination_by structural a _ _ _ _ _ _ => a

/-- A claim's optional ending, followed by what neither begins nor continues one, is decoded
uniquely. -/
theorem optEnding_unique : ∀ (a b : Option Ending) (r s : List Token),
    NotBegins (fun t => opensEnding t || continuesCompleted t) r →
    NotBegins (fun t => opensEnding t || continuesCompleted t) s →
      optEnding a ++ r = optEnding b ++ s → a = b ∧ r = s
  | none, none, r, s, _, _, h => ⟨rfl, by simpa [optEnding] using h⟩
  | none, some e, r, s, hr, _, h => by
    obtain ⟨t, rest, e', ht⟩ := ending_head e
    simp only [optEnding, List.nil_append, e', List.cons_append] at h
    exact absurd (hr _ _ h) (by simp [ht])
  | some e, none, r, s, _, hs, h => by
    obtain ⟨t, rest, e', ht⟩ := ending_head e
    simp only [optEnding, List.nil_append, e', List.cons_append] at h
    exact absurd (hs _ _ h.symm) (by simp [ht])
  | some e, some e', r, s, hr, hs, h => by
    obtain ⟨rfl, rfl⟩ := ending_unique e e' r s (.mono (fun t ht => by simp [ht]) hr)
      (.mono (fun t ht => by simp [ht]) hs) h
    exact ⟨rfl, rfl⟩
termination_by structural a _ _ _ _ _ _ => a

/-- How a sentence closes, followed by what does not continue it, is decoded uniquely. -/
theorem closing_unique : ∀ (a b : Ending) (r s : List Token),
    NotBegins continuesCompleted r → NotBegins continuesCompleted s →
      closing a ++ r = closing b ++ s → a = b ∧ r = s := by
  intro a b r s hr hs h
  rcases a with _ | ⟨xs, ob⟩ | w <;> rcases b with _ | ⟨xs', ob'⟩ | w' <;>
    simp only [closing, List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq,
      Tok.phrase.injEq, reduceCtorEq, false_and, true_and] at h
  all_goals first
    | exact ⟨rfl, h⟩
    | (obtain ⟨rfl, h₁⟩ := citedList_pf _ _ _ _ h
       obtain ⟨rfl, rfl⟩ := obligation_pf _ _ r s h₁
       exact ⟨rfl, rfl⟩)
    | (obtain ⟨rfl, rfl⟩ := completed_unique _ _ r s hr hs h; exact ⟨rfl, rfl⟩)
termination_by structural a _ _ _ _ _ _ => a

/-- A claim, followed by what follows a claim, is decoded uniquely. -/
theorem chain_unique : ∀ (a b : Chain) (r s : List Token), Begins endsChain r →
    Begins endsChain s → chain a ++ r = chain b ++ s → a = b ∧ r = s
  | .mk xs ls e cs, .mk xs' ls' e' cs', r, s, hr, hs, h => by
    simp only [chain, List.append_assoc] at h
    obtain ⟨rfl, h₁⟩ := under_unique xs xs' _ _ (afterUnder ls e cs hr) (afterUnder ls' e' cs' hs) h
    obtain ⟨rfl, h₂⟩ := links_unique ls ls' _ _ (afterLinks e cs hr) (afterLinks e' cs' hs) h₁
    obtain ⟨rfl, h₃⟩ := optEnding_unique e e' _ _ (afterEnding cs hr) (afterEnding cs' hs) h₂
    obtain ⟨rfl, rfl⟩ := nested_unique cs cs' r s (notLparen hr) (notLparen hs) h₃
    exact ⟨rfl, rfl⟩
termination_by structural a _ _ _ _ _ _ => a

/-- A claim's own consequences, followed by what does not begin them, are decoded uniquely. -/
theorem nested_unique : ∀ (a b : List Consequence) (r s : List Token),
    NotBegins (· == .punct .lparen) r → NotBegins (· == .punct .lparen) s →
      nested a ++ r = nested b ++ s → a = b ∧ r = s
  | [], [], r, s, _, _, h => ⟨rfl, by simpa [nested] using h⟩
  | [], c :: cs, r, s, hr, _, h => by
    simp only [nested, List.nil_append, List.cons_append] at h
    exact absurd (hr _ _ h) (by simp)
  | c :: cs, [], r, s, _, hs, h => by
    simp only [nested, List.nil_append, List.cons_append] at h
    exact absurd (hs _ _ h.symm) (by simp)
  | c :: cs, c' :: cs', r, s, _, _, h => by
    simp only [nested, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h₁⟩ := consequence_unique c c' _ _ (afterConsequence cs ⟨_, _, rfl, rfl⟩)
      (afterConsequence cs' ⟨_, _, rfl, rfl⟩) h
    obtain ⟨rfl, h₂⟩ := consequences_unique cs cs' _ _ ⟨_, _, rfl, rfl⟩ ⟨_, _, rfl, rfl⟩ h₁
    simp only [List.cons.injEq, true_and] at h₂
    exact ⟨rfl, h₂⟩
termination_by structural a _ _ _ _ _ _ => a

/-- A consequence, followed by what follows a claim, is decoded uniquely. -/
theorem consequence_unique : ∀ (a b : Consequence) (r s : List Token), Begins endsChain r →
    Begins endsChain s → consequence a ++ r = consequence b ++ s → a = b ∧ r = s
  | .mk rs c, .mk rs' c', r, s, hr, hs, h => by
    simp only [consequence, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h₁⟩ := reasons_unique rs rs' _ _ (afterConsequenceReasons c hr)
      (afterConsequenceReasons c' hs) h
    obtain ⟨rfl, rfl⟩ := chain_unique c c' r s hr hs h₁
    exact ⟨rfl, rfl⟩
termination_by structural a _ _ _ _ _ _ => a

/-- Consequences, followed by an end, are decoded uniquely. -/
theorem consequences_unique : ∀ (a b : List Consequence) (r s : List Token),
    Begins endsConsequences r → Begins endsConsequences s →
      consequences a ++ r = consequences b ++ s → a = b ∧ r = s
  | [], [], r, s, _, _, h => ⟨rfl, by simpa [consequences] using h⟩
  | [], c :: cs, r, s, hr, _, h => by
    obtain ⟨rs, ch⟩ := c
    obtain ⟨t, r', rfl, ht⟩ := hr
    simp only [consequences, consequence, List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨e, -⟩ := h
    subst e
    simp [endsConsequences] at ht
  | c :: cs, [], r, s, _, hs, h => by
    obtain ⟨rs, ch⟩ := c
    obtain ⟨t, r', rfl, ht⟩ := hs
    simp only [consequences, consequence, List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨e, -⟩ := h
    subst e
    simp [endsConsequences] at ht
  | c :: cs, c' :: cs', r, s, hr, hs, h => by
    simp only [consequences, List.append_assoc] at h
    obtain ⟨rfl, h₁⟩ := consequence_unique c c' _ _ (afterConsequence cs hr)
      (afterConsequence cs' hs) h
    obtain ⟨rfl, rfl⟩ := consequences_unique cs cs' r s hr hs h₁
    exact ⟨rfl, rfl⟩
termination_by structural a _ _ _ _ _ _ => a

/-- A split, followed by what follows a move, is decoded uniquely. -/
theorem split_unique : ∀ (a b : Split) (r s : List Token), Begins endsMove r → Begins endsMove s →
    split a ++ r = split b ++ s → a = b ∧ r = s := by
  intro a b r s hr hs h
  have hk := split_kind_eq a b r s h
  have genTail : ∀ {r : List Token}, Begins endsMove r →
      NotBegins (fun t => t == .phrase .forEvery || bindersTail t) r := fun hr =>
    endsMove_not rfl rfl hr
  -- What follows an induction's value without its generalization begins neither `along` nor
  -- `using`.
  have afterValue : ∀ (g : Binders) {r : List Token} (p : Phrase), p ≠ .forEvery →
      endsMove (.phrase p) = false → Begins endsMove r → ∀ rest,
        generalized g ++ r ≠ .phrase p :: rest := by
    intro g r p hp hp' hr rest e
    rcases generalized_head g with eg | ⟨rest', eg⟩
    · rw [eg, List.nil_append] at e
      obtain ⟨t, r', rfl, ht⟩ := hr
      simp only [List.cons.injEq] at e
      obtain ⟨rfl, -⟩ := e
      simp [hp'] at ht
    · rw [eg, List.cons_append, List.cons.injEq, Tok.phrase.injEq] at e
      exact hp e.1.symm
  rcases a with ⟨x, _ | ⟨rel, name?⟩ | ⟨c, ys⟩, g⟩ | ⟨x, p?⟩ | ⟨y, cl⟩ | e | ⟨ls, ob⟩ |
      ⟨p, q⟩ | ⟨kn, st, sa, sb⟩ | ⟨c?, ns, l?, ps, body⟩ | ⟨mc, body⟩ <;>
    rcases b with ⟨x', _ | ⟨rel', name?'⟩ | ⟨c', ys'⟩, g'⟩ | ⟨x', p?'⟩ | ⟨y', cl'⟩ | e' |
      ⟨ls', ob'⟩ | ⟨p', q'⟩ | ⟨kn', st', sa', sb'⟩ | ⟨c?', ns', l?', ps', body'⟩ | ⟨mc', body'⟩ <;>
    simp only [Split.kind, reduceCtorEq] at hk
  -- Induction, by the type's own principle, along a relation, or by one the text cites.
  · simp only [split, List.cons_append, List.cons.injEq, Tok.formula.injEq, true_and] at h
    obtain ⟨rfl, h₁⟩ := h
    obtain ⟨rfl, rfl⟩ := generalized_unique g g' r s (genTail hr) (genTail hs) h₁
    exact ⟨rfl, rfl⟩
  · cases name?' <;> simp only [split, inductionValue] at h <;> split at h
    all_goals try { simp at h }
    simp only [List.cons_append, List.nil_append, List.cons.injEq,
      Tok.formula.injEq, true_and] at h
    exact absurd h.2 (afterValue g _ (by decide) rfl hr _)
  · cases ys' <;> simp only [split, furtherTargets, List.flatMap_nil, List.flatMap_cons,
      List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq, Tok.formula.injEq,
      true_and] at h
    all_goals exact absurd h.2 (afterValue g _ (by decide) rfl hr _)
  · cases name? <;> simp only [split, inductionValue] at h <;> split at h
    all_goals try { simp at h }
    simp only [List.cons_append, List.nil_append, List.cons.injEq,
      Tok.formula.injEq, true_and] at h
    exact absurd h.2.symm (afterValue g' _ (by decide) rfl hs _)
  · have values : ∀ (n n' : Option Lean.Name) (x x' : Term) (r s : List Token),
        inductionValue n x ++ r = inductionValue n' x' ++ s →
          n = n' ∧ x = x' ∧ r = s := by
      intro n n' x x' r s same
      cases n <;> cases n' <;> simp_all [inductionValue]
    unfold split at h
    split at h <;> split at h
    · rename_i e e'
      simp only [List.cons_append, List.nil_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl, h₁⟩ := values _ _ _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := generalized_unique g g' r s (genTail hr) (genTail hs) h₁
      exact ⟨by rw [e, e'], rfl⟩
    · simp at h
    · simp at h
    · simp only [List.cons_append, List.nil_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl, h₁⟩ := values _ _ _ _ _ _ h
      simp only [List.cons.injEq, Tok.formula.injEq, true_and] at h₁
      obtain ⟨rfl, h₁⟩ := h₁
      obtain ⟨rfl, rfl⟩ := generalized_unique g g' r s (genTail hr) (genTail hs) h₁
      exact ⟨rfl, rfl⟩
  · cases ys' <;> cases name? <;>
      simp only [split, inductionValue, furtherTargets, List.flatMap_nil, List.flatMap_cons] at h <;>
      split at h <;> simp at h
  · cases ys <;> simp only [split, furtherTargets, List.flatMap_nil, List.flatMap_cons,
      List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq, Tok.formula.injEq,
      true_and] at h
    all_goals exact absurd h.2.symm (afterValue g' _ (by decide) rfl hs _)
  · cases ys <;> cases name?' <;>
      simp only [split, inductionValue, furtherTargets, List.flatMap_nil, List.flatMap_cons] at h <;>
      split at h <;> simp at h
  · simp only [split, List.cons_append, List.append_assoc, List.cons.injEq, Tok.formula.injEq,
      true_and] at h
    obtain ⟨rfl, h₁⟩ := h
    obtain ⟨rfl, after⟩ := furtherTargets_using ys ys' _ _ h₁
    obtain ⟨rfl, h₂⟩ := cited_pf c c' _ _ after
    obtain ⟨rfl, rfl⟩ := generalized_unique g g' r s (genTail hr) (genTail hs) h₂
    exact ⟨rfl, rfl⟩
  -- The cases of a value, or those a text lists.
  · simp only [split, List.cons_append, List.cons.injEq, Tok.formula.injEq, true_and] at h
    obtain ⟨rfl, h₁⟩ := h
    obtain ⟨rfl, rfl⟩ := opt_unique (citedTagged_pf .using) (C := (· == .phrase .using))
      (fun _ => ⟨_, _, rfl, rfl⟩) p? p?' r s (endsMove_not rfl rfl hr) (endsMove_not rfl rfl hs) h₁
    exact ⟨rfl, rfl⟩
  -- A simultaneous induction: what it is on, then its claims, each a label and a statement.
  · simp only [split, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h₁⟩ := inducted_pf _ _ _ _ h
    simp only [List.cons.injEq, true_and] at h₁
    obtain ⟨rfl, rfl⟩ := flat_unique claimOf_pf claimOf_head cl cl' r s
      (endsMove_not rfl rfl hr) (endsMove_not rfl rfl hs) h₁
    exact ⟨rfl, rfl⟩
  -- How a computation went: its term, between its phrases.
  · simp only [split, List.cons_append, List.nil_append, List.cons.injEq, Tok.formula.injEq,
      true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · simp only [split, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h₁⟩ := formulas_pf _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := obligation_pf ob ob' r s h₁
    exact ⟨rfl, rfl⟩
  -- A list with its obligation, and a proposition and its negation, which has none.
  · simp only [split, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨-, h₁⟩ := formulas_pf _ _ _ _ h
    exact absurd h₁.symm (endsMove_ne_obligation hs ob r)
  · simp only [split, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨-, h₁⟩ := formulas_pf _ _ _ _ h
    exact absurd h₁ (endsMove_ne_obligation hr ob' s)
  · simp only [split, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨same, rfl⟩ := formulas_pf _ _ _ _ h
    simp only [List.cons.injEq, and_true] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨rfl, rfl⟩
  -- A stated motive, a case, a stated motive's case.
  · simp only [split, List.cons_append, List.cons.injEq, Tok.formula.injEq, Tok.name.injEq,
      true_and] at h
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  · simp only [split, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, rfl, h₁⟩ := pattern_unique c? c?' ns ns' _ _ (afterPattern l? ps _)
      (afterPattern l?' ps' _) h
    obtain ⟨rfl, h₂⟩ := called_unique l? l?' _ _ (afterCaseCalled ps _) (afterCaseCalled ps' _) h₁
    obtain ⟨rfl, h₃⟩ := premises_unique ps ps' _ _ (.cons rfl) (.cons rfl) h₂
    simp only [List.cons.injEq, true_and] at h₃
    obtain ⟨rfl, h₄⟩ := text_unique body body' _ _ (.cons rfl) (.cons rfl) h₃
    simp only [List.cons.injEq, true_and] at h₄
    exact ⟨rfl, h₄⟩
  · simp only [split, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h₁⟩ := motiveCase_unique mc mc' _ _ h
    simp only [List.cons.injEq, true_and] at h₁
    obtain ⟨rfl, h₂⟩ := text_unique body body' _ _ (.cons rfl) (.cons rfl) h₁
    simp only [List.cons.injEq, true_and] at h₂
    exact ⟨rfl, h₂⟩
termination_by structural a _ _ _ _ _ _ => a

/-- A move, followed by what follows a move, is decoded uniquely. -/
theorem move_unique : ∀ (a b : Move) (r s : List Token), Begins endsMove r → Begins endsMove s →
    move a ++ r = move b ++ s → a = b ∧ r = s := by
  intro a b r s hr hs h
  have hk := kind_eq a b r s hr hs h
  rcases a with c | ⟨xs, _ | ob⟩ | ⟨indices, xs, pointwise, ob⟩ | ⟨q, ob, _ | _⟩ | ⟨ts, tob?⟩ | ⟨x, τ?, t, ob?⟩ |
    ⟨x, τ, spec, ob⟩ | ⟨x, τ, spec, ob⟩ | ⟨p, _ | n | ⟨ob, caseName?⟩ | _ | ob | (_ | _) | l⟩ | ⟨ps, ob⟩ | sp |
    ⟨e, ob?⟩ | ⟨lead, st, ψ, e?⟩ | ⟨xs, ob⟩ | ⟨ls, e?⟩ | body <;>
    rcases b with c' | ⟨xs', _ | ob'⟩ | ⟨indices', xs', pointwise', ob'⟩ | ⟨q', ob', _ | _⟩ | ⟨ts', tob?'⟩ | ⟨x', τ?', t', ob?'⟩ |
      ⟨x', τ', spec', ob'⟩ | ⟨x', τ', spec', ob'⟩ |
      ⟨p', _ | n' | ⟨ob', caseName?'⟩ | _ | ob' | (_ | _) | l'⟩ | ⟨ps', ob'⟩ | sp' | ⟨e', ob?'⟩ |
      ⟨lead', st', ψ', e?'⟩ | ⟨xs', ob'⟩ | ⟨ls', e?'⟩ | body' <;>
    simp only [Move.kind, reduceCtorEq] at hk
  all_goals simp only [move, List.cons_append, List.nil_append, List.append_assoc,
    List.cons.injEq, Tok.phrase.injEq, Tok.formula.injEq, Tok.name.injEq, reduceCtorEq, false_and,
    and_false, true_and] at h
  -- A claim, a binding, a witness.
  case claim.claim =>
    obtain ⟨rfl, rfl⟩ := chain_unique _ _ r s (endsMove_endsChain hr) (endsMove_endsChain hs) h
    exact ⟨rfl, rfl⟩
  case bind.none.bind.none =>
    obtain ⟨rfl, rfl⟩ :=
      binders_unique _ _ r s (endsMove_not rfl rfl hr) (endsMove_not rfl rfl hs) h
    exact ⟨rfl, rfl⟩
  case bind.some.bind.some =>
    obtain ⟨rfl, h₁⟩ := binders_unique _ _ _ _ (afterBinders _ r) (afterBinders _ s) h
    obtain ⟨rfl, rfl⟩ := obligation_pf _ _ r s h₁
    exact ⟨rfl, rfl⟩
  case bindEach.bindEach =>
    have chooseTail (ts : List Token) : NotBegins bindersTail (.phrase .choose :: ts) :=
      .cons (by simp [bindersTail, opensTypes, isColon, isRelation, isAndFurther,
        isSuchThat, isAsTheType])
    have pointwiseTail (ts : List Token) :
        NotBegins bindersTail (.phrase .pointwiseObligation :: ts) :=
      .cons (by simp [bindersTail, opensTypes, isColon, isRelation, isAndFurther,
        isSuchThat, isAsTheType])
    obtain ⟨rfl, h₁⟩ := binders_unique _ _ _ _ (chooseTail _) (chooseTail _) h
    simp only [List.cons.injEq, true_and] at h₁
    obtain ⟨rfl, h₂⟩ := binders_unique _ _ _ _ (pointwiseTail _) (pointwiseTail _) h₁
    simp only [List.cons.injEq, Tok.formula.injEq, true_and] at h₂
    obtain ⟨rfl, h₃⟩ := h₂
    obtain ⟨rfl, rfl⟩ := obligation_pf _ _ r s h₃
    exact ⟨rfl, rfl⟩
  case witness.witness =>
    obtain ⟨rfl, h₁⟩ := formulas_pf _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := optObligation_unique _ _ r s (notObligation hr) (notObligation hs) h₁
    exact ⟨rfl, rfl⟩
  -- What suffices, what remains.
  case suffices.true.suffices.true =>
    obtain ⟨rfl, h₁⟩ := h
    split at h₁ <;> split at h₁
    · rename_i e e'
      rw [(isNothing_iff _).mp e, (isNothing_iff _).mp e']
      exact ⟨rfl, by simpa using h₁⟩
    · exact absurd (by simpa using h₁) (endsMove_ne_obligation hr _ s)
    · exact absurd (by simpa using h₁.symm) (endsMove_ne_obligation hs _ r)
    · obtain ⟨rfl, rfl⟩ := obligation_pf _ _ r s h₁
      exact ⟨rfl, rfl⟩
  case suffices.false.suffices.false =>
    split at h <;> split at h
    · rename_i e e'
      simp only [List.cons_append, List.nil_append, List.cons.injEq, Tok.formula.injEq,
        true_and] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [(restatesByDefinition_iff _).mp e, (restatesByDefinition_iff _).mp e']
      exact ⟨rfl, rfl⟩
    · simp at h
    · simp at h
    · simp only [List.cons_append, List.cons.injEq, Tok.formula.injEq, true_and] at h
      obtain ⟨rfl, h₁⟩ := h
      obtain ⟨rfl, rfl⟩ := obligation_pf _ _ r s h₁
      exact ⟨rfl, rfl⟩
  case suffices.false.suffices.true =>
    split at h <;> (try split at h) <;> simp at h
  case suffices.true.suffices.false =>
    split at h <;> (try split at h) <;> simp at h
  -- Definitions.
  case define.define =>
    obtain ⟨rfl, h₁⟩ := h
    obtain ⟨rfl, h₂⟩ := opt_unique (tagged_pf (tag := .punct .colon) fun _ _ e => by cases e; rfl)
      (C := isColon) (fun _ => ⟨_, _, rfl, rfl⟩) _ _ _ _ (.cons rfl) (.cons rfl) h₁
    simp only [List.cons.injEq, Tok.formula.injEq, true_and] at h₂
    obtain ⟨rfl, h₃⟩ := h₂
    obtain ⟨rfl, rfl⟩ := optObligation_unique _ _ r s (notObligation hr) (notObligation hs) h₃
    exact ⟨rfl, rfl⟩
  case define.defineBy => rcases τ? with _ | τ <;> simp [opt] at h
  case define.defineUnique => rcases τ? with _ | τ <;> simp [opt] at h
  case defineBy.define => rcases τ?' with _ | τ <;> simp [opt] at h
  case defineUnique.define => rcases τ?' with _ | τ <;> simp [opt] at h
  case defineBy.defineBy =>
    obtain ⟨rfl, rfl, rfl, h₁⟩ := h
    split at h₁ <;> split at h₁
    · rename_i e e'
      rw [(isNothing_iff _).mp e, (isNothing_iff _).mp e']
      exact ⟨rfl, by simpa using h₁⟩
    · exact absurd (by simpa using h₁) (endsMove_ne_obligation hr _ s)
    · exact absurd (by simpa using h₁.symm) (endsMove_ne_obligation hs _ r)
    · obtain ⟨rfl, rfl⟩ := obligation_pf _ _ r s h₁
      exact ⟨rfl, rfl⟩
  case defineUnique.defineUnique =>
    obtain ⟨rfl, rfl, rfl, h₁⟩ := h
    obtain ⟨rfl, rfl⟩ := obligation_pf _ _ r s h₁
    exact ⟨rfl, rfl⟩
  -- Suppositions.
  case suppose.plain.suppose.plain =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  case suppose.plain.suppose.case =>
    cases caseName?' with
    | none => exact absurd h.2 (endsMove_ne_obligation hr _ s)
    | some name =>
      obtain ⟨t, r', rfl, ht⟩ := hr
      simp only [Option.map_some, called, labelName, List.cons_append, List.cons.injEq] at h
      obtain ⟨_, rfl, _⟩ := h
      simp [endsMove] at ht
  case suppose.case.suppose.plain =>
    cases caseName? with
    | none => exact absurd h.2.symm (endsMove_ne_obligation hs _ r)
    | some name =>
      obtain ⟨t, s', rfl, ht⟩ := hs
      simp only [Option.map_some, called, labelName, List.cons_append, List.cons.injEq] at h
      obtain ⟨_, rfl, _⟩ := h
      simp [endsMove] at ht
  case suppose.plain.suppose.condition => exact absurd h.symm (label_ne_formula _ _ _ _)
  case suppose.condition.suppose.plain => exact absurd h (label_ne_formula _ _ _ _)
  case suppose.case.suppose.condition => exact absurd h.symm (label_ne_formula _ _ _ _)
  case suppose.condition.suppose.case => exact absurd h (label_ne_formula _ _ _ _)
  -- A supposition that names its hypothesis, `Suppose p, and call this h`: `, and call this` follows
  -- the formula, where the end of a move, an obligation, or a label's `holds` would.
  case suppose.named.suppose.named =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  case suppose.plain.suppose.named =>
    obtain ⟨t, r', rfl, ht⟩ := hr
    simp [endsMove] at ht
    rcases ht with rfl | rfl <;> simp_all
  case suppose.named.suppose.plain =>
    obtain ⟨t, s', rfl, ht⟩ := hs
    simp [endsMove] at ht
    rcases ht with rfl | rfl <;> simp_all
  case suppose.named.suppose.case =>
    cases caseName?' with
    | none =>
      obtain ⟨t, rest, e, ht⟩ := obligation_head ob'
      rw [e] at h
      simp only [Option.map_none, called, List.nil_append, List.cons_append,
        List.cons.injEq] at h
      obtain ⟨_, rfl, _⟩ := h
      simp [opensObligation, opensReason, opensDischarge] at ht
    | some name =>
      simp only [Option.map_some, called, labelName, List.cons_append,
        List.cons.injEq, Tok.name.injEq, true_and] at h
      exact absurd h.2.2 (endsMove_ne_obligation hr _ s)
  case suppose.case.suppose.named =>
    cases caseName? with
    | none =>
      obtain ⟨t, rest, e, ht⟩ := obligation_head ob
      rw [e] at h
      simp only [Option.map_none, called, List.nil_append, List.cons_append,
        List.cons.injEq] at h
      obtain ⟨_, rfl, _⟩ := h
      simp [opensObligation, opensReason, opensDischarge] at ht
    | some name =>
      simp only [Option.map_some, called, labelName, List.cons_append,
        List.cons.injEq, Tok.name.injEq, true_and] at h
      exact absurd h.2.2.symm (endsMove_ne_obligation hs _ r)
  case suppose.named.suppose.condition => exact absurd h.symm (label_ne_formula _ _ _ _)
  case suppose.condition.suppose.named => exact absurd h (label_ne_formula _ _ _ _)
  case suppose.case.suppose.case =>
    obtain ⟨rfl, h₁⟩ := h
    have afterObligation : ∀ ob r, NotBegins (· == .phrase .andCallThis) (obligation ob ++ r) := by
      intro ob r
      apply NotBegins.append_of_begins r (obligation_head ob)
      intro t ht
      cases t <;> simp [opensObligation, opensReason, opensDischarge] at ht ⊢
      rename_i phrase
      cases phrase <;> simp at ht ⊢
    obtain ⟨names, h₂⟩ := called_unique _ _ _ _ (afterObligation ob r) (afterObligation ob' s) h₁
    have same : caseName? = caseName?' := by
      exact (Option.map_inj_right (fun _ _ h => Label.fact.inj h)).mp names
    subst caseName?'
    obtain ⟨rfl, rfl⟩ := obligation_pf _ _ r s h₂
    exact ⟨rfl, rfl⟩
  case suppose.withoutLoss.suppose.withoutLoss =>
    obtain ⟨rfl, h₁⟩ := h
    obtain ⟨rfl, rfl⟩ := obligation_pf _ _ r s h₁
    exact ⟨rfl, rfl⟩
  case suppose.condition.suppose.condition =>
    obtain ⟨rfl, h₁⟩ := label_pf _ _ _ _ h
    simp only [List.cons.injEq, Tok.formula.injEq, true_and] at h₁
    obtain ⟨rfl, rfl⟩ := h₁
    exact ⟨rfl, rfl⟩
  case suppose.byContradiction.suppose.byContradiction =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  case suppose.direction.true.suppose.direction.true =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  case suppose.direction.false.suppose.direction.false =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  -- Substitutions, splits, closes.
  case substitute.substitute =>
    obtain ⟨rfl, h₁⟩ := substitutions_pf _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := optObligation_unique _ _ r s (notObligation hr) (notObligation hs) h₁
    exact ⟨rfl, rfl⟩
  case split.split =>
    obtain ⟨rfl, rfl⟩ := split_unique _ _ r s hr hs h
    exact ⟨rfl, rfl⟩
  case close.close =>
    obtain ⟨rfl, h₁⟩ := closing_unique _ _ _ _ (afterOptObligation _ hr) (afterOptObligation _ hs) h
    obtain ⟨rfl, rfl⟩ := optObligation_unique _ _ r s (notObligation hr) (notObligation hs) h₁
    exact ⟨rfl, rfl⟩
  -- A replay: its lead, the substitution it states, its claim, and its ending.
  case similarly.similarly =>
    obtain ⟨rfl, h₁⟩ := replay_pf _ _ _ _ h
    obtain ⟨rfl, h₂⟩ := stated_pf _ _ _ _ h₁
    simp only [List.cons.injEq, Tok.formula.injEq] at h₂
    obtain ⟨rfl, h₃⟩ := h₂
    obtain ⟨rfl, rfl⟩ := optEnding_unique _ _ r s (endsMove_not rfl rfl hr)
      (endsMove_not rfl rfl hs) h₃
    exact ⟨rfl, rfl⟩
  -- `We have shown that (a) ⇒ (b) ⇒ …`: its labels, then how it ends.
  case shown.shown =>
    obtain ⟨rfl, h₁⟩ := labels_pf _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := opt_unique shownEnding_pf shownEnding_head _ _ r s
      (endsMove_not rfl rfl hr) (endsMove_not rfl rfl hs) h₁
    exact ⟨rfl, rfl⟩
  -- `If p, then the desired result holds`: its binders, then its obligation.
  case ifDesired.ifDesired =>
    have thenHolds : ∀ r : List Token,
        NotBegins bindersTail (.phrase .thenTheDesiredResultHolds :: r) := fun _ =>
      .cons (by simp [bindersTail, opensTypes, isColon, isRelation, isAndFurther, isSuchThat,
      isAsTheType])
    obtain ⟨rfl, h₁⟩ := binders_unique _ _ _ _ (thenHolds _) (thenHolds _) h
    simp only [List.cons.injEq, true_and] at h₁
    obtain ⟨rfl, rfl⟩ := obligation_pf _ _ r s h₁
    exact ⟨rfl, rfl⟩
  -- A block read as one sentence: its sentences, bracketed.
  case block.block =>
    obtain ⟨rfl, h₁⟩ := text_unique _ _ _ _ (.cons rfl) (.cons rfl) h
    simp only [List.cons.injEq, true_and] at h₁
    exact ⟨rfl, h₁⟩
termination_by structural a _ _ _ _ _ _ => a

end

end Print

/-! ## The printer is injective -/

/-- Two core texts that print alike are the same text: the round trip, which requires the printed
core text to be the source, pins down the core text the checker reads. -/
theorem Text.print_injective {t₁ t₂ : Text} (h : t₁.print = t₂.print) : t₁ = t₂ :=
  (Print.text_unique t₁ t₂ [] [] .nil .nil (by simpa [Text.print] using h)).1

/-! ## With formulas as their source text -/

/-- A token with its formula's payload forgotten. -/
def Tok.erase {φ : Type} : Tok φ → Tok Unit
  | .word w => .word w
  | .phrase p => .phrase p
  | .relation r => .relation r
  | .punct p => .punct p
  | .lead w => .lead w
  | .name n => .name n
  | .selection kind => .selection kind
  | .number n => .number n
  | .part c => .part c
  | .condition c => .condition c
  | .factLabel h => .factLabel h
  | .display n => .display n
  | .formula _ => .formula ()
  | .draft => .draft
  | .implied => .implied
  | .stop => .stop
  | .indent => .indent
  | .dedent => .dedent

/-- A token's formula, if it is one. -/
def Tok.formula? {φ : Type} : Tok φ → Option φ
  | .formula f => some f
  | _ => none

/-- A source token and a printed one agree: they are the same token, but for a formula, whose
source text `R` relates to the term the core text records for it, as elaborating the text in
its slot gives the term. -/
def Tok.Agrees {φ ψ : Type} (R : φ → ψ → Prop) (a : Tok φ) (b : Tok ψ) : Prop :=
  a.erase = b.erase ∧ ∀ x y, a.formula? = some x → b.formula? = some y → R x y

/-- Under a relation that gives one term for a text, a source token agrees with at most one
printed token. -/
theorem Tok.Agrees.unique {φ ψ : Type} {R : φ → ψ → Prop}
    (functional : ∀ x a b, R x a → R x b → a = b) {x : Tok φ} {a b : Tok ψ}
    (ha : x.Agrees R a) (hb : x.Agrees R b) : a = b := by
  obtain ⟨ea, fa⟩ := ha
  obtain ⟨eb, fb⟩ := hb
  cases x <;> cases a <;> simp [Tok.erase] at ea <;> cases b <;> simp_all [Tok.erase, Tok.formula?]
  rename_i f g h
  exact functional f g h fa fb

/-- Each token of a source agrees with the printed token in its place, and there are as many. -/
def Tok.AgreeAll {φ ψ : Type} (R : φ → ψ → Prop) : List (Tok φ) → List (Tok ψ) → Prop
  | [], [] => True
  | a :: as, b :: bs => a.Agrees R b ∧ AgreeAll R as bs
  | _, _ => False

/-- The round trip, with formulas carried as their source text: if each source token agrees with
the printed core text's, under an elaboration `R` that gives at most one term for a text, the
source determines the core text. So `arta check`, tokenizing the source with each formula as
its text, and requiring it to agree with the certificate's text printed, reads the one core text
the source writes. -/
theorem Text.print_determined {φ : Type} (R : φ → Term → Prop)
    (functional : ∀ x a b, R x a → R x b → a = b) (source : List (Tok φ)) {t₁ t₂ : Text}
    (h₁ : Tok.AgreeAll R source t₁.print) (h₂ : Tok.AgreeAll R source t₂.print) : t₁ = t₂ := by
  apply Text.print_injective
  generalize t₁.print = p₁ at h₁
  generalize t₂.print = p₂ at h₂
  induction source generalizing p₁ p₂ with
  | nil =>
    cases p₁ <;> cases p₂ <;> simp_all [Tok.AgreeAll]
  | cons x source ih =>
    cases p₁ with
    | nil => simp [Tok.AgreeAll] at h₁
    | cons a p₁ =>
      cases p₂ with
      | nil => simp [Tok.AgreeAll] at h₂
      | cons b p₂ =>
        obtain ⟨ha, h₁⟩ := h₁
        obtain ⟨hb, h₂⟩ := h₂
        rw [Tok.Agrees.unique functional ha hb, ih _ h₁ _ h₂]

/-- Exact equality for the mutually nested core text, through its injective encoding. -/
def Text.decEq (a b : Text) : Decidable (a = b) :=
  if same : a.print = b.print then .isTrue (Text.print_injective same)
  else .isFalse (fun equality => same (congrArg Text.print equality))

end ArtaSemantics
