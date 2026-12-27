import ArtaSemantics.Core

/-! Pure erasure of justification terms, shared by correspondence and the P1 printer theorem.
The erasure keeps every claim, citation, label, binder, and block position. It changes only the
term after a written justification, recursively through blocks and consequences. -/

namespace ArtaSemantics

/-! ## Erasing justifications -/

namespace Justifications

/-- The term every justification is replaced by. Any constant would do. -/
def erased : Term := .sort

mutual

/-- A text, every justification `erased`. -/
def text : List Sentence → List Sentence
  | [] => []
  | s :: ss => sentence s :: text ss

/-- A sentence, every justification `erased`: its move's and its consequences'. -/
def sentence : Sentence → Sentence
  | .mk fs l rs m cs => .mk fs l rs (move m) (consequences cs)

/-- A discharge: a justification `erased`, a block's justifications `erased`. -/
def discharge : Discharge → Discharge
  | .term _ => .term erased
  | .block body => .block (text body)
  | .draft => .draft
  | .implied => .implied
  | .inspection => .inspection
  | .citedContradiction against => .citedContradiction against

/-- An obligation, its discharge's justifications `erased`. -/
def obligation : Obligation → Obligation
  | .mk rs d => .mk rs (discharge d)

/-- An optional obligation. -/
def optObligation : Option Obligation → Option Obligation
  | none => none
  | some ob => some (obligation ob)

/-- A link, its obligation's justifications `erased`. -/
def link : Link → Link
  | .mk r st w ob => .mk r st w (obligation ob)

/-- A chain's links. -/
def links : List Link → List Link
  | [] => []
  | l :: ls => link l :: links ls

/-- An ending, a contradiction's obligation's justifications `erased`. -/
def ending : Ending → Ending
  | .desired => .desired
  | .contradiction xs ob => .contradiction xs (obligation ob)
  | .completing what => .completing what

/-- An optional ending. -/
def optEnding : Option Ending → Option Ending
  | none => none
  | some e => some (ending e)

/-- A chain: its links', its ending's, and its consequences' justifications `erased`. -/
def chain : Chain → Chain
  | .mk xs ls e? cs => .mk xs (links ls) (optEnding e?) (consequences cs)

/-- A consequence, its claim's justifications `erased`. -/
def consequence : Consequence → Consequence
  | .mk rs c => .mk rs (chain c)

/-- Consequences in turn. -/
def consequences : List Consequence → List Consequence
  | [] => []
  | c :: cs => consequence c :: consequences cs

/-- A supposition, the obligation of a case or a reduction `erased`. -/
def supposition : Supposition → Supposition
  | .plain => .plain
  | .named h => .named h
  | .case ob name? => .case (obligation ob) name?
  | .byContradiction => .byContradiction
  | .withoutLoss ob => .withoutLoss (obligation ob)
  | .direction first => .direction first
  | .condition l => .condition l

/-- A split, a listed analysis's obligation and a case's block `erased`. -/
def split : Split → Split
  | .induction x p g => .induction x p g
  | .cases x p? => .cases x p?
  | .simultaneous x claims => .simultaneous x claims
  | .computed e => .computed e
  | .listed ps ob => .listed ps (obligation ob)
  | .excludedMiddle p q => .excludedMiddle p q
  | .statedMotive k state start last => .statedMotive k state start last
  | .case c? ns l? ps body => .case c? ns l? ps (text body)
  | .motiveCase c body => .motiveCase c (text body)

/-- A move, every obligation's and block's justifications `erased`. -/
def move : Move → Move
  | .claim c => .claim (chain c)
  | .bind xs ob? => .bind xs (optObligation ob?)
  | .bindEach indices xs pointwise ob => .bindEach indices xs pointwise (obligation ob)
  | .suffices q ob onlyGoal => .suffices q (obligation ob) onlyGoal
  | .witness ts ob? => .witness ts (optObligation ob?)
  | .define x τ? t ob? => .define x τ? t (optObligation ob?)
  | .defineBy x τ spec ob => .defineBy x τ spec (obligation ob)
  | .defineUnique x τ spec ob => .defineUnique x τ spec (obligation ob)
  | .suppose p mode => .suppose p (supposition mode)
  | .substitute ps ob? => .substitute ps (optObligation ob?)
  | .split s => .split (split s)
  | .close e ob? => .close (ending e) (optObligation ob?)
  | .similarly lead st ψ e? => .similarly lead st ψ (optEnding e?)
  | .ifDesired xs ob => .ifDesired xs (obligation ob)
  | .shown labels e? => .shown labels e?
  | .block body => .block (text body)

end

end Justifications

/-- A core text with every justification replaced by one constant term: what of the text a reader
reads, a justification being read only as the leaf it must be (`Discharges.term`). -/
def Text.eraseJustifications (t : Text) : Text := Justifications.text t

/-- Erasure maps sentences independently; it never changes their positions. -/
theorem Text.eraseJustifications_map (text : Text) :
    text.eraseJustifications = text.map Justifications.sentence := by
  induction text with
  | nil => rfl
  | cons sentence text ih => simp [Text.eraseJustifications, Justifications.text] at ih ⊢; exact ih

/-- Erasure preserves the number of source sentences. -/
@[simp] theorem Text.eraseJustifications_length (text : Text) :
    text.eraseJustifications.length = text.length := by
  rw [Text.eraseJustifications_map, List.length_map]

/-- Erasure preserves the sentence at each source position. -/
theorem Text.eraseJustifications_getElem? (text : Text) (i : Nat) :
    text.eraseJustifications[i]? = text[i]?.map Justifications.sentence := by
  rw [Text.eraseJustifications_map, List.getElem?_map]

end ArtaSemantics
