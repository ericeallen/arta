import ArtaSemantics.Core

/-!
# A core text's justifications, mapped

Each written justification `:= j` of a core text replaced by `f j`, everything else kept: how the
assembly puts each justification's leaf in its place, the leaf the skeleton has at its obligation
, once the search has found it.
-/

namespace Arta.Certify.Fill

open ArtaSemantics

mutual

/-- A text, each justification mapped. -/
def text (f : Term → Term) : List Sentence → List Sentence
  | [] => []
  | s :: ss => sentence f s :: text f ss

/-- A sentence, each justification mapped: its move's and its consequences'. -/
def sentence (f : Term → Term) : Sentence → Sentence
  | .mk fs l rs m cs => .mk fs l rs (move f m) (consequences f cs)

/-- A discharge: a justification mapped, a block's justifications mapped. -/
def discharge (f : Term → Term) : Discharge → Discharge
  | .term j => .term (f j)
  | .block body => .block (text f body)
  | .draft => .draft
  | .implied => .implied
  | .inspection => .inspection
  | .citedContradiction against => .citedContradiction against

/-- An obligation, its discharge's justifications mapped. -/
def obligation (f : Term → Term) : Obligation → Obligation
  | .mk rs d => .mk rs (discharge f d)

/-- An optional obligation. -/
def optObligation (f : Term → Term) : Option Obligation → Option Obligation
  | none => none
  | some ob => some (obligation f ob)

/-- A link, its obligation's justifications mapped. -/
def link (f : Term → Term) : Link → Link
  | .mk r st w ob => .mk r st w (obligation f ob)

/-- A chain's links. -/
def links (f : Term → Term) : List Link → List Link
  | [] => []
  | l :: ls => link f l :: links f ls

/-- An ending, a contradiction's obligation's justifications mapped. -/
def ending (f : Term → Term) : Ending → Ending
  | .desired => .desired
  | .contradiction xs ob => .contradiction xs (obligation f ob)
  | .completing what => .completing what

/-- An optional ending. -/
def optEnding (f : Term → Term) : Option Ending → Option Ending
  | none => none
  | some e => some (ending f e)

/-- A chain: its links', its ending's, and its consequences' justifications mapped. -/
def chain (f : Term → Term) : Chain → Chain
  | .mk xs ls e? cs => .mk xs (links f ls) (optEnding f e?) (consequences f cs)

/-- A consequence, its claim's justifications mapped. -/
def consequence (f : Term → Term) : Consequence → Consequence
  | .mk rs c => .mk rs (chain f c)

/-- Consequences in turn. -/
def consequences (f : Term → Term) : List Consequence → List Consequence
  | [] => []
  | c :: cs => consequence f c :: consequences f cs

/-- A supposition, the obligation of a case or a reduction mapped. -/
def supposition (f : Term → Term) : Supposition → Supposition
  | .plain => .plain
  | .named h => .named h
  | .case ob name? => .case (obligation f ob) name?
  | .byContradiction => .byContradiction
  | .withoutLoss ob => .withoutLoss (obligation f ob)
  | .direction first => .direction first
  | .condition l => .condition l

/-- A split, a listed analysis's obligation and a case's block mapped. -/
def split (f : Term → Term) : Split → Split
  | .induction x p g => .induction x p g
  | .cases x p? => .cases x p?
  | .simultaneous x claims => .simultaneous x claims
  | .computed e => .computed e
  | .listed ps ob => .listed ps (obligation f ob)
  | .excludedMiddle p q => .excludedMiddle p q
  | .statedMotive k state start last => .statedMotive k state start last
  | .case c? ns l? ps body => .case c? ns l? ps (text f body)
  | .motiveCase c body => .motiveCase c (text f body)

/-- A move, every obligation's and block's justifications mapped. -/
def move (f : Term → Term) : Move → Move
  | .claim c => .claim (chain f c)
  | .bind xs ob? => .bind xs (optObligation f ob?)
  | .bindEach indices xs pointwise ob => .bindEach indices xs pointwise (obligation f ob)
  | .suffices q ob onlyGoal => .suffices q (obligation f ob) onlyGoal
  | .witness ts ob? => .witness ts (optObligation f ob?)
  | .define x τ? t ob? => .define x τ? t (optObligation f ob?)
  | .defineBy x τ spec ob => .defineBy x τ spec (obligation f ob)
  | .defineUnique x τ spec ob => .defineUnique x τ spec (obligation f ob)
  | .suppose p mode => .suppose p (supposition f mode)
  | .substitute ps ob? => .substitute ps (optObligation f ob?)
  | .split s => .split (split f s)
  | .close e ob? => .close (ending f e) (optObligation f ob?)
  | .similarly lead st ψ e? => .similarly lead st ψ (optEnding f e?)
  | .ifDesired xs ob => .ifDesired xs (obligation f ob)
  | .shown labels e? => .shown labels e?
  | .block body => .block (text f body)

end


end Arta.Certify.Fill
