import ArtaSemantics.Soundness
import ArtaSemantics.ErasureSlots

/-!
# Where the relation reads each sentence

The round trip elaborates each formula of the source again and requires it to be the term the
core text records. A term means what it does only in a context: the model numbers variables by
position, so `#5` is one variable in one branch and another in the next. The context the round
trip elaborates a sentence in must be the one the relation read it in, and ArtaReader's own numbering is not to be trusted for it. So the checker reports, for
each step of the derivation it accepts, where the sentence the step reads is in the source and the
context the step reads it in (`Reading`, `readingsOf`), and `checkDerivation_readings` proves the
report right.

A sentence is named by its path through the text's blocks (`Text.sentenceAt?`): `[i]` for the
proof's `i`th sentence, and `p ++ [k, j]` for the `j`th sentence of the block in slot `k` of the
sentence at `p` (`Sentence.slots`). Each step reads its text's first sentence, and the sentences
its row reads itself (`Step.reads`): a case analysis its items, `Case p` among them, where the
analysis is. A reading follows a derivation of `Corr` from step to step,
each continuation's text where its row says it is (`Place`), so that the readings are those of
the derivation itself (`CorrRead`), not of some other reading of the same text: one sentence can be
read in several places, `In each case, S` once in each case, and two sentences can be alike, and
only the derivation says which context read which. What a step reads is the source's sentence or
what an earlier step made of it where it is (`Sentence.Read`): `Then S` read as `S`, the rest of
`Let x, y` as `Let y`, a sentence and its consequence `, so q` each as a sentence of its own. A
replay's continuation reads the replayed block's text renamed, no text of the source, and is not
reported: the round trip reads that block where it is.
-/

namespace ArtaSemantics

/-! ## Paths and places -/

/-- The sentence at a path through a text's blocks: `[i]` the text's `i`th sentence, and
`i :: k :: p` the sentence at `p` in the block in slot `k` of the `i`th (`Sentence.slots`). -/
def Text.sentenceAt? : Text → List Nat → Option Sentence
  | _, [] => none
  | t, [i] => t[i]?
  | t, i :: k :: rest =>
    match t[i]? with
    | some s =>
      match s.slots[k]? with
      | some (some body) => body.sentenceAt? rest
      | _ => none
    | none => none

/-- Where a sentence a step reads is in the source: the path of the source's sentence it is, or
was made from; and how many of that sentence's slots come before its own, nonzero only for a
consequence a step made a sentence of its own. -/
structure Location where
  path : List Nat
  slots : Nat := 0
  /-- Exact case transports encountered on the path, in application order. -/
  renamings : List VariableRenaming := []
  deriving DecidableEq, Repr, Inhabited

/-- The locations of the sentences of the proof's text. -/
def Location.ofText (t : Text) : List Location :=
  (List.range t.length).map fun i => ⟨[i], 0, []⟩

/-- The locations of the `n` sentences of the block in slot `slot` of the sentence at `loc`. -/
def Location.ofBlock (loc : Location) (slot n : Nat) : List Location :=
  (List.range n).map fun j => ⟨loc.path ++ [loc.slots + slot, j], 0, loc.renamings⟩

/-- Where the sentences of a continuation's text `c` are, from where those of its step's text
`t` are, `locs`, as its place says; none for a replay's, no text of the source. -/
def Place.locate (locs : List Location) (t c : Text) : Place → Option (List Location)
  | .rest | .substitution => some ((locs.drop (t.length - c.length)).take c.length)
  | .from m => some ((locs.drop (t.length - m)).take c.length)
  | .consequence =>
    match locs, t with
    | loc :: more, s :: _ =>
      s.splitConsequence.map fun (first, _) =>
        loc :: { loc with slots := loc.slots + first.slots.length } :: more
    | _, _ => none
  | .block m slot => (locs[t.length - m]?).map fun loc => loc.ofBlock slot c.length
  | .replay => none
  | .rejustified original => original.locate locs t c
  | .transported mapping original => (original.locate locs t c).map fun locations =>
      locations.map fun loc => { loc with renamings := loc.renamings ++ [mapping] }

/-- A reading: the path of the sentence a step reads (`Text.sentenceAt?`), the context the step
reads it in, the goal the step reads it against, and the sentence the step reads, the source's or
what an earlier step made of it. The goal is what a formula's expected type is a function of: `Take 1` against `∃ C : ℝ, C > 0` reads
`1` as a real, and the round trip elaborates it so. -/
structure Reading where
  path : List Nat
  ctx : Context
  goal : Term
  sentence : Sentence
  renamings : List VariableRenaming := []

/-- The reading of a step at `Γ` against `G` of the text `text`, its sentences at `locs`: its first
sentence, where it is. A text with no sentence, as a result that the following are equivalent
closed with none left, reads none. -/
def headReading (locs : List Location) (Γ : Context) (G : Term) : Text → List Reading
  | s :: _ =>
    match locs with
    | loc :: _ => [⟨loc.path, Γ, G, s, loc.renamings⟩]
    | [] => []
  | [] => []

/-- The readings of the sentences of a step's text `t` at `Γ` against `G` that its row reads
itself, besides its first (`Step.reads`, by their places counted back from the end of `t`): a case
analysis's items, read where the analysis is, against its goal. -/
def readsReadings (locs : List Location) (Γ : Context) (G : Term) (t : Text) :
    List Nat → List Reading
  | [] => []
  | m :: ms =>
    (match locs[t.length - m]?, t[t.length - m]? with
      | some loc, some s => [⟨loc.path, Γ, G, s, loc.renamings⟩]
      | _, _ => []) ++ readsReadings locs Γ G t ms

/-! ## What a step reads

What a step leaves of the sentence it reads, for the step after it to read where the sentence is:
a lead word taken off, a frame, an unfolding read before the cases, an ending the rows make
explicit, the rest of a binding after its first name. -/

/-- One step's making of a sentence from the one it reads, the sentence read again where it is
(`Matches.lead`, the rows of a frame, `unmarkedCloses`, `completingClaim`, `impliedClaim`,
`impliedCompleting`, `unfoldingCases`, `introduce`), or the sentence itself. -/
inductive Sentence.Becomes : Sentence → Sentence → Prop where
  | same {s : Sentence} : Sentence.Becomes s s
  | lead {frames : List Frame} {w : String} {reasons : List Reason} {m : Move}
      {cs : List Consequence} :
      Sentence.Becomes (.mk frames (some w) reasons m cs) (.mk frames none reasons m cs)
  | frame {f : Frame} {frames : List Frame} {lead : Option String} {reasons : List Reason}
      {m : Move} {cs : List Consequence} :
      Sentence.Becomes (.mk (f :: frames) lead reasons m cs) (.mk frames lead reasons m cs)
  | desired {frames : List Frame} {lead : Option String} {reasons : List Reason} {xs : Binders}
      {links : List Link} {cs cs' : List Consequence} :
      Sentence.Becomes (.mk frames lead reasons (.claim (.mk xs links none cs)) cs')
        (.mk frames lead reasons (.claim (.mk xs links (some .desired) cs)) cs')
  | implied {frames : List Frame} {lead : Option String} {reasons : List Reason} {xs : Binders}
      {links : List Link} {a b : Label} {cs cs' : List Consequence} :
      Sentence.Becomes
        (.mk frames lead reasons (.claim (.mk xs links (some (.completing (.implication a b))) cs))
          cs')
        (.mk (Frame.afterImplication frames) lead reasons (.claim (.mk xs links (some .desired) cs)) cs')
  | impliedCompleting {frames : List Frame} {lead : Option String} {reasons : List Reason}
      {xs : Binders} {links : List Link} {a b : Label} {cs cs' : List Consequence} :
      Sentence.Becomes
        (.mk frames lead reasons
          (.claim (.mk xs links (some (.completing (.implicationAndProof a b))) cs)) cs')
        (.mk frames lead reasons (.claim (.mk xs links (some (.completing (.implication a b))) cs))
          cs')
  | completing {frames : List Frame} {lead : Option String} {reasons : List Reason}
      {xs : Binders} {links : List Link} {cs cs' : List Consequence} {completed : Completed} :
      Sentence.Becomes
        (.mk frames lead reasons (.claim (.mk xs links (some (.completing completed)) cs)) cs')
        (.mk frames lead reasons (.claim (.mk xs links (some .desired) cs)) cs')
  | unfolded {frames : List Frame} {lead : Option String} {names : List Lean.Name}
      {places? : Option (List (Option Lean.Name))} {m : Move} {cs : List Consequence} :
      Sentence.Becomes (.mk frames lead [.unfolding names places?] m cs) (.mk frames lead [] m cs)
  | introduced {xs : Binders} {more : List Lean.Name} {v : Term} :
      more ≠ [] →
      Sentence.Becomes (moveSentence [] (.bind xs none))
        (moveSentence [] (.bind (xs.afterFirst v more) none))
  /-- The supposition of `Let x be such that p` once its names are introduced, `Suppose p`.
-/
  | supposed {xs : Binders} {p : Term} :
      Sentence.Becomes (moveSentence [] (.bind xs none)) (moveSentence [] (.suppose p .plain))

  /-- The remaining substitution pairs keep their original sentence position. -/
  | substituted {e x : Term} {next : Term × Term} {more : List (Term × Term)} :
      Sentence.Becomes (moveSentence [] (.substitute ((e, x) :: next :: more) none))
        (moveSentence [] (.substitute (next :: more) none))

/-- That a step reads `s` where the source has `source`: the source's sentence, what steps made of
it (`Becomes`), or, of a sentence with consequences, the sentence or its first consequence, each
made a sentence of its own (`Sentence.splitConsequence`). `k` is the number of the source's slots
before those of `s`, nonzero for a consequence. -/
inductive Sentence.Read (source : Sentence) : Nat → Sentence → Prop where
  | source : Sentence.Read source 0 source
  | becomes {k : Nat} {a b : Sentence} : Sentence.Read source k a → a.Becomes b →
      Sentence.Read source k b
  | substitution {k : Nat} {e x : Term} {next : Term × Term}
      {more : List (Term × Term)} {ob : Obligation} :
      Sentence.Read source k
        (moveSentence [] (.substitute ((e, x) :: next :: more) (some ob))) →
      Sentence.Read source k (moveSentence [] (.substitute (next :: more) none))
  | first {k : Nat} {a first next : Sentence} : Sentence.Read source k a →
      a.splitConsequence = some (first, next) → Sentence.Read source k first
  | next {k : Nat} {a first next : Sentence} : Sentence.Read source k a →
      a.splitConsequence = some (first, next) →
      Sentence.Read source (k + first.slots.length) next
  /-- A shared branch sentence under its exact checked variable transport. -/
  | branchRenaming {k : Nat} {a b : Sentence} {mapping : VariableRenaming} :
      Sentence.Read source k a →
      Justifications.sentence (a.rename mapping.apply) = Justifications.sentence b →
      Sentence.Read source k b
  /-- The same written sentence, with justification terms supplied in this reading's scope. -/
  | justifications {k : Nat} {a b : Sentence} : Sentence.Read source k a →
      Justifications.sentence a = Justifications.sentence b → Sentence.Read source k b

/-! ## The readings of a derivation

`CorrRead` is `CorrAt` with each step's reading: a derivation of correspondence, and the readings
of its steps, in the derivation's order, each where its sentence is. Each continuation's text is
read where its row's `Place` says, each block of an obligation in its slot of the step's sentence.
It is `CorrAt` and more (`CorrRead.corrAt`); the readings say where each step of that derivation
reads, and in what context. -/

mutual

/-- `Discharges`, with the readings of a block that discharges the obligation, the obligation's
discharge in slot `slot` of the sentence at `loc`. -/
inductive DischargesRead (J : Judgments) (sig : Signature) (aux : Auxiliaries) :
    Location → Nat → Replayable → Context → Term → Discharge → Skeleton → List Reading → Prop where
  | term {loc : Location} {slot : Nat} {R : Replayable} {Γ : Context} {φ j : Term} :
      DischargesRead J sig aux loc slot R Γ φ (.term j) (.leaf j) []
  | draft {loc : Location} {slot : Nat} {R : Replayable} {Γ : Context} {φ j : Term} :
      DischargesRead J sig aux loc slot R Γ φ .draft (.leaf j) []
  | block {loc : Location} {slot : Nat} {R : Replayable} {Γ : Context} {φ : Term} {body : Text}
      {proof : Skeleton} {rs : List Reading} :
      CorrRead J sig aux (loc.ofBlock slot body.length) R Γ φ body proof rs →
      DischargesRead J sig aux loc slot R Γ φ (.block body) proof rs
  | inspection {loc : Location} {slot : Nat} {R : Replayable} {Γ : Context} {φ j : Term} :
      J.evident Γ φ → DischargesRead J sig aux loc slot R Γ φ .inspection (.leaf j) []
  | citedContradiction {loc : Location} {slot : Nat} {R : Replayable} {Γ : Context} {φ j : Term} {against : List Cited} :
      CitedContradiction J sig Γ against φ j → DischargesRead J sig aux loc slot R Γ φ (.citedContradiction against) (.leaf j) []

/-- `CorrAt`, its text's sentences at `locs`, with the readings of the steps of its derivation:
the step's own, its first sentence's and those of the sentences its row reads itself
(`Step.reads`), then those of the blocks of its obligations, in order, then those of its
continuations, in order. A replay's continuation corresponds, and is read nowhere. -/
inductive CorrRead (J : Judgments) (sig : Signature) (aux : Auxiliaries) :
    List Location → Replayable → Context → Term → Text → Skeleton → List Reading → Prop where
  | step {locs : List Location} {R : Replayable} {Γ : Context} {G : Term} {text : Text}
      {proof : Skeleton} {s : Step} {blocks continued : List (List Reading)} :
      Matches J sig aux R Γ G text proof s →
      (∀ p ∈ s.statements, J.conv p.1 p.2.1 p.2.2) →
      blocks.length = s.obligations.length →
      (∀ i o, s.obligations[i]? = some o → ∀ d, o.discharge? = some d →
        DischargesRead J sig aux (locs.headD default) o.slot (R.block s) o.ctx o.statement d
          o.proof (blocks.getD i [])) →
      (∀ i o, s.obligations[i]? = some o → o.discharge? = none → blocks.getD i [] = []) →
      (∀ o ∈ s.obligations,
        ReasonsHold J sig aux (group := R.inductionGroup?) o.ctx (o.argument?.getD o.ctx) o.statement o.proof o.reasons) →
      (∀ u ∈ s.uses, u.1.uses aux (.fvar u.2) = true) →
      continued.length = s.continuations.length →
      (∀ i c, s.continuations[i]? = some c → ∀ locs', c.place.locate locs text c.text = some locs' →
        CorrRead J sig aux locs' (R.into s c) c.ctx c.goal c.text c.proof
          (continued.getD i [])) →
      (∀ i c, s.continuations[i]? = some c → c.place.locate locs text c.text = none →
        CorrAt J sig aux (R.into s c) c.ctx c.goal c.text c.proof ∧ continued.getD i [] = []) →
      CorrRead J sig aux locs R Γ G text proof
        (headReading locs Γ G text ++ readsReadings locs Γ G text s.reads ++ blocks.flatten ++
          continued.flatten)

end

mutual

/-- A discharge with its readings is a discharge. -/
theorem DischargesRead.discharges {J : Judgments} {sig : Signature} {aux : Auxiliaries} :
    ∀ {loc : Location} {slot : Nat} {R : Replayable} {Γ : Context} {φ : Term} {d : Discharge}
      {proof : Skeleton} {rs : List Reading},
      DischargesRead J sig aux loc slot R Γ φ d proof rs → Discharges J sig aux R Γ φ d proof
  | _, _, _, _, _, _, _, _, .term => .term
  | _, _, _, _, _, _, _, _, .draft => .draft
  | _, _, _, _, _, _, _, _, .block corr => .block corr.corrAt
  | _, _, _, _, _, _, _, _, .inspection evident => .inspection evident
  | _, _, _, _, _, _, _, _, .citedContradiction evident => .citedContradiction evident

/-- A derivation with its readings is a derivation of `CorrAt`. -/
theorem CorrRead.corrAt {J : Judgments} {sig : Signature} {aux : Auxiliaries} :
    ∀ {locs : List Location} {R : Replayable} {Γ : Context} {G : Term} {text : Text}
      {proof : Skeleton} {rs : List Reading},
      CorrRead J sig aux locs R Γ G text proof rs → CorrAt J sig aux R Γ G text proof
  | _, _, _, _, _, _, _, .step m statements _ discharged _ reasons uses _ continued replayed =>
    .step m statements
      (fun o mem d found => by
        obtain ⟨i, at_i⟩ := List.getElem?_of_mem mem
        exact (discharged i o at_i d found).discharges)
      reasons uses
      (fun c mem => by
        obtain ⟨i, at_i⟩ := List.getElem?_of_mem mem
        cases located : c.place.locate _ _ c.text with
        | none => exact (replayed i c at_i located).1
        | some locs' => exact (continued i c at_i locs' located).corrAt)

end

end ArtaSemantics

namespace ArtaSemantics.Checker

open ArtaSemantics

/-! ## The checker's report -/

/-- What the checker calls to read a block or a continuation: where its sentences are, what a
replay at its beginning may name, its context, goal, text, proof, and derivation. -/
abbrev Reader := List Location → Replayable → Context → Term → Text → Skeleton → Derivation →
  List Reading

/-- The readings of an obligation's discharge, in slot `o.slot` of the sentence at `loc`: a
block's, by its derivation; nothing else reads a sentence. -/
def obligationReadings (read : Reader) (R : Replayable) (loc : Location) (o : Obligated)
    (block? : Option Derivation) : List Reading :=
  match o.discharge?, block? with
  | some (.block body), some d =>
    read (loc.ofBlock o.slot body.length) R o.ctx o.statement body o.proof d
  | _, _ => []

/-- The readings of each obligation's discharge, the blocks' derivations in order. -/
def obligationsReadings (read : Reader) (R : Replayable) (loc : Location) :
    List Obligated → List (Option Derivation) → List (List Reading)
  | [], _ => []
  | o :: os, blocks =>
    obligationReadings read R loc o (blocks.headD none) ::
      obligationsReadings read R loc os blocks.tail

/-- The readings of a continuation of the step `s`, its text where its place says, from where its
step's text `text` is, `locs`; none for a replay's. -/
def continuationReadings (read : Reader) (R : Replayable) (s : Step) (locs : List Location)
    (text : Text) (c : Continuation) (d : Derivation) : List Reading :=
  match c.place.locate locs text c.text with
  | some locs' => read locs' (R.into s c) c.ctx c.goal c.text c.proof d
  | none => []

/-- The readings of each continuation of the step `s`, by the derivations in order. -/
def continuationsReadings (read : Reader) (R : Replayable) (s : Step) (locs : List Location)
    (text : Text) : List Continuation → List Derivation → List (List Reading)
  | c :: cs, d :: ds =>
    continuationReadings read R s locs text c d :: continuationsReadings read R s locs text cs ds
  | _, _ => []

/-- Where the checker reads each sentence, walking a derivation at most `fuel` deep as `checkWith`
does: each step's reading (`headReading`), then its blocks', then its continuations'. -/
def readWith (sig : Signature) (aux : Auxiliaries) : Nat → Reader
  | 0 => fun _ _ _ _ _ _ _ => []
  | fuel + 1 => fun locs R Γ G text proof d =>
    match d with
    | .step row blocks _ continuations =>
      match checkRow sig aux R Γ G text proof row with
      | some (s, _) =>
        headReading locs Γ G text ++ readsReadings locs Γ G text s.reads ++
          (obligationsReadings (readWith sig aux fuel) (R.block s) (locs.headD default)
            s.obligations blocks).flatten ++
          (continuationsReadings (readWith sig aux fuel) R s locs text s.continuations
            continuations).flatten
      | none => []

/-! ## The report is the derivation's -/

variable {J : Judgments} {sig : Signature} {aux : Auxiliaries}

/-- The checker's recursive call, and its reader, are sound for `CorrRead`: whatever the call
accepts, on claims that hold, corresponds, with the reader's readings, wherever its sentences
are. -/
def RecurReads (J : Judgments) (sig : Signature) (aux : Auxiliaries) (recur : Recur)
    (read : Reader) : Prop :=
  ∀ locs R Γ G text proof d, Sound J (recur R Γ G text proof d)
    (CorrRead J sig aux locs R Γ G text proof (read locs R Γ G text proof d))

theorem obligationsReadings_length {read : Reader} {R : Replayable} {loc : Location} :
    ∀ (os : List Obligated) (blocks : List (Option Derivation)),
      (obligationsReadings read R loc os blocks).length = os.length
  | [], _ => rfl
  | _ :: os, blocks => by
    simp only [obligationsReadings, List.length_cons, obligationsReadings_length os blocks.tail]

/-- An obligation discharged by nothing reads nothing. -/
theorem obligationsReadings_undischarged {read : Reader} {R : Replayable} {loc : Location} :
    ∀ {os : List Obligated} {blocks : List (Option Derivation)} {i : Nat} {o : Obligated},
      os[i]? = some o → o.discharge? = none →
      (obligationsReadings read R loc os blocks).getD i [] = []
  | o' :: os, blocks, 0, o, found, empty => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
    simp [obligationsReadings, obligationReadings, empty]
  | _ :: os, blocks, i + 1, o, found, empty => by
    simp only [List.getElem?_cons_succ] at found
    simpa [obligationsReadings] using
      obligationsReadings_undischarged (read := read) (R := R) (loc := loc) (blocks := blocks.tail)
        found empty

/-- The check of an obligation's discharge is sound for its discharge with the readings of its
block, given that the recursive call is sound for `CorrRead`. -/
theorem dischargeCheck_reads {recur : Recur} {read : Reader}
    (reads : RecurReads J sig aux recur read) {complete : Bool} {R : Replayable} {o : Obligated}
    {block? : Option Derivation} {loc : Location} :
    Sound J (dischargeCheck sig recur complete R o block?)
      (∀ d, o.discharge? = some d → DischargesRead J sig aux loc o.slot R o.ctx o.statement d
        o.proof (obligationReadings read R loc o block?)) := by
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
        simp only [obligationReadings, discharge]
        rw [‹o.proof = _›, same]
        exact .term
    · exact none_sound
  · have discharge := ‹o.discharge? = _›
    split
    · exact none_sound
    · split
      · exact pass_sound fun d some => by
          rw [discharge] at some
          cases some
          simp only [obligationReadings, discharge]
          rw [‹o.proof = _›]
          exact .draft
      · exact none_sound
  · have discharge := ‹o.discharge? = _›
    exact (reads _ _ _ _ _ _ _).mono fun corr d' some => by
      rw [discharge] at some
      cases some
      simp only [obligationReadings, discharge]
      exact .block corr
  · exact none_sound
  · exact none_sound
  · have discharge := ‹o.discharge? = _›
    split
    · exact trust_sound.mono fun evident d some => by
        rw [discharge] at some
        cases some
        simp only [obligationReadings, discharge]
        rw [‹o.proof = _›]
        exact .inspection evident
    · exact none_sound
  · have discharge := ‹o.discharge? = _›
    split
    · exact citedContradictionCheck_sound.mono fun evident d some => by
        rw [discharge] at some
        cases some
        simp only [obligationReadings, discharge]
        rw [‹o.proof = _›]
        exact .citedContradiction evident
    · exact none_sound

/-- The check of each obligation's discharge is sound for each, with its readings. -/
theorem dischargesCheck_reads {recur : Recur} {read : Reader}
    (reads : RecurReads J sig aux recur read) {complete : Bool} {R : Replayable}
    {loc : Location} :
    ∀ (os : List Obligated) (blocks : List (Option Derivation)),
      Sound J (dischargesCheck sig recur complete R os blocks)
        (∀ i o, os[i]? = some o → ∀ d, o.discharge? = some d →
          DischargesRead J sig aux loc o.slot R o.ctx o.statement d o.proof
            ((obligationsReadings read R loc os blocks).getD i []))
  | [], _ => pass_sound fun _ _ found => nomatch found
  | o :: os, blocks =>
    (both_sound (dischargeCheck_reads reads (loc := loc))
      (dischargesCheck_reads reads (loc := loc) os blocks.tail)).mono
      fun ⟨first, rest⟩ i o' found => by
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          simpa [obligationsReadings] using first
        | succ i =>
          simp only [List.getElem?_cons_succ] at found
          simpa [obligationsReadings] using rest i o' found

/-- The check of each continuation is sound for each, with its readings where its text is, or,
for a replay's, for `CorrAt`, reading nothing. -/
theorem continuationsCheck_reads {recur : Recur} {read : Reader}
    (reads : RecurReads J sig aux recur read) (sound : RecurSound J recur (CorrAt J sig aux))
    {R : Replayable} {s : Step} {locs : List Location} {text : Text} :
    ∀ (cs : List Continuation) (ds : List Derivation),
      Sound J (continuationsCheck recur R s cs ds)
        ((continuationsReadings read R s locs text cs ds).length = cs.length ∧
          (∀ i c, cs[i]? = some c → ∀ locs', c.place.locate locs text c.text = some locs' →
            CorrRead J sig aux locs' (R.into s c) c.ctx c.goal c.text c.proof
              ((continuationsReadings read R s locs text cs ds).getD i [])) ∧
          (∀ i c, cs[i]? = some c → c.place.locate locs text c.text = none →
            CorrAt J sig aux (R.into s c) c.ctx c.goal c.text c.proof ∧
              (continuationsReadings read R s locs text cs ds).getD i [] = []))
  | [], [] => pass_sound ⟨rfl, fun _ _ found => (nomatch found), fun _ _ found => (nomatch found)⟩
  | [], _ :: _ => none_sound
  | _ :: _, [] => none_sound
  | c :: cs, d :: ds => by
    dsimp only [continuationsCheck]
    cases located : c.place.locate locs text c.text with
    | some locs' =>
      refine (both_sound (reads locs' (R.into s c) c.ctx c.goal c.text c.proof d)
        (continuationsCheck_reads (locs := locs) (text := text) reads sound cs ds)).mono
        fun ⟨first, len, rest, replayed⟩ =>
          ⟨by simp [continuationsReadings, len], fun i c' found locs'' located' => ?_,
            fun i c' found none => ?_⟩
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          rw [located] at located'
          cases located'
          simpa [continuationsReadings, continuationReadings, located] using first
        | succ i =>
          simp only [List.getElem?_cons_succ] at found
          simpa [continuationsReadings] using rest i c' found locs'' located'
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          rw [located] at none
          cases none
        | succ i =>
          simp only [List.getElem?_cons_succ] at found
          simpa [continuationsReadings] using replayed i c' found none
    | none =>
      refine (both_sound (sound (R.into s c) c.ctx c.goal c.text c.proof d)
        (continuationsCheck_reads (locs := locs) (text := text) reads sound cs ds)).mono
        fun ⟨first, len, rest, replayed⟩ =>
          ⟨by simp [continuationsReadings, len], fun i c' found locs'' located' => ?_,
            fun i c' found none => ?_⟩
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          rw [located] at located'
          cases located'
        | succ i =>
          simp only [List.getElem?_cons_succ] at found
          simpa [continuationsReadings] using rest i c' found locs'' located'
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst found
          exact ⟨first, by simp [continuationsReadings, continuationReadings, located]⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at found
          simpa [continuationsReadings] using replayed i c' found none

/-- The checker is sound at any fuel for `CorrRead`, with the readings it reports. -/
theorem checkWith_reads {complete : Bool} :
    ∀ fuel, RecurReads J sig aux (checkWith sig aux complete fuel) (readWith sig aux fuel)
  | 0, _, _, _, _, _, _, _ => none_sound
  | fuel + 1, locs, R, Γ, G, text, proof, .step row blocks reasons continuations => by
    dsimp only [checkWith, readWith]
    split
    · rename_i s premises found
      rw [found]
      exact (both_sound (checkRow_sound row _ _ found)
        (both_sound (all_sound fun _ _ => convClaim_sound)
          (both_sound (dischargesCheck_reads (checkWith_reads fuel) (loc := locs.headD default)
              s.obligations blocks)
            (both_sound (obligationReasonsCheck_sound _ _)
              (both_sound require_sound
                (continuationsCheck_reads (locs := locs) (text := text) (checkWith_reads fuel)
                  (checkWith_sound fuel) _ _)))))).mono
        fun ⟨row, statements, discharged, reasons, uses, length, continued, replayed⟩ =>
          .step row statements (obligationsReadings_length _ _) discharged
            (fun _ _ found none => obligationsReadings_undischarged found none) reasons uses
            length continued replayed
    · exact none_sound

end Checker

open Checker in
/-- Where the checker reads each sentence of the text, by the derivation `d`, as it checks it:
for each step of the derivation, the path of the sentence it reads, the context it reads it in, and
the sentence (`Reading`), in the derivation's order. Meaningful where the checker accepts
(`checkDerivation_readings`). -/
def readingsOf (sig : Signature) (aux : Auxiliaries) (Γ : Context) (G : Term) (text : Text)
    (proof : Skeleton) (d : Derivation) : List Reading :=
  readWith sig aux d.depth (Location.ofText text) {} Γ G text proof d

/-- The readings of a certificate's derivation (`readingsOf`). -/
def Certificate.readings (sig : Signature) (aux : Auxiliaries) (cert : Certificate) :
    List Reading :=
  readingsOf sig aux cert.context cert.goal cert.text cert.skeleton cert.derivation

/-! ## Each reading is where its sentence is

That the readings of a derivation are where the sentences they read are: each row puts its
continuations' texts and its obligations' blocks where they are in its own text (`Placed`,
`Matches.placed`), so that, from the proof's text, each step's sentence is the source's at its
path, or made from it (`Aligned`, `CorrRead.located`). -/

/-- That the sentence at `loc` in `src` is, or was made into, `s`. -/
def Location.Holds (src : Text) (loc : Location) (s : Sentence) : Prop :=
  ∃ source, src.sentenceAt? loc.path = some source ∧ source.Read loc.slots s

/-- That each sentence of `t` is, in `src`, where `locs` says. -/
def Aligned (src : Text) (locs : List Location) (t : Text) : Prop :=
  locs.length = t.length ∧
    ∀ (i : Nat) (loc : Location) (s : Sentence), locs[i]? = some loc → t[i]? = some s →
      loc.Holds src s

/-- That `c` is the text of `t` from its sentence `m` before its end on, as many sentences as `c`
has, its first as written or as a step leaves it (`Sentence.Becomes`). -/
def Window (t : Text) (m : Nat) (c : Text) : Prop :=
  m ≤ t.length ∧ (c = [] ∨ ∃ s s' rest n, t.drop (t.length - m) = s :: rest ∧ s.Becomes s' ∧
    c = s' :: rest.take n)

/-- That a continuation of a step whose text is `t` is where its place says. -/
def ExactlyPlaced (t : Text) (c : Continuation) : Prop :=
  match c.place with
  | .rest => Window t c.text.length c.text
  | .from m => Window t m c.text
  | .consequence => ∃ s first next tail, t = s :: tail ∧ s.splitConsequence = some (first, next) ∧
      c.text = first :: next :: tail
  | .block m slot => ∃ s, t[t.length - m]? = some s ∧ s.slots[slot]? = some (some c.text)
  | .substitution => ∃ e x next more ob tail,
      t = moveSentence [] (.substitute ((e, x) :: next :: more) (some ob)) :: tail ∧
      c.text = moveSentence [] (.substitute (next :: more) none) :: tail
  | .replay => True
  | .rejustified _ | .transported _ _ => False

/-- A case-local body is at its unchanged source place, with only justification terms varied. -/
def Placed (t : Text) (c : Continuation) : Prop :=
  match c.place with
  | .rejustified original => ∃ source, source.eraseJustifications = c.text.eraseJustifications ∧
      ExactlyPlaced t { c with text := source, place := original }
  | .transported mapping original => ∃ source, Text.Renamed mapping source c.text ∧
      ExactlyPlaced t { c with text := source, place := original }
  | _ => ExactlyPlaced t c

/-- Induction provenance does not alter the source place or body of a case. -/
theorem inheritCaseInduction_placed (Γ : Context) (routes : List ReboundRoute)
    (index : Nat) (branches : List Branch) (conts : List Continuation) (text : Text) :
    (∀ c ∈ inheritCaseInduction Γ routes index branches conts, Placed text c) ↔
      ∀ c ∈ conts, Placed text c :=
  inheritCaseInduction_all Γ routes (Placed text) (by
    intro c ctx
    cases c with
    | mk original goal body proof previous labeled place scope =>
      cases place <;> simp [Placed, ExactlyPlaced]) index branches conts

/-- A case view preserves the selected branch's exact source place. -/
theorem CaseContinuations.placed {view : Context → Context → Prop} {text : Text} :
    ∀ {originals actuals : List Continuation}, CaseContinuations view originals actuals →
      (∀ c ∈ originals, Placed text c) → ∀ c ∈ actuals, Placed text c
  | _, _, .nil, _, _, mem => by cases mem
  | _, _, .cons (original := original) (actual := actual) (body := body)
      place same viewed rest, placed, c, mem => by
    rcases List.mem_cons.1 mem with rfl | later
    · refine ⟨original.text, same, ?_⟩
      have old := placed original (List.mem_cons_self ..)
      cases original with
      | mk ctx goal source proof previous labeled position =>
        cases position <;> simp_all [Place.isCaseBody, Placed, ExactlyPlaced]
    · exact rest.placed (fun c mem => placed c (List.mem_cons_of_mem _ mem)) c later

/-- A transported continuation keeps its source place and the positions of its nested blocks. -/
theorem CaseTextView.placed {text : Text} {original actual : Continuation}
    (view : CaseTextView original actual) (placed : Placed text original) : Placed text actual := by
  obtain ⟨mapping, same, renamed, place⟩ := view
  rw [same]
  refine ⟨original.text, renamed, ?_⟩
  cases original with
  | mk ctx goal source proof previous labeled position scope =>
    cases position <;> simp only [Place.isCaseBody, Bool.false_eq_true] at place
    · exact placed
    · exact placed

theorem CaseTextViews.placed {text : Text} :
    ∀ {originals actuals : List Continuation}, CaseTextViews originals actuals →
      (∀ c ∈ originals, Placed text c) → ∀ c ∈ actuals, Placed text c
  | _, _, .nil, _, _, mem => by cases mem
  | _, _, .cons view rest, placed, c, mem => by
    rcases List.mem_cons.1 mem with rfl | later
    · exact view.placed (placed _ (List.mem_cons_self ..))
    · exact rest.placed (fun c mem => placed c (List.mem_cons_of_mem _ mem)) c later

/-- That an obligation of a step whose text is `t` has its block, if one discharges it, in its
slot of the step's sentence. -/
def ObligationPlaced (t : Text) (o : Obligated) : Prop :=
  ∀ body, o.discharge? = some (.block body) →
    ∃ s, t.head? = some s ∧ s.slots[o.slot]? = some (some body)

/-- What a step makes of a sentence has its slots. -/
theorem Sentence.Becomes.slots {a b : Sentence} : a.Becomes b → b.slots = a.slots
  | .same | .lead | .frame | .desired | .implied | .impliedCompleting | .completing | .unfolded
  | .introduced _ | .supposed | .substituted => by
    simp [Sentence.slots, Move.slots, Chain.slots, Ending.slots?, Obligation.slots?]

/-- A sentence's slots are its own, then its first consequence's. -/
theorem Sentence.splitConsequence_slots {s first next : Sentence}
    (h : s.splitConsequence = some (first, next)) : s.slots = first.slots ++ next.slots := by
  rcases s with ⟨frames, lead, reasons, m, _ | ⟨⟨cReasons, chain⟩, cs⟩⟩
  · simp [Sentence.splitConsequence] at h
  · simp only [Sentence.splitConsequence, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Sentence.slots, Move.slots, Consequence.slotsAll]

/-- Erasure equality preserves each actual source position. -/
theorem Text.eraseJustifications_at {a b : Text}
    (same : a.eraseJustifications = b.eraseJustifications) {i : Nat} {sentence : Sentence}
    (found : b[i]? = some sentence) :
    ∃ original, a[i]? = some original ∧
      Justifications.sentence original = Justifications.sentence sentence := by
  have atPosition := congrArg (fun text : Text => text[i]?) same
  rw [Text.eraseJustifications_getElem?, Text.eraseJustifications_getElem?, found] at atPosition
  cases original : a[i]? with
  | none => simp [original] at atPosition
  | some value => exact ⟨value, rfl, by simpa [original] using atPosition⟩

theorem Text.rename_eq_map (mapping : Nat → Nat) (text : Text) :
    text.rename mapping = text.map (Sentence.rename mapping) := by
  induction text with
  | nil => rfl
  | cons s text ih => simp only [Text.rename, List.map_cons, ih]

/-- A block's sentences retain their source positions through the same readings as its parent. -/
def Text.Read (source actual : Text) : Prop :=
  source.length = actual.length ∧ ∀ {i : Nat} {sentence : Sentence},
    actual[i]? = some sentence →
      ∃ original, source[i]? = some original ∧ original.Read 0 sentence

/-- An absent slot stays absent; a present block keeps its sentence-by-sentence source reading. -/
def SlotRead (source actual : Option Text) : Prop := Option.Rel Text.Read source actual

/-- A block is read at its own source positions. -/
theorem Text.Read.refl (text : Text) : Text.Read text text :=
  ⟨rfl, fun found => ⟨_, found, .source⟩⟩

/-- Supplying branch-local justification terms preserves the source reading of each sentence. -/
theorem Text.Read.justifications {source middle actual : Text} (read : Text.Read source middle)
    (same : middle.eraseJustifications = actual.eraseJustifications) : Text.Read source actual := by
  have lengths : middle.length = actual.length := by simpa using congrArg List.length same
  refine ⟨read.1.trans lengths, fun found => ?_⟩
  obtain ⟨previous, atPrevious, agrees⟩ := Text.eraseJustifications_at same found
  obtain ⟨original, atOriginal, reading⟩ := read.2 atPrevious
  exact ⟨original, atOriginal, .justifications reading agrees⟩

/-- The exact checked mapping is inherited by every sentence in a nested block. -/
theorem Text.Read.renamed {source middle actual : Text} {mapping : VariableRenaming}
    (read : Text.Read source middle) (same : Text.Renamed mapping middle actual) :
    Text.Read source actual := by
  have lengths : middle.length = actual.length := by
    simpa [Text.Renamed, Text.rename_eq_map] using congrArg List.length same
  refine ⟨read.1.trans lengths, fun found => ?_⟩
  obtain ⟨renamed, atRenamed, agrees⟩ := Text.eraseJustifications_at same found
  rw [Text.rename_eq_map, List.getElem?_map] at atRenamed
  obtain ⟨previous, atPrevious, rfl⟩ := Option.map_eq_some_iff.1 atRenamed
  obtain ⟨original, atOriginal, reading⟩ := read.2 atPrevious
  exact ⟨original, atOriginal, .branchRenaming reading agrees⟩

/-- A slot can change its justifications without changing its source block. -/
theorem SlotRead.justifications {source middle actual : Option Text} (read : SlotRead source middle)
    (same : middle.map Text.eraseJustifications = actual.map Text.eraseJustifications) :
    SlotRead source actual := by
  cases source <;> cases middle <;> cases actual <;> simp_all [SlotRead]
  exact Text.Read.justifications read same

/-- The parent's checked renaming transports each present nested slot. -/
theorem SlotRead.renamed {source middle actual : Option Text} {mapping : VariableRenaming}
    (read : SlotRead source middle)
    (same : middle.map (fun text => (text.rename mapping.apply).eraseJustifications) =
      actual.map Text.eraseJustifications) : SlotRead source actual := by
  cases source <;> cases middle <;> cases actual <;> simp_all [SlotRead]
  exact Text.Read.renamed read same

/-- A slot of a sentence read is the source's, after the slots before it. -/
theorem Sentence.Read.slots {source : Sentence} :
    ∀ {k : Nat} {s : Sentence}, source.Read k s →
      ∀ {i : Nat} {x : Option Text}, s.slots[i]? = some x →
        ∃ original, source.slots[k + i]? = some original ∧
          SlotRead original x
  | _, _, .source, i, x, h => by
    refine ⟨x, by simpa using h, ?_⟩
    cases x with
    | none => exact .none
    | some text => exact .some (Text.Read.refl text)
  | _, _, .becomes read made, i, x, h => read.slots (by rw [← made.slots]; exact h)
  | _, _, .substitution _, _, _, h => by
    simp [Sentence.slots, Move.slots, Obligation.slots?, Consequence.slotsAll] at h
  | _, _, .first read split, i, x, h => read.slots (by
      rw [Sentence.splitConsequence_slots split,
        List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]
      exact h)
  | _, _, .next (first := f) read split, i, x, h => by
    have := read.slots (i := f.slots.length + i) (x := x) (by
      rw [Sentence.splitConsequence_slots split, List.getElem?_append_right (by omega)]
      simpa using h)
    simpa [Nat.add_assoc] using this
  | _, _, .branchRenaming (a := a) (b := b) (mapping := mapping) read same, i, x, h => by
    have slotsEq := congrArg Sentence.slots same
    rw [Justifications.sentence_slots, Justifications.sentence_slots,
      Renaming.sentence_slots] at slotsEq
    have indexed := congrArg (fun values : List (Option Text) => values[i]?) slotsEq
    simp only [Justifications.slots, Renaming.slots, List.map_map, Function.comp_def,
      List.getElem?_map, h, Option.map_some] at indexed
    cases found : a.slots[i]? with
    | none => simp [found] at indexed
    | some y =>
      have masked : y.map (fun text => (text.rename mapping.apply).eraseJustifications) =
          x.map Text.eraseJustifications := by simpa [found, Option.map_map, Function.comp_def] using indexed
      obtain ⟨original, atSource, agrees⟩ := read.slots found
      exact ⟨original, atSource, SlotRead.renamed agrees masked⟩
  | _, _, .justifications (a := a) (b := b) read same, i, x, h => by
    have slotsEq : Justifications.slots a.slots = Justifications.slots b.slots := by
      rw [← Justifications.sentence_slots, ← Justifications.sentence_slots]
      exact congrArg Sentence.slots same
    have indexed := congrArg (fun values : List (Option Text) => values[i]?) slotsEq
    simp only [Justifications.slots, List.getElem?_map, h, Option.map_some] at indexed
    cases found : a.slots[i]? with
    | none => simp [found] at indexed
    | some y =>
      have masked : y.map Text.eraseJustifications = x.map Text.eraseJustifications := by
        simpa [found] using indexed
      obtain ⟨original, atSource, agrees⟩ := read.slots found
      exact ⟨original, atSource, SlotRead.justifications agrees masked⟩

/-- The sentences of a block of a sentence are at its path, the slot, and their number. -/
theorem Text.sentenceAt?_block :
    ∀ {src : Text} {p : List Nat} {s : Sentence} {k : Nat} {body : Text} {j : Nat},
      src.sentenceAt? p = some s → s.slots[k]? = some (some body) →
      src.sentenceAt? (p ++ [k, j]) = body[j]?
  | _, [], _, _, _, _, found, _ => by simp [Text.sentenceAt?] at found
  | src, [i], s, k, body, j, found, slot => by
    simp only [Text.sentenceAt?] at found
    simp [Text.sentenceAt?, found, slot]
  | src, i :: k' :: rest, s, k, body, j, found, slot => by
    simp only [Text.sentenceAt?] at found
    split at found
    · rename_i s' found'
      split at found
      · rename_i body' slot'
        simp only [List.cons_append, Text.sentenceAt?, found', slot']
        exact Text.sentenceAt?_block found slot
      · cases found
    · cases found

/-- The proof's text is where it is. -/
theorem Aligned.ofText (src : Text) : Aligned src (Location.ofText src) src := by
  refine ⟨by simp [Location.ofText], fun i loc s hl hs => ?_⟩
  have bound : i < src.length := (List.getElem?_eq_some_iff.1 hs).1
  simp only [Location.ofText, List.getElem?_map, List.getElem?_range bound, Option.map_some,
    Option.some.injEq] at hl
  subst hl
  exact ⟨s, by simpa [Text.sentenceAt?] using hs, .source⟩

/-- A block in a slot is where the source sentence is, preserving all non-justification text. -/
theorem Aligned.ofBlock {src : Text} {loc : Location} {s : Sentence} {slot : Nat} {body : Text}
    (holds : loc.Holds src s) (found : s.slots[slot]? = some (some body)) :
    Aligned src (loc.ofBlock slot body.length) body := by
  obtain ⟨source, at_loc, read⟩ := holds
  obtain ⟨original, sourceSlot, masked⟩ := read.slots found
  cases original with
  | none => simp [SlotRead] at masked
  | some original =>
    have reading : Text.Read original body := by simpa [SlotRead] using masked
    refine ⟨by simp [Location.ofBlock], fun j loc' sentence hl hs => ?_⟩
    have bound : j < body.length := (List.getElem?_eq_some_iff.1 hs).1
    simp only [Location.ofBlock, List.getElem?_map, List.getElem?_range bound, Option.map_some,
      Option.some.injEq] at hl
    subst hl
    obtain ⟨value, atOriginal, agrees⟩ := reading.2 hs
    refine ⟨value, ?_, agrees⟩
    rw [Text.sentenceAt?_block at_loc sourceSlot, atOriginal]

/-- A branch may change justification terms while retaining every source position. -/
theorem Aligned.rejustified {src a b : Text} {locs : List Location}
    (aligned : Aligned src locs a) (same : a.eraseJustifications = b.eraseJustifications) :
    Aligned src locs b := by
  have lengths : a.length = b.length := by
    simpa using congrArg List.length same
  refine ⟨aligned.1.trans lengths, fun i loc sentence atLoc found => ?_⟩
  obtain ⟨original, atOriginal, agrees⟩ := Text.eraseJustifications_at same found
  obtain ⟨source, atSource, read⟩ := aligned.2 i loc original atLoc atOriginal
  exact ⟨source, atSource, .justifications read agrees⟩

/-- The exact source sentence at each position of a recursively transported body. -/
theorem Text.Renamed.at {mapping : VariableRenaming} {source actual : Text}
    (renamed : Text.Renamed mapping source actual) {i : Nat} {sentence : Sentence}
    (found : actual[i]? = some sentence) :
    ∃ original, source[i]? = some original ∧
      Justifications.sentence (original.rename mapping.apply) = Justifications.sentence sentence := by
  obtain ⟨renamedSentence, atRenamed, same⟩ := Text.eraseJustifications_at renamed found
  rw [Text.rename_eq_map, List.getElem?_map] at atRenamed
  obtain ⟨original, atSource, rfl⟩ := Option.map_eq_some_iff.1 atRenamed
  exact ⟨original, atSource, same⟩

/-- Record the same variable transport at every source location of the branch body. -/
def Location.transported (mapping : VariableRenaming) (loc : Location) : Location :=
  { loc with renamings := loc.renamings ++ [mapping] }

theorem Aligned.transported {src source actual : Text} {locs : List Location}
    {mapping : VariableRenaming} (aligned : Aligned src locs source)
    (renamed : Text.Renamed mapping source actual) :
    Aligned src (locs.map (Location.transported mapping)) actual := by
  have lengths : source.length = actual.length := by
    simpa [Text.Renamed, Text.rename_eq_map] using congrArg List.length renamed
  refine ⟨by simpa only [List.length_map] using aligned.1.trans lengths, ?_⟩
  intro i loc sentence atLoc found
  rw [List.getElem?_map] at atLoc
  obtain ⟨originalLoc, originalAt, rfl⟩ := Option.map_eq_some_iff.1 atLoc
  obtain ⟨original, atSource, same⟩ := renamed.at found
  obtain ⟨written, atWritten, read⟩ := aligned.2 i originalLoc original originalAt atSource
  exact ⟨written, atWritten, .branchRenaming read same⟩

/-- The first sentence of a text is where its first location says. -/
theorem Aligned.head {src : Text} {locs : List Location} {s : Sentence} {t : Text}
    (h : Aligned src locs (s :: t)) : ∃ loc more, locs = loc :: more ∧ loc.Holds src s := by
  obtain ⟨len, each⟩ := h
  match locs, len with
  | loc :: more, _ => exact ⟨loc, more, rfl, each 0 loc s rfl rfl⟩

/-- A window of a text is where the text says. -/
theorem Aligned.window {src : Text} {locs : List Location} {t c : Text} {m : Nat}
    (h : Aligned src locs t) (w : Window t m c) :
    Aligned src ((locs.drop (t.length - m)).take c.length) c := by
  obtain ⟨len, each⟩ := h
  obtain ⟨le, rfl | ⟨s, s', rest, n, dropped, becomes, rfl⟩⟩ := w
  · exact ⟨by simp, fun _ _ _ _ found => by simp at found⟩
  · have restLength : rest.length + 1 = m := by
      have := congrArg List.length dropped
      simp only [List.length_drop, List.length_cons] at this
      omega
    refine ⟨?_, fun i loc x hl hx => ?_⟩
    · simp only [List.length_take, List.length_drop, List.length_cons, len]
      omega
    · simp only [List.getElem?_take, List.getElem?_drop] at hl
      split at hl
      · rename_i within
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          have at_t : t[t.length - m + 0]? = some s := by
            rw [← List.getElem?_drop, dropped]
            rfl
          obtain ⟨source, at_loc, read⟩ := each _ loc s hl at_t
          exact ⟨source, at_loc, .becomes read becomes⟩
        | succ i =>
          simp only [List.getElem?_cons_succ, List.getElem?_take] at hx
          split at hx
          · have at_t : t[t.length - m + (i + 1)]? = some x := by
              rw [← List.getElem?_drop, dropped]
              exact hx
            exact each _ loc x hl at_t
          · cases hx
      · cases hl

/-- A continuation where its place says is where its text is. -/
theorem ExactlyPlaced.aligned {src : Text} {locs : List Location} {t : Text} {c : Continuation}
    {locs' : List Location} (h : Aligned src locs t) (placed : ExactlyPlaced t c)
    (located : c.place.locate locs t c.text = some locs') : Aligned src locs' c.text := by
  unfold ExactlyPlaced at placed
  unfold Place.locate at located
  split at placed <;> rename_i place <;> simp only [place] at located
  · cases located
    exact h.window placed
  · cases located
    exact h.window placed
  · obtain ⟨s, first, next, tail, rfl, split, text⟩ := placed
    obtain ⟨loc, more, rfl, holds⟩ := h.head
    simp only [split, Option.map_some, Option.some.injEq] at located
    subst located
    rw [text]
    obtain ⟨source, at_loc, read⟩ := holds
    obtain ⟨len, each⟩ := h
    refine ⟨by simpa using len, fun i loc' x hl hx => ?_⟩
    match i, hl, hx with
    | 0, hl, hx =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hl hx
      subst hl hx
      exact ⟨source, at_loc, .first read split⟩
    | 1, hl, hx =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hl hx
      subst hl hx
      exact ⟨source, at_loc, .next read split⟩
    | i + 2, hl, hx =>
      simp only [List.getElem?_cons_succ] at hl hx
      exact each (i + 1) loc' x (by simpa using hl) (by simpa using hx)
  · obtain ⟨s, found, slot⟩ := placed
    obtain ⟨loc, at_loc, rfl⟩ := Option.map_eq_some_iff.1 located
    exact Aligned.ofBlock (h.2 _ loc s at_loc found) slot
  · obtain ⟨e, x, next, more, ob, tail, rfl, text⟩ := placed
    cases located
    rw [text]
    simp only [List.length_cons, Nat.sub_self, List.drop_zero]
    obtain ⟨len, each⟩ := h
    refine ⟨by simp only [List.length_take, len, List.length_cons]; omega,
      fun i loc sentence hl hs => ?_⟩
    simp only [List.getElem?_take] at hl
    split at hl
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
        subst hs
        obtain ⟨source, found, read⟩ := each 0 loc _ hl rfl
        exact ⟨source, found, .substitution read⟩
      | succ i =>
        exact each (i + 1) loc sentence hl hs
    · cases hl
  · cases located
  · exact False.elim placed
  · exact False.elim placed

/-- A rejustified case body keeps the original source paths and slots. -/
theorem Placed.aligned {src : Text} {locs : List Location} {t : Text} {c : Continuation}
    {locs' : List Location} (aligned : Aligned src locs t) (placed : Placed t c)
    (located : c.place.locate locs t c.text = some locs') : Aligned src locs' c.text := by
  cases place : c.place with
  | rejustified original =>
    obtain ⟨source, same, exactPlace⟩ := (by simpa [Placed, place] using placed :
      ∃ source, source.eraseJustifications = c.text.eraseJustifications ∧
        ExactlyPlaced t { c with text := source, place := original })
    have lengths : source.length = c.text.length := by
      simpa using congrArg List.length same
    have sameLocations : ∀ p : Place, p.locate locs t source = p.locate locs t c.text := by
      intro p
      induction p <;> simp_all [Place.locate]
    have originalLocated : original.locate locs t source = some locs' := by
      rw [sameLocations]
      simpa only [place, Place.locate] using located
    exact (ExactlyPlaced.aligned aligned exactPlace originalLocated).rejustified same
  | transported mapping original =>
    obtain ⟨source, same, exactPlace⟩ := (by simpa [Placed, place] using placed :
      ∃ source, Text.Renamed mapping source c.text ∧
        ExactlyPlaced t { c with text := source, place := original })
    have lengths : source.length = c.text.length := by
      simpa [Text.Renamed, Text.rename_eq_map] using congrArg List.length same
    have sameLocations : ∀ p : Place, p.locate locs t source = p.locate locs t c.text := by
      intro p
      induction p <;> simp_all [Place.locate]
    have transportedLocation : (original.locate locs t c.text).map
        (List.map (Location.transported mapping)) = some locs' := by
      change (original.locate locs t c.text).map (fun locations =>
        locations.map fun loc => { loc with renamings := loc.renamings ++ [mapping] }) = some locs'
      simpa only [place, Place.locate] using located
    obtain ⟨previous, before, rfl⟩ := Option.map_eq_some_iff.1 transportedLocation
    have sourceLocated : original.locate locs t source = some previous := by
      rw [sameLocations]; exact before
    exact (ExactlyPlaced.aligned aligned exactPlace sourceLocated).transported same
  | _ => exact ExactlyPlaced.aligned aligned (by simpa [Placed, place] using placed) located

/-! ### Each row puts its texts where they are -/

theorem Window.of_eq {t pre mid post : Text} {s s' : Sentence} {m : Nat}
    (ht : t = pre ++ s :: (mid ++ post)) (hm : m = mid.length + post.length + 1)
    (h : s.Becomes s') : Window t m (s' :: mid) := by
  subst ht hm
  refine ⟨by simp only [List.length_append, List.length_cons]; omega,
    .inr ⟨s, s', mid ++ post, mid.length, ?_, h, by simp⟩⟩
  have : (pre ++ s :: (mid ++ post)).length - (mid.length + post.length + 1) = pre.length := by
    simp only [List.length_append, List.length_cons]; omega
  rw [this, List.drop_left]

theorem Window.of_eq' {t pre mid post : Text} {m : Nat} (ht : t = pre ++ (mid ++ post))
    (hm : m = mid.length + post.length) : Window t m mid := by
  cases mid with
  | nil => exact ⟨by subst ht hm; simp, .inl rfl⟩
  | cons s rest => exact Window.of_eq (post := post) ht (by simp [hm]; omega) .same

theorem Window.of_suffix {t pre text : Text} (ht : t = pre ++ text) :
    Window t text.length text :=
  Window.of_eq' (pre := pre) (post := []) (by simp [ht]) (by simp)

theorem Window.of_head {s s' : Sentence} {text : Text} (h : s.Becomes s') :
    Window (s :: text) (text.length + 1) (s' :: text) :=
  Window.of_eq (pre := []) (post := []) (by simp) (by simp) h

/-- The texts a row divides its text into: a sentence, then two texts, the first a block of its
own (`iffConverse`, `conditionSuppose`, `witnessUnique`), or with a sentence between them
(`iff`). -/
theorem Window.first {s : Sentence} {a b : Text} : Window (s :: a ++ b) (a.length + b.length) a :=
  Window.of_eq' (pre := [s]) rfl rfl

theorem Window.second {s : Sentence} {a b : Text} : Window (s :: a ++ b) b.length b :=
  Window.of_suffix (pre := s :: a) rfl

theorem Window.before {s m : Sentence} {a b : Text} :
    Window (s :: a ++ m :: b) (a.length + 1 + b.length) a :=
  Window.of_eq' (pre := [s]) (post := m :: b) rfl (by simp; omega)

theorem Window.after {s m : Sentence} {a b : Text} : Window (s :: a ++ m :: b) b.length b :=
  Window.of_suffix (pre := s :: a ++ [m]) (by simp)

theorem ObligationPlaced.of {t rest : Text} {s : Sentence} {o : Obligated} {d : Discharge}
    (ht : t = s :: rest) (hd : o.discharge? = some d) (slot : s.slots[o.slot]? = some d.block?) :
    ObligationPlaced t o := by
  intro body h
  rw [hd] at h
  cases h
  exact ⟨s, by simp [ht], slot⟩

theorem ObligationPlaced.undischarged {t : Text} {o : Obligated} (hd : o.discharge? = none) :
    ObligationPlaced t o := fun _ h => by
  rw [hd] at h
  cases h

/-- A claim's links are its first slots. -/
theorem Sentence.claim_slot {frames : List Frame} {lead : Option String} {reasons : List Reason}
    {xs : Binders} {links : List Link} {ending? : Option Ending} {cs cs' : List Consequence}
    {k : Nat} {link : Link} (h : links[k]? = some link) :
    (Sentence.mk frames lead reasons (.claim (.mk xs links ending? cs)) cs').slots[k]? =
      some link.discharge.block? := by
  have bound := (List.getElem?_eq_some_iff.1 h).1
  simp only [Sentence.slots, Move.slots, Chain.slots, List.append_assoc]
  rw [List.getElem?_append_left (by simpa using bound), List.getElem?_map, h]
  rfl

theorem linkStep_shape {Γ : Context} {extra : List Reason} {slot : Nat} {link : Link}
    {recorded : Term} {proof : Skeleton} {s : Step}
    (h : linkStep Γ extra slot link recorded proof = some s) :
    s.continuations = [] ∧
      ∀ o ∈ s.obligations, o.slot = slot ∧ o.discharge? = some link.discharge := by
  unfold linkStep at h
  split at h
  · cases h
    exact ⟨rfl, fun o mem => by simp at mem; subst mem; exact ⟨rfl, rfl⟩⟩
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨rfl, fun o mem => by simp at mem; subst mem; exact ⟨rfl, rfl⟩⟩
  · cases h

theorem linksStep_shape {Γ : Context} :
    ∀ {slot : Nat} {links : List Link} {leaves : List (Term × Skeleton)} {s : Step},
      linksStep Γ slot links leaves = some s →
      s.continuations = [] ∧ ∀ o ∈ s.obligations,
        ∃ k link, links[k]? = some link ∧ o.slot = slot + k ∧ o.discharge? = some link.discharge
  | _, [], [], s, h => by cases h; exact ⟨rfl, fun _ mem => nomatch mem⟩
  | slot, link :: links, (recorded, proof) :: leaves, s, h => by
    unfold linksStep at h
    split at h
    · rename_i first rest firstFound restFound
      cases h
      obtain ⟨firstConts, firstObls⟩ := linkStep_shape firstFound
      obtain ⟨restConts, restObls⟩ := linksStep_shape restFound
      refine ⟨by simp [Step.append, firstConts, restConts], fun o mem => ?_⟩
      simp only [Step.append, List.mem_append] at mem
      rcases mem with mem | mem
      · obtain ⟨slotIs, discharge⟩ := firstObls o mem
        exact ⟨0, link, rfl, by simp [slotIs], discharge⟩
      · obtain ⟨k, link', found, slotIs, discharge⟩ := restObls o mem
        exact ⟨k + 1, link', by simpa using found, by simp [slotIs]; omega, discharge⟩
    · cases h
  | _, [], _ :: _, _, h => by cases h
  | _, _ :: _, [], _, h => by cases h

/-- A chain's obligations have their blocks in their links' slots. -/
theorem linksStep_placed {Γ : Context} {links source : List Link} {leaves : List (Term × Skeleton)}
    {s : Step} {frames : List Frame} {lead : Option String} {reasons : List Reason}
    {xs : Binders} {ending? : Option Ending} {cs cs' : List Consequence} {rest : Text}
    (h : linksStep Γ 0 links leaves = some s)
    (same : source.map Link.discharge = links.map Link.discharge) :
    ∀ o ∈ s.obligations, ObligationPlaced
      (.mk frames lead reasons (.claim (.mk xs source ending? cs)) cs' :: rest) o := by
  intro o mem
  obtain ⟨k, link, found, slotIs, discharge⟩ := (linksStep_shape h).2 o mem
  have atSlot := congrArg (fun ds : List Discharge => ds[k]?) same
  simp only [List.getElem?_map, found, Option.map_some] at atSlot
  cases sourceFound : source[k]? with
  | none => simp [sourceFound] at atSlot
  | some original =>
    have sameDischarge : original.discharge = link.discharge := by
      simpa [sourceFound] using atSlot
    rw [← sameDischarge] at discharge
    exact .of rfl discharge
      (by rw [slotIs, Nat.zero_add]; exact Sentence.claim_slot sourceFound)

theorem boundObligations_shape {Γ : Context} {bounds : List (Term × Skeleton)}
    {ob? : Option Obligation} {o : Obligated} (mem : o ∈ boundObligations Γ bounds ob?) :
    ∃ rs d, ob? = some (.mk rs d) ∧ o.slot = 0 ∧ o.discharge? = some d := by
  unfold boundObligations at mem
  split at mem
  · cases mem
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    exact ⟨_, _, rfl, rfl, rfl⟩

theorem replayStep?_shape {R : Replayable} {Γ : Context} {lead : Replay}
    {stated : List (Term × Lean.Name)} {lets : List (Lean.Name × Term × Term)} {target : Term}
    {replay : Skeleton} {s : Step} {body? : Option Text}
    (h : replayStep? R Γ lead stated lets target replay body? = some s) :
    s.obligations = [] ∧ ∀ c ∈ s.continuations, c.place = .replay := by
  unfold replayStep? at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · cases h
        exact ⟨rfl, fun c mem => by simp at mem; subst mem; rfl⟩
      · cases h
    · cases h
  · cases h

theorem Text.withoutUniquenessAim_becomes :
    ∀ text : Text, text.withoutUniquenessAim = text ∨
      ∃ s s' rest, text = s :: rest ∧ s.Becomes s' ∧ text.withoutUniquenessAim = s' :: rest
  | .mk (.aim .uniqueness :: _) _ _ _ _ :: rest =>
    .inr ⟨_, _, rest, rfl, .frame, rfl⟩
  | [] => .inl rfl
  | .mk [] _ _ _ _ :: _ => .inl rfl
  | .mk (.label _ :: _) _ _ _ _ :: _ => .inl rfl
  | .mk (.aim (.goal _) :: _) _ _ _ _ :: _ => .inl rfl
  | .mk (.aim (.label _) :: _) _ _ _ _ :: _ => .inl rfl
  | .mk (.aim .otherDirection :: _) _ _ _ _ :: _ => .inl rfl
  | .mk (.aim .nothing :: _) _ _ _ _ :: _ => .inl rfl
  | .mk (.scope _ :: _) _ _ _ _ :: _ => .inl rfl
  | .mk (.aside :: _) _ _ _ _ :: _ => .inl rfl
  | .mk (.inductionHypothesis _ :: _) _ _ _ _ :: _ => .inl rfl
  | .mk (.conditionImplication :: _) _ _ _ _ :: _ => .inl rfl

theorem Window.withoutUniquenessAim {t pre text : Text} (ht : t = pre ++ text) :
    Window t text.withoutUniquenessAim.length text.withoutUniquenessAim := by
  rcases Text.withoutUniquenessAim_becomes text with same | ⟨s, s', rest, rfl, becomes, made⟩
  · rw [same]
    exact Window.of_suffix ht
  · rw [made]
    exact Window.of_eq (pre := pre) (post := []) (by simp [ht]) (by simp) becomes

theorem drop_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    l.drop i = x :: (l.drop i).tail := by
  have first : (l.drop i)[0]? = some x := by rw [List.getElem?_drop]; simpa using h
  match e : l.drop i, first with
  | y :: rest, h' =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    simp [h']

theorem CasesAssign.placed {J : Judgments} {mode : PremiseMode} {view : Context → Context → Prop} :
    ∀ {Γ : Context} {items : Text} {used : CaseUses} {branches : List Branch}
      {conts : List Continuation} {views : List (Context × Context)}, CasesAssign J mode view Γ items used branches conts views →
      ∀ (s : Sentence), ∀ c ∈ conts, Placed (s :: items) c
  | _, _, _, _, _, _, .nil _, _, _, mem => nomatch mem
  | _, items, _, _, _, _, .given (i := i) found _ _ _ _ rest, s, c, mem => by
    rcases List.mem_cons.1 mem with rfl | later
    · have bound := (List.getElem?_eq_some_iff.1 found).1
      have : (s :: items).length - (items.length - i) = i + 1 := by simp; omega
      exact ⟨_, by rw [this, List.getElem?_cons_succ]; exact found,
        by simp [Sentence.slots, Move.slots, Consequence.slotsAll]⟩
    · exact CasesAssign.placed rest s c later
  | _, items, _, _, _, _, .each (i := i) (remaining := remaining) (frames := frames) (lead := lead)
      (reasons := reasons) (m := m) (cs := cs) found _ _ rest, s, c, mem => by
    rcases List.mem_cons.1 mem with rfl | later
    · have bound := (List.getElem?_eq_some_iff.1 found).1
      refine ⟨by simp; omega, .inr ⟨.mk (.scope (.each remaining) :: frames) lead reasons m cs, _,
        (items.drop i).tail, 0, ?_, .frame, rfl⟩⟩
      have : (s :: items).length - (items.length - i) = i + 1 := by simp; omega
      rw [this, List.drop_succ_cons, drop_of_getElem? found]
      rfl
    · exact CasesAssign.placed rest s c later
  | _, items, _, _, _, _, .named (i := i) (first := first) (patterns := patterns) (frames := frames) (lead := lead)
      (reasons := reasons) (m := m) (cs := cs) found _ _ _ _ rest, s, c, mem => by
    rcases List.mem_cons.1 mem with rfl | later
    · have bound := (List.getElem?_eq_some_iff.1 found).1
      refine ⟨by simp; omega, .inr ⟨.mk (.scope (.constructors first patterns) :: frames) lead reasons m cs, _,
        (items.drop i).tail, 0, ?_, .frame, rfl⟩⟩
      have : (s :: items).length - (items.length - i) = i + 1 := by simp; omega
      rw [this, List.drop_succ_cons, drop_of_getElem? found]
      rfl
    · exact CasesAssign.placed rest s c later
  | _, _, _, _, _, _, .omitted _ _ _ rest, s, c, mem => CasesAssign.placed rest s c mem
  | _, items, _, _, _, _, .givenBody (i := i) (body := body) found _ _ _ same _ rest,
      s, c, mem => by
    rcases List.mem_cons.1 mem with rfl | later
    · refine ⟨body, same.symm, ?_⟩
      have bound := (List.getElem?_eq_some_iff.1 found).1
      have : (s :: items).length - (items.length - i) = i + 1 := by simp; omega
      exact ⟨_, by rw [this, List.getElem?_cons_succ]; exact found,
        by simp [Sentence.slots, Move.slots, Consequence.slotsAll]⟩
    · exact CasesAssign.placed rest s c later
  | _, items, _, _, _, _, .eachBody (i := i) (remaining := remaining) (frames := frames)
      (lead := lead) (reasons := reasons) (m := m) (cs := cs) found _ same _ rest,
      s, c, mem => by
    rcases List.mem_cons.1 mem with rfl | later
    · refine ⟨[.mk frames lead reasons m cs], same.symm, ?_⟩
      have bound := (List.getElem?_eq_some_iff.1 found).1
      refine ⟨by simp; omega, .inr ⟨.mk (.scope (.each remaining) :: frames) lead reasons m cs, _,
        (items.drop i).tail, 0, ?_, .frame, rfl⟩⟩
      have : (s :: items).length - (items.length - i) = i + 1 := by simp; omega
      rw [this, List.drop_succ_cons, drop_of_getElem? found]
      rfl
    · exact CasesAssign.placed rest s c later

  | _, items, _, _, _, _, .namedBody (i := i) (first := first) (patterns := patterns) (frames := frames)
      (lead := lead) (reasons := reasons) (m := m) (cs := cs) found _ _ _ same _ rest,
      s, c, mem => by
    rcases List.mem_cons.1 mem with rfl | later
    · refine ⟨[.mk frames lead reasons m cs], same.symm, ?_⟩
      have bound := (List.getElem?_eq_some_iff.1 found).1
      refine ⟨by simp; omega, .inr ⟨.mk (.scope (.constructors first patterns) :: frames) lead reasons m cs, _,
        (items.drop i).tail, 0, ?_, .frame, rfl⟩⟩
      have : (s :: items).length - (items.length - i) = i + 1 := by simp; omega
      rw [this, List.drop_succ_cons, drop_of_getElem? found]
      rfl
    · exact CasesAssign.placed rest s c later

theorem NamedCases.shape {J : Judgments} {Γ : Context} {disjuncts : List Term}
    {branches : List Branch} {given : List Nat} {sentence : Sentence} {place : Place}
    {previous? : Option Block} :
    ∀ {taken : List Nat} {patterns : List Term} {taken' : List Nat} {s : Step},
      NamedCases J Γ disjuncts branches given sentence place previous? taken patterns taken' s →
      s.obligations = [] ∧ ∀ c ∈ s.continuations, c.text = [sentence] ∧ c.place = place
  | _, _, _, _, .nil => ⟨rfl, fun _ mem => nomatch mem⟩
  | _, _, _, _, .cons _ _ _ _ _ _ rest => by
    obtain ⟨empty, each⟩ := NamedCases.shape rest
    refine ⟨by simp [Step.append, disjunctCase, empty], fun c mem => ?_⟩
    simp only [Step.append, disjunctCase, List.cons_append, List.nil_append, List.mem_cons]
      at mem
    rcases mem with rfl | later
    · exact ⟨rfl, rfl⟩
    · exact each c later

theorem EachCase.shape {Γ : Context} {branches : List Branch} {sentence : Sentence}
    {place : Place} {previous? : Option Block} :
    ∀ {ks : List Nat} {s : Step}, EachCase Γ branches sentence place previous? ks s →
      s.obligations = [] ∧ ∀ c ∈ s.continuations, c.text = [sentence] ∧ c.place = place
  | _, _, .nil => ⟨rfl, fun _ mem => nomatch mem⟩
  | _, _, .cons _ _ rest => by
    obtain ⟨empty, each⟩ := EachCase.shape rest
    refine ⟨by simp [Step.append, disjunctCase, empty], fun c mem => ?_⟩
    simp only [Step.append, disjunctCase, List.cons_append, List.nil_append, List.mem_cons]
      at mem
    rcases mem with rfl | later
    · exact ⟨rfl, rfl⟩
    · exact each c later

/-- An item of a case analysis, read alone, its scope taken off. -/
theorem Window.item {t pre items : Text} {frames : List Frame} {lead : Option String}
    {reasons : List Reason} {m : Move} {cs : List Consequence} {f : Frame}
    (ht : t = pre ++ .mk (f :: frames) lead reasons m cs :: items) :
    Window t (items.length + 1) [.mk frames lead reasons m cs] :=
  Window.of_eq (pre := pre) (mid := []) (post := items) (by simp [ht]) (by simp)
    (Sentence.Becomes.frame (f := f))

theorem DisjunctItems.placed {J : Judgments} {Γ : Context} {disjuncts : List Term}
    {branches : List Branch} {given : List Nat} :
    ∀ {taken : List Nat} {first : Bool} {previous? : Option Block} {items : Text} {s : Step},
      DisjunctItems J Γ disjuncts branches given taken first previous? items s →
      ∀ (pre : Text), s.obligations = [] ∧ ∀ c ∈ s.continuations, Placed (pre ++ items) c
  | _, _, _, _, _, .nil _, _ => ⟨rfl, fun _ mem => nomatch mem⟩
  | _, _, _, _, _, .case (body := body) (items := items) (label? := label?) (q := q) _ _ _ _ _ _
      rest, pre => by
    obtain ⟨empty, each⟩ := DisjunctItems.placed rest
      (pre ++ [moveSentence [] (.split (.case none [] label? [(none, q)] body))])
    refine ⟨by simp [Step.append, disjunctCase, empty], fun c mem => ?_⟩
    simp only [Step.append, disjunctCase, List.nil_append, List.cons_append, List.mem_cons]
      at mem
    rcases mem with rfl | later
    · have at_pre : (pre ++ moveSentence [] (.split (.case none [] label? [(none, q)] body)) ::
          items).length - (items.length + 1) = pre.length := by simp
      exact ⟨moveSentence [] (.split (.case none [] label? [(none, q)] body)),
        by rw [at_pre]; simp,
        by simp [Sentence.slots, Move.slots, Consequence.slotsAll]⟩
    · simpa using each c later
  | _, _, _, _, _, .named (frames := frames) (lead := lead) (reasons := reasons) (m := m)
      (cs := cs) (patterns := patterns) (items := items) _ cases rest, pre => by
    obtain ⟨empty, each⟩ := NamedCases.shape cases
    obtain ⟨restEmpty, restEach⟩ := DisjunctItems.placed rest
      (pre ++ [.mk (.scope (.named patterns) :: frames) lead reasons m cs])
    refine ⟨by simp [Step.append, empty, restEmpty], fun c mem => ?_⟩
    simp only [Step.append, List.mem_append] at mem
    rcases mem with mem | later
    · obtain ⟨text, place⟩ := each c mem
      unfold Placed ExactlyPlaced
      rw [place, text]
      exact Window.item rfl
    · simpa using restEach c later
  | _, _, _, _, _, .each (frames := frames) (lead := lead) (reasons := reasons) (m := m)
      (cs := cs) (remaining := remaining) (items := items) _ _ cases rest, pre => by
    obtain ⟨empty, each⟩ := EachCase.shape cases
    obtain ⟨restEmpty, restEach⟩ := DisjunctItems.placed rest
      (pre ++ [.mk (.scope (.each remaining) :: frames) lead reasons m cs])
    refine ⟨by simp [Step.append, empty, restEmpty], fun c mem => ?_⟩
    simp only [Step.append, List.mem_append] at mem
    rcases mem with mem | later
    · obtain ⟨text, place⟩ := each c mem
      unfold Placed ExactlyPlaced
      rw [place, text]
      exact Window.item rfl
    · simpa using restEach c later

theorem PartsAssign.placed :
    ∀ {previous? : Option Block} {labeled : List Block} {Γ : Context} {G : Term} {c : Char}
      {s : Sentence} {more : Text} {proof : Skeleton} {conts : List Continuation},
      PartsAssign previous? labeled Γ G c s more proof conts →
      ∀ (pre : Text), ∀ x ∈ conts, Placed (pre ++ s :: more) x
  | _, _, _, _, _, _, _, _, _, .split (f := f) (frames := frames) (lead := lead)
      (reasons := reasons) (m := m) (cs := cs) (partText := partText) (next := next)
      (rest := rest) _ divides later, pre, x, mem => by
    rcases List.mem_cons.1 mem with rfl | mem
    · exact Window.of_eq (pre := pre) (post := next :: rest) (by rw [divides])
        (by simp [divides]) (Sentence.Becomes.frame (f := f))
    · have := PartsAssign.placed later (pre ++ .mk (f :: frames) lead reasons m cs :: partText) x
        mem
      simpa [divides] using this
  | _, _, _, _, _, _, _, _, _, .last (f := f) _, pre, x, mem => by
    rcases List.mem_singleton.1 mem with rfl
    exact Window.of_eq (pre := pre) (post := []) (by simp) (by simp)
      (Sentence.Becomes.frame (f := f))

/-! ## Where a claim's body, and a layer, leave what they read -/

/-- A window that does not reach a text's first sentence is the same window whatever that sentence
is. -/
theorem Window.cons_head {s s' : Sentence} {t c : Text} {m : Nat} (hm : m ≤ t.length)
    (w : Window (s :: t) m c) : Window (s' :: t) m c := by
  have key : ∀ x : Sentence, (x :: t).drop ((x :: t).length - m) = t.drop (t.length - m) := by
    intro x
    have : (x :: t).length - m = (t.length - m) + 1 := by simp only [List.length_cons]; omega
    rw [this, List.drop_succ_cons]
  obtain ⟨_, rest⟩ := w
  refine ⟨by simp only [List.length_cons]; omega, ?_⟩
  simp only [key] at rest ⊢
  exact rest

/-- A continuation within its step's text after the first sentence (`Continuation.withinTail`)
is where its place says whatever the first sentence is. -/
theorem Placed.of_withinTail {s s' : Sentence} {t : Text} {c : Continuation}
    (within : c.withinTail t.length = true) (placed : Placed (s :: t) c) : Placed (s' :: t) c := by
  rcases c with ⟨ctx, goal, text, proof, previous, labeled, place, scope⟩
  cases place with
  | rest =>
    simp only [Continuation.withinTail, decide_eq_true_eq] at within
    exact Window.cons_head within placed
  | «from» m =>
    simp only [Continuation.withinTail, decide_eq_true_eq] at within
    exact Window.cons_head within placed
  | replay => trivial
  | _ => simp [Continuation.withinTail] at within

/-- Where a continuation is depends only on its place and its text. -/
theorem Placed.congr {t : Text} {c c' : Continuation} (place : c'.place = c.place)
    (text : c'.text = c.text) (placed : Placed t c) : Placed t c' := by
  rcases c with ⟨ctx, goal, txt, prf, prev, lab, pl, sc⟩
  rcases c' with ⟨ctx', goal', txt', prf', prev', lab', pl', sc'⟩
  simp only at place text
  subst place text
  cases pl' <;> exact placed

/-- An obligation's block is in the same slot of a sentence with the same slots. -/
theorem ObligationPlaced.of_slots {s s' : Sentence} {t : Text} {o o' : Obligated}
    (placed : ObligationPlaced (s :: t) o) (same : s'.slots = s.slots)
    (hd : o'.discharge? = o.discharge?) (hs : o'.slot = o.slot) : ObligationPlaced (s' :: t) o' := by
  intro body h
  rw [hd] at h
  obtain ⟨x, hx, slot⟩ := placed body h
  simp only [List.head?_cons, Option.some.injEq] at hx
  subst hx
  exact ⟨s', rfl, by rw [same, hs]; exact slot⟩

/-- A link's obligation under the claim's binders is discharged in the link's slot. -/
theorem underLinkStep_shape {Γ : Context} {xs : Binders} {binds : List Bind}
    {reasons : List Reason} {link : Link} {conclusion : Term} {proof : Skeleton} {s : Step}
    (h : underLinkStep Γ xs binds reasons link conclusion proof = some s) :
    s.continuations = [] ∧
      ∀ o ∈ s.obligations, o.slot = 0 ∧ o.discharge? = some link.discharge := by
  unfold underLinkStep at h
  obtain ⟨base, baseFound, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨conts, obls⟩ := linkStep_shape baseFound
  refine ⟨conts, fun o mem => ?_⟩
  obtain ⟨original, originalMem, rfl⟩ := List.mem_map.1 mem
  obtain ⟨slot, discharge⟩ := obls original originalMem
  refine ⟨slot, ?_⟩
  rw [discharge]
  rcases link with ⟨_, _, _, ⟨_, _⟩⟩
  rfl

/-- A claim body's obligations have their blocks in its sentence's slots, and its only
continuation is a replay's. -/
theorem claimBody?_placed {R : Replayable} {Γ : Context} {body? : Option Text} {m : Move}
    {claim : Term} {proof : Skeleton} {b : ClaimBody}
    (h : claimBody? R Γ body? m claim proof = some b) {frames : List Frame}
    {lead : Option String} {reasons : List Reason} {cs : List Consequence} {rest : Text} :
    (∀ c ∈ b.step.continuations, c.place = .replay) ∧
      ∀ o ∈ b.step.obligations, ObligationPlaced (.mk frames lead reasons m cs :: rest) o := by
  unfold claimBody? at h
  split at h
  · split at h
    · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨conts, obls⟩ := linkStep_shape found
      refine ⟨fun c mem => by simp [conts] at mem, fun o mem => ?_⟩
      obtain ⟨slot, discharge⟩ := obls o mem
      exact .of rfl discharge (by rw [slot]; exact Sentence.claim_slot (k := 0) rfl)
    · split at h
      · split at h
        · split at h
          · split at h
            · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
              obtain ⟨conts, obls⟩ := underLinkStep_shape found
              refine ⟨fun c mem => by simp [conts] at mem, fun o mem => ?_⟩
              simp only [List.mem_append, List.mem_singleton] at mem
              rcases mem with mem | rfl
              · obtain ⟨slot, discharge⟩ := obls o mem
                exact .of rfl discharge (by rw [slot]; exact Sentence.claim_slot (k := 0) rfl)
              · exact .of rfl rfl (by simp [Sentence.slots, Move.slots, Chain.slots,
                  Ending.slots?])
            · cases h
          · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
            obtain ⟨conts, obls⟩ := underLinkStep_shape found
            refine ⟨fun c mem => by simp [conts] at mem, fun o mem => ?_⟩
            obtain ⟨slot, discharge⟩ := obls o mem
            exact .of rfl discharge (by rw [slot]; exact Sentence.claim_slot (k := 0) rfl)
        · cases h
      · cases h
  · split at h
    · split at h
      · obtain ⟨ls, found, rfl⟩ := Option.map_eq_some_iff.1 h
        refine ⟨fun c mem => by simp [Step.append, (linksStep_shape found).1] at mem,
          fun o mem => ?_⟩
        simp only [Step.append, List.mem_append, List.mem_singleton] at mem
        rcases mem with mem | rfl
        · exact linksStep_placed found rfl o mem
        · exact .undischarged rfl
      · cases h
    · split at h
      · split at h
        · obtain ⟨ls, found, rfl⟩ := Option.map_eq_some_iff.1 h
          refine ⟨fun c mem => by simp [Step.append, (linksStep_shape found).1] at mem,
            fun o mem => ?_⟩
          simp only [Step.append, List.mem_append, List.mem_singleton] at mem
          rcases mem with mem | rfl
          · exact linksStep_placed found (by
              simp only [List.map_map]
              apply List.map_congr_left
              intro link _
              cases link with
              | mk relation statement witness ob => cases ob; rfl) o mem
          · exact .undischarged rfl
        · cases h
      · cases h
  · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨obls, conts⟩ := replayStep?_shape found
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp only [Step.append, List.append_nil] at mem
      exact conts c mem
    · simp [Step.append, obls] at mem
  · cases h

theorem replayStep?_scope {R : Replayable} {Γ : Context} {lead : Replay}
    {stated : List (Term × Lean.Name)} {lets : List (Lean.Name × Term × Term)} {target : Term}
    {replay : Skeleton} {s : Step} {body? : Option Text}
    (h : replayStep? R Γ lead stated lets target replay body? = some s) :
    ∀ c ∈ s.continuations, c.scope = .inherit := by
  unfold replayStep? at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · cases h
        exact fun c mem => by simp at mem; subst mem; rfl
      · cases h
    · cases h
  · cases h

/-- A claim's body opens no case: its only continuation, a replay's, inherits its scope. -/
theorem claimBody?_scope {R : Replayable} {Γ : Context} {body? : Option Text} {m : Move}
    {claim : Term} {proof : Skeleton} {b : ClaimBody}
    (h : claimBody? R Γ body? m claim proof = some b) :
    ∀ c ∈ b.step.continuations, c.scope = .inherit := by
  intro c mem
  unfold claimBody? at h
  split at h
  · split at h
    · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [(linkStep_shape found).1] at mem
    · split at h
      · split at h
        · split at h
          · split at h
            · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
              simp [(underLinkStep_shape found).1] at mem
            · cases h
          · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
            simp [(underLinkStep_shape found).1] at mem
        · cases h
      · cases h
  · split at h
    · split at h
      · obtain ⟨ls, found, rfl⟩ := Option.map_eq_some_iff.1 h
        simp [Step.append, (linksStep_shape found).1] at mem
      · cases h
    · split at h
      · split at h
        · obtain ⟨ls, found, rfl⟩ := Option.map_eq_some_iff.1 h
          simp [Step.append, (linksStep_shape found).1] at mem
        · cases h
      · cases h
  · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Step.append, List.append_nil] at mem
    exact replayStep?_scope found c mem
  · cases h

/-- The ending a claim's body leaves is in the slot after the body's. -/
theorem claimBody?_endingSlot {R : Replayable} {Γ : Context} {body? : Option Text} {m : Move}
    {claim : Term} {proof : Skeleton} {b : ClaimBody}
    (h : claimBody? R Γ body? m claim proof = some b) {against : List Cited}
    {rs : List Reason} {d : Discharge}
    (ending : b.ending? = some (.contradiction against (.mk rs d))) {frames : List Frame}
    {lead : Option String} {reasons : List Reason} {cs : List Consequence} :
    (Sentence.mk frames lead reasons m cs).slots[b.slots]? = some d.block? := by
  unfold claimBody? at h
  split at h
  · split at h
    · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
      subst ending
      simp [Sentence.slots, Move.slots, Chain.slots, Ending.slots?]
    · split at h
      · split at h
        · split at h
          · split at h
            · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
              cases ending
            · cases h
          · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
            subst ending
            simp [Sentence.slots, Move.slots, Chain.slots, Ending.slots?]
        · cases h
      · cases h
  · split at h
    · split at h
      · obtain ⟨ls, found, rfl⟩ := Option.map_eq_some_iff.1 h
        subst ending
        simp [Sentence.slots, Move.slots, Chain.slots, Ending.slots?]
      · cases h
    · split at h
      · split at h
        · obtain ⟨ls, found, rfl⟩ := Option.map_eq_some_iff.1 h
          subst ending
          simp [Sentence.slots, Move.slots, Chain.slots, Ending.slots?]
        · cases h
      · cases h
  · obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.1 h
    subst ending
    simp [Sentence.slots, Move.slots, Ending.slots?]
  · cases h

/-- Each row's continuations, and each of its obligations' blocks, are where they are in its
text. -/
theorem Matches.placed {J : Judgments} {sig : Signature} {aux : Auxiliaries} {R : Replayable}
    {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} {s : Step} :
    Matches J sig aux R Γ G text proof s →
      (∀ c ∈ s.continuations, Placed text c) ∧ ∀ o ∈ s.obligations, ObligationPlaced text o := by
  intro m
  induction m with
  | caseTexts matching chosen ih =>
    obtain ⟨_, obligations, _, _, views⟩ := Step.caseTexts?_shape chosen
    exact ⟨views.placed ih.1, by simpa only [obligations] using ih.2⟩
  | copyUse matching chosen same ih =>
    obtain ⟨_, obligations, continuations, _⟩ := Step.copyUse_shape chosen
    simpa only [obligations, continuations] using ih
  | prepared =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    exact Window.of_suffix (pre := []) (by simp)
  | claimNote found _ =>
    obtain ⟨conts, obls⟩ := claimBody?_placed found (frames := []) (lead := none) (reasons := [])
      (cs := []) (rest := _)
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp only [Step.append, List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · simp [Placed, ExactlyPlaced, conts c mem]
      · exact Window.of_suffix (pre := [_]) rfl
    · simp only [Step.append, List.append_nil] at mem
      exact obls o mem
  | claimCloses found _ | claimClosesSymm found _ | claimClosesWith found _ _ =>
    obtain ⟨conts, obls⟩ := claimBody?_placed found (frames := []) (lead := none) (reasons := [])
      (cs := []) (rest := [])
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp only [Step.append, List.append_nil] at mem
      simp [Placed, ExactlyPlaced, conts c mem]
    · simp only [Step.append, List.append_nil] at mem
      exact obls o mem
  | claimContradiction found ending =>
    obtain ⟨conts, obls⟩ := claimBody?_placed found (frames := []) (lead := none) (reasons := [])
      (cs := []) (rest := [])
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp only [Step.append, List.append_nil] at mem
      simp [Placed, ExactlyPlaced, conts c mem]
    · simp only [Step.append, List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · exact obls o mem
      · exact .of rfl rfl (claimBody?_endingSlot found ending)
  | reason _ _ _ within ih =>
    have within := List.all_eq_true.1 within
    refine ⟨fun c mem => Placed.of_withinTail (within c mem) (ih.1 c mem), fun o mem => ?_⟩
    obtain ⟨o', mem', hd, hs⟩ := Step.addReason_obligation mem
    exact ObligationPlaced.of_slots (ih.2 o' mem') rfl hd hs
  | labeled _ _ labelled within ih =>
    obtain ⟨obls, c, conts, _, c', conts', text', place', -, -⟩ := Step.labelFact_shape labelled
    have within := List.all_eq_true.1 within
    refine ⟨fun x mem => ?_, fun o mem => ?_⟩
    · rw [conts'] at mem
      simp only [List.mem_singleton] at mem
      subst mem
      have mem : c ∈ _ := conts ▸ List.mem_singleton_self c
      exact Placed.congr place' text' (Placed.of_withinTail (within c mem) (ih.1 c mem))
    · rw [obls] at mem
      exact ObligationPlaced.of_slots (ih.2 o mem) rfl rfl rfl
  | reasoned _ _ _ _ within ih =>
    have within := List.all_eq_true.1 within
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp only [Step.reasonedBy, List.mem_map] at mem
      obtain ⟨c', mem', rfl⟩ := mem
      exact Placed.congr rfl rfl (Placed.of_withinTail (within c' mem') (ih.1 c' mem'))
    · obtain ⟨o', mem', hd, hs⟩ := Step.reasonedBy_obligation mem
      exact ObligationPlaced.of_slots (ih.2 o' mem') rfl hd hs
  | aside _ _ within ih =>
    have within := List.all_eq_true.1 within
    exact ⟨fun c mem => Placed.of_withinTail (within c mem) (ih.1 c mem),
      fun o mem => ObligationPlaced.of_slots (ih.2 o mem) rfl rfl rfl⟩
  | ifDesired _ _ =>
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp at mem
      subst mem
      exact Window.of_suffix (pre := [_]) rfl
    · simp at mem
      subst mem
      exact .of rfl rfl (by simp [Sentence.slots, Move.slots, Obligation.slots?])
  | desiredImplicit =>
    refine ⟨fun c mem => by simp at mem, fun o mem => ?_⟩
    simp at mem
    subst mem
    exact .of rfl rfl (by simp [Sentence.slots, Move.slots, Ending.slots?, Obligation.slots?])
  | unmarkedCloses _ =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    exact Window.of_head (text := []) .desired
  | completingClaim _ =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    exact Window.of_head (text := []) .completing
  | contradicts _ =>
    refine ⟨fun c mem => by simp at mem, fun o mem => ?_⟩
    simp at mem
    subst mem
    exact .of rfl rfl (by simp [Sentence.slots, Move.slots, Ending.slots?,
      Obligation.slots?])
  | conditionClaim _ _ _ _ _ _ | «suffices» | supposeCase | withoutLoss _ _ _ | substitute
  | exist _ _ _ | existSeveral _ _ _ _ | existEach _ _ _ _ _ _ _ _ _ _
  | defineUnique =>
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp at mem
      subst mem
      exact Window.of_suffix (pre := [_]) rfl
    · simp at mem
      subst mem
      exact .of rfl rfl (by simp [Sentence.slots, Move.slots,
        Chain.slots, Link.discharge, Obligation.slots?])
  | sufficesExtensionality _ | sufficesDefinition _ | sufficesByDefinition _ | remainsConjunct _ _ _ | define | defineFact | suppose _ | supposeDep _
  | supposeContrary _ | byContradiction
  | inductionAlong _ _ _ _ | shown _ _ _ _
  | substituteKnown _ =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    exact Window.of_suffix (pre := [_]) rfl
  | substituteMoreKnown _ =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    exact Window.of_head .substituted
  | substituteBundleInline _ =>
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp at mem
      subst mem
      exact Window.of_suffix (pre := [_]) rfl
    · simp at mem
      subst mem
      intro body impossible
      cases impossible
  | substituteBundle =>
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp at mem
      subst mem
      exact ⟨_, _, _, _, _, _, rfl, rfl⟩
    · simp at mem
      subst mem
      intro body impossible
      cases impossible
  | introduce _ _ _ =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    simp only [Placed, introduceRest]
    split
    · split
      · exact Window.of_head .supposed
      · exact Window.of_suffix (pre := [_]) rfl
    · exact Window.of_head (.introduced ‹_›)
  | introduceSuch _ _ _ | introduceSuchDep _ _ _ =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    simp only [Placed, introduceRest]
    split
    · split
      · exact Window.of_head .supposed
      · exact Window.of_suffix (pre := [_]) rfl
    · exact Window.of_head (.introduced ‹_›)
  | defineBy _ =>
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp at mem
      subst mem
      exact Window.of_suffix (pre := [_]) rfl
    · simp only [List.mem_cons, List.mem_map, Option.mem_toList] at mem
      rcases mem with rfl | ⟨⟨φ, p⟩, _, rfl⟩
      · exact .undischarged rfl
      · exact .of rfl rfl (by simp [Sentence.slots, Move.slots, Obligation.slots?])
  | witness _ _ _ =>
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp at mem
      subst mem
      exact Window.of_suffix (pre := [_]) rfl
    · obtain ⟨rs, d, rfl, slot, discharge⟩ := boundObligations_shape mem
      exact .of rfl discharge (by rw [slot]; simp [Sentence.slots, Move.slots,
        Obligation.slots?])
  | witnessBounds _ _ _ _ =>
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp at mem
      subst mem
      exact Window.of_suffix (pre := [_]) rfl
    · simp only [boundObligationsAt, List.mem_map] at mem
      obtain ⟨⟨⟨bound, proof⟩, actual⟩, _, rfl⟩ := mem
      exact .of rfl rfl (by simp [Sentence.slots, Move.slots, Obligation.slots?, Discharge.block?])
  | witnessUnique whole _ =>
    subst whole
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    rcases mem with rfl | rfl
    · exact Window.first
    · exact Window.withoutUniquenessAim (pre := _ :: _) rfl
  | witnessUniqueBounded whole _ =>
    subst whole
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp at mem
      rcases mem with rfl | rfl
      · exact Window.first
      · exact Window.withoutUniquenessAim (pre := _ :: _) rfl
    · simp at mem
      subst mem
      exact .of rfl rfl (by simp [Sentence.slots, Move.slots, Obligation.slots?])
  | iff _ _ whole | iffLabeled _ _ _ whole | iffForwardLabeled _ _ _ whole
  | iffBothLabeled _ _ _ _ whole =>
    subst whole
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    rcases mem with rfl | rfl
    · exact Window.before
    · exact Window.after
  | iffConverse whole | iffConverseLabeled _ whole | conditionSuppose _ _ _ _ whole =>
    subst whole
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    rcases mem with rfl | rfl
    · exact Window.first
    · exact Window.second
  | obtain _ _ _ _ _ _ | obtainDeferred _ _ _ _ _ _ _ =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    exact Window.of_suffix (pre := []) rfl
  | asConjunction _ _ | aimAsConjunction _ | aimRestate _ | aimNothing | inductionClause _ _ _ | aimCondition _ _ _ _ =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    first
      | exact Window.of_head .same
      | exact Window.of_head .frame
  | lead =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    exact Window.of_head .lead
  | impliedClaim _ _ _ _ _ _ _ =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    exact Window.of_head (text := []) .implied
  | impliedCompleting _ =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    exact Window.of_head (text := []) .impliedCompleting
  | impliedCloses _ _ _ _ _ _ _ _ | impliedClosesWith _ _ _ _ _ _ _ _ _ | conditionsClosed =>
    exact ⟨fun c mem => by simp at mem, fun o mem => by simp at mem⟩
  | parts assign =>
    exact ⟨fun c mem => PartsAssign.placed assign [] c mem, fun o mem => by simp at mem⟩
  | completes _ whole =>
    subst whole
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    exact Window.of_eq' (pre := []) (post := [completesSentence]) rfl (by simp)
  | consequence split =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    exact ⟨_, _, _, _, rfl, split, rfl⟩
  | block =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    exact ⟨_, rfl, by simp [Sentence.slots, Move.slots, Consequence.slotsAll]⟩
  | cases _ _ _ _ assign _ | inversion _ assign _ | computation _ _ assign
  | simultaneous _ _ _ _ _ _ assign _ | induction _ _ _ _ _ _ _ assign _ =>
    exact ⟨(inheritCaseInduction_placed ..).2 (CasesAssign.placed assign _),
      fun o mem => by simp at mem⟩
  | simultaneousParts _ _ _ _ assign _ =>
    exact ⟨fun c mem => CasesAssign.placed assign _ c mem, fun o mem => by simp at mem⟩
  | disjunction _ _ items =>
    obtain ⟨empty, each⟩ := items.placed [_]
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp only [Step.append, List.nil_append] at mem
      exact each c mem
    · simp only [Step.append, empty, List.append_nil, List.mem_singleton] at mem
      subst mem
      exact .of rfl rfl (by simp [Sentence.slots, Move.slots, Obligation.slots?])
  | disjunctionOf _ _ items | propositionCases _ _ _ items =>
    obtain ⟨empty, each⟩ := items.placed [_]
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp only [Step.append, List.nil_append] at mem
      exact each c mem
    · simp [Step.append, empty] at mem
  | disjunctionViewed _ _ _ _ _ items views =>
    obtain ⟨empty, each⟩ := items.placed [_]
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp only [Step.append, List.nil_append] at mem
      exact views.placed each c mem
    · simp only [Step.append, empty, List.append_nil, List.mem_singleton] at mem
      subst mem
      exact .of rfl rfl (by simp [Sentence.slots, Move.slots, Obligation.slots?])
  | disjunctionOfViewed _ _ _ items views | propositionCasesViewed _ _ _ _ items views =>
    obtain ⟨empty, each⟩ := items.placed [_]
    refine ⟨fun c mem => ?_, fun o mem => ?_⟩
    · simp only [Step.append, List.nil_append] at mem
      exact views.placed each c mem
    · simp [Step.append, empty] at mem
  | unfoldingCases _ _ | unfoldingBeforeView _ _ =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    subst mem
    exact Window.of_head .unfolded
  | partTail _ whole =>
    subst whole
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    rcases mem with rfl | rfl
    · exact Window.of_eq (pre := []) rfl rfl .same
    · exact Window.second
  | aimPart whole | aimClaim whole | aimOtherDirection whole _ _ _ _ _ _ =>
    subst whole
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    rcases mem with rfl | rfl
    · exact Window.of_eq (pre := []) rfl rfl .frame
    · exact Window.second
  | statedMotive _ _ _ _ =>
    refine ⟨fun c mem => ?_, fun o mem => by simp at mem⟩
    simp at mem
    rcases mem with rfl | rfl | rfl
    · simp only [Placed, ExactlyPlaced]
      exact ⟨_, by simp; rfl, by simp [Sentence.slots, Move.slots]⟩
    · simp only [Placed, ExactlyPlaced]
      exact ⟨_, by simp; rfl, by simp [Sentence.slots, Move.slots]⟩
    · exact Window.of_suffix (pre := [_, _, _]) rfl

/-- That a reading is where its sentence is in `src`: the sentence at its path is the source of
the sentence it reads. -/
def Reading.Located (src : Text) (r : Reading) : Prop :=
  ∃ source k, src.sentenceAt? r.path = some source ∧ source.Read k r.sentence

theorem mem_readsReadings {locs : List Location} {Γ : Context} {G : Term} {t : Text}
    {r : Reading} :
    ∀ {ms : List Nat}, r ∈ readsReadings locs Γ G t ms →
      ∃ (k : Nat) (loc : Location) (s : Sentence), locs[k]? = some loc ∧ t[k]? = some s ∧
        r = ⟨loc.path, Γ, G, s, loc.renamings⟩
  | [], mem => nomatch mem
  | _ :: ms, mem => by
    simp only [readsReadings, List.mem_append] at mem
    rcases mem with here | later
    · split at here
      · rename_i loc s atLoc atS
        simp only [List.mem_singleton] at here
        exact ⟨_, loc, s, atLoc, atS, here⟩
      · cases here
    · exact mem_readsReadings (ms := ms) later

theorem getD_of_getElem? {α : Type} {l : List (List α)} {i : Nat} {x : List α}
    (h : l[i]? = some x) : l.getD i [] = x := by
  simp [List.getD_eq_getElem?_getD, h]

mutual

/-- Each reading of a block that discharges an obligation is where its sentence is, if the block
is where its slot is. -/
theorem DischargesRead.located {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {src : Text} :
    ∀ {loc : Location} {slot : Nat} {R : Replayable} {Γ : Context} {φ : Term} {d : Discharge}
      {proof : Skeleton} {rs : List Reading},
      DischargesRead J sig aux loc slot R Γ φ d proof rs →
      (∀ body, d = .block body → Aligned src (loc.ofBlock slot body.length) body) →
      ∀ r ∈ rs, r.Located src
  | _, _, _, _, _, _, _, _, .term, _, _, mem => nomatch mem
  | _, _, _, _, _, _, _, _, .draft, _, _, mem => nomatch mem
  | _, _, _, _, _, _, _, _, .block corr, aligned, r, mem => corr.located (aligned _ rfl) r mem
  | _, _, _, _, _, _, _, _, .inspection _, _, _, mem => nomatch mem
  | _, _, _, _, _, _, _, _, .citedContradiction _, _, _, mem => nomatch mem

/-- Each reading of a derivation is where its sentence is, if the text's sentences are where
`locs` says. -/
theorem CorrRead.located {J : Judgments} {sig : Signature} {aux : Auxiliaries} {src : Text} :
    ∀ {locs : List Location} {R : Replayable} {Γ : Context} {G : Term} {text : Text}
      {proof : Skeleton} {rs : List Reading},
      CorrRead J sig aux locs R Γ G text proof rs → Aligned src locs text → ∀ r ∈ rs, r.Located src
  | locs, _, Γ, _, text, _, _,
      .step (s := s) (blocks := blocks) (continued := continued) m _ blocksLength discharged
        undischarged _ _ continuedLength continuations replayed,
      aligned, r, mem => by
    obtain ⟨placedContinuations, placedObligations⟩ := m.placed
    simp only [List.mem_append, List.mem_flatten] at mem
    rcases mem with ((head | readsMem) | ⟨rs, rsMem, rMem⟩) | ⟨rs, rsMem, rMem⟩
    · unfold headReading at head
      split at head
      · rename_i sentence more
        split at head
        · rename_i loc locs'
          simp only [List.mem_singleton] at head
          subst head
          obtain ⟨len, each⟩ := aligned
          obtain ⟨source, at_loc, read⟩ := each 0 loc sentence rfl rfl
          exact ⟨source, loc.slots, at_loc, read⟩
        · cases head
      · cases head
    · obtain ⟨k, loc, sentence, atLoc, atS, rfl⟩ := mem_readsReadings readsMem
      obtain ⟨source, at_loc, read⟩ := aligned.2 k loc sentence atLoc atS
      exact ⟨source, loc.slots, at_loc, read⟩
    · obtain ⟨i, at_i⟩ := List.getElem?_of_mem rsMem
      have bound : i < s.obligations.length :=
        blocksLength ▸ (List.getElem?_eq_some_iff.1 at_i).1
      obtain ⟨o, found⟩ : ∃ o, s.obligations[i]? = some o :=
        ⟨_, List.getElem?_eq_getElem bound⟩
      have readings := getD_of_getElem? at_i
      cases discharge : o.discharge? with
      | none =>
        have := undischarged i o found discharge
        rw [readings] at this
        subst this
        cases rMem
      | some d =>
        rw [← readings] at rMem
        refine (discharged i o found d discharge).located (fun body isBlock => ?_) r rMem
        subst isBlock
        obtain ⟨sentence, first, slot⟩ :=
          placedObligations o (List.mem_of_getElem? found) body discharge
        match text, first, aligned with
        | _ :: _, rfl, aligned =>
          obtain ⟨loc, more, rfl, holds⟩ := aligned.head
          exact Aligned.ofBlock holds slot
    · obtain ⟨i, at_i⟩ := List.getElem?_of_mem rsMem
      have bound : i < s.continuations.length :=
        continuedLength ▸ (List.getElem?_eq_some_iff.1 at_i).1
      obtain ⟨c, found⟩ : ∃ c, s.continuations[i]? = some c :=
        ⟨_, List.getElem?_eq_getElem bound⟩
      have readings := getD_of_getElem? at_i
      cases located : c.place.locate locs text c.text with
      | none =>
        have := (replayed i c found located).2
        rw [readings] at this
        subst this
        cases rMem
      | some locs' =>
        rw [← readings] at rMem
        exact (continuations i c found locs' located).located
          ((placedContinuations c (List.mem_of_getElem? found)).aligned aligned located) r rMem

end

mutual

/-- Each reading of a block is a step's: at its context, a step reads its sentence. -/
theorem DischargesRead.reads {J : Judgments} {sig : Signature} {aux : Auxiliaries} :
    ∀ {loc : Location} {slot : Nat} {R : Replayable} {Γ : Context} {φ : Term} {d : Discharge}
      {proof : Skeleton} {rs : List Reading},
      DischargesRead J sig aux loc slot R Γ φ d proof rs → ∀ r ∈ rs,
        ∃ (R' : Replayable) (text' : Text) (proof' : Skeleton),
          CorrAt J sig aux R' r.ctx r.goal text' proof' ∧ r.sentence ∈ text'
  | _, _, _, _, _, _, _, _, .term, _, mem => nomatch mem
  | _, _, _, _, _, _, _, _, .draft, _, mem => nomatch mem
  | _, _, _, _, _, _, _, _, .block corr, r, mem => corr.reads r mem
  | _, _, _, _, _, _, _, _, .inspection _, _, mem => nomatch mem
  | _, _, _, _, _, _, _, _, .citedContradiction _, _, mem => nomatch mem

/-- Each reading of a derivation is a step's: at its context, a step reads its sentence, and the
text from it corresponds. -/
theorem CorrRead.reads {J : Judgments} {sig : Signature} {aux : Auxiliaries} :
    ∀ {locs : List Location} {R : Replayable} {Γ : Context} {G : Term} {text : Text}
      {proof : Skeleton} {rs : List Reading},
      CorrRead J sig aux locs R Γ G text proof rs → ∀ r ∈ rs,
        ∃ (R' : Replayable) (text' : Text) (proof' : Skeleton),
          CorrAt J sig aux R' r.ctx r.goal text' proof' ∧ r.sentence ∈ text'
  | locs, R, Γ, G, text, proof, _,
      .step (s := s) (blocks := blocks) (continued := continued) m statements blocksLength
        discharged undischarged reasons uses continuedLength continuations replayed, r, mem => by
    simp only [List.mem_append, List.mem_flatten] at mem
    rcases mem with ((head | readsMem) | ⟨rs, rsMem, rMem⟩) | ⟨rs, rsMem, rMem⟩
    · unfold headReading at head
      split at head
      · rename_i sentence more
        split at head
        · simp only [List.mem_singleton] at head
          subst head
          exact ⟨R, sentence :: more, proof, (CorrRead.step m statements blocksLength discharged
            undischarged reasons uses continuedLength continuations replayed).corrAt,
            List.mem_cons_self ..⟩
        · cases head
      · cases head
    · obtain ⟨k, loc, sentence, atLoc, atS, rfl⟩ := mem_readsReadings readsMem
      exact ⟨R, text, proof, (CorrRead.step m statements blocksLength discharged undischarged
        reasons uses continuedLength continuations replayed).corrAt, List.mem_of_getElem? atS⟩
    · obtain ⟨i, at_i⟩ := List.getElem?_of_mem rsMem
      have bound : i < s.obligations.length :=
        blocksLength ▸ (List.getElem?_eq_some_iff.1 at_i).1
      obtain ⟨o, found⟩ : ∃ o, s.obligations[i]? = some o :=
        ⟨_, List.getElem?_eq_getElem bound⟩
      have readings := getD_of_getElem? at_i
      cases discharge : o.discharge? with
      | none =>
        have := undischarged i o found discharge
        rw [readings] at this
        subst this
        cases rMem
      | some d =>
        rw [← readings] at rMem
        exact (discharged i o found d discharge).reads r rMem
    · obtain ⟨i, at_i⟩ := List.getElem?_of_mem rsMem
      have bound : i < s.continuations.length :=
        continuedLength ▸ (List.getElem?_eq_some_iff.1 at_i).1
      obtain ⟨c, found⟩ : ∃ c, s.continuations[i]? = some c :=
        ⟨_, List.getElem?_eq_getElem bound⟩
      have readings := getD_of_getElem? at_i
      cases located : c.place.locate locs text c.text with
      | none =>
        have := (replayed i c found located).2
        rw [readings] at this
        subst this
        cases rMem
      | some locs' =>
        rw [← readings] at rMem
        exact (continuations i c found locs' located).reads r rMem

end

open Checker in
/-- **The checker reports where the relation reads each sentence.** If the checker accepts a
derivation, on trusted claims each of which holds under `J`, then:
- its readings (`readingsOf`) are those of a derivation of `Corr`, step by step (`CorrRead`,
  which gives `Corr` itself, `CorrRead.corrAt`): each reading's context is that of a step of the
  derivation that establishes the correspondence, reading the step's first sentence or one its
  row reads itself (`Step.reads`); every step is read, but those of a replay's continuation, which
  reads no text of the source;
- each reading is where its sentence is: the sentence at its path in the text is the source of
  the sentence the step reads, that sentence itself or what earlier steps made of it where it is
  (`Sentence.Read`);
- and at each reading's context, against its goal, a text with the sentence read corresponds,
  the step's.

So the round trip elaborates each formula of the sentence at a reading's path in that reading's
context, as the relation reads it, and a formula whose meaning depends on an expected type, as
the value of `Take 1`, against the goal the relation reads its sentence against. -/
theorem checkDerivation_readings {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {Γ : Context} {G : Term} {text : Text} {proof : Skeleton} {d : Derivation}
    {complete : Bool} {claims : List TrustedClaim}
    (accepted : checkDerivation sig aux Γ G text proof d complete = some claims)
    (holds : ∀ c ∈ claims, c.Holds J) :
    CorrRead J sig aux (Location.ofText text) {} Γ G text proof
        (readingsOf sig aux Γ G text proof d) ∧
      ∀ r ∈ readingsOf sig aux Γ G text proof d, r.Located text ∧
        ∃ (R : Replayable) (text' : Text) (proof' : Skeleton),
          CorrAt J sig aux R r.ctx r.goal text' proof' ∧ r.sentence ∈ text' := by
  have read := checkWith_reads (complete := complete) d.depth (Location.ofText text) {} Γ G text
    proof d claims accepted holds
  exact ⟨read, fun r mem => ⟨read.located (Aligned.ofText text) r mem, read.reads r mem⟩⟩

/-- **The readings of a certificate** (`checkDerivation_readings`): if the checker accepts it,
and each assertion it returns holds under `J`, its readings are those of a derivation of its
text's correspondence, each where its sentence is, each a step's, at its context and goal. -/
theorem Certificate.check_readings {J : Judgments} {sig : Signature} {aux : Auxiliaries}
    {cert : Certificate} {complete : Bool} {assertions : List Assertion}
    (accepted : cert.check sig aux complete = some assertions)
    (holds : ∀ a ∈ assertions, a.claim.Holds J) :
    CorrRead J sig aux (Location.ofText cert.text) {} cert.context cert.goal cert.text
        cert.skeleton (cert.readings sig aux) ∧
      ∀ r ∈ cert.readings sig aux, r.Located cert.text ∧
        ∃ (R : Replayable) (text' : Text) (proof' : Skeleton),
          CorrAt J sig aux R r.ctx r.goal text' proof' ∧ r.sentence ∈ text' := by
  unfold Certificate.check at accepted
  split at accepted
  · split at accepted
    · rename_i needed found
      split at accepted
      · rename_i covers
        cases accepted
        exact checkDerivation_readings found fun c mem => by
          obtain ⟨a, asserted, same⟩ := covers.1 c mem
          exact same ▸ holds a asserted
      · cases accepted
    · cases accepted
  · cases accepted

end ArtaSemantics
