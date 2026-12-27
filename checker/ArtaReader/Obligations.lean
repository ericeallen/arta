import ArtaReader.Claims
import ArtaReader.Discharge
import ArtaReader.Spelling
import ArtaReader.Words

/-!
# The obligations of a text, and those it gives no reason for

A sentence that carries an obligation gives its justification, `:= j`. Where a text leaves one out, a
draft can prove the obligation, so that the proof is whole and only the text shows the gap.
`unjustifiedIn` says which obligations of a text are left so. `arta-lean check`, `arta-lean dev
certify` and the certificate theorems (`ArtaReader.Certify.Emission`) refuse what it finds.
-/

namespace Arta.Obligations

open Lean

/-- The syntax that carries an obligation: each link of a claim, the sentences that choose
witnesses, reduce the goal, or assume without loss of generality, and a fact a statement's preamble
notes (`Arta.Preamble.notedSentence`). Except for choices, whose consequences follow it, the
optional justification is the last argument. -/
def obligationKinds : List Name :=
  [`Arta.claimHead, `Arta.chainStep, `Arta.iffStep, `Arta.chooseSentence,
    `Arta.existSentence, `Arta.choiceMove, `Arta.eachChoose, `Arta.sufficesSentence,
    `Arta.wlogSentence, `Arta.desiredFollows,
    `Arta.definePropertiesSentence, `Arta.Preamble.notedSentence]

/-- Sentences that carry an obligation only sometimes, whose justification, when they have
one, is their last argument: `Define x : τ by …` when its type's constructor requires
something, `Suppose p` for a case, `By X, it suffices to show p` when `X` is a result, not
extensionality or the definitions, which take none, `Take t` when its existential bounds its
variable, as `∃ C > 0, P` does. Whether one without a
justification carries an obligation is known only from elaboration, which records it
(`unjustifiedObligations`). -/
def optionalObligationKinds : List Name :=
  [`Arta.defineBySentence, `Arta.defineByMove, `Arta.supposeSentence,
    `Arta.substitutionSentence, `Arta.enumeratedCases,
    `Arta.takeSentence]

/-- An obligation-bearing sentence and, if present, its justification `:= j`; and, for the
first claim of a sentence, the sentence, whose first line its justification is measured from
when the claim begins on a later line, as "By X," then the claim. -/
structure Sentence where
  stx : Syntax
  justification? : Option Syntax
  sentence? : Option Syntax := none

/-- The obligation-bearing sentences in `stx`. A justification is not searched, since
anything inside it is erased with it; nor is a quotation, `⟪Hence q := j⟫`
(`ArtaReader.Certify.Quote`), whose sentences are a term's data, not the proof's, and carry no
obligation. -/
partial def sentences (env : Environment) (stx : Syntax) : Array Sentence :=
  if Spelling.isQuotation stx then #[]
  -- Native reductions carry their checked bridge in the reason rather than a written
  -- justification. The merged production is otherwise an ordinary `It suffices` move.
  else if isGeneralSentence stx &&
      (let parts := generalParts stx
       parts.move.getKind == `Arta.sufficesSentence &&
       parts.move[6].getNumArgs == 0 && parts.move[7].getNumArgs == 0 &&
       (singleByReason? parts.reasons).any (fun reason =>
         [some "definition", some "extensionality"].contains (keywordOf reason))) then #[]
  -- Each sentence of a block: its first obligation is its own claim.
  else if stx.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented then
    (stx[0].getSepArgs.flatMap scopedItems).foldl (init := #[]) fun found s =>
      let inner := sentences env s
      -- A sentence that opens a block, as `Case 0`, has no claim of its own there: the first
      -- obligation is then its block's first sentence's, already marked.
      found ++ (inner.mapIdx fun i o =>
        if i == 0 && o.sentence?.isNone then { o with sentence? := some s } else o)
  -- A chain as the elaborator reads it: a chain of equivalences begins with its whole first
  -- proposition (`Arta.regroupChain`).
  else if stx.getKind == `Arta.claimChain && regroupChainShape env stx != stx then
    (regroupChainShape env stx).getArgs.foldl (fun found child => found ++ sentences env child) #[]
  else if [`Arta.chooseSentence, `Arta.existSentence, `Arta.choiceMove].contains stx.getKind then
    let group := stx[7]
    #[{ stx, justification? := if group.getNumArgs == 1 then some group[0] else none }] ++
      stx[8].getArgs.foldl (fun found child => found ++ sentences env child) #[]
  else if obligationKinds.contains stx.getKind then
    let group := stx.getArgs.back!
    #[{ stx, justification? := if group.getNumArgs == 1 then some group[0] else none }]
  else if optionalObligationKinds.contains stx.getKind then
    let group := stx.getArgs.back!
    if group.getNumArgs == 1 then #[{ stx, justification? := some group[0] }] else #[]
  else
    stx.getArgs.foldl (fun found child => found ++ sentences env child) #[]

/-- An obligation that the text gives no justification for. -/
inductive Unjustified where
  /-- A sentence that the parse tree shows to have none. -/
  | sentence (stx : Syntax)
  /-- One that elaboration recorded (`unjustifiedObligations`), where its sentence is, with the
  justification that a draft found, if any. -/
  | recorded (position? : Option String.Pos.Raw) (draft? : Option String)

/-- Where the obligation is, if it has a place in the source. -/
def Unjustified.position? : Unjustified → Option String.Pos.Raw
  | .sentence stx => stx.getPos?
  | .recorded position? _ => position?

/-- The obligations that elaboration `recorded`: one for each place, in the order of the source, with
the justification that a draft found there, if any; except where the parse tree already shows the
sentence, one of `missing`, to have no justification. -/
def recordedBeyond (missing : Array Syntax) (recorded : Array UnjustifiedObligation) :
    Array Unjustified := Id.run do
  let within (position : String.Pos.Raw) (stx : Syntax) : Bool :=
    match stx.getPos?, stx.getTailPos? with
    | some start, some stop => start.byteIdx ≤ position.byteIdx && position.byteIdx < stop.byteIdx
    | _, _ => false
  let reported (o : UnjustifiedObligation) : Bool :=
    o.position?.any fun p => missing.any (within p)
  let places := (recorded.filter (!reported ·)).map (·.position?)
  let places := places.toList.eraseDups.toArray.qsort fun a b =>
    (a.map (·.byteIdx)).getD 0 < (b.map (·.byteIdx)).getD 0
  return places.map fun place =>
    .recorded place (recorded.findSome? fun o => if o.position? == place then o.draft? else none)

/-- The obligations of `commands` that have no justification: each sentence the parse tree shows to
lack one, and each other that elaboration `recorded`. -/
def unjustifiedIn (env : Environment) (commands : Array Syntax)
    (recorded : Array UnjustifiedObligation) : Array Unjustified :=
  let missing := (commands.flatMap (sentences env)).filterMap fun s =>
    if s.justification?.isNone then some s.stx else none
  missing.map .sentence ++ recordedBeyond missing recorded

end Arta.Obligations
