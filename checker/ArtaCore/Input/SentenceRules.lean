import ArtaCore.Syntax
import ArtaReader.Names

namespace ArtaCore.Input.Parser
open Lean

/-- The forms of an author file that an indexed manuscript leaves out of a sentence, heading or
standing declaration that it otherwise reads. The type is closed, so that the summary of the indexed
grammar (`ArtaCore.Input.ModeM`) lists every form that the reader refuses as one of these. -/
inductive OutsideForm where
  | takenWitness | consequence | becauseReason | sinceReason | otherOpening | reasonBefore | range
  | smallerValues | inductionTarget | generalization | otherPrinciple | inductionInReason
  | labeledCase | casePatterns | namedCase | caseWhere | caseWithoutPremise | constructorCases
  | otherCases | completingEnding | completingSentence | partImplication | scopedBlock
  | severalLetBinders | otherDomain | otherDefinition | severalChosen | pointwiseDomain | otherPointwise
  | severalTaken | justifiedTake | closerArguments
  | otherOperation | inequalityOperation | otherRemark | intermediateName
  | headingModifiers | headingUniverses | standingBinding | severalStanding

/-- How a refusal describes a form, and the surface rule that would read it. -/
structure OutsideForm.Entry where
  form : String
  row : String

def OutsideForm.entry : OutsideForm → OutsideForm.Entry
  | .takenWitness => ⟨"a claim that supplies a witness with taking", "witnesses"⟩
  | .consequence => ⟨"an inline consequence of a claim", "consequences"⟩
  | .becauseReason => ⟨"a sentence introduced by Because or Since", "reasons"⟩
  | .sinceReason => ⟨"a claim link with a since clause", "reasons"⟩
  | .otherOpening =>
    ⟨"an opening that is neither `By …` nor `Hence` and its like, such as `Clearly` or `h implies that`",
      "reasons"⟩
  | .reasonBefore => ⟨"a reason before a sentence that claims nothing, as in `By h, choose k`", "reasons"⟩
  | .range => ⟨"a claim link with a range", "ranges"⟩
  | .smallerValues =>
    ⟨"a supposition that cites the strong induction hypothesis for smaller values", "induction"⟩
  | .inductionTarget => ⟨"an induction on something other than variables", "induction"⟩
  | .generalization =>
    ⟨"an induction for all values of a variable that is written with a condition or a relation", "induction"⟩
  | .otherPrinciple =>
    ⟨"an induction or a case analysis by a principle that the reviewed interface does not have", "induction"⟩
  | .inductionInReason => ⟨"an induction inside the justification of a split into cases", "induction"⟩
  | .labeledCase => ⟨"a labeled Case in a split on propositions", "case arms"⟩
  | .casePatterns => ⟨"additional patterns in a case arm", "case arms"⟩
  | .namedCase => ⟨"a naming clause on a case arm", "case arms"⟩
  | .caseWhere => ⟨"where premises on a case arm", "case arms"⟩
  | .caseWithoutPremise => ⟨"supposing a case without a matching goal premise", "case assumptions"⟩
  | .constructorCases => ⟨"constructor cases on a data variable", "case analysis"⟩
  | .otherCases => ⟨"a split on propositions into other than two cases", "case analysis"⟩
  | .completingEnding =>
    ⟨"the claim ending `completing the proof` in a proof of labeled parts", "proof endings"⟩
  | .completingSentence =>
    ⟨"the sentence `This completes the proof` in a proof of labeled parts", "proof endings"⟩
  | .partImplication =>
    ⟨"an inline ending proving that one labeled part implies another", "labeled parts"⟩
  | .scopedBlock =>
    ⟨"an indented block of sentences, other than a claim's proof, a case or a direction of an equivalence",
      "blocks"⟩
  | .severalLetBinders =>
    ⟨"names in one proof Let that do not share one type or set, as `u, v ∈ V` do: write one `Let` \
      for each", "binders"⟩
  | .otherDomain => ⟨"a variable with a relation or a noun, as in `Let k > 0`", "binders"⟩
  | .otherDefinition => ⟨"a Define other than `Define x = t`", "definitions"⟩
  | .severalChosen => ⟨"multiple witnesses in one Choose", "choice"⟩
  | .pointwiseDomain => ⟨"a pointwise choice with an explicit prefix domain", "pointwise choice"⟩
  | .otherPointwise =>
    ⟨"a pointwise choice with a condition, several arguments, no type of its value or no one cited fact",
      "pointwise choice"⟩
  | .severalTaken => ⟨"multiple witnesses in one Take", "witnesses"⟩
  | .justifiedTake => ⟨"Take with a justification", "witness justifications"⟩
  | .closerArguments => ⟨"a closer with arguments other than one bracketed list", "justifications"⟩
  | .otherOperation => ⟨"an operation other than adding a term to both sides", "operations"⟩
  | .inequalityOperation => ⟨"adding a term to both sides of an inequality", "operations"⟩
  | .otherRemark => ⟨"a non-claim Remark", "remarks"⟩
  | .intermediateName => ⟨"naming an intermediate link of a chain", "chains"⟩
  | .headingModifiers => ⟨"a theorem heading with declaration modifiers", "theorem headings"⟩
  | .headingUniverses => ⟨"explicit universe binders on a theorem heading", "theorem headings"⟩
  | .standingBinding => ⟨"this Throughout binding", "standing binders"⟩
  | .severalStanding => ⟨"several Throughout suppositions", "standing binders"⟩

/-- Every form, in the order of the summary. -/
def OutsideForm.all : List OutsideForm :=
  [.takenWitness, .consequence, .becauseReason, .sinceReason, .otherOpening, .reasonBefore, .range,
    .smallerValues, .inductionTarget, .generalization, .otherPrinciple, .inductionInReason,
    .labeledCase, .casePatterns, .namedCase, .caseWhere, .caseWithoutPremise, .constructorCases,
    .otherCases, .completingEnding, .completingSentence, .partImplication, .scopedBlock,
    .severalLetBinders, .otherDomain, .otherDefinition, .severalChosen, .pointwiseDomain, .otherPointwise,
    .severalTaken, .justifiedTake, .closerArguments, .otherOperation, .inequalityOperation, .otherRemark,
    .intermediateName, .headingModifiers, .headingUniverses, .standingBinding, .severalStanding]

theorem OutsideForm.mem_all (form : OutsideForm) : form ∈ OutsideForm.all := by
  cases form <;> simp [all]

/-- The refusal of a form that the indexed grammar leaves out. -/
def outsidePrototype (form : OutsideForm) : MessageData :=
  .tagged unsupportedTag m!"outside the indexed grammar: {form.entry.form} ({form.entry.row})"

/-- The refusal of an induction or a case analysis by `principle`. It names the principle, which the text does
not show where it is the type's own. -/
def outsidePrinciple (principle : Name) : MessageData :=
  m!"{outsidePrototype .otherPrinciple}: `{principle}`"

/-- The refusal of a sentence of a kind that the indexed grammar leaves out, by the form that the sentence's
documentation shows first. The summary of the indexed grammar lists each by that form, as `not read`. -/
def outsideSentence (sentence : Syntax) : CoreM MessageData := do
  let kind := sentence.getKind
  let form? := (← findDocString? (← getEnv) kind).bind fun shown => (shown.splitOn "`")[1]?
  let form := form?.getD kind.toString
  return .tagged unsupportedTag m!"outside the indexed grammar: a sentence of the form `{form}` (sentences)"

/-- The names `scope` of a sentence, as `Arta.Names` asks about them. `takenApart` are the variables that an
induction takes apart there. -/
def namesIn (scope : NameSet) (takenApart : Array Name := #[]) : Arta.Names.Scope :=
  { context := {}, fixed := {}, written := (Std.TreeSet.toArray scope).map ({ name := · }), takenApart }

/-- Enter one writable sentence binder in its lexical scope, where it must have no meaning yet
(`Arta.Names.meaning?`), and no name there may have it below the line (`Arta.Names.subscripted?`), unless it is one
of the variables `takenApart`, with which a case goes on.
Formula binders are handled by the host reader and generated labels have no writable spelling. -/
def enterSentenceBinder (scope : NameSet) (ref : Syntax) (name : Name)
    (inductionHypothesis := false) (takenApart : Array Name := #[]) : Elab.Term.TermElabM NameSet := do
  unless Arta.Names.writable name do return scope
  let names := namesIn scope takenApart
  if (Arta.Names.meaning? names name).isSome then
    if inductionHypothesis then
      throwErrorAt ref "this arm would name its induction hypothesis `{name}`, but the earlier binder `{name}` is still in scope"
    throwErrorAt ref "the earlier binder `{name}` is still in scope; choose a new name"
  if let some (under, meaning) ← Arta.Names.subscripted? names name then
    throwErrorAt ref (← Arta.Names.subscriptRefusal name under meaning)
  return scope.insert name

def telescopeNames (ctx : Telescope) : NameSet :=
  ctx.foldl (init := {}) fun names d => names.insert d.userName

end ArtaCore.Input.Parser
