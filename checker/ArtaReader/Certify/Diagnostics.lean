import ArtaReader.Certify.Search
import ArtaSemantics.Readings

/-!
# Certificate diagnostics

Untrusted reporting, with the proved checker as its independent acceptance test. Core form
counts describe `Search.moveKind` after translation, never the original syntax identifiers or
synonyms. Source paths follow the same `Location`/`Place` operations as `readingsOf`; replayed
text has no source path. A failed row includes its printable witness, rather than guessing it
from an error string. Search's `Repr CaseTaken` and `Repr CaseVariant` omit case context/body
details, so that display
is not a serialization of the full certificate. None of these diagnostics decides correspondence.
-/

namespace Arta.Certify.Diagnostics

open ArtaSemantics ArtaSemantics.Checker

/-- The name of a reason with a proof (`Row.reasoned`), by what it is: `Because p`, or an
operation. -/
def reasonedName : ProofWhy → String
  | .known _ => "because"
  | .operation _ => "operation"

/-- The relation row's constructor, independently of its witness values. Exhaustive so that a
new relation row requires an explicit reporting name. -/
def rowName : Row → String
  | .caseTexts .. => "caseTexts"
  | .copyUse .. => "copyUse"
  | .prepared => "prepared"
  | .claimNote _ => "claimNote"
  | .claimCloses _ => "claimCloses"
  | .claimContradiction _ => "claimContradiction"
  | .reason base => "reason/" ++ rowName base
  | .labeled base => "labeled/" ++ rowName base
  | .aside base => "aside/" ++ rowName base
  | .reasoned why base => reasonedName why ++ "/" ++ rowName base
  | .ifDesired => "ifDesired"
  | .desiredImplicit => "desiredImplicit"
  | .contradicts => "contradicts"
  | .exist => "exist"
  | .existSeveral => "existSeveral"
  | .existEach => "existEach"
  | .suffices => "suffices"
  | .sufficesExtensionality => "sufficesExtensionality"
  | .sufficesByDefinition => "sufficesByDefinition"
  | .remainsConjunct .. => "remainsConjunct"
  | .introduce => "introduce"
  | .introduceSuch => "introduceSuch"
  | .introduceSuchDep => "introduceSuchDep"
  | .define => "define"
  | .defineFact => "defineFact"
  | .defineBy => "defineBy"
  | .defineUnique => "defineUnique"
  | .witness => "witness"
  | .witnessBounds .. => "witnessBounds"
  | .witnessUnique .. => "witnessUnique"
  | .witnessUniqueBounded .. => "witnessUniqueBounded"
  | .suppose => "suppose"
  | .supposeDep => "supposeDep"
  | .supposeCase => "supposeCase"
  | .withoutLoss .. => "withoutLoss"
  | .supposeContrary => "supposeContrary"
  | .byContradiction => "byContradiction"
  | .iff .. => "iff"
  | .iffConverse .. => "iffConverse"
  | .unmarkedCloses => "unmarkedCloses"
  | .completingClaim => "completingClaim"
  | .substitute => "substitute"
  | .substituteKnown => "substituteKnown"
  | .substituteMoreKnown => "substituteMoreKnown"
  | .substituteBundle => "substituteBundle"
  | .substituteBundleInline => "substituteBundleInline"
  | .parts .. => "parts"
  | .asConjunction => "asConjunction"
  | .completes => "completes"
  | .consequence => "consequence"
  | .block => "block"
  | .cases .. => "cases"
  | .induction .. => "induction"
  | .inductionAlong => "inductionAlong"
  | .inversion .. => "inversion"
  | .computation .. => "computation"
  | .simultaneous .. => "simultaneous"
  | .simultaneousParts .. => "simultaneousParts"
  | .disjunction .. => "disjunction"
  | .disjunctionOf .. => "disjunctionOf"
  | .propositionCases .. => "propositionCases"
  | .disjunctionViews .listed .. => "disjunctionViewed"
  | .disjunctionViews .known .. => "disjunctionOfViewed"
  | .disjunctionViews (.proposition _) .. => "propositionCasesViewed"
  | .unfoldingCases => "unfoldingCases"
  | .unfoldingBeforeView _ => "unfoldingBeforeView"
  | .partTail .. => "partTail"
  | .aimPart .. => "aimPart"
  | .aimClaim .. => "aimClaim"
  | .aimRestate => "aimRestate"
  | .aimNothing => "aimNothing"
  | .aimOtherDirection .. => "aimOtherDirection"
  | .inductionClause _ => "inductionClause"
  | .conditionSuppose .. => "conditionSuppose"
  | .aimCondition => "aimCondition"
  | .impliedClaim => "impliedClaim"
  | .impliedCompleting => "impliedCompleting"
  | .impliedCloses => "impliedCloses"
  | .conditionsClosed => "conditionsClosed"
  | .shown => "shown"
  | .lead => "lead"
  | .obtain => "obtain"
  | .obtainDeferred => "obtainDeferred"
  | .statedMotive => "statedMotive"

/-- The rows a row reads with, counted each once: a layer and the rows underneath it. -/
def rowNames : Row → List String
  | .reason base => "reason" :: rowNames base
  | .labeled base => "labeled" :: rowNames base
  | .aside base => "aside" :: rowNames base
  | .reasoned why base => reasonedName why :: rowNames base
  | row => [rowName row]

/-- A core move, including its split kind, as opposed to a source-syntax form. A claim under
binders is distinguished by the existing search vocabulary. -/
def coreForm : Sentence → String
  | .mk _ _ _ move _ => "core.move." ++ Search.moveKind move

/-- Each sentence written in the core text counted once, including its written blocks. The
same sentence read in several branches is still one sentence here. -/
partial def coreForms (text : Text) : List String :=
  text.flatMap fun sentence =>
    coreForm sentence :: ((sentence.slots.filterMap id).flatMap coreForms)

private def increment (name : String) : List (String × Nat) → List (String × Nat)
  | [] => [(name, 1)]
  | (key, count) :: more =>
    if key == name then (key, count + 1) :: more else (key, count) :: increment name more

private def counts (names : List String) : List (String × Nat) :=
  names.foldl (fun found name => increment name found) []

/-- Counts of the rows actually visited in an accepted derivation and the written core moves.
Rows count readings, while core forms count source sentences; their totals can differ. -/
structure Stats where
  rowCounts : List (String × Nat)
  coreFormCounts : List (String × Nat)
  deriving Repr, BEq

/-- An edge in the certificate's derivation, distinct from a path in the written text. -/
inductive Edge where
  | obligation (index : Nat)
  | continuation (index : Nat)
  deriving Repr, BEq

/-- The first failing check, in the order row/premises/statements/discharges/reasons/uses/
continuations. This is logical check order, not an assertion about compiled evaluation order. -/
inductive Cause where
  | fuel | rowShape | rowPremises | statements
  | discharge (index : Nat)
  | reasons (index : Nat)
  | uses | continuations
  deriving Repr, BEq

structure Failure where
  derivationPath : List Edge
  sourcePath? : Option (List Nat)
  row : String
  /-- Search's printable row, including indices but omitting CaseTaken unfolding contexts. -/
  rowWitness : String
  coreForm? : Option String
  cause : Cause
  deriving Repr, BEq

/-- A diagnostic walk. Only blocks the row actually discharges are visited: surplus block
certificates, which the checker ignores, must not inflate accepted row counts. -/
def traceWith (sig : Signature) (aux : Auxiliaries) (complete : Bool) :
    Nat → List Edge → Option (List Location) → Replayable → Context → Term → Text →
      Skeleton → Derivation → Except Failure (List String)
  | fuel, path, locations, R, Γ, G, text, proof, .step row blocks reasons continuations => do
    let fail := fun cause =>
      Failure.mk path ((locations.bind fun ls => ls.head?).map (·.path))
        (rowName row) (reprStr row) (text.head?.map coreForm) cause
    match fuel with
    | 0 => throw (fail .fuel)
    | fuel + 1 =>
      let some (s, premises) := checkRow sig aux R Γ G text proof row
        | throw (fail .rowShape)
      if premises.isNone then throw (fail .rowPremises)
      if (all (fun p => convClaim p.1 p.2.1 p.2.2) s.statements).isNone then
        throw (fail .statements)
      let mut rows := rowNames row
      for (o, i) in s.obligations.zipIdx do
        let block := (blocks[i]?).getD none
        match o.discharge?, block with
        | some (.block body), some d =>
          let nested := (locations.bind fun ls => ls.head?).map fun loc =>
            loc.ofBlock o.slot body.length
          rows := rows ++ (← traceWith sig aux complete fuel (path ++ [.obligation i]) nested
            (R.block s) o.ctx o.statement body o.proof d)
        | _, _ =>
          if (dischargeCheck sig (fun _ _ _ _ _ _ => pass) complete (R.block s) o block).isNone then
            throw (fail (.discharge i))
      for (o, i) in s.obligations.zipIdx do
        if (reasonsCheck sig aux (group := R.inductionGroup?) o.ctx (o.argument?.getD o.ctx) o.statement o.proof
            (o.reasons.any Reason.cites) o.reasons ((reasons[i]?).getD [])).isNone then
          throw (fail (.reasons i))
      if (require (∀ u ∈ s.uses, u.1.uses aux (.fvar u.2) = true)).isNone then
        throw (fail .uses)
      if s.continuations.length != continuations.length then throw (fail .continuations)
      for ((c, d), i) in (s.continuations.zip continuations).zipIdx do
        let nested := locations.bind fun ls => c.place.locate ls text c.text
        rows := rows ++ (← traceWith sig aux complete fuel (path ++ [.continuation i]) nested
          (R.into s c) c.ctx c.goal c.text c.proof d)
      return rows

/-- The actual checker and the diagnostic walk disagreeing is a reporting defect, never a reason
to override the checker's verdict. Stats are available only when both accept. -/
structure Audit where
  checkerAccepted : Bool
  agrees : Bool
  stats? : Option Stats
  failure? : Option Failure
  deriving Repr

/-- Compare diagnostic acceptance against the proved function at exactly its derivation-depth
fuel. The caller must continue to use `checkDerivation` for acceptance and claim discharge. -/
def inspect (sig : Signature) (aux : Auxiliaries) (Γ : Context) (G : Term) (text : Text)
    (proof : Skeleton) (d : Derivation) (complete : Bool := false) : Audit :=
  let actual := (checkDerivation sig aux Γ G text proof d complete).isSome
  let traced := traceWith sig aux complete d.depth [] (some (Location.ofText text))
    {} Γ G text proof d
  match traced with
  | .ok rows =>
    { checkerAccepted := actual, agrees := actual,
      stats? := if actual then some ⟨counts rows, counts (coreForms text)⟩ else none,
      failure? := none }
  | .error failure =>
    { checkerAccepted := actual, agrees := !actual, stats? := none, failure? := some failure }

end Arta.Certify.Diagnostics
