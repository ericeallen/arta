module

/-!
# Declarative Rule Clauses

The 21 inference rules of Arta's proof language encoded as a typestate-indexed sequence of
premises. Every rule belongs to one of five judgment kinds (`Kind`), starts at stage `.start`,
advances through its named premises (`RuleStage`), and ends at `.ready` with `.assemble`.

**Design choices:**
- **Single source of truth for execution and specification.** Rather than hardcoding each rule's
  control flow in one file and describing it separately in documentation, `ruleClause` lists the
  exact premise sequence as data. `ArtaEngine/Rules/Derivation.lean` interprets each `RuleProgram`
  step to check proofs, while `engine/definition/` inspects `ruleClause` to verify correspondence
  with the published rule table.
- **Typestate-indexed stages.** Indexing `RuleProgram` by `(r : RuleId k)` and `RuleStage r`
  (a GADT / typestate pattern) lets Lean's type checker reject any clause or interpreter that
  skips, duplicates, or reorders a premise.
- **No generated `SizeOf` boilerplate.** `set_option genSizeOf false` suppresses automatic
  well-founded size instances on these large indexed inductives; nothing recurses by `SizeOf` on
  them.

**Map:**
- `Kind` and `RuleId` enumerate the five judgment classes and 21 rules.
- `RuleStage` names the intermediate states reached after each premise of each rule.
- `RuleProgram` and `ruleClause` assemble the canonical premise chain for every rule.

Lean notation: `inductive RuleId : Kind → Type` defines an indexed family (a GADT); `f <| x` is
right-associative application `f (x)` used to chain nested constructors without trailing
parentheses; `abbrev` defines a transparent type alias.
-/

public section
set_option genSizeOf false
namespace ArtaEngine.Rules

/-- The five judgment forms in the proof checker: top-level proof steps (`proof`), subgoal
obligations (`obligation`), term-level justifications (`justification`), call arguments
(`argument`), and tuple-literal components (`aComponent`). -/
inductive Kind where | proof | obligation | justification | argument | aComponent

/-- Identifier for each of the 21 published inference rules, indexed by the judgment `Kind` it
derives. -/
inductive RuleId : Kind → Type where
  | oJust : RuleId .obligation
  | jTerm : RuleId .justification
  | aTerm : RuleId .argument
  | aComponentTerm : RuleId .aComponent
  | showStep : RuleId .proof
  | letVar : RuleId .proof
  | oBlock : RuleId .obligation
  | aHole : RuleId .argument
  | aCloser : RuleId .argument
  | aComponentJust : RuleId .aComponent
  | haveStep : RuleId .proof
  | sufficesStep : RuleId .proof
  | supposeStep : RuleId .proof
  | takeStep : RuleId .proof
  | chooseStep : RuleId .proof
  | letDef : RuleId .proof
  | jApp : RuleId .justification
  | jTuple : RuleId .justification
  | jCloser : RuleId .justification
  | splitStep : RuleId .proof
  | casesStep : RuleId .proof

/-- Typestate stages within a rule's premise chain. Every rule starts at `.start`, advances
through rule-specific intermediate stages (one per premise), and finishes at `.ready`. -/
inductive RuleStage : {k : Kind} → RuleId k → Type where
  | start {k : Kind} {r : RuleId k} : RuleStage r
  | ready {k : Kind} {r : RuleId k} : RuleStage r
  | justified : RuleStage .oJust
  | claimRead : RuleStage .showStep
  | goalCompared : RuleStage .showStep
  | domainRead : RuleStage .letVar
  | domainTyped : RuleStage .letVar
  | extended : RuleStage .letVar
  | product : RuleStage .letVar
  | domainCompared : RuleStage .letVar
  | dataChecked : RuleStage .letVar
  | oBlock.proves : RuleStage .oBlock
  | aHole.dataType : RuleStage .aHole
  | aCloser.proposition : RuleStage .aCloser
  | aComponentJust.proposition : RuleStage .aComponentJust
  | haveStep.readsClaim : RuleStage .haveStep
  | haveStep.fresh : RuleStage .haveStep
  | haveStep.provesClaim : RuleStage .haveStep
  | haveStep.continues : RuleStage .haveStep
  | sufficesStep.readsClaim : RuleStage .sufficesStep
  | sufficesStep.provesReduction : RuleStage .sufficesStep
  | supposeStep.readsClaim : RuleStage .supposeStep
  | supposeStep.fresh : RuleStage .supposeStep
  | supposeStep.exposesProduct : RuleStage .supposeStep
  | supposeStep.sameDomain : RuleStage .supposeStep
  | takeStep.exposesExists : RuleStage .takeStep
  | takeStep.readsWitness : RuleStage .takeStep
  | chooseStep.readsDomain : RuleStage .chooseStep
  | chooseStep.typeDomain : RuleStage .chooseStep
  | chooseStep.freshWitness : RuleStage .chooseStep
  | chooseStep.readsProperty : RuleStage .chooseStep
  | chooseStep.freshFact : RuleStage .chooseStep
  | chooseStep.provesExistence : RuleStage .chooseStep
  | chooseStep.continues : RuleStage .chooseStep
  | letDef.readsValue : RuleStage .letDef
  | letDef.typed : RuleStage .letDef
  | letDef.freshName : RuleStage .letDef
  | letDef.freshEquation : RuleStage .letDef
  | letDef.continues : RuleStage .letDef
  | jApp.application : RuleStage .jApp
  | jApp.checksArguments : RuleStage .jApp
  | jTuple.tuple : RuleStage .jTuple
  | jTuple.termCount : RuleStage .jTuple
  | jTuple.fieldCount : RuleStage .jTuple
  | jCloser.closer : RuleStage .jCloser
  | jCloser.typed : RuleStage .jCloser
  | jCloser.usesFacts : RuleStage .jCloser
  | splitStep.split : RuleStage .splitStep
  | splitStep.fieldCount : RuleStage .splitStep
  | casesStep.casesInstance : RuleStage .casesStep
  | casesStep.sidePresent : RuleStage .casesStep
  | casesStep.provesSide : RuleStage .casesStep
  | casesStep.armCount : RuleStage .casesStep

/-- Each constructor names a premise of the published rule. Its input and
output stages specify which scoped operands are bound for its continuation. -/
inductive RuleProgram : {k : Kind} → (r : RuleId k) → RuleStage r → Type where
  | readsTerm (next : RuleProgram .jTerm .ready) : RuleProgram .jTerm .start
  | readsArgument (next : RuleProgram .aTerm .ready) : RuleProgram .aTerm .start
  | readsComponent (next : RuleProgram .aComponentTerm .ready) : RuleProgram .aComponentTerm .start
  | justifies (next : RuleProgram .oJust .justified) : RuleProgram .oJust .start
  | meetsReason (next : RuleProgram .oJust .ready) : RuleProgram .oJust .justified
  | readsClaim (next : RuleProgram .showStep .claimRead) : RuleProgram .showStep .start
  | sameGoal (next : RuleProgram .showStep .goalCompared) : RuleProgram .showStep .claimRead
  | provesClaim (next : RuleProgram .showStep .ready) : RuleProgram .showStep .goalCompared
  | readsDomain (next : RuleProgram .letVar .domainRead) : RuleProgram .letVar .start
  | typeDomain (next : RuleProgram .letVar .domainTyped) : RuleProgram .letVar .domainRead
  | fresh (next : RuleProgram .letVar .extended) : RuleProgram .letVar .domainTyped
  | exposesProduct (next : RuleProgram .letVar .product) : RuleProgram .letVar .extended
  | sameDomain (next : RuleProgram .letVar .domainCompared) : RuleProgram .letVar .product
  | dataDomain (next : RuleProgram .letVar .dataChecked) : RuleProgram .letVar .domainCompared
  | continues (next : RuleProgram .letVar .ready) : RuleProgram .letVar .dataChecked
  | oBlock.proves (next : RuleProgram .oBlock RuleStage.oBlock.proves) :
      RuleProgram .oBlock .start
  | oBlock.meetsReason (next : RuleProgram .oBlock .ready) :
      RuleProgram .oBlock RuleStage.oBlock.proves
  | aHole.dataType (next : RuleProgram .aHole RuleStage.aHole.dataType) :
      RuleProgram .aHole .start
  | aHole.typed (next : RuleProgram .aHole .ready) :
      RuleProgram .aHole RuleStage.aHole.dataType
  | aCloser.proposition (next : RuleProgram .aCloser RuleStage.aCloser.proposition) :
      RuleProgram .aCloser .start
  | aCloser.justifies (next : RuleProgram .aCloser .ready) :
      RuleProgram .aCloser RuleStage.aCloser.proposition
  | aComponentJust.proposition (next : RuleProgram .aComponentJust RuleStage.aComponentJust.proposition) :
      RuleProgram .aComponentJust .start
  | aComponentJust.justifies (next : RuleProgram .aComponentJust .ready) :
      RuleProgram .aComponentJust RuleStage.aComponentJust.proposition
  | haveStep.readsClaim (next : RuleProgram .haveStep RuleStage.haveStep.readsClaim) :
      RuleProgram .haveStep .start
  | haveStep.fresh (next : RuleProgram .haveStep RuleStage.haveStep.fresh) :
      RuleProgram .haveStep RuleStage.haveStep.readsClaim
  | haveStep.provesClaim (next : RuleProgram .haveStep RuleStage.haveStep.provesClaim) :
      RuleProgram .haveStep RuleStage.haveStep.fresh
  | haveStep.continues (next : RuleProgram .haveStep RuleStage.haveStep.continues) :
      RuleProgram .haveStep RuleStage.haveStep.provesClaim
  | haveStep.usesClaim (next : RuleProgram .haveStep .ready) :
      RuleProgram .haveStep RuleStage.haveStep.continues
  | sufficesStep.readsClaim (next : RuleProgram .sufficesStep RuleStage.sufficesStep.readsClaim) :
      RuleProgram .sufficesStep .start
  | sufficesStep.provesReduction (next : RuleProgram .sufficesStep RuleStage.sufficesStep.provesReduction) :
      RuleProgram .sufficesStep RuleStage.sufficesStep.readsClaim
  | sufficesStep.continues (next : RuleProgram .sufficesStep .ready) :
      RuleProgram .sufficesStep RuleStage.sufficesStep.provesReduction
  | supposeStep.readsClaim (next : RuleProgram .supposeStep RuleStage.supposeStep.readsClaim) :
      RuleProgram .supposeStep .start
  | supposeStep.fresh (next : RuleProgram .supposeStep RuleStage.supposeStep.fresh) :
      RuleProgram .supposeStep RuleStage.supposeStep.readsClaim
  | supposeStep.exposesProduct (next : RuleProgram .supposeStep RuleStage.supposeStep.exposesProduct) :
      RuleProgram .supposeStep RuleStage.supposeStep.fresh
  | supposeStep.sameDomain (next : RuleProgram .supposeStep RuleStage.supposeStep.sameDomain) :
      RuleProgram .supposeStep RuleStage.supposeStep.exposesProduct
  | supposeStep.continues (next : RuleProgram .supposeStep .ready) :
      RuleProgram .supposeStep RuleStage.supposeStep.sameDomain
  | takeStep.exposesExists (next : RuleProgram .takeStep RuleStage.takeStep.exposesExists) :
      RuleProgram .takeStep .start
  | takeStep.readsWitness (next : RuleProgram .takeStep RuleStage.takeStep.readsWitness) :
      RuleProgram .takeStep RuleStage.takeStep.exposesExists
  | takeStep.continues (next : RuleProgram .takeStep .ready) :
      RuleProgram .takeStep RuleStage.takeStep.readsWitness
  | chooseStep.readsDomain (next : RuleProgram .chooseStep RuleStage.chooseStep.readsDomain) :
      RuleProgram .chooseStep .start
  | chooseStep.typeDomain (next : RuleProgram .chooseStep RuleStage.chooseStep.typeDomain) :
      RuleProgram .chooseStep RuleStage.chooseStep.readsDomain
  | chooseStep.freshWitness (next : RuleProgram .chooseStep RuleStage.chooseStep.freshWitness) :
      RuleProgram .chooseStep RuleStage.chooseStep.typeDomain
  | chooseStep.readsProperty (next : RuleProgram .chooseStep RuleStage.chooseStep.readsProperty) :
      RuleProgram .chooseStep RuleStage.chooseStep.freshWitness
  | chooseStep.freshFact (next : RuleProgram .chooseStep RuleStage.chooseStep.freshFact) :
      RuleProgram .chooseStep RuleStage.chooseStep.readsProperty
  | chooseStep.provesExistence (next : RuleProgram .chooseStep RuleStage.chooseStep.provesExistence) :
      RuleProgram .chooseStep RuleStage.chooseStep.freshFact
  | chooseStep.continues (next : RuleProgram .chooseStep RuleStage.chooseStep.continues) :
      RuleProgram .chooseStep RuleStage.chooseStep.provesExistence
  | chooseStep.usesWitnessOrFact (next : RuleProgram .chooseStep .ready) :
      RuleProgram .chooseStep RuleStage.chooseStep.continues
  | letDef.readsValue (next : RuleProgram .letDef RuleStage.letDef.readsValue) :
      RuleProgram .letDef .start
  | letDef.typed (next : RuleProgram .letDef RuleStage.letDef.typed) :
      RuleProgram .letDef RuleStage.letDef.readsValue
  | letDef.freshName (next : RuleProgram .letDef RuleStage.letDef.freshName) :
      RuleProgram .letDef RuleStage.letDef.typed
  | letDef.freshEquation (next : RuleProgram .letDef RuleStage.letDef.freshEquation) :
      RuleProgram .letDef RuleStage.letDef.freshName
  | letDef.continues (next : RuleProgram .letDef RuleStage.letDef.continues) :
      RuleProgram .letDef RuleStage.letDef.freshEquation
  | letDef.typeDomain (next : RuleProgram .letDef .ready) :
      RuleProgram .letDef RuleStage.letDef.continues
  | jApp.application (next : RuleProgram .jApp RuleStage.jApp.application) :
      RuleProgram .jApp .start
  | jApp.checksArguments (next : RuleProgram .jApp RuleStage.jApp.checksArguments) :
      RuleProgram .jApp RuleStage.jApp.application
  | jApp.typed (next : RuleProgram .jApp .ready) :
      RuleProgram .jApp RuleStage.jApp.checksArguments
  | jTuple.tuple (next : RuleProgram .jTuple RuleStage.jTuple.tuple) :
      RuleProgram .jTuple .start
  | jTuple.termCount (next : RuleProgram .jTuple RuleStage.jTuple.termCount) :
      RuleProgram .jTuple RuleStage.jTuple.tuple
  | jTuple.fieldCount (next : RuleProgram .jTuple RuleStage.jTuple.fieldCount) :
      RuleProgram .jTuple RuleStage.jTuple.termCount
  | jTuple.checksFields (next : RuleProgram .jTuple .ready) :
      RuleProgram .jTuple RuleStage.jTuple.fieldCount
  | jCloser.closer (next : RuleProgram .jCloser RuleStage.jCloser.closer) :
      RuleProgram .jCloser .start
  | jCloser.typed (next : RuleProgram .jCloser RuleStage.jCloser.typed) :
      RuleProgram .jCloser RuleStage.jCloser.closer
  | jCloser.usesFacts (next : RuleProgram .jCloser RuleStage.jCloser.usesFacts) :
      RuleProgram .jCloser RuleStage.jCloser.typed
  | jCloser.usesResults (next : RuleProgram .jCloser .ready) :
      RuleProgram .jCloser RuleStage.jCloser.usesFacts
  | splitStep.split (next : RuleProgram .splitStep RuleStage.splitStep.split) :
      RuleProgram .splitStep .start
  | splitStep.fieldCount (next : RuleProgram .splitStep RuleStage.splitStep.fieldCount) :
      RuleProgram .splitStep RuleStage.splitStep.split
  | splitStep.provesParts (next : RuleProgram .splitStep .ready) :
      RuleProgram .splitStep RuleStage.splitStep.fieldCount
  | casesStep.casesInstance (next : RuleProgram .casesStep RuleStage.casesStep.casesInstance) :
      RuleProgram .casesStep .start
  | casesStep.sidePresent (next : RuleProgram .casesStep RuleStage.casesStep.sidePresent) :
      RuleProgram .casesStep RuleStage.casesStep.casesInstance
  | casesStep.provesSide (next : RuleProgram .casesStep RuleStage.casesStep.provesSide) :
      RuleProgram .casesStep RuleStage.casesStep.sidePresent
  | casesStep.armCount (next : RuleProgram .casesStep RuleStage.casesStep.armCount) :
      RuleProgram .casesStep RuleStage.casesStep.provesSide
  | casesStep.provesArms (next : RuleProgram .casesStep .ready) :
      RuleProgram .casesStep RuleStage.casesStep.armCount
  | assemble {k : Kind} {r : RuleId k} : RuleProgram r .ready

/-! ## Canonical Rule Clauses

`RuleClause r` is a complete premise program for rule `r` starting from `.start`. `ruleClause`
assigns each of the 21 rules its canonical sequence of premises ending in `.assemble`. -/

variable {k : Kind}

/-- A complete rule program beginning at `.start` and terminating at `.ready`. -/
abbrev RuleClause (r : RuleId k) := RuleProgram r .start

open RuleProgram in
/-- Maps each `RuleId` to its canonical premise sequence. Interpreted by
`ArtaEngine/Rules/Derivation.lean` and audited against the language definition by
`engine/definition/`. -/
@[expose] def ruleClause : {k : Kind} → (r : RuleId k) → RuleClause r
  | _, .jTerm => .readsTerm .assemble
  | _, .aTerm => .readsArgument .assemble
  | _, .aComponentTerm => .readsComponent .assemble
  | _, .oJust => .justifies (.meetsReason .assemble)
  | _, .showStep => .readsClaim (.sameGoal (.provesClaim .assemble))
  | _, .letVar => .readsDomain (.typeDomain (.fresh (.exposesProduct (.sameDomain (.dataDomain (.continues .assemble))))))
  | _, .oBlock =>
    oBlock.proves (oBlock.meetsReason .assemble)
  | _, .aHole =>
    aHole.dataType (aHole.typed .assemble)
  | _, .aCloser =>
    aCloser.proposition (aCloser.justifies .assemble)
  | _, .aComponentJust =>
    aComponentJust.proposition (aComponentJust.justifies .assemble)
  | _, .haveStep =>
    haveStep.readsClaim <| haveStep.fresh <| haveStep.provesClaim <|
      haveStep.continues <| haveStep.usesClaim .assemble
  | _, .sufficesStep =>
    sufficesStep.readsClaim (sufficesStep.provesReduction (sufficesStep.continues .assemble))
  | _, .supposeStep =>
    supposeStep.readsClaim <| supposeStep.fresh <| supposeStep.exposesProduct <|
      supposeStep.sameDomain <| supposeStep.continues .assemble
  | _, .takeStep =>
    takeStep.exposesExists (takeStep.readsWitness (takeStep.continues .assemble))
  | _, .chooseStep =>
    chooseStep.readsDomain <| chooseStep.typeDomain <| chooseStep.freshWitness <| chooseStep.readsProperty <|
      chooseStep.freshFact <| chooseStep.provesExistence <| chooseStep.continues <| chooseStep.usesWitnessOrFact .assemble
  | _, .letDef =>
    letDef.readsValue <| letDef.typed <| letDef.freshName <|
      letDef.freshEquation <| letDef.continues <| letDef.typeDomain .assemble
  | _, .jApp =>
    jApp.application (jApp.checksArguments (jApp.typed .assemble))
  | _, .jTuple =>
    jTuple.tuple <| jTuple.termCount <|
      jTuple.fieldCount <| jTuple.checksFields .assemble
  | _, .jCloser =>
    jCloser.closer <| jCloser.typed <|
      jCloser.usesFacts <| jCloser.usesResults .assemble
  | _, .splitStep =>
    splitStep.split (splitStep.fieldCount (splitStep.provesParts .assemble))
  | _, .casesStep =>
    casesStep.casesInstance <| casesStep.sidePresent <| casesStep.provesSide <|
      casesStep.armCount <| casesStep.provesArms .assemble

end ArtaEngine.Rules
