import Lean
import ArtaReader
import ArtaSemantics.Checker
import ArtaReader.Certify.Extract
import ArtaReader.Certify.Slots
import ArtaReader.Certify.Search
import ArtaReader.Certify.Fill
import ArtaReader.Certify.Admissions
import ArtaReader.Certify.Declarations
import ArtaReader.Certify.Inputs
import ArtaReader.Certify.Formulas
import ArtaReader.Certify.Diagnostics
import ArtaReader.Certify.Progress

/-!
# `arta-lean dev certify`: one certificate per theorem, checked

For each proof, this command assembles the certificate in the scope of the proof.
It runs the compiled checker and reports the last stage the certificate reached.

1. `core`: the translator reads every sentence;
2. `extract`: the skeleton denotes the erased term;
3. `walk`: the validator walks the proof, recording its snapshots (the validator's own
   correspondence mismatches are reported beside, and are certify's verdict only where a later
   step of the proof or a limit leaves it without an answer);
   `policy` separately enforces the native construction-source and foundation checks;
4. `slots`: every formula of the core text is filled from the walk (`ArtaReader.Certify.Slots`);
5. `derivation`: the bounded guided search finds a derivation (`ArtaReader.Certify.Search`); a
   search that finds none within its bounds stops here, apart from a refusal by the checker;
6. `checker`: `checkDerivation … (complete := true)` accepts the certificate, the text's
   justifications the skeleton's leaves by position;
7. `readings`: the required source readings and contexts agree;
8. `formulas`: the source formulas elaborate to the core terms in those contexts; those of a split on
   a disjunction must also have the proof's universe levels, which is reported after the claims;
9. `claims`: each emitted claim independently discharged in its reconstructed context.

Token tiling is also checked, as stage `tokens`. `checked` means the implemented
stages passed; the full corpus differential and release integration remain separate gates.
`relative` means that they passed for a proof that rests on open results, whose statements they
took as given (`ArtaReader.Certify.Admissions`): its text is read as any other, and it is not certified.
Diagnostic row/core-move counts and checker failures are cross-checked against the proved
function. The certificate is hash-consed in one pass (`ShareCommon`) before checking, so its
fast paths walk graphs.
-/

namespace Arta.Certify.Certificates

open Lean Meta Elab Term
open ArtaSemantics hiding Term
open ArtaSemantics.Checker

abbrev progress := Progress.report

/-- Render operational diagnostics while the exception still carries its message context; no
failed certification work is retried. The formatting has Lean's default budget for a declaration,
counted from its start, in place of the declaration's, which the failure it reports may have spent;
one that runs out gives a fixed message. -/
def operationalMessage (error : Exception) : TermElabM String :=
  withTheReader Core.Context ({ · with maxHeartbeats := 200000 * 1000 }) <| withCurrHeartbeats do
    tryCatchRuntimeEx
      (do return ← (← addMessageContext error.toMessageData).toString)
      (fun _ => pure "the operational exception's detailed diagnostic could not be rendered")

/-- How far a theorem's certificate got. -/
inductive Stage where
  /-- The noted facts of the theorem's statement (`Preamble.notedSentence`): each justification
  read again, independently of the heading's elaborator, as a proof of its fact in the context of
  the statement's earlier parameters that uses what it cites and only what the book permits, the
  statement so read the theorem's type (`StatementCheck`). -/
  | statement
  | tokens | core | extract | walk | policy | slots | derivation | checker | readings | formulas | claims
  /-- Certification could not run or complete for this proof; no stage-specific verdict was
  observed. -/
  | operational
  /-- Every stage passes, with the statements of open results taken as given. It is a refusal, since
  those results have no proof. -/
  | relative
  /-- Every stage built so far passes, including the emitted claims' discharge. -/
  | checked
  deriving BEq, Repr, Inhabited

def Stage.name : Stage → String
  | .statement => "statement"
  | .tokens => "tokens" | .core => "core" | .extract => "extract" | .walk => "walk" | .policy => "policy"
  | .slots => "slots"
  | .derivation => "derivation" | .checker => "checker" | .claims => "claims"
  | .readings => "readings" | .formulas => "formulas"
  | .operational => "operational"
  | .relative => "relative"
  | .checked => "checked"

/-- Whether no stage finds a fault in the text. -/
def Stage.passed : Stage → Bool
  | .checked | .relative => true
  | .statement | .tokens | .core | .extract | .walk | .policy | .slots | .derivation | .checker
  | .readings | .formulas | .claims | .operational => false

/-- One theorem's verdict: the stage it failed at, or `checked`, and what it says. -/
structure Verdict where
  name : Name
  stage : Stage
  why : String := ""
  /-- Why there is no verdict, if there is none: `why` then says where the certification stopped. -/
  unanswered : Option Unanswered := none
  /-- The text was not read, because of an admission that `why` names. -/
  admission : Bool := false
  /-- The open results behind the proof, itself included if it is one. The check takes the statements of the
  others as given. None where nobody knows them: the search for them stopped, or the proof was not read. -/
  openResults : Option (Array Admissions.OpenResult)
  /-- The validator's mismatches on the same proof. -/
  mismatches : Nat := 0
  /-- The validator actually ran; zero is not an acceptance measurement before the walk. -/
  validatorKnown : Bool := false
  /-- Steps of the derivation, if found, and the trusted claims the checker returned, by kind. -/
  stepCount : Nat := 0
  claims : List (String × Nat) := []
  /-- Wall-clock milliseconds spent discharging emitted trusted claims. -/
  claimMillis : Nat := 0
  /-- Exact independently refused claims, for producer refinement only. -/
  failedClaims : List TrustedClaim := []
  /-- Discharge actually ran, even if its measured duration rounded to zero milliseconds. -/
  claimMeasured : Bool := false
  /-- The rows the search tried. -/
  tried : Nat := 0
  /-- What the search noted at each step, if asked to explain (`Search.Bounds.explain`). -/
  notes : Array String := #[]
  /-- Observed only after an accepted derivation and agreement of the diagnostic walk. -/
  rowCounts? : Option (List (String × Nat)) := none
  coreFormCounts? : Option (List (String × Nat)) := none
  /-- A checker's actual refusal, localized by the independently cross-checked diagnostic. -/
  failure? : Option Diagnostics.Failure := none
  /-- The noted facts of the statement whose justifications stage `statement` checked. -/
  noted : Nat := 0
  /-- Identification conventions found in the actual kernel proof, including book helpers. -/
  identifications : Array Name := #[]

/-- `verdict` on a proof for which the search `found` no derivation, where `why` says so and `sought`
is what it looked for. A search that a bound stopped has seen no defect: there is then no verdict, and
the message names the bound and says what the proof's author can do. -/
def Verdict.withoutDerivation (verdict : Verdict) (bounds : Search.Bounds) (found : Search.Found)
    (sought why : String) : Verdict :=
  let verdict := { verdict with tried := found.tried, notes := verdict.notes ++ found.notes }
  match found.stopped? with
  | none => { verdict with why }
  | some stop => { verdict with
      unanswered := some (.limit .certificateSearch)
      why := s!"the search for {sought} stopped at {stop.describe bounds}. State a fact that many \
        sentences rest on once, with `Note`, name each variable that a reason leaves without a name, \
        or split the proof into lemmas" }

/-- Whether the proof is refused for no more than what is open in it or behind it. The check of axioms
refuses it for that, so the CLI need not repeat it. -/
def Verdict.onlyOpen (v : Verdict) : Bool :=
  v.admission || v.stage == .relative && v.validatorKnown && v.mismatches == 0

/-- The kind of a trusted claim, as a report names it. -/
abbrev claimKind := Inputs.kind

/-- The number of steps of a derivation. -/
partial def derivationSize : ArtaSemantics.Derivation → Nat
  | .step _ blocks _ continuations =>
    1 + (blocks.filterMap id).foldl (· + derivationSize ·) 0 +
      continuations.foldl (· + derivationSize ·) 0

/- The core finds the hypothesis that a statement's `Let x ∈ S` gives, as `the definition of x`
cites it, by the name that the reader gives it, which no source can write. -/
#guard (Arta.Preamble.hypothesisName (mkIdent `x)).getId == ArtaSemantics.hypothesisName `x

/-- The context a proof begins in, and its goal: the statement's binders, numbered from 0, each
a fact if a proposition, else bound, latest first; and the conclusion after them. -/
def statementContext (type : Expr) (count : Nat) :
    MetaM (Except String (ArtaSemantics.Context × ArtaSemantics.Term)) := do
  forallBoundedTelescope type (some count) fun xs goal => do
    let mut Γ : ArtaSemantics.Context := []
    for h : i in [:xs.size] do
      let x := xs[i]
      let numbering := Numbering.of (xs[:i].toArray.map (·.fvarId!))
      let t ← instantiateMVars (← inferType x)
      match eraseShared numbering t with
      | .error why => return .error why
      | .ok type =>
        let kind := if ← isProp t then EntryKind.fact else .bound
        let entry : Entry := { name := ← x.fvarId!.getUserName, id := i, type, kind }
        Γ := entry :: Γ
    match eraseShared (Numbering.of (xs.map (·.fvarId!))) (← instantiateMVars goal) with
    | .error why => return .error why
    | .ok G => return .ok (Γ, G)

/-- The auxiliary lemmas the skeleton's leaves reach, closed transitively: each internal constant
with its value erased (`usedConstants`' auxiliary lemmas, which `uses` looks inside). -/
partial def auxiliaries (leaves : List ArtaSemantics.Term) : MetaM Auxiliaries := do
  let rec visit (pending : List Name) (seen : NameSet) (found : Auxiliaries) :
      MetaM Auxiliaries := do
    match pending with
    | [] => return found
    | c :: rest =>
      if seen.contains c || !c.isInternalDetail then return ← visit rest seen found
      let seen := seen.insert c
      let some info ← Declarations.declaration? c | return ← visit rest seen found
      let some value := info.value? (allowOpaque := true) | return ← visit rest seen found
      match eraseShared {} value with
      | .ok t => visit (value.getUsedConstants.toList ++ rest) seen (found ++ [(c, t)])
      | .error _ => visit rest seen found
  let consts := leaves.flatMap fun t => t.refsDistinct.filterMap fun
    | .const c => some c
    | .fvar _ => none
  visit consts {} []

/-- The leaves of a skeleton. -/
partial def leavesOf (s : Skeleton) : List ArtaSemantics.Term :=
  match s with
  | .leaf t => [t]
  | s => s.subproofs.flatMap leavesOf ++ match s with
    | .split _ _ _ _ branches | .disjunction _ _ branches =>
      branches.flatMap fun | .mk _ _ _ body => leavesOf body
    | _ => []

/-- The signature: each constant the proof's text names by identifier or book number, with its
library equations' names (`libraryDefinitionNames`), sorted by name. Removing a written name
therefore preserves the order of the remaining names. -/
def signatureOf (block : Syntax) : CoreM Signature := do
  let env ← getEnv
  let mut names : Std.HashSet Name := {}
  for id in block.topDown do
    if let some number := id.isLit? scientificLitKind then
      -- A decimal in a formula is a literal too, so a number may stand for several results here.
      for name in Arta.Numbering.numbered env number do
        if env.contains name then names := names.insert name
    unless id.isIdent do continue
    for (c, _) in (← resolveGlobalName id.getId) do
      if env.contains c then names := names.insert c
      for d in libraryDefinitionNames c do
        if env.contains d then names := names.insert d
    for d in libraryDefinitionNames id.getId do
      if env.contains d then names := names.insert d
  return names.toList.mergeSort Name.lt

/-- `s` with each leaf the search read under a claim's binders (`Search.underLeaf?`) read so: a
note, closing or reasoned claim whose actual leaf and claim match the reading. -/
partial def readUnder (readings : Array Search.UnderReading) (s : Skeleton) : Skeleton :=
  if readings.isEmpty then s else
  let s := match s with
    | .note claim _ (.leaf t) _ | .closes claim _ (.leaf t) =>
      match readings.find? fun (r : Search.UnderReading) => r.claim == claim && r.leaf == t with
      | some r => r.apply s
      | none => s
    | s => s
  s.mapParts (readUnder readings)

/-- The finite data whose correspondence the checker decides. The source and kernel anchors
are kept outside this value so mutations cannot change what it is checked against. -/
structure Candidate where
  context : ArtaSemantics.Context
  goal : ArtaSemantics.Term
  text : ArtaSemantics.Text
  skeleton : Skeleton
  derivation : ArtaSemantics.Derivation

/-- An assembled candidate together with the source scopes and independent statement/proof
anchors needed by the reader's check. Keeping assembly separate also exposes the real emitted
data to certificate mutation tests and companion theorem generation. -/
structure Assembly where
  block : Syntax
  slots : Slots.ProofSlots
  signature : Signature
  auxiliaries : Auxiliaries
  initialContext : ArtaSemantics.Context
  initialGoal : ArtaSemantics.Term
  kernelTerm : ArtaSemantics.Term
  arity : Nat
  frame : ProofFrame
  /-- Actual kernel source nodes and their scopes, retained for independent branch metadata replay. -/
  sourceReads : Array Read
  /-- Fixed pre-search data: exclusions refer to these exact contextual terms. -/
  searchText : ArtaSemantics.Text
  searchSkeleton : Skeleton
  candidate : Candidate
  base : Verdict

/-- A proof with what the walk of its text found and recorded, and the verdict on it as it stands after the walk. -/
structure WalkedProof where
  block : Syntax
  type : Expr
  value : Expr
  found : Validate.Found
  record : Validate.WalkRecord
  measured : Verdict

/-- Walk the text of a theorem in its command scope, unless the proof cannot be read for what is open in it or behind
it (`admissions`). -/
def walkProof (name : Name) (statement : Validate.StatementSource) (block : Syntax) (type value : Expr)
    (sections : Array (Name × Name)) (admissions : Admissions.Admissions) :
    TermElabM (Except Verdict WalkedProof) := do
  let openResults := admissions.all name
  let unread (why : String) : Verdict :=
    { name, stage := .walk, admission := true, openResults := some openResults, why }
  if admissions.own then return .error <| unread <| if Admissions.onlyRecovered type value
    then "Lean reports an error in the proof" else "the proof has a `sorry` of its own"
  unless openResults.isEmpty do
    let computing ← Admissions.computedWith type value
    unless computing.isEmpty do
      return .error (unread s!"the check unfolds {Admissions.describe computing}, which \
        {if computing.size == 1 then "computes" else "compute"} with a `sorry`")
  progress name "walk and slots"
  let (found, record) ← Slots.walk statement block type value sections
  let mismatches := found.mismatches.size
  -- A walk that stopped has an answer only where it had found a mismatch.
  let validatorKnown := found.stop?.isNone || mismatches > 0
  return .ok { block, type, value, found, record
               measured := { name, stage := .walk, openResults := some openResults, mismatches, validatorKnown } }

/-- What `check` says of the proof. A mismatch that the walk found is a defect of the text, whatever comes after it. So
where `check` has no answer, the mismatches decide. -/
def WalkedProof.decided (proof : WalkedProof) (check : TermElabM Verdict) : TermElabM Verdict := do
  let mismatches := proof.found.mismatches
  if mismatches.isEmpty then return ← check
  let verdict? ← tryCatchRuntimeEx (some <$> check) fun _ => return none
  if let some verdict := verdict? then if verdict.unanswered.isNone then return verdict
  return { proof.measured with why := "; ".intercalate (← mismatches.mapM (·.message.toString)).toList }

/-- Assemble an untrusted candidate from a proof whose text is walked. -/
def assembleWalked (proof : WalkedProof) (bounds : Search.Bounds := {}) : TermElabM (Except Verdict Assembly) := do
  let { block, type, value, found, record, measured } := proof
  let { name, openResults, .. } := measured
  -- Ordinary exceptions retain their stage. Resource limits reach the reporting boundary.
  let slots : String ⊕ Slots.ProofSlots ←
    tryCatchRuntimeEx (.inr <$> Slots.proofSlots name block found record) fun e => do
      Unanswered.rethrow e
      return .inl (← e.toMessageData.toString)
  let slots ← match slots with
    | .inl why => return .error { measured with why := s!"an exception: {why}" }
    | .inr slots => pure slots
  unless slots.policyFailures.isEmpty do
    return .error { measured with
      stage := .policy, why := String.intercalate "\n" slots.policyFailures.toList }
  -- Walking and filling have their own limits. Their consumed heartbeats cannot reduce
  -- the independent extraction/search phase's unchanged allowance.
  withCurrHeartbeats do
    progress name "source round trip"
    match ← RoundTrip.checkSource block with
    | .error (.tokens why) => return .error { measured with stage := .tokens, why }
    | .error (.core why) => return .error { measured with stage := .core, why }
    | .ok () => pure ()
    progress name "extraction and embedding"
    -- The extraction, checked.
    let (levels, node, sourceReads, body) ← try extract type value
      catch e =>
        Unanswered.rethrow e
        return .error { measured with stage := .extract, why := ← e.toMessageData.toString }
    progress name "extracted; metadata check"
    let skeleton := node.skeleton
    try Metadata.check skeleton
    catch e =>
      Unanswered.rethrow e
      return .error { measured with stage := .extract, why := ← e.toMessageData.toString }
    progress name "kernel erasure"
    let term ← match eraseShared (Numbering.of levels) body with
      | .error why => return .error { measured with stage := .extract, why }
      | .ok term => pure term
    -- Preserve structural sharing before any embedding walk, rather than only its final equality.
    progress name "share embedding inputs"
    let (skeleton, frame, term) := _root_.ShareCommon.shareCommon' (skeleton, node.frame, term)
    let denotes (s : Skeleton) : Bool := (s.toTermAt levels.size frame).any (sameTerm · term)
    progress name "skeleton denotation"
    unless denotes skeleton do
      return .error { measured with stage := .extract, why := "the skeleton does not denote the term" }
    progress name "embedded; statement context"
    let some text := slots.text?
      | return .error { measured with stage := .core, why := slots.refused?.getD "" }
    let unfilled? := slots.formulas.find? fun o => match o.fill with
      | .unfilled _ => true
      | _ => false
    if let some o := unfilled? then
      let why := match o.fill with
        | .unfilled why => why
        | _ => ""
      let text ← RoundTrip.quoted o.slot.stx
      return .error { measured with stage := .slots, why := s!"{text}: {why.replace "\n" " "}" }
    -- The context, the goal, the signature, and the auxiliary lemmas.
    let (Γ, G) ← match ← statementContext type levels.size with
      | .ok r => pure r
      | .error why => return .error { measured with stage := .extract, why }
    progress name "signature and auxiliary declarations"
    let sig ← signatureOf block
    -- Only explicit definition citations can use equation-family metadata. Requesting it for
    -- every formula identifier needlessly forces Lean's lazy equation-proof generation.
    -- Keep the defining names that DefinitionCited may select before the cited name itself.
    let definitions := slots.definitionCitations.flatMap fun name =>
      (name :: libraryDefinitionNames name).filter (sig.contains ·)
    -- A definition cited by name or number, `By 1.28`, may be used through the equations ArtaReader
    -- generated for it, which are recorded, not generated lazily as Lean's are.
    let env ← getEnv
    let definitions := definitions ++
      sig.filter fun name => !(Arta.Numbering.generatedEquations env name).isEmpty
    let aux ← Declarations.withDefinitionEquations (← auxiliaries (leavesOf skeleton)) definitions
    let aux ← Declarations.withCitationSchemas aux term
    -- The derivation.
    let (Γ, G, text, skeleton) := ShareCommon.shareCommon (Γ, G, text, skeleton)
    let searchText := text
    let searchSkeleton := skeleton
    progress name "derivation search"
    let operationTypes ← Inputs.operationSelectionTypes slots
    let casePreferences ← Inputs.casePreferences slots
    let reasonProjections ← Inputs.reasonProjections slots
    let found := Search.search sig aux Γ G text skeleton bounds slots.unfoldings.toList
      operationTypes casePreferences reasonProjections slots.beforeCaseUnfoldings.toList
      slots.localTypeUnfoldings.toList
    let deepest := match found.missed? with
      | some (depth, m) => s!"; at depth {depth}, {m.describe}"
      | none => ""
    let missedVerdict := Verdict.withoutDerivation { measured with stage := .derivation } bounds found
      "its certificate" s!"no derivation within the bounds{deepest}"
    let some derivation := found.derivation? | return .error missedVerdict
    progress name "candidate assembly"
    -- The leaves the search read under a claim's binders, read so in the skeleton, which must
    -- still denote the term.
    let skeleton := readUnder found.readings skeleton
    unless found.readings.isEmpty || denotes skeleton do
      return .error { missedVerdict with
        why := "the skeleton, its leaves read under claims' binders, does not denote the term" }
    -- The justifications by position: each placeholder, the leaf at its obligation.
    let text := Fill.text (fun j => (Search.placeholder? j).bind (found.leaves[·]?) |>.getD j) text
    -- The whole certificate hash-consed in one pass, so that the checker's fast paths walk graphs.
    let (Γ, G, text, skeleton, derivation) := ShareCommon.shareCommon (Γ, G, text, skeleton, derivation)
    let size := derivationSize derivation
    let passed : Verdict := if openResults.any (·.isEmpty) then { missedVerdict with stage := .checked, why := "" }
      else { missedVerdict with
        stage := .relative
        why := s!"text checked relative to open results: {(openResults.map Admissions.describe).getD "not known"}" }
    let base := { passed with stepCount := size }
    return .ok {
      block
      slots
      signature := sig
      auxiliaries := aux
      initialContext := Γ
      initialGoal := G
      kernelTerm := term
      arity := levels.size
      frame
      sourceReads
      searchText
      searchSkeleton
      candidate := { context := Γ, goal := G, text, skeleton, derivation }
      base }

/-- Assemble an untrusted candidate from a theorem in its command scope. -/
def assemble (name : Name) (statement : Validate.StatementSource) (block : Syntax) (type value : Expr)
    (sections : Array (Name × Name)) (bounds : Search.Bounds := {}) :
    TermElabM (Except Verdict Assembly) := do
  match ← walkProof name statement block type value sections (← Admissions.ofProof name type value) with
  | .error verdict => return .error verdict
  | .ok proof => assembleWalked proof bounds

/-- Authenticate each candidate's metadata against the actual kernel input. Each independent
check gets the configured finite allowance, regardless of work spent re-embedding the proof. -/
def checkCandidateMetadata (assembled : Assembly) (candidate : Candidate) :
    TermElabM (Except Verdict Unit) := do
  let skeleton := candidate.skeleton
  let base := assembled.base
  let aux := assembled.auxiliaries
  -- Recomputing a large pure embedding must not consume the independent metadata checks'
  -- finite allowances. Each check still refuses on its own resource failure.
  progress base.name "candidate eliminator metadata"
  try withCurrHeartbeats <| Metadata.check skeleton
  catch e =>
    Unanswered.rethrow e
    return .error { base with stage := .extract, why := ← e.toMessageData.toString }
  progress base.name "candidate branch values"
  try withCurrHeartbeats <| Metadata.checkCaseValues assembled.sourceReads skeleton
  catch e =>
    Unanswered.rethrow e
    return .error { base with stage := .extract, why := ← e.toMessageData.toString }
  progress base.name "candidate restated binders"
  try withCurrHeartbeats <| Metadata.checkRestatedBindings assembled.sourceReads skeleton
  catch e =>
    Unanswered.rethrow e
    return .error { base with stage := .extract, why := ← e.toMessageData.toString }
  progress base.name "candidate environment declarations"
  match ← withCurrHeartbeats <| Declarations.check aux assembled.kernelTerm with
  | .error why => return .error { base with stage := .readings, why }
  | .ok () => pure ()
  return .ok ()

/-- Verify a candidate against its source's independently read statement and erased kernel
proof, then its derivation, source formulas and discharged claims. -/
def verify (assembled : Assembly) (candidate : Candidate) : TermElabM Verdict := withCurrHeartbeats do
  let { context := Γ, goal := G, text, skeleton, derivation } := candidate
  let sig := assembled.signature
  let aux := assembled.auxiliaries
  let slots := assembled.slots
  let block := assembled.block
  let base := assembled.base
  progress base.name "candidate embedding and declaration checks"
  unless Γ == assembled.initialContext && Slots.sameUpToBinderNames G assembled.initialGoal do
    return { base with stage := .readings, why := "the certificate's initial context or goal differs from the statement" }
  unless (skeleton.toTermAt assembled.arity assembled.frame).any (sameTerm · assembled.kernelTerm) do
    return { base with stage := .extract, why := "the candidate skeleton does not denote the kernel proof" }
  match ← checkCandidateMetadata assembled candidate with
  | .error verdict => return verdict
  | .ok () => pure ()
  progress base.name "proved checker and diagnostics"
  let checked := checkDerivation sig aux Γ G text skeleton derivation (complete := true)
  let diagnostic := Diagnostics.inspect sig aux Γ G text skeleton derivation (complete := true)
  unless diagnostic.agrees && diagnostic.checkerAccepted == checked.isSome do
    return { base with
      stage := .checker
      why := "internal reporting defect: diagnostics disagree with the proved checker" }
  let base := { base with
    rowCounts? := diagnostic.stats?.map Diagnostics.Stats.rowCounts
    coreFormCounts? := diagnostic.stats?.map Diagnostics.Stats.coreFormCounts
    failure? := diagnostic.failure? }
  match checked with
  | none =>
    let detail := diagnostic.failure?.map fun f => s!" ({f.row}: {repr f.cause})"
    return { base with
      stage := .checker
      why := "the checker refuses the derivation found" ++ detail.getD "" }
  | some claims =>
    let kinds := (claims.map claimKind).eraseDups
    let counts := kinds.map fun k => (k, (claims.filter (claimKind · == k)).length)
    let base := { base with claims := counts }
    progress base.name "source contexts and formulas"
    let source : Except String (Discharge.Inputs × Except Formulas.Failure (Option String)) ←
      tryCatchRuntimeEx
        (withCurrHeartbeats do
          let readings := readingsOf sig aux Γ G text skeleton derivation
          let inputs ← Inputs.ofSlots slots (readings.map (·.ctx))
          let result ← Formulas.check block slots text readings inputs assembled.sourceReads
            diagnostic.replays diagnostic.handedOn
          return .ok (inputs, result))
        (fun error => do
          Unanswered.rethrow error
          return .error (← operationalMessage error))
    match source with
    | .error why =>
      return { base with
        stage := .formulas
        unanswered := some .fault
        why := "source formula check could not complete: " ++ why }
    | .ok (inputs, source) =>
        let mismatch? ← match source with
          | .error (.readings why) => return { base with stage := .readings, why }
          | .error (.formulas why) => return { base with stage := .formulas, why }
          | .ok mismatch? => pure mismatch?
        progress base.name s!"discharge {claims.length} claims"
        let started ← IO.monoMsNow
        let discharged ← tryCatchRuntimeEx
          (Except.ok <$> Inputs.dischargeClaimsDetailed inputs claims base.name)
          fun e => do
            Unanswered.rethrow e
            return .error (← operationalMessage e)
        let elapsed := (← IO.monoMsNow) - started
        if let some scopes := inputs.scopes then
          let { contexts, entries, built, termsAsked, termsBuilt, .. } ← scopes.get
          progress base.name s!"scopes: {contexts} contexts of {entries} entries, {built} built; \
            terms: {termsAsked} asked, {termsBuilt} built"
        let base := { base with claims := counts, claimMillis := elapsed, claimMeasured := true }
        match discharged with
        | .ok (.ok ()) =>
          -- What the claims accept without universe levels must hold with them.
          if let some why := mismatch? then return { base with stage := .formulas, why }
          return base
        | .ok (.error failure) =>
          return { base with
            stage := .claims
            why := failure.message
            failedClaims := failure.claim :: failure.later }
        | .error why => return { base with
            stage := .claims, unanswered := some .fault
            why := s!"claim discharge could not complete: {why}" }


/-- Refine the producer's candidate using only exact independently refused claims. Return the
last finite candidate with its verdict so theorem emission can quote the actual checked data. -/
def verifyRefined (initial : Assembly) (bounds : Search.Bounds := {}) :
    TermElabM (Verdict × Candidate) := do
  let mut assembled := initial
  let mut bounds := bounds
  let mut claimMillis := 0
  let mut claimMeasured := false
  -- Every refusal excludes one exact contextual claim, and a pass reports every one that it sees. Each
  -- pass leaves out at least one more claim than the last. The finite row allowance also bounds
  -- refinement attempts; elapsed time and operational errors never select another candidate.
  for _ in [:bounds.rows + 1] do
    let verdict ← verify assembled assembled.candidate
    claimMillis := claimMillis + verdict.claimMillis
    claimMeasured := claimMeasured || verdict.claimMeasured
    let verdict := { verdict with claimMillis, claimMeasured }
    if verdict.failedClaims.isEmpty then return (verdict, assembled.candidate)
    let refused := verdict.failedClaims.filter (!bounds.excludedClaims.contains ·)
    if refused.isEmpty then
      return ({ verdict with why := verdict.why ++ "; search repeated an excluded claim" },
        assembled.candidate)
    progress verdict.name "refined derivation search"
    let operationTypes ← Inputs.operationSelectionTypes assembled.slots
    let casePreferences ← Inputs.casePreferences assembled.slots
    let reasonProjections ← Inputs.reasonProjections assembled.slots
    let searchWithout (claims : List TrustedClaim) (rowsUsed : Nat) : Search.Bounds × Search.Found :=
      let bounds := { bounds with excludedClaims := claims ++ bounds.excludedClaims, rowsUsed }
      (bounds, Search.search assembled.signature assembled.auxiliaries
        assembled.initialContext assembled.initialGoal assembled.searchText assembled.searchSkeleton
        bounds assembled.slots.unfoldings.toList operationTypes casePreferences reasonProjections
        assembled.slots.beforeCaseUnfoldings.toList assembled.slots.localTypeUnfoldings.toList)
    let withoutAll := searchWithout refused verdict.tried
    -- Where nothing is found without all of them, one belongs to a wrong sentence, and the first may
    -- belong to a right one that can be read otherwise. Only the first is left out then, so that the
    -- claim that the last pass refuses, and the report names, is the wrong sentence's.
    let (narrowed, found) :=
      if withoutAll.2.derivation?.isSome || refused.length == 1 then withoutAll
      else searchWithout (refused.take 1) withoutAll.2.tried
    bounds := narrowed
    let some derivation := found.derivation?
      | return (verdict.withoutDerivation bounds found
          s!"another certificate, after the first was refused ({verdict.why}),"
          (verdict.why ++ "; no alternative derivation within the remaining bounds"),
          assembled.candidate)
    let skeleton := readUnder found.readings assembled.searchSkeleton
    let text := Fill.text
      (fun j => (Search.placeholder? j).bind (found.leaves[·]?) |>.getD j) assembled.searchText
    let (text, skeleton, derivation) := ShareCommon.shareCommon (text, skeleton, derivation)
    assembled := {
      assembled with
      candidate := {
        context := assembled.initialContext
        goal := assembled.initialGoal
        text
        skeleton
        derivation }
      base := {
        assembled.base with
        tried := found.tried
        notes := verdict.notes ++ found.notes
        stepCount := derivationSize derivation } }
  return ({
    assembled.base with
    stage := .derivation
    unanswered := some (.limit .certificateSearch)
    claimMillis
    claimMeasured
    why := "candidate refinement exhausted the finite row allowance" }, assembled.candidate)

/-- How many noted facts the statement `body` writes (`Preamble.notedSentence`). -/
def notedFactsOf (body : Syntax) : Nat :=
  (body[0].getArgs.filter (·.isOfKind ``Arta.Preamble.notedSentence)).size

/-- The verdict on one theorem, in its command's scope. `admissions` is what is open in its proof or behind it. -/
def certify (name : Name) (statement : Validate.StatementSource) (block : Syntax) (type value : Expr)
    (sections : Array (Name × Name)) (admissions : Admissions.Admissions) (bounds : Search.Bounds := {}) :
    TermElabM Verdict := do
  Validate.enableUsedRealizations value
  let identifications := Identification.usedConventions (← getEnv) value
  let verdict ← match ← walkProof name statement block type value sections admissions with
    | .error verdict => pure verdict
    | .ok proof => proof.decided do
      match ← assembleWalked proof bounds with
      | .error verdict => return verdict
      | .ok assembled => return (← verifyRefined assembled bounds).1
  progress name s!"finished at {verdict.stage.name}"
  return { verdict with identifications }

/-- Whether `selector` names the theorem `name`: in full, or by its last components. -/
def selects (selector : String) (name : Name) : Bool :=
  name.toString == selector || name.toString.endsWith ("." ++ selector)

open Command in
/-- The verdicts on the theorems `cmd` declares with a ArtaReader proof, in their scope, as
`Validate.validateCommand` finds them. -/
partial def certifyCommand (cmd : Syntax) (bounds : Search.Bounds := {})
    (explain? : Option String := none) : CommandElabM (Array Verdict) := do
  if cmd.getKind == ``Lean.Parser.Command.in then
    elabCommand (← `(command| section))
    try
      elabCommand cmd[0]
      return ← certifyCommand cmd[2] bounds explain?
    finally
      elabCommand (← `(command| end))
  let blocks := Validate.theoremBlocksIn (← getEnv) cmd
  unless blocks.isEmpty do
    return ← blocks.foldlM (init := #[]) fun verdicts (id, block) => do
      let env ← getEnv
      return verdicts ++
        (← certifyTheorem id block (Validate.statementOf? env cmd id) (Validate.statementSource env cmd id))
  cmd.getArgs.foldlM (init := #[]) fun acc arg =>
    return acc ++ (← certifyCommand arg bounds explain?)
where
  /-- The verdict on the theorem named `id` whose proof is `block`, if it has a ArtaReader proof, its
  statement `statement?` if it is written in ArtaReader, and `source` what writes it. -/
  certifyTheorem (id block : Syntax) (statement? : Option Syntax) (source : Validate.StatementSource) :
      CommandElabM (Array Verdict) := do
    let some name ← Validate.declarationName? id | return #[]
    let some (.thmInfo info) := (← getEnv).find? name | return #[]
    let fromRules := Validate.builtFromRules (.thmInfo info)
    -- Ordinary private helpers share the reader's exemption. A public block must
    -- fail closed even if a future sentence can elaborate without a rule marker.
    if !fromRules && isPrivateName name && (← liftCoreM (Transcription.transcribed? name)).isNone then return #[]
    let stopped (openResults : Option (Array Admissions.OpenResult)) (error : Exception) : TermElabM Verdict := do
      return {
        name
        stage := .operational
        openResults
        unanswered := some (.ofException error)
        why := "certification could not complete: " ++ (← operationalMessage error) }
    -- What is open is looked up before all else, so that every verdict names it, wherever the rest stops.
    let found : Except Verdict Admissions.Admissions ← Command.liftTermElabM <|
      tryCatchRuntimeEx (.ok <$> Admissions.ofProof name info.type info.value) (.error <$> stopped none ·)
    let admissions ← match found with
      | .ok admissions => pure admissions
      | .error verdict => return #[verdict]
    let openResults := some (admissions.all name)
    unless fromRules do
      return #[{
        name
        stage := .operational
        admission := admissions.own
        openResults
        why := "certification cannot validate this proof block: its term is not built from \
          ArtaReader's rules" }]
    let explain := explain?.any (selects · name)
    let scope ← getScope
    let verdict ← runTermElabM fun xs =>
      tryCatchRuntimeEx
        (do
          let sections ← (scope.varUIds.zip xs).mapM fun (uid, x) =>
            return (uid, (← x.fvarId!.getUserName).eraseMacroScopes)
          -- Stage `statement`: a noted fact's justification is part of the statement, which the
          -- proof's certificate takes as given (`statementContext`), so it is checked here. The
          -- check is the validator's own (`Validate.validateCommand` runs it on every statement
          -- written in ArtaReader), so its mismatches are the validator's: a refusal here is the
          -- validator's refusal too, at least these mismatches.
          let noted := (statement?.map notedFactsOf).getD 0
          if let some body := statement? then
            if noted > 0 then
              let found ← StatementCheck.check body info.type xs scope.varUIds
              unless found.isEmpty do
                let why ← found.mapM fun (_, message) => message.toString
                return { name, stage := .statement, openResults, why := "; ".intercalate why.toList, noted,
                         validatorKnown := true, mismatches := found.size }
          return { ← certify name source block info.type info.value sections admissions { bounds with explain } with
                   noted })
        (stopped openResults)
    return #[verdict]

/-- Account for every rule-built constant the elaborator added, independently of the text
traversal. A macro or an unsupported declaration form must not silently lose a certificate. -/
def reconcileInventory (env : Environment) (added : Array Name) (verdicts : Array Verdict) :
    Array Verdict := Id.run do
  let mut found := verdicts
  for name in added do
    let some info := env.find? name | continue
    unless Validate.builtFromRules info do continue
    unless verdicts.any (·.name == name) do
      found := found.push {
        name
        stage := .operational
        openResults := none
        why := "certificate inventory mismatch: this declaration is built from ArtaReader's rules, \
          but no certificate was produced for it" }
  return found

/-- A verdict on one line. -/
def Verdict.line (v : Verdict) : String :=
  let validator := if !v.validatorKnown then "validator unknown" else
    if v.mismatches == 0 then "validated" else s!"{v.mismatches} mismatches"
  if v.stage.passed then
    let claims := ", ".intercalate (v.claims.map fun (k, n) => s!"{n} {k}")
    let noted := if v.noted == 0 then "" else
      s!"; {v.noted} noted {if v.noted == 1 then "fact" else "facts"} checked"
    s!"{v.name}: {if v.stage == .relative then v.why else "checked"} ({v.stepCount} steps, \
      claims: {if claims.isEmpty then "none" else claims}; {v.tried} rows tried{noted}; {validator})"
  else s!"{v.name}: refused at {v.stage.name}: {v.why.replace "\n" " "} ({validator})"

/-- `#certify cmd`: elaborate the command, then certify each of its ArtaReader proofs and report. -/
syntax (name := certifyTestCommand) "#certify " command : command

@[command_elab certifyTestCommand] def elabCertify : Command.CommandElab := fun stx => do
  Command.elabCommand stx[1]
  let verdicts ← certifyCommand stx[1]
  logInfo (String.intercalate "\n" (verdicts.toList.map (·.line)))

end Arta.Certify.Certificates
