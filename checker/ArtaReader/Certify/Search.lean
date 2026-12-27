import ArtaSemantics.Checker
import ArtaReader.Certify.Extract
import ArtaReader.Certify.Fill

/-!
# Finding the derivation

.4: the derivation of a
certificate is found by a **bounded guided search** through the proved checker's own rows, not
recorded by the validator's walk. At each step the search tries, in a fixed order, the rows
(`Row`) the checker has, each with its small witnesses enumerated in a fixed order, and keeps the
first that `Checker.checkRow` accepts and whose obligations' blocks, reasons, and continuations
are found in turn. Among rows and witnesses that are accepted, one that needs no trusted claim
is preferred to one that does, so that a wrong index into the context, which the checker returns
as a comparison to discharge rather than refuses, is not taken while a right one exists.

A question that the search has answered is not asked again (`ask`). Where a sentence can be read in
several ways, each way asks for the same rest of the proof. To search for it after every way would
multiply the rows by the number of ways, sentence after sentence.

The search is pure, bounded by counts (`Bounds`), never by time, so that every machine finds the
same derivation. Each claim that a discharger rejects excludes later candidates requiring that exact
claim, including its full numbered context (`Bounds.excludedClaims`). Refinement retains the
original witness order and carries `Found.tried` into `Bounds.rowsUsed`, against one cumulative
row ceiling. Resource exhaustion is not a rejected claim. Trust is unchanged, since the checker
verifies what is found
(`checkDerivation`). What it found or failed to find at each step is logged (`Logged`), so that
the walk's own events can replace it row by row.

A justification enters by position (§4): while searching, a written justification is a
placeholder (`justificationPlaceholder k`), and the search records the leaf the skeleton has at
its obligation (`Assumed.leaves`), which the assembly then puts in its place.

A claim under binders proved by one justification, `If x ∈ S, then q := j`, has the proof
`fun x h => j`, in which the extraction reads no rule, so that it keeps it as one leaf; the
relation reads it under the claim's binders, `.under [x, h] (.leaf j)` (`claimBody?`), a node
that denotes the same term. Only the text tells the two apart, so the search reads the
leaf so where the text's sentence is such a claim (`underLeaf?`), and records each such reading
(`Assumed.readings`), which the assembly then makes in the skeleton (`Skeleton.readUnder`).
-/

namespace Arta.Certify.Search

open ArtaSemantics ArtaSemantics.Checker

/-! ## Bounds and the log -/

/-- The search's bounds, all counts. -/
structure Bounds where
  /-- Rows tried, over the whole proof. -/
  rows : Nat := 200000
  /-- Rows consumed by earlier candidates of this theorem. `tried` remains cumulative. -/
  rowsUsed : Nat := 0
  /-- Exact contextual claims independently refused by discharge. These only prune candidates;
  a surviving candidate still goes through the proved checker and every discharger. -/
  excludedClaims : List TrustedClaim := []
  /-- Witness combinations tried for one obligation's reasons. -/
  reasonCombinations : Nat := 256
  /-- Assignments of a split's branches tried at one step. -/
  assignments : Nat := 512
  /-- Ways tried at one step in which the text's cases name the branches of a listed split, or its
  claims the motives of a simultaneous induction. -/
  namings : Nat := 64
  /-- Nesting of steps. -/
  depth : Nat := 4000
  /-- Whether to record each step's rows and why each failed (`SearchState.notes`), for
  `arta-lean dev certify --explain`. -/
  explain : Bool := false
  deriving Inhabited

/-- A bound that left something of the search untried. A search that then finds no derivation has seen
no defect in the text. -/
inductive Stop where
  | rows | depth
  /-- The combinations of witnesses for one obligation's reasons. -/
  | reasons
  /-- The ways in which the items of a split take its branches. -/
  | assignments
  /-- The ways in which they name them. -/
  | namings
  deriving BEq

/-- What `stop` is a bound on, for a report. -/
def Stop.describe (bounds : Bounds) : Stop → String
  | .rows => s!"the limit of {bounds.rows} steps for one proof"
  | .depth => s!"the limit of {bounds.depth} sentences that depend on each other"
  | .reasons => s!"the limit of {bounds.reasonCombinations} ways to read the reasons of one sentence"
  | .assignments => s!"the limit of {bounds.assignments} ways to read the cases of one split"
  | .namings => s!"the limit of {bounds.namings} ways to match the cases of one split with its formulas"

/-- The first `bound` of the results of `all`, which gives as many of them as it is asked for, in
one order, and whether there are more. -/
def within {α : Type} (bound : Nat) (all : Nat → List α) : List α × Bool :=
  let found := all (bound + 1)
  (found.take bound, found.length > bound)

/-- One step the search decided: where (its depth and the first sentence's form), the row it
found, and how many rows it tried; or that it found none. -/
structure Logged where
  depth : Nat
  row? : Option Row
  tried : Nat

/-- A claim's proof that is one leaf, read under the claim's binders (`underLeaf?`): the claim,
the leaf, `fun x h => j`, the binders, and the leaf within them, `j`. -/
structure UnderReading where
  claim : Term
  leaf : Term
  binds : List Bind
  body : Term
  deriving BEq

/-- Coordinates in the actual derivation tree, independent of search retries and candidate order. -/
inductive ProofEdge where
  | obligation (index : Nat)
  | continuation (index : Nat)
  deriving BEq, Hashable

abbrev ProofPath := List ProofEdge

/-- What a derivation found so far assumes of the certificate: the leaf found at each written
justification, and the leaves read under a claim's binders. -/
structure Assumed where
  leaves : Std.HashMap Nat Term := {}
  caseLeaves : Std.HashMap (ProofPath × Nat) Term := {}
  readings : Array UnderReading := #[]
  deriving BEq

local instance : DecidableEq Text := Text.decEq
deriving instance BEq for Block, Replayable

/-- What the search is asked at one place of a proof (`find`), and what is assumed by then. In one
search, with what it is given (`Given`), its signature and its bounds the same, this decides the
answer: so whatever else `find` came to read would have to be added here. -/
structure Question where
  /-- Where the question is asked. Its length is the depth, which the bound on nesting and the report
  of a miss read. It comes first, so that comparing two questions ends here unless they are asked at
  one place: the other fields are as large as the proof. -/
  path : ProofPath
  scope : ProofPath
  replayable : Replayable
  context : Context
  goal : Term
  text : Text
  proof : Skeleton
  assumed : Assumed
  deriving BEq

/-- The place, and the length of the text: what most differs between the questions asked at one place
is how many of the sentences there belong to a part. -/
instance : Hashable Question := ⟨fun question => hash (question.path, question.text.length)⟩

/-- The answer to a question: the derivation, if there is one, and what is assumed after it. -/
structure Answer where
  derivation? : Option Derivation
  assumed : Assumed

/-- Why a step has no derivation, for its report: the text's first sentence and the proof it is
read against, and what failed. -/
inductive Miss where
  /-- No row reads the sentence against the proof. -/
  | unread (sentence? : Option Sentence) (proof : Skeleton)
  /-- A row reads it, but no obligation's discharge is the proof's. -/
  | discharge (sentence? : Option Sentence) (proof : Skeleton)
  /-- A row reads it, but no witnesses of an obligation's reasons are accepted; the citations
  the proof does not meet, if they are why. -/
  | reasons (sentence? : Option Sentence) (reasons : List Reason) (unmet : List ArtaSemantics.Cited)
  /-- A row reads it, but the rest does not use what the step adds. -/
  | uses (sentence? : Option Sentence)
  /-- A row reads it, but its justification, written once, is read again for a proof whose leaf
  is another term, as `In each case, … := j` is in each case. -/
  | twoProofs (sentence? : Option Sentence)
  /-- A row reads it, but it is a draft, which a complete proof does not have. -/
  | draft (sentence? : Option Sentence)
  /-- The candidate needs a contextual claim that independent discharge already refused. -/
  | excludedClaim (sentence? : Option Sentence)
  /-- No row reads it, and the proof's node states a goal other than the one in force, as when the
  node's goal is a definitional reduction of it (a case's `match` reduced). -/
  | goalChanged (sentence? : Option Sentence) (proof : Skeleton)
  /-- No row reads an induction whose branches bind induction hypotheses none of which their
  proofs use, as `Skeleton.uses` reads them (`Branch.usesInductive`). -/
  | hypothesesUnused (sentence? : Option Sentence)
  /-- No row reads a substitution of several pairs, `Substituting a for x and b for y`. -/
  | severalPairs (sentence? : Option Sentence)
  /-- No row reads a case analysis whose unfolding is left to each case, or made definitionally
  before them, `Unfolding f in h, we consider the cases of x`, around the node `inner`. -/
  | unfoldingInEachCase (sentence? : Option Sentence) (inner : Skeleton)
  /-- No row reads an induction whose split erases a variable `Generalizes` does not allow, as
  the indices of an inductive family's value, which Lean's `induction` reverts. -/
  | generalizes (sentence? : Option Sentence) (names : List Lean.Name)

/-- A source case's recorded binder types guide candidate order only. The proved checker
and independent source-context/formula checks still decide every proposed assignment. -/
structure CasePreference where
  constructor : Lean.Name
  names : List Lean.Name
  binderTypes : List Term
  deriving Inhabited

/-- What a search is given besides its first question, the same throughout. -/
structure Given where
  /-- All source-walk unfolding candidates, including proved restatements and goals. -/
  unfoldings : List (Term × Term) := []
  /-- Changes that actually replaced source local types, used for visible case scopes.
  The full list remains available for omitted cases and explicit restatement/goal routes. -/
  localTypeUnfoldings : List (Term × Term) := []
  /-- Definitional changes recorded before entering the cases, in that source scope. -/
  beforeCaseUnfoldings : List (Term × Term) := []
  /-- Untrusted equation-type preferences from actual operation sites. -/
  operationTypes : List (LatestSelection × Term) := []
  casePreferences : List CasePreference := []
  reasonProjections : List Term := []

/-- The search's state: the rows tried so far, the log, and what the derivation found so far
assumes. -/
structure SearchState where
  tried : Nat := 0
  log : Array Logged := #[]
  assumed : Assumed := {}
  /-- The questions answered so far. An answer that a bound cut short is not among them (`ask`). -/
  answers : Std.HashMap Question Answer := {}
  /-- The bound that stopped the search at a question, if one did. -/
  exhausted? : Option Stop := none
  /-- The first bound that cut off a list of candidates, at a step that found none among the rest. -/
  cut? : Option Stop := none
  /-- The deepest step the search found no derivation for, and why. -/
  missed? : Option (Nat × Miss) := none
  /-- With `Bounds.explain`, each step's rows and why each failed, in order. -/
  notes : Array String := #[]

abbrev SearchM := ReaderT Given (StateM SearchState)

/-- Record the bound that cut off a list of candidates, if one did. -/
def cutAt (stop? : Option Stop) : SearchM Unit :=
  if stop?.isNone then pure () else modify fun s => { s with cut? := s.cut?.or stop? }

/-- A sentence's form, as a report names it. -/
def moveKind : Move → String
  | .claim (.mk xs ..) => if xs == { names := [] } then "claim" else "claim under binders"
  | .bind .. => "bind" | .bindEach .. => "bindEach" | .suffices .. => "suffices" | .witness .. => "witness"
  | .define .. => "define" | .defineBy .. => "defineBy" | .defineUnique .. => "defineUnique"
  | .suppose .. => "suppose" | .substitute .. => "substitute" | .close .. => "close"
  | .similarly .. => "similarly" | .ifDesired .. => "ifDesired" | .shown .. => "shown"
  | .block .. => "block"
  | .split s => "split." ++ match s with
    | .induction .. => "induction" | .cases .. => "cases" | .simultaneous .. => "simultaneous"
    | .computed .. => "computed" | .listed .. => "listed" | .excludedMiddle .. => "excludedMiddle"
    | .statedMotive .. => "statedMotive" | .case .. => "case" | .motiveCase .. => "motiveCase"

/-- A case taken, as a note shows it: without the context an unfolding gives. -/
instance : Repr CaseTaken where
  reprPrec
    | .given i ps _, _ => s!"given {i} {ps}"
    | .each i _, _ => s!"each {i}"
    | .named i j _, _ => s!"named {i} pattern {j}"
    | .omitted _, _ => "omitted"
    | .withBody (.given i ps _) _, _ => s!"given {i} {ps}, case-local body"
    | .withBody (.each i _) _, _ => s!"each {i}, case-local body"
    | .withBody (.named i j _) _, _ => s!"named {i} pattern {j}, case-local body"
    | .withBody _ _, _ => "invalid case-local body"

instance : Repr CaseVariant where
  reprPrec _ _ := "case-local context and body"

local instance : Repr Text where
  reprPrec body _ := s!"replay body ({body.length} sentences)"

deriving instance Repr for Row

/-- A sentence's form, or that there is none. -/
def sentenceKind : Option Sentence → String
  | some (.mk _ _ _ m _) => moveKind m
  | none => "no sentence"

/-- A reason's kind, as a report names it. -/
def reasonKind : Reason → String
  | .word w => s!"{repr w}" | .fact _ => "fact" | .cited _ => "cited"
  | .derived .. => "derived" | .unfolding .. => "unfolding"
  | .extensionality => "extensionality"

/-- What a citation names, as a report says it. -/
def citedName : ArtaSemantics.Cited → String
  | .result n => toString n
  | .definitionOf ns => s!"the definition of {", ".intercalate (ns.map toString)}"
  | .inductionHypotheses none => "the induction hypotheses"
  | .inductionHypotheses (some f) => s!"the induction hypothesis for {f}"
  | .term _ => "a fact written as a term"

/-- A miss, as a report says it. -/
def Miss.describe : Miss → String
  | .unread s p => s!"no row reads a {sentenceKind s} against a {p.kind}"
  | .discharge s p => s!"a {sentenceKind s}'s discharge is not its proof's, a {p.kind}"
  | .reasons s rs [] => s!"no witnesses of a {sentenceKind s}'s reasons ({", ".intercalate
      (rs.map reasonKind)}) are accepted"
  | .reasons s _ unmet => s!"a {sentenceKind s}'s proof does not use what it cites: {", ".intercalate
      (unmet.map citedName)}"
  | .uses s => s!"the rest does not use what a {sentenceKind s} adds"
  | .twoProofs s => s!"a {sentenceKind s}'s justification, written once, stands for two different \
      proofs"
  | .draft s => s!"a {sentenceKind s} is a draft, which a complete proof does not have"
  | .excludedClaim _ => "the candidate needs a previously refused contextual claim"
  | .goalChanged s p => s!"no row reads a {sentenceKind s} against a {p.kind} whose goal is not the \
      goal in force"
  | .hypothesesUnused s => s!"no row reads a {sentenceKind s} whose induction hypotheses the \
      branches do not use, as the relation reads uses"
  | .severalPairs s => s!"no row reads a {sentenceKind s} of several pairs"
  | .unfoldingInEachCase s inner => s!"no row reads a {sentenceKind s} whose unfolding is left to \
      each case, around a {inner.kind}"
  | .generalizes s ns => s!"no row reads a {sentenceKind s} whose split erases {ns}, which \
      `Generalizes` does not allow"

/-- The miss `m`, of the step whose first sentence is `s`. -/
def Miss.at (s : Option Sentence) : Miss → Miss
  | .discharge _ p => .discharge s p
  | .twoProofs _ => .twoProofs s
  | .draft _ => .draft s
  | .excludedClaim _ => .excludedClaim s
  | m => m

/-- Why no row reads the sentence `s` against `proof` at `Γ` and `G`, as far as the search can
tell. -/
def unreadMiss (aux : Auxiliaries) (Γ : Context) (G : Term) (s : Option Sentence) (proof : Skeleton) :
    Miss :=
  match s, proof with
  | _, .note _ G' _ _ | _, .closes _ G' _ | _, .closesSymm _ G' _ | _, .closesWith _ G' _ _
  | _, .contradiction _ G' _ _ | _, .choose _ _ G' _ _ =>
    if G' != G then .goalChanged s proof else .unread s proof
  | some (.mk _ _ _ (.split (.induction x _ generalized)) _), .split _ _ target erased branches =>
    if !decide (Generalizes Γ x target generalized.names erased) then
      .generalizes s ((Γ.filter (erased.erased.contains ·.id)).map (·.name)).reverse
    else if branches.any (·.hasInductive) &&
        !branchesUseInductive aux (Γ.erase erased) erased.routes branches then
      .hypothesesUnused s
    else .unread s proof
  | some (.mk _ _ _ (.substitute (_ :: _ :: _) _) _), _ => .severalPairs s
  | some (.mk _ _ [.unfolding ..] (.split _) _), .unfolding _ _ [] [] inner =>
    .unfoldingInEachCase s inner
  | _, _ => .unread s proof

/-- Record that the step at `depth` has no derivation, and why, if it is the deepest so far. -/
def missed (depth : Nat) (m : Miss) : SearchM Unit :=
  modify fun s => if s.missed?.any (·.1 ≥ depth) then s else { s with missed? := some (depth, m) }

/-- With `explain`, a note at `depth`. -/
def note (bounds : Bounds) (depth : Nat) (line : Unit → String) : SearchM Unit :=
  if bounds.explain then modify fun s => { s with notes := s.notes.push ("".pushn ' ' (2 * depth) ++ line ()) }
  else pure ()

/-! ## Justifications by position -/

/-- The constant of a justification's placeholder. -/
def placeholderName : Lean.Name := `Arta.Certify.justification

/-- The placeholder of the `k`th written justification. -/
def justificationPlaceholder (k : Nat) : Term :=
  .app (.ref (.const placeholderName)) (.natLit k)

/-- The number of a placeholder. -/
def placeholder? : Term → Option Nat
  | .app (.ref (.const n)) (.natLit k) => if n == placeholderName then some k else none
  | _ => none

/-! ## A justification under a claim's binders -/

/-- The binders of `n` leading `fun`s of `t`, the first numbered `first`, each its name and its
type at the variables before it, and `t`'s body at all of them; `vs` those bound so far. -/
def peelLambdas (first : Nat) : Nat → List Term → Term → Option (List (Lean.Name × Term) × Term)
  | 0, vs, t => some ([], t.instantiateAll vs)
  | n + 1, vs, .lam x τ body =>
    (peelLambdas first n (vs ++ [.ref (.fvar (first + vs.length))]) body).map fun (bs, b) =>
      ((x, τ.instantiateAll vs) :: bs, b)
  | _ + 1, _, _ => none

/-- The binders of the first sentence of `text`, if it is a claim under binders, `If x ∈ S, then
q`, `q for every v ∈ V`, or `If p, then the desired result holds`. -/
def claimBinders? (text : Text) : Option Binders :=
  match text.head? with
  | some (.mk _ _ _ (.claim (.mk xs _ _ _)) _) | some (.mk _ _ _ (.ifDesired xs _) _) =>
    if xs == { names := [] } then none else some xs
  | _ => none

/-- Read a claim's one leaf under its written binders (`underClaim`), preserving their actual
names, types and fact markers. A reasoned claim binds its reason before the range variables;
notes and closings begin the range at the context's next variable. -/
def underLeaf? (Γ : Context) (text : Text) (proof : Skeleton) : Option UnderReading := do
  let xs ← claimBinders? text
  let (claim, leaf, first) ← match proof with
    | .note claim _ (.leaf t) _ | .closes claim _ (.leaf t) => some (claim, t, Γ.next)
    -- A claim after a reason with a proof (`Rule.because`): the reason is the next variable.
    | .because _ _ (.note claim _ (.leaf t) _) | .because _ _ (.closes claim _ (.leaf t)) =>
      some (claim, t, Γ.next + 1)
    | _ => none
  let (binds, _) ← underClaim xs first claim
  let (bound, body) ← peelLambdas first binds.length [] leaf
  let binds := (bound.zip binds).map fun ((x, τ), b) => { b with name := x, type := τ }
  return { claim, leaf, binds, body }

/-- `proof` with its leaf read under the claim's binders, as `r` reads it. -/
def UnderReading.apply (r : UnderReading) : Skeleton → Skeleton
  | .note claim goal _ rest => .note claim goal (.under r.binds (.leaf r.body)) rest
  | .closes claim goal _ => .closes claim goal (.under r.binds (.leaf r.body))
  | .because reason reasonProof (.note claim goal _ rest) =>
      .because reason reasonProof (.note claim goal (.under r.binds (.leaf r.body)) rest)
  | .because reason reasonProof (.closes claim goal _) =>
      .because reason reasonProof (.closes claim goal (.under r.binds (.leaf r.body)))
  | proof => proof

/-! ## Scoring a check

The checker returns, rather than decides, what it cannot decide; a check with fewer claims that
are not trivially true is preferred. -/

/-- The claims of a check that are not trivially true, or none if it refuses. -/
def cost : Check → Option Nat
  | none => none
  | some claims => some claims.length

/-- Whether a check needs a claim independently refused in an earlier candidate. Equality
includes the entire numbered context and every argument of the claim. -/
def Bounds.excludes (bounds : Bounds) (check : Check) : Bool :=
  check.any fun claims => claims.any bounds.excludedClaims.contains

/-- The original cost, after discarding only candidates that need an excluded claim. -/
def Bounds.cost (bounds : Bounds) (check : Check) : Option Nat :=
  if bounds.excludes check then none else Arta.Certify.Search.cost check

/-! ## Candidate rows -/

/-- The rows that take no witness, in the order tried. -/
def plainRows : List Row :=
  [.prepared, .lead, .consequence, .unmarkedCloses, .completingClaim, .contradicts, .ifDesired,
    .exist, .existSeveral, .existEach, .suffices, .sufficesByDefinition,
    .introduce, .introduceSuch, .introduceSuchDep, .define, .defineFact, .defineBy, .defineUnique,
    .witness, .suppose, .supposeDep, .supposeCase, .supposeContrary, .byContradiction,
    .substitute, .substituteKnown, .asConjunction, .completes, .block, .inductionAlong,
    .unfoldingCases, .aimRestate, .aimNothing, .inductionClause false, .inductionClause true,
    .aimCondition, .impliedClaim, .impliedCompleting, .impliedCloses, .conditionsClosed, .shown,
    .obtain]

/-- Primitive row checks consumed by an attempt, including a wrapper's checked base. -/
def rowChecks : Row → Nat
  | .copyUse base _ | .caseTexts base _ => rowChecks base + 1
  | .reason base | .labeled base | .aside base | .reasoned _ base => rowChecks base + 1
  | _ => 1

/-! ## Rows through layers

A sentence's frames and reasons are layers over its move (`Matches.labeled`, `aside`, `reason`),
peeled off its head in a fixed order. The candidates are computed from the sentence, not
searched: one composite for each base row its move and proof admit. -/

/-- The layer row of a frame, if it is one: a label naming a fact, or `Remark:`. -/
def frameLayer? : Frame → Option (Row → Row)
  | .label l => if l.factName?.isSome then some .labeled else none
  | .aside => some .aside
  | _ => none

/-- The ending rows over a claim's body (`claimBody?`), by the rule its proof applies: a forward
cut, a closing, or a contradiction. A claim with no ending whose proof closes the goal is read
first by `unmarkedCloses`, which writes the ending. -/
def claimEndingRows (m : Move) (proof? : Option Skeleton) : List Row :=
  let closes := match m with
    | .claim (.mk _ _ ending? _) => (ending? matches some .desired)
    | .similarly .. => true
    | _ => false
  match m with
  | .claim .. | .similarly .. =>
    match proof? with
    | some (.note ..) => [.claimNote]
    | some (.closes ..) | some (.closesSymm ..) | some (.closesWith ..) =>
      if closes then [.claimCloses] else []
    | some (.contradiction ..) => [.claimContradiction]
    | _ => []
  | _ => []

/-- The move rows a layer may stand over, besides the ending rows of a claim: the moves that
leave a fact a label may name, and those with an obligation a reason may be checked on. -/
def layerBaseRows (m : Move) (proof? : Option Skeleton) : List Row :=
  match m with
  | .bind _ (some _) => [.exist, .existSeveral]
  | .bindEach .. => [.existEach]
  | .defineBy .. => [.defineBy]
  | .defineUnique .. => [.defineUnique]
  | .suffices _ _ false => [.suffices]
  | .close .desired (some _) => [.desiredImplicit]
  | .suppose _ (.case ..) => [.supposeCase]
  | .suppose _ (.withoutLoss _) =>
    match proof? with
    | some (.wlog supposition _ _ binds _ _) =>
      let (exact, converted) := (List.range binds.length).partition fun i =>
        (binds[i]?).any (fun binder => binder.type.alphaEq supposition)
      (exact ++ converted).map .withoutLoss
    | _ => []
  | .suppose .. => [.suppose, .supposeDep, .supposeContrary, .byContradiction]
  | _ => []

/-- Prefer exact facts and recomputed knowledge before speculative conversions.
A definition hiding a conjunction has no structural `parts`; trying every unrelated fact first
can exhaust the shared row allowance before its authenticated field is considered. -/
def knownCandidates (Γ : Context) (p : Term) : List Known := Id.run do
  let mut exact : List Known := []
  let mut converted : List Known := []
  for (entry, i) in Γ.zipIdx do
    for (part, k) in entry.type.parts.zipIdx do
      if part == p then exact := .fact i k :: exact
      else converted := .fact i k :: converted
  return exact.reverse ++ [.given, .evident] ++ converted.reverse

/-- The ways a reason with a proof may hold (`ProofWhy`), its proof `reasonProof`, in `Γ`:
`Because p` known as an actual projection of a fact, then as each part of each fact, given, or
evident (`knownCandidates`); an operation, with the latest equations it operates on as the
context's, or as `operationTypes` selects them, a registered phrase's literal view among them. -/
def proofWhys (Γ : Context) (operationTypes : List (LatestSelection × Term)) (reasonProof : Term) :
    Reason → List ProofWhy
  | .fact p => ((Known.projected reasonProof) :: knownCandidates Γ p).map .known
  | .derived _ _ _ on selection =>
    let count := on.countP Option.isNone
    let selected := if count == 0 then [] else
      let equations := Γ.filter fun e => e.kind == .fact &&
        ((selection == .equations && e.type.isEq) || operationTypes.contains (selection, e.type))
      [ProofWhy.operation (some (((equations.take count).reverse).map (·.id)))]
    .operation none :: selected
  | _ => []

/-- Whether a reason's proof is in the proof term, `Rule.because`: `Because p` and an
operation. -/
def _root_.ArtaSemantics.Reason.proofShaped : Reason → Bool
  | .fact _ | .derived .. => true
  | _ => false

/-- The layers of a sentence's reasons, outermost first, in `Γ`, over the proof `proof?`: each
checked reason a `reason` layer, each with a proof a `reasoned` layer for each way it may hold,
whose proof is the move's under `Rule.because`; and the proof under them all. None if a reason is
of neither kind, or one with a proof stands over no `Rule.because`. -/
def reasonLayers (Γ : Context) (operationTypes : List (LatestSelection × Term)) :
    List Reason → Option Skeleton → Option (List (Row → Row) × Option Skeleton)
  | [], proof? => some ([id], proof?)
  | r :: rs, proof? =>
    if r.proofShaped then
      match proof? with
      | some (.because reason reasonProof body) =>
        (reasonLayers (Γ.fact `reason reason) operationTypes rs (some body)).map
          fun (inner, base) =>
            ((proofWhys Γ operationTypes reasonProof r).flatMap fun why =>
              inner.map fun f row => .reasoned why (f row), base)
      | _ => none
    else if r.checked then
      (reasonLayers Γ operationTypes rs proof?).map fun (inner, base) =>
        (inner.map fun f row => .reason (f row), base)
    else none

/-- The rows that read the first sentence of `text` through its layers: each frame a layer, then
each reason, over the ending rows of a claim or, for a sentence with a layer, the move rows a
layer may stand over, each read against the move's proof. None for a sentence with a lead, a
consequence, a frame that is not a layer, or a reason no layer checks; their own rows read
them. -/
def layeredRows (Γ : Context) (text : Text) (proof? : Option Skeleton)
    (operationTypes : List (LatestSelection × Term) := []) : List Row :=
  match text.head? with
  -- A reason with a proof before a standalone implication between conditions, which the row
  -- reads under its frame (`Matches.conditionClaim`).
  | some (.mk [.conditionImplication] none reasons@(_ :: _) _ []) =>
    if reasons.any Reason.proofShaped then
      match reasonLayers Γ operationTypes reasons proof? with
      | some (reasoned, _) => reasoned.map (· .impliedClaim)
      | none => []
    else []
  | some (.mk frames none reasons m []) =>
    match frames.mapM frameLayer?, reasonLayers Γ operationTypes reasons proof? with
    | some layers, some (reasoned, base?) =>
      let bases := claimEndingRows m base? ++
        (if layers.isEmpty && reasons.isEmpty then [] else layerBaseRows m base?)
      bases.flatMap fun base => reasoned.map fun f =>
        layers.foldr (fun layer row => layer row) (f base)
    | _, _ => []
  | _ => []

/-- Actual referenced context copies for a failed forward-cut continuation. No type equality is
assumed here: each selected whole type/conjunct becomes an independently capped checker claim. -/
def copyRowsAt (aux : Auxiliaries) (Γ : Context) (proof : Skeleton) (step : Step) (base : Row) :
    List Row := Id.run do
  if base matches .copyUse .. then return []
  let some rest := (match proof with
    | .note _ _ _ rest | .contradiction _ _ _ rest => some rest
    | _ => none) | return []
  let mut rows : Array Row := #[]
  for (use, i) in step.uses.zipIdx do
    unless use == (rest, Γ.next) && !rest.uses aux (.fvar Γ.next) do continue
    for (entry, j) in Γ.zipIdx do
      if entry.kind == .gone || entry.kind == .definition || entry.kind == .replayed then continue
      unless rest.uses aux (.fvar entry.id) do continue
      for (_, k) in entry.type.parts.zipIdx do
        let choice : UseCopy := ⟨i, j, k⟩
        if (Step.copyUse aux Γ proof step choice).isSome then
          rows := rows.push (.copyUse base choice)
  return rows.toList

/-- `copyRowsAt`, under the layers of reasons with a proof: a copy of the claim's use is the
move's row's, read where the move is, in the context with the reason, against its proof under
`Rule.because`; the reason's uses come after the move's, so the move's are numbered the same. -/
def copyRows (aux : Auxiliaries) (Γ : Context) (proof : Skeleton) (step : Step) : Row → List Row
  | .reasoned why inner =>
    match proof with
    | .because reason _ body =>
      (copyRows aux (Γ.fact `reason reason) body step inner).map (.reasoned why ·)
    | _ => []
  | base => copyRowsAt aux Γ proof step base

/-- Whether a sentence has a frame `f`. -/
def sentenceFrames : Sentence → List Frame
  | .mk fs _ _ _ _ => fs

/-- A sentence's move. -/
def sentenceMove : Sentence → Move
  | .mk _ _ _ m _ => m

/-- A sentence's reasons. -/
def sentenceReasons : Sentence → List Reason
  | .mk _ _ rs _ _ => rs

/-- The places in `text`, after its first sentence, where a sentence with a part's label begins:
how a text divides between the parts of its proof. -/
def partStarts (text : Text) : List Nat :=
  (List.range text.length).filter fun i =>
    i > 0 && ((text[i]?.map sentenceFrames).getD []).any fun
      | .label (.part _) | .aim (.label (.part _)) => true
      | _ => false

/-- The splits of `parts`: the number of sentences of each part but the last after its first,
from the places where parts begin; the last part is the rest (`partsAssign`). -/
def partSplits (text : Text) : List Nat :=
  let starts := 0 :: partStarts text ++ [text.length]
  ((starts.zip starts.tail).map fun (a, b) => b - a - 1).dropLast

/-- Whether the source explicitly closes its current body, including a written consequence. -/
def closingEnding : Option ArtaSemantics.Ending → Bool
  | some .desired | some (.completing _) => true
  | _ => false

mutual
partial def closingChain : Chain → Bool
  | .mk _ _ ending consequences => closingEnding ending || consequences.any closingConsequence
partial def closingConsequence : Consequence → Bool
  | .mk _ chain => closingChain chain
end

def closingSentence : Sentence → Bool
  | .mk _ _ _ move consequences =>
    (match move with
      | .claim chain => closingChain chain
      | .close .desired _ | .close (.completing _) _ => true
      | _ => false) || consequences.any closingConsequence

/-- An aim's first sentence is already in its body: its split counts only those after it. -/
def aimBodySplits (text : Text) : List Nat :=
  let candidates := List.range (text.length + 1)
  let (closed, other) := candidates.partition fun split => (text[split]?).any closingSentence
  closed ++ other

/-- Each row to try for a step at `Γ` reading `text` against the proof `proof`, in order: those
that take no witness, then those whose witnesses the text and the context bound. The cases rows
come apart (`caseRows`). -/
def rowCandidates (Γ : Context) (text : Text) (proof? : Option Skeleton := none)
    (operationTypes : List (LatestSelection × Term) := []) : List Row :=
  let n := text.length
  let splits := List.range (n + 1)
  let indices := List.range Γ.length
  let head? := text.head?
  -- A supposition written as its formula opens an implication between conditions where the
  -- proof notes one, as `Suppose p` does in a result that the following are equivalent
  -- (`Supposition.conditionIndex?`).
  let opensImplication := match proof? with
    | some (.note (.pi ..) _ (.under [_] _) _) => true
    | _ => false
  let conditionFormula := if opensImplication then splits.map .conditionSuppose else []
  let byMove := match head?.map sentenceMove with
    | some (.close .desired _) => [.desiredImplicit]
    | some (.witness ..) => splits.map .witnessUnique ++ splits.map .witnessUniqueBounded
    | some (.suffices _ _ true) => indices.flatMap fun i => [.remainsConjunct i true,
        .remainsConjunct i false]
    | some (.suppose _ (.withoutLoss _)) =>
      match proof? with
      | some (.wlog supposition _ _ binds _ _) =>
        let (exact, converted) := (List.range binds.length).partition fun i =>
          (binds[i]?).any (fun binder => binder.type.alphaEq supposition)
        (exact ++ converted).map .withoutLoss
      | _ => []
    | some (.suppose _ (.direction _)) =>
      splits.map .iff ++ splits.map .iffConverse ++ conditionFormula
    | some (.suppose _ (.condition _)) => splits.map .conditionSuppose
    | some (.suppose _ .plain) => conditionFormula
    | some (.substitute (_ :: _ :: _) none) => [.substituteMoreKnown]
    | some (.substitute (_ :: _ :: _) (some _)) => [.substituteBundle, .substituteBundleInline]
    | some (.split (.statedMotive ..)) => [.statedMotive]
    | _ => []
  let byFrame := match head?.map sentenceFrames with
    | some (.label (.part _) :: _) | some (.aim (.label (.part _)) :: _) =>
      [.parts (partSplits text)]
    | some (.aim _ :: _) =>
      let preferred := aimBodySplits text
      preferred.map .aimPart ++ preferred.map .aimClaim ++
        (preferred.flatMap fun s => indices.flatMap fun i =>
          [.aimOtherDirection s i true, .aimOtherDirection s i false])
    | _ => []
  let extensionality := match head? with
    | some (.mk [] none [.extensionality] (.suffices _ (.mk [] .implied) false) []) =>
      [.sufficesExtensionality]
    | _ => []
  layeredRows Γ text proof? operationTypes ++ extensionality ++ plainRows ++ byMove ++ byFrame ++
    (if proof?.any (fun | .parts .. => true | _ => false) then splits.map .partTail else [])

/-! ## Cases -/

/-- The branches of a split proof, under an unfolding if it has one. -/
def branchesOf : Skeleton → Option (List Branch)
  | .split _ _ _ _ branches => some branches
  | .unfolding _ _ [] [] (.split _ _ _ _ branches) => some branches
  | .disjunction _ _ branches => some branches
  | .unfolding _ _ [] [] (.disjunction _ _ branches) => some branches
  | _ => none

/-- The constructor a case item names, if the item is a case of one. -/
def itemConstructor? : Sentence → Option Lean.Name
  | .mk [] none [] (.split (.case c? _ _ _ _)) [] => c?
  | _ => none

/-- The premises a case item states. -/
def itemPremises : Sentence → List (Option Label × Term)
  | .mk [] none [] (.split (.case _ _ _ stated _)) [] => stated
  | _ => []

/-- The branch names already resolved from a case's source pattern and premise labels. -/
def itemBinderNames : Sentence → List Lean.Name
  | .mk [] none [] (.split (.case _ names _ _ _)) [] => names
  | _ => []

/-- Whether a case item is `In each case` (`remaining` false) or `In each remaining case`. -/
def itemEach? : Sentence → Option Bool
  | .mk (.scope (.each remaining) :: _) _ _ _ _ => some remaining
  | _ => none

/-- The requested prefix of a concatenation, constructing only the prefix still needed from
 each choice. The callback receives the remaining length. -/
private def prefixFlatMap {α β : Type} (limit : Nat) (choices : List α)
    (generate : Nat → α → List β) : List β :=
  match choices with
  | [] => []
  | choice :: more =>
    if limit = 0 then [] else
      let first := generate limit choice
      first ++ prefixFlatMap (limit - first.length) more generate

private theorem prefixFlatMap_eq {α β : Type} (limit : Nat) (choices : List α)
    (generate : Nat → α → List β) (complete : α → List β)
    (correct : ∀ size choice, generate size choice = (complete choice).take size) :
    prefixFlatMap limit choices generate = (choices.flatMap complete).take limit := by
  induction choices generalizing limit with
  | nil => simp [prefixFlatMap]
  | cons choice more ih =>
    by_cases empty : limit = 0
    · simp [empty, prefixFlatMap]
    · simp only [prefixFlatMap, empty, ↓reduceIte, correct, ih, List.flatMap_cons,
        List.take_append, List.length_take]
      congr 2
      omega

/-- Eligible case binders, with source names first, then exact types, then the remaining
binders in their original order; first of all, for a computation's unlabeled equality whose sides
are one term, no binder (`PremisesKnown.unified`). -/
def premiseChoiceOrder (mode : PremiseMode) (binds : List Bind) (names : List Lean.Name)
    (premise : Option Label × Term) (used : List Nat) : List (Option Nat) :=
  let eligible := (List.range binds.length).filter fun k =>
    ((binds[k]?.map mode.accepts).getD false) && !used.contains k
  let labels := (suppositionNames premise.1).getD []
  let named := eligible.filter fun k => (names[k]?).any labels.contains
  let exact := eligible.filter fun k =>
    !named.contains k && (binds[k]?.map (·.type == premise.2)).getD false
  let unified := mode == .whole && premise.1.isNone && premise.2.isReflexiveEq
  (if unified then [none] else []) ++
    (named ++ exact ++ eligible.filter fun k => !named.contains k && !exact.contains k).map some

/-- All ordered assignments, retained as the specification of the bounded generator. -/
def premiseChoices (mode : PremiseMode) (binds : List Bind) (names : List Lean.Name)
    (premises : List (Option Label × Term)) (used : List Nat := []) : List (List (Option Nat)) :=
  match premises with
  | [] => [[]]
  | premise :: more =>
    (premiseChoiceOrder mode binds names premise used).flatMap fun k =>
      (premiseChoices mode binds names more (k.toList ++ used)).map (k :: ·)

/-- The first `limit` premise assignments, without constructing the remaining permutations.
Candidate order and repeated-binder exclusion are exactly those of `premiseChoices`. -/
def premiseChoicesPrefix (limit : Nat) (mode : PremiseMode) (binds : List Bind)
    (names : List Lean.Name) (premises : List (Option Label × Term))
    (used : List Nat := []) : List (List (Option Nat)) :=
  if limit = 0 then [] else
    match premises with
    | [] => [[]]
    | premise :: more =>
      prefixFlatMap limit (premiseChoiceOrder mode binds names premise used) fun remaining k =>
        (premiseChoicesPrefix remaining mode binds names more (k.toList ++ used)).map (k :: ·)

/-- Bounded generation preserves the exhaustive generator's exact prefix. -/
theorem premiseChoicesPrefix_eq (limit : Nat) (mode : PremiseMode) (binds : List Bind)
    (names : List Lean.Name) (premises : List (Option Label × Term)) (used : List Nat) :
    premiseChoicesPrefix limit mode binds names premises used =
      (premiseChoices mode binds names premises used).take limit := by
  induction premises generalizing limit used with
  | nil =>
    cases limit <;> simp [premiseChoicesPrefix, premiseChoices]
  | cons premise more ih =>
    by_cases empty : limit = 0
    · simp [empty, premiseChoicesPrefix]
    · simp only [premiseChoicesPrefix, empty, ↓reduceIte, premiseChoices]
      apply prefixFlatMap_eq
      intro size choice
      rw [ih, List.map_take]

/-- Each way a split's `branches` may be taken by the items of `items`, in order, at most `bound`:
a branch by a case of its constructor not taken before, its premises read as the row requires
(`mode`); by `In each case`; or omitted. -/
partial def assignments (mode : PremiseMode) (items : Text) (branches : List Branch) (bound : Nat)
    (used : CaseUses := {}) (preferences : List CasePreference := []) : List (List CaseTaken) :=
  match branches with
  | [] => [[]]
  | .mk c binds _ proof :: more =>
    let given := (List.range items.length).flatMap fun i =>
      match items[i]? with
      | some item =>
        if used.items.contains i then [] else
        match itemConstructor? item with
        | some c' =>
          if c' != c then [] else
          let stated := mode.read (itemPremises item)
          let names := itemBinderNames item
          let choices := premiseChoicesPrefix 8 mode binds names stated
          choices.map fun ps => (CaseTaken.given i ps none, used.addItem i)
        | none =>
          -- A disjunction's case names no constructor; its premise is the disjunct.
          if (match item with
              | .mk [] none [] (.split (.case none _ _ _ _)) [] => true
              | _ => false) then
            let stated := mode.read (itemPremises item)
            (premiseChoicesPrefix 8 mode binds (itemBinderNames item) stated).map fun ps =>
              (CaseTaken.given i ps none, used.addItem i)
          else []
      | none => []
    let each := (List.range items.length).filterMap fun i =>
      match items[i]? with
      | some item => if (itemEach? item).isSome then some (CaseTaken.each i none, used.addItem i)
          else none
      | none => none
    let named : List (CaseTaken × CaseUses) := (List.range items.length).flatMap fun (i : Nat) =>
      match (items[i]? : Option Sentence) with
      | some (.mk (.scope (.constructors head patterns) :: _) _ _ _ _) =>
        (head :: patterns).zipIdx.filterMap fun ((constructor, _), j) =>
          if constructor == c && !used.patterns.contains (i, j) then
            some (CaseTaken.named i j none, used.addPattern i j)
          else none
      | _ => []
    let omitted := if proof.isOmitted then [(CaseTaken.omitted none, used)] else []
    let (preferred, otherGiven) := given.partition fun (taken, _) =>
      match taken with
      | .given i _ _ =>
        (items[i]?).any fun item => preferences.any fun hint =>
          hint.constructor == c && hint.names == itemBinderNames item &&
          hint.binderTypes.length == binds.length &&
          (hint.binderTypes.zip binds).all (fun (type, binder) => type.alphaEq binder.type)
      | _ => false
    -- Impossible branches must be considered before a generic case body: otherwise their
    -- unused `each` alternatives can exhaust the fixed assignment prefix. All choices remain.
    let options := omitted ++ preferred ++ otherGiven ++ named ++ each
    -- The options in order, each with the first ways of taking the branches after it, until there
    -- are `bound`: the ways of taking every branch multiply, so they are never all built.
    options.foldl (init := []) fun found (t, used') =>
      if found.length ≥ bound then found
      else found ++ (assignments mode items more (bound - found.length) used' preferences).map (t :: ·)

/-- The first `bound` ways of choosing one of each of `choices`, in order, the later choices
varying first: the product of the lists, never built whole. -/
def boundedProduct {α : Type} (bound : Nat) : List (List α) → List (List α)
  | [] => [[]]
  | c :: cs =>
    let rest := boundedProduct bound cs
    (c.flatMap fun k => rest.map (k :: ·)).take bound

/-- The motives of a simultaneous induction's proof. -/
def motivesOf : Skeleton → List Term
  | .split (.simultaneous motives) .. | .split (.simultaneousParts motives _) .. => motives
  | _ => []

/-- The types of the first `n` binders of the statement `e`, each under the binders before it. -/
def binderTypes : Nat → Term → List Term
  | n + 1, .pi _ τ body => τ :: binderTypes n body
  | _, _ => []

/-- The number of `fun`s a motive begins with: the indices and the value it is of. -/
def lambdaCount : Term → Nat
  | .lam _ _ body => lambdaCount body + 1
  | _ => 0

/-- The motives a simultaneous induction's claim `φ` may state, by number: those whose binders
`φ` begins with, the same types, which the walk pairs it with (`walkSimultaneous`); every motive
if none is. -/
def motiveCandidates (motives : List Term) (φ : Term) : List Nat :=
  let over := (List.range motives.length).filter fun k =>
    match motives[k]? with
    | some m =>
      let types := binderTypes (lambdaCount m) φ
      types.length == lambdaCount m && binderTypes (lambdaCount m) m.lambdasAsPis == types
    | none => false
  if over.isEmpty then List.range motives.length else over

/-- The disjuncts a text's `In the cases p and q` items name, each by its number among a split's
`count` branches: at most `bound` candidates in order, the first the one whose statement is the
item's own. -/
def namedCandidates (items : Text) (branches : List Branch) (bound : Nat) : List (List Nat) :=
  let patterns := items.flatMap fun s => match sentenceFrames s with
    | .scope (.named ps) :: _ => ps
    | _ => []
  let choose (p : Term) : List Nat :=
    let exact := (List.range branches.length).filter fun j =>
      match (branches[j]? : Option Branch) with
      | some (.mk _ binds _ _) => binds.any (·.type == p)
      | none => false
    exact ++ (List.range branches.length).filter (!exact.contains ·)
  boundedProduct bound (patterns.map choose)

/-- Apply the supplied source-walk candidates at the named places. Visible source scopes
use only actual local type changes; omitted cases may use proved simplifications too.
The checker independently checks every replacement. -/
def unfoldedContext (ctx : Context) (places? : Option (List (Option Lean.Name)))
    (unfoldings : List (Term × Term)) : Context := ctx.map fun entry =>
  if atPlace places? entry.name &&
      (ctx.find? fun current => current.kind != .gone && current.name == entry.name).any
        (·.id == entry.id) then
    match unfoldings.find? (·.1 == entry.type) with
    | some (_, after) =>
      -- A proof-based rewrite has its own authenticated binder. The original local still
      -- has its original type in the source scope and must not be changed definitionally.
      if ctx.any (fun actual => (ctx.restatement? actual.id).any fun (before, restated) =>
          before.id == entry.id && restated.type == after) then entry
      else { entry with type := after }
    | none => entry
  else entry

/-- The cases `taken` with the unfolding left to each context (`CaseTaken.unfolded?`).
Visible cases retain the source's local types unless the walk actually replaced them.
Omitted cases have no source snapshot and may need a proved simplification to refute them. -/
def withUnfoldedContexts (mode : PremiseMode) (Γ : Context) (items : Text)
    (places? : Option (List (Option Lean.Name))) (unfoldings : List (Term × Term))
    (localTypeUnfoldings : List (Term × Term)) :
    List Branch → List CaseTaken → List CaseTaken
  | .mk _ binds _ _ :: branches, t :: taken =>
    let unfold := fun ctx => unfoldedContext ctx places? localTypeUnfoldings
    let t := match t with
      | .given i ps _ =>
        let ctx := match items[i]? with
          | some (.mk [] none [] (.split (.case _ names none stated _)) []) =>
            match premisesKnown Γ mode binds [] (mode.read stated) ps with
            | some (labels, _) => Γ.withBinds (caseNames names labels 0 binds) binds
            | none => Γ.withBinds [] binds
          | _ => Γ.withBinds [] binds
        .given i ps (some (unfold ctx))
      | .each i _ => .each i (some (unfold (Γ.withBinds [] binds)))
      | .named i j _ =>
        let names := match items[i]? with
          | some (.mk (.scope (.constructors head patterns) :: _) _ _ _ _) =>
            ((head :: patterns)[j]?).map Prod.snd |>.getD []
          | _ => []
        .named i j (some (unfold (Γ.withBinds names binds)))
      | .omitted _ =>
        .omitted (some (unfoldedContext (Γ.withBinds [] binds) places? unfoldings))
      | .withBody original body => .withBody original body
    t :: withUnfoldedContexts mode Γ items places? unfoldings localTypeUnfoldings branches taken
  | _, taken => taken

/-- The rows of a proposition's cases, the goal of each case the proof omits closed by what the
case supposes, or not. -/
def propositionRows (branches : List Branch) (named : List Nat) : List Row :=
  [.propositionCases (branches.map fun _ => false) named,
    .propositionCases (branches.map fun _ => true) named]

/-- The rows of a split step, each with its branches' assignments, and the bound that left some out;
for a case analysis whose unfolding is left to each case (`caseUnfolding`), each case's context with
it made, from the walk's `unfoldings`. -/
def caseRows (Γ : Context) (text : Text) (proof : Skeleton) (bounds : Bounds)
    (unfoldings : List (Term × Term)) (preferences : List CasePreference := [])
    (localTypeUnfoldings : List (Term × Term) := unfoldings) : List Row × Option Stop :=
  match text, branchesOf proof with
  | s :: items, some branches =>
    let taken (mode : PremiseMode) : List (List CaseTaken) × Option Stop :=
      let (taken, more) := within bounds.assignments (assignments mode items branches · {} preferences)
      (taken, if more then some .assignments else none)
    let (named, moreNamed) := within bounds.namings (namedCandidates items branches)
    let namedStop := if moreNamed then some .namings else none
    match sentenceMove s with
    | .split (.cases ..) =>
      let (cases, casesStop) := taken .equation
      let (inversions, inversionsStop) := taken .inversion
      let (cases, inversions) := match sentenceReasons s, proof with
        | [.unfolding _ places?], .unfolding _ _ [] [] (.split _ _ _ erased _) =>
          (cases.map (withUnfoldedContexts .equation (Γ.erase erased) items places? unfoldings
              localTypeUnfoldings branches),
            inversions.map (withUnfoldedContexts .inversion (Γ.erase erased) items places? unfoldings
              localTypeUnfoldings branches))
        | _, _ => (cases, inversions)
      let changes : List (Option CaseGoalChange) := none :: (match proof with
        | .unfolding _ _ [] [] (.split _ _ _ bindings _) =>
          let goals := bindings.caseGoals.zipIdx.flatMap fun (original?, branch) =>
            match original? with
            | none => []
            | some original => unfoldings.filterMap fun (before, after) =>
              if before == original && before != after then some (some ⟨branch, after, .goal⟩) else none
          let hypotheses := branches.zipIdx.flatMap fun (b, branch) =>
            let .mk _ binds _ _ := b
            let ctx := (Γ.erase bindings).withBinds [] binds
            ctx.filterMap fun entry => do
              let (original, actual) ← ctx.restatement? entry.id
              if original.type != actual.type && unfoldings.contains (original.type, actual.type)
              then some (some ⟨branch, actual.type, .restatement actual.id⟩) else none
          let unused := branches.zipIdx.flatMap fun (b, branch) =>
            let .mk _ binds _ _ := b
            let ctx := (Γ.erase bindings).withBinds [] binds
            ctx.flatMap fun original =>
              if original.kind != .fact then [] else
                unfoldings.filterMap fun (before, after) =>
                  if before == original.type && before != after then
                    some (some ⟨branch, after, .hypothesis original.id⟩)
                  else none
          let transported := branches.zipIdx.flatMap fun (b, branch) =>
            let .mk _ binds _ _ := b
            let bound := (Γ.erase bindings).next
            let ctx := (Γ.erase bindings).withBinds [] binds
            bindings.routes.flatMap fun route =>
              if route.branch != branch then [] else ctx.flatMap fun original =>
                unfoldings.filterMap fun (before, after) =>
                  if before == original.type && before != after &&
                      (transportedUnfolding? bound bindings.routes branch ctx original.id
                        route.binder after).isSome then
                    some (some ⟨branch, after, .transported original.id route.binder⟩)
                  else none
          goals ++ hypotheses ++ transported ++ unused
        | _ => []) |>.eraseDups
      (cases.flatMap (fun taken => changes.map (fun change => Row.cases taken change)) ++
        inversions.flatMap (fun taken => changes.map (fun change => Row.inversion taken change)) ++
        named.flatMap fun named =>
          [.disjunction named, .disjunctionOf named] ++ propositionRows branches named,
        casesStop.or (inversionsStop.or namedStop))
    | .split (.excludedMiddle ..) => (named.flatMap (propositionRows branches), namedStop)
    | .split (.induction ..) => let (taken, stop) := taken .conjuncts; (taken.map .induction, stop)
    | .split (.computed _) => let (taken, stop) := taken .whole; (taken.map .computation, stop)
    | .split (.simultaneous _ claims) =>
      let (claimed, moreClaimed) := within bounds.namings
        (boundedProduct · (claims.map fun (_, φ) => motiveCandidates (motivesOf proof) φ))
      let (taken, stop) := taken .conjuncts
      (claimed.flatMap fun c => taken.flatMap fun t => [.simultaneous c t, .simultaneousParts c t],
        stop.or (if moreClaimed then some .namings else none))
    | .split (.listed ..) =>
      (named.flatMap fun named => [.disjunction named, .disjunctionOf named], namedStop)
    | _ => ([], none)
  | _, _ => ([], none)

/-- Actual disjunction continuations, in their original order, with source-derived unfolding
contexts. The checker independently validates both the view and every preserved proof. -/
def disjunctionRows (Γ : Context) (G : Term) (text : Text) (proof : Skeleton)
    (rows : List Row) (localTypeUnfoldings : List (Term × Term)) : List Row := Id.run do
  let some (.mk frames lead reasons move consequences :: items) := some text | return []
  let some data := disjunctionView Γ G reasons proof | return []
  let raw := Skeleton.disjunction data.statement data.proof data.branches
  let source := Sentence.mk frames lead data.reasons move consequences :: items
  return rows.filterMap fun row => do
    let (kind, named, result) ← match row with
      | .disjunction named => some (.listed, named, disjunctionRow Γ named source raw)
      | .disjunctionOf named => some (.known, named, disjunctionOfRow Γ named source raw)
      | .propositionCases goals named =>
        some (.proposition goals, named, propositionCasesRow Γ goals named source raw)
      | _ => none
    let (step, _) ← result
    let variants := step.continuations.map fun c =>
      let actual := match data.view with
        | .asGiven => c.ctx
        | .unfolded _ places? => unfoldedContext c.ctx places? localTypeUnfoldings
      CaseVariant.mk actual c.text
    return .disjunctionViews kind named variants

/-! ## Reasons -/

/-- Follow the claim's conjunctions and binders when seeking a `By definition` witness.
The existing search bounds limit depth and candidates; no fixed shallow template excludes a
nested claim. Failed independent claims prune each subtree before combinations are formed.
Beside the witnesses, whether a bound left some out. -/
def definitionWitnesses (bounds : Bounds) : Nat → Context → Term → List ByDefinitionWitness × Bool
  | depth, Γ, claim => Id.run do
    let direct := [.truth, .equation, .equivalence] ++ (List.range Γ.length).map .fact
    let (structured, more) := match depth, claim with
      | d + 1, .app (.app (.ref (.const `And)) a) b => Id.run do
        let (left, moreLeft) := definitionWitnesses bounds d Γ a
        let (right, moreRight) := definitionWitnesses bounds d Γ b
        let mut combined : List ByDefinitionWitness := []
        for first in left do
          for second in right do
            if combined.length >= bounds.reasonCombinations then break
            combined := .conjunction first second :: combined
          if combined.length >= bounds.reasonCombinations then break
        return (combined.reverse,
          moreLeft || moreRight || left.length * right.length > bounds.reasonCombinations)
      | d + 1, .pi _ type body =>
        let inner := body.instantiate (.ref (.fvar Γ.next))
        let (values, moreValues) := definitionWitnesses bounds d (Γ.bound .anonymous type) inner
        let (facts, moreFacts) := definitionWitnesses bounds d (Γ.fact .anonymous type) inner
        (values.map .everyValue ++ facts.map .underHypothesis, moreValues || moreFacts)
      | _, _ => ([], false)
    let accepted := (structured ++ direct).filter fun witness =>
      (bounds.cost (byDefinitionCheck Γ claim witness)).isSome
    let (accepted, cut) := within bounds.reasonCombinations (accepted.take ·)
    return (accepted, more || cut)

/-- The witnesses to try for one reason, in order, and whether a bound left some out; facts name an
actual context entry and part. -/
def reasonCandidates (bounds : Bounds) (Γ : Context) (claim : Term)
    (projections : List Term := []) : Reason → List ReasonWitness × Bool
  | .word .recall => (.none :: (List.range Γ.length).map .recall, false)
  | .word .restatement => ([.none, .restatement false, .restatement true], false)
  | .word .definition =>
    let (witnesses, more) := definitionWitnesses bounds bounds.depth Γ claim
    (.none :: witnesses.map .definition, more)
  | .fact _ => (projections.map .factProjection ++
    (List.range Γ.length).flatMap fun i =>
      (List.range ((Γ[i]?).map (·.type.parts.length) |>.getD 0)).map (.fact i ·), false)
  | _ => ([.none], false)

/-- The witnesses of an obligation's reasons: the combination the checker accepts with the
fewest trusted claims, the first in order among equals, within `bound` combinations; and whether
there are more. -/
def reasonWitnesses (sig : Signature) (aux : Auxiliaries) (bounds : Bounds)
    (group : Option InductionGroup) (o : Obligated) (projections : List Term := []) :
    Option (List ReasonWitness) × Bool := Id.run do
  let candidates := o.reasons.map (reasonCandidates bounds o.ctx o.statement projections)
  let combos := candidates.foldr (fun (witnesses, _) acc =>
    witnesses.flatMap fun w => acc.map (w :: ·)) [[]]
  let (combos, more) := within bounds.reasonCombinations (combos.take ·)
  let more := more || candidates.any (·.2)
  let mut best : Option (Nat × List ReasonWitness) := none
  for ws in combos do
    match bounds.cost (reasonsCheck sig aux (group := group) o.ctx (o.argument?.getD o.ctx) o.statement o.proof
        (o.reasons.any Reason.cites) o.reasons ws) with
    | some c =>
      if c == 0 then return (some ws, more)
      if best.all (c < ·.1) then best := some (c, ws)
    | none => pure ()
  return (best.map (·.2), more)

/-! ## The search -/

/-- The check of an obligation's discharge while searching: as the checker's, but a written
justification, still a placeholder, matches any leaf, which is recorded in the current branch
scope. Repeated readings within that scope must agree; different cases may elaborate different
leaves for the same written justification. Why it fails, if it does. -/
def dischargeAccepted (o : Obligated) (scope : ProofPath := []) : SearchM (Option Miss) := do
  let notProof := some (Miss.discharge none o.proof)
  match o.discharge? with
  | some (.term j) =>
    match o.proof, placeholder? j with
    | .leaf leaf, some k =>
      let assumed := (← get).assumed
      let recorded? := if scope.isEmpty then assumed.leaves[k]? else assumed.caseLeaves[(scope, k)]?
      match recorded? with
      | some recorded => return if recorded == leaf then none else some (.twoProofs none)
      | none =>
        modify fun s => { s with assumed := if scope.isEmpty then
            { s.assumed with leaves := s.assumed.leaves.insert k leaf }
          else { s.assumed with caseLeaves := s.assumed.caseLeaves.insert (scope, k) leaf } }
        return none
    | .leaf leaf, none => return if leaf == j then none else notProof
    | _, _ => return notProof
  -- Certify checks a complete proof, every discharge written (`Complete`).
  | some .draft => return some (.draft none)
  | some .inspection | some (.citedContradiction _) =>
    return match o.proof with
      | .leaf _ => none
      | _ => notProof
  | some .implied => return notProof
  | some (.block _) | none => return none

/-- The independently elaborated proof of each bound of one written `Take` justification. -/
def witnessBoundRows (G : Term) (text : Text) (proof : Skeleton) : List Row :=
  match text.head? with
  | some (.mk [] none [] (.witness ts (some (.mk _ (.term _)))) []) =>
    match takeChain G ts proof with
    | some (_, bounds, _, _) =>
      if bounds.length ≤ 1 then [] else
      match bounds.mapM (fun (_, proof) => match proof with | .leaf term => some term | _ => none) with
      | some actual => [.witnessBounds actual]
      | none => []
    | none => []
  | _ => []

/-- Keep one representative reading of the written term slot; the row's ordered leaves carry
its other actual readings. Only the first bound is used for this source representative. -/
def assumeWitnessSlot (row : Row) (text : Text) (scope : ProofPath) (step : Step) :
    SearchM (Option Miss) := do
  match row, text.head?, step.obligations.head? with
  | .witnessBounds _,
      some (.mk [] none [] (.witness _ (some (.mk _ (.term written)))) []), some first =>
    dischargeAccepted { first with discharge? := some (.term written) } scope
  | _, _, _ => pure none

/-- The rows whose continuations are actual selected branches. -/
def branchAssignments : Row → Option (List CaseTaken)
  | .caseTexts base _ => branchAssignments base
  | .cases taken _ | .induction taken | .inversion taken _ | .computation taken => some taken
  | .simultaneous _ taken | .simultaneousParts _ taken => some taken
  | _ => none

/-- Whether every continuation belongs to an actual selected branch. -/
def branchesScoped (row : Row) : Bool :=
  match row with
  | .disjunctionViews .. => true
  | _ => (branchAssignments row).isSome

/-- Attach exactly one filled body per actual selected branch, preserving omitted assignments. -/
def attachBodies : List CaseTaken → List Text → List CaseTaken
  | .omitted ctx :: taken, bodies => .omitted ctx :: attachBodies taken bodies
  | taken :: rest, body :: bodies => .withBody taken body :: attachBodies rest bodies
  | taken, _ => taken

/-- A case row with its already checked source body's justification terms filled in branch scope. -/
def withBranchBodies (row : Row) (bodies : List Text) : Row :=
  match row with
  | .caseTexts base _ => .caseTexts base (some bodies)
  | .cases taken goal? => .cases (attachBodies taken bodies) goal?
  | .induction taken => .induction (attachBodies taken bodies)
  | .inversion taken goal? => .inversion (attachBodies taken bodies) goal?
  | .computation taken => .computation (attachBodies taken bodies)
  | .simultaneous claimed taken => .simultaneous claimed (attachBodies taken bodies)
  | .simultaneousParts claimed taken => .simultaneousParts claimed (attachBodies taken bodies)
  | .disjunctionViews kind named variants =>
    .disjunctionViews kind named (variants.zipWith (fun v body => { v with text := body }) bodies)
  | row => row

/-- Read one branch's assignments first, retaining root assignments for obligations outside it. -/
def fillScoped (assumed : Assumed) (scope : ProofPath) (text : Text) : Text :=
  Fill.text (fun term => match placeholder? term with
    | none => term
    | some key => (assumed.caseLeaves[(scope, key)]?).orElse (fun _ => assumed.leaves[key]?)
        |>.getD term) text

/-- Record the independently elaborated replay body. The checker compares its entire text
with the original block after substitution, allowing only justification terms to differ. -/
def withReplayBody (row : Row) (body : Text) : Row :=
  match row with
  | .claimNote _ => .claimNote (some body)
  | .claimCloses _ => .claimCloses (some body)
  | .claimContradiction _ => .claimContradiction (some body)
  | .reason base => .reason (withReplayBody base body)
  | .labeled base => .labeled (withReplayBody base body)
  | .aside base => .aside (withReplayBody base body)
  | row => row

mutual

/-- The answer to a question, searched for once: what `find` answered when it was first asked, or
what `find` answers now. Where a sentence can be read in several ways, each asks for the same rest of
the proof. -/
partial def ask (sig : Signature) (aux : Auxiliaries) (bounds : Bounds) (R : Replayable)
    (Γ : Context) (G : Term) (text : Text) (proof : Skeleton) (path scope : ProofPath) :
    SearchM (Option Derivation) := do
  let question : Question :=
    { path, scope, replayable := R, context := Γ, goal := G, text, proof, assumed := (← get).assumed }
  if let some answer := (← get).answers[question]? then
    note bounds path.length fun _ => "asked before, and answered so"
    modify fun s => { s with assumed := answer.assumed }
    return answer.derivation?
  let derivation? ← find sig aux bounds R Γ G text proof path scope
  modify fun s => if s.exhausted?.isSome then s else
    { s with answers := s.answers.insert question { derivation?, assumed := s.assumed } }
  return derivation?

/-- A derivation for `text` against `proof` at `Γ` and `G`, found within the bounds, or none. -/
partial def find (sig : Signature) (aux : Auxiliaries) (bounds : Bounds) (R : Replayable)
    (Γ : Context) (G : Term) (text : Text) (proof : Skeleton) (path : ProofPath := [])
    (scope : ProofPath := []) : SearchM (Option Derivation) := do
  let depth := path.length
  if depth > bounds.depth then
    modify fun s => { s with exhausted? := some .depth }
    return none
  -- A claim under binders proved by one leaf is read under them; every row that reads such a
  -- claim reads its proof there, or hands the node on unchanged to a continuation that does.
  let reading? := underLeaf? Γ text proof
  let proof := (reading?.map (·.apply proof)).getD proof
  if let some r := reading? then
    modify fun s => { s with assumed.readings := s.assumed.readings.push r }
  let { unfoldings, localTypeUnfoldings, beforeCaseUnfoldings, operationTypes, casePreferences, .. } ←
    read
  -- The unfolding is of the goal the proof records, the goal in force up to conversion.
  let before := match text.head?, proof with
    | some (.mk [] none [.unfolding _ places?] (.split split) []),
        .unfolding recorded unfolded [] [] body =>
      if !split.followsUnfolding then [] else
      let actual := unfoldedContext Γ places? beforeCaseUnfoldings
      let before := if contextPlacesChange Γ actual recorded unfolded places? then
          [.unfoldingBeforeView actual] else []
      let deferred := if G == unfolded && (body matches .obtain ..) then
          [.obtainDeferred] else []
      before ++ deferred
    | _, _ => []
  let (caseRows, casesCut?) :=
    caseRows Γ text proof bounds unfoldings casePreferences localTypeUnfoldings
  let ordinary := rowCandidates Γ text (some proof) operationTypes ++ caseRows
  let rows := witnessBoundRows G text proof ++ ordinary ++
    disjunctionRows Γ G text proof ordinary localTypeUnfoldings ++ before
  let rows := rows.flatMap fun row =>
    let shared := (branchAssignments row).any (fun taken => taken.any fun
      | .each .. | .named .. => true
      | _ => false)
    if shared then [.caseTexts row none, row] else [row]
  note bounds depth fun _ => s!"a {sentenceKind text.head?} against a {proof.kind}, {text.length} \
    sentences, Γ.next {Γ.next}{if reading?.isSome then ", its leaf read under the claim's binders" else ""}"
  let start := (← get).tried
  -- The accepted rows, in order, each with what it needs; the cheapest kept.
  let mut best : Option (Nat × Derivation × Assumed) := none
  let mut read := false
  let mut pending := rows
  while !pending.isEmpty do
    let row := pending.head!
    pending := pending.tail!
    let checks := rowChecks row
    if (← get).tried + checks > bounds.rows then
      modify fun s => { s with exhausted? := some .rows }
      break
    modify fun s => { s with tried := s.tried + checks }
    let some (step, premises) := checkRow sig aux R Γ G text proof row | continue
    let some own := bounds.cost premises
      | if bounds.excludes premises then
          read := true
          missed depth (.excludedClaim text.head?)
        note bounds depth fun _ => s!"- {reprStr row}: its premises refused"
    read := true
    pending := copyRows aux Γ proof step row ++ pending
    note bounds depth fun _ => s!"- {reprStr row}: read, {own} claims, \
      {step.obligations.length} obligations, {step.continuations.length} continuations"
    -- A row that needs as many claims as the best found so far cannot replace it.
    if best.any (·.1 ≤ own) then continue
    -- Keep what was assumed so far, in case this row fails further on.
    let saved := (← get).assumed
    if let some miss ← assumeWitnessSlot row text scope step then
      missed depth (miss.at text.head?)
      modify fun s => { s with assumed := saved }
      continue
    match ← stepDerivation sig aux bounds R text.head? step path scope (branchesScoped row) with
    | some (blocks, reasons, continuations, inner) =>
      let actualAssumed := (← get).assumed
      let actualRow := if branchesScoped row then
          withBranchBodies row (step.continuations.zipIdx.map fun (c, i) =>
            fillScoped actualAssumed (path ++ [.continuation i]) c.text)
        else row
      let actualRow := (step.continuations.zipIdx.find? (fun (c, _) => c.place == .replay)).map
        (fun (c, i) => withReplayBody actualRow
          (fillScoped actualAssumed (path ++ [.continuation i]) c.text)) |>.getD actualRow
      let d := Derivation.step actualRow blocks reasons continuations
      let total := own + inner
      if total == 0 then
        let entry : Logged := { depth, row? := some row, tried := (← get).tried - start }
        modify fun s => { s with log := s.log.push entry }
        return some d
      if best.all (total < ·.1) then best := some (total, d, (← get).assumed)
      modify fun s => { s with assumed := saved }
    | none => modify fun s => { s with assumed := saved }
  if let some (_, _, assumed) := best then modify fun s => { s with assumed }
  unless read do missed depth (unreadMiss aux Γ G text.head? proof)
  if best.isNone then
    note bounds depth fun _ => "none"
    cutAt casesCut?
  let bestRow? : Option Row := best.map fun
    | (_, .step row _ _ _, _) => row
  let entry : Logged := { depth, row? := bestRow?, tried := (← get).tried - start }
  modify fun s => { s with log := s.log.push entry }
  return best.map (·.2.1)

/-- For a step a row accepted: each obligation's block's derivation and reasons' witnesses, and
each continuation's derivation, with the trusted claims they need; or none. -/
partial def stepDerivation (sig : Signature) (aux : Auxiliaries) (bounds : Bounds)
    (R : Replayable) (sentence? : Option Sentence) (s : Step) (path scope : ProofPath)
    (branches : Bool) : SearchM (Option (List (Option Derivation) × List (List ReasonWitness) × List Derivation ×
      Nat)) := do
  let depth := path.length
  let mut blocks := #[]
  let mut reasons := #[]
  let mut claims := 0
  let statements := all (fun p => convClaim p.1 p.2.1 p.2.2) s.statements
  let some statementCost := bounds.cost statements
    | if bounds.excludes statements then missed depth (.excludedClaim sentence?)
      return none
  for (o, i) in s.obligations.zipIdx do
    if (o.discharge? matches some .inspection) &&
        bounds.excludedClaims.contains (.evident o.ctx o.statement) then
      missed depth (.excludedClaim sentence?)
      return none
    if let some (.citedContradiction against) := o.discharge? then
      if let .leaf proof := o.proof then
        let checks := Checker.citedContradictionCheck sig o.ctx against o.statement proof
        if bounds.excludes checks then
          missed depth (.excludedClaim sentence?)
          return none
    if let some m ← dischargeAccepted o scope then
      let m := m.at sentence?
      note bounds depth fun _ => s!"  {m.describe}"
      missed depth m
      return none
    match o.discharge? with
    | some (.block body) =>
      match ← ask sig aux bounds (R.block s) o.ctx o.statement body o.proof
          (path ++ [.obligation i]) scope with
      | some d => blocks := blocks.push (some d)
      | none => return none
    | _ => blocks := blocks.push none
    let (witnesses?, more) :=
      reasonWitnesses sig aux bounds R.inductionGroup? o (← read).reasonProjections
    match witnesses? with
    | some ws =>
      reasons := reasons.push ws
      claims := claims + ((bounds.cost (reasonsCheck sig aux (group := R.inductionGroup?) o.ctx (o.argument?.getD o.ctx) o.statement
        o.proof (o.reasons.any Reason.cites) o.reasons ws)).getD 0)
    | none =>
      let unmet := o.reasons.flatMap fun
        | .cited xs => xs.filter fun x => (citedCheck sig aux (group := R.inductionGroup?) o.ctx o.proof x).isNone
        | _ => []
      let m := Miss.reasons sentence? o.reasons unmet
      note bounds depth fun _ => s!"  {m.describe}"
      missed depth m
      cutAt (if more then some .reasons else none)
      return none
  unless s.uses.all (fun u => u.1.uses aux (.fvar u.2)) do
    note bounds depth fun _ => "  the rest does not use what the step adds"
    missed depth (.uses sentence?)
    return none
  claims := claims + statementCost
  let mut continuations := #[]
  for (c, i) in s.continuations.zipIdx do
    let next := path ++ [.continuation i]
    match ← ask sig aux bounds (R.into s c) c.ctx c.goal c.text c.proof next
        (if branches || c.place == .replay then next else scope) with
    | some d => continuations := continuations.push d
    | none => return none
  return some (blocks.toList, reasons.toList, continuations.toList, claims)

end

/-- What the search found for a proof: the derivation, if any, the leaves of its written
justifications by number, the leaves it read under a claim's binders, the bound that left something
untried where there is no derivation, and its log. -/
structure Found where
  derivation? : Option Derivation
  leaves : Std.HashMap Nat Term
  readings : Array UnderReading
  stopped? : Option Stop
  missed? : Option (Nat × Miss)
  tried : Nat
  log : Array Logged
  notes : Array String

/-- Search a derivation for `text` against `proof` at `Γ` and `G`. -/
def search (sig : Signature) (aux : Auxiliaries) (Γ : Context) (G : Term) (text : Text)
    (proof : Skeleton) (bounds : Bounds := {}) (unfoldings : List (Term × Term) := [])
    (operationTypes : List (LatestSelection × Term) := [])
    (casePreferences : List CasePreference := []) (reasonProjections : List Term := [])
    (beforeCaseUnfoldings : List (Term × Term) := [])
    (localTypeUnfoldings : List (Term × Term) := unfoldings) : Found :=
  let given : Given :=
    { unfoldings, localTypeUnfoldings, beforeCaseUnfoldings, operationTypes, casePreferences,
      reasonProjections }
  let (d?, s) := (find sig aux bounds {} Γ G text proof).run given |>.run
    { tried := bounds.rowsUsed }
  { derivation? := d?, leaves := s.assumed.leaves, readings := s.assumed.readings,
    stopped? := if d?.isSome then none else s.exhausted?.or s.cut?
    missed? := s.missed?, tried := s.tried, log := s.log, notes := s.notes }

end Arta.Certify.Search
