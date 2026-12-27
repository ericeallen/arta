import ArtaCore.Host
namespace ArtaCore
open Lean

/-- What marks a refusal of a form that this release does not read. Such a text has no verdict: nobody has
found a defect in it. -/
def unsupportedTag : Name := `arta.unsupported

inductive Scope (α : Type) where
  | all
  | only (names : Array α)
  deriving Inhabited

inductive Reference where
  | label (name : Name)
  /-- A computed witness may select an unnamed, shadowed fact by its telescope index. -/
  | telescopeFact (index : Nat)
  | this
  | formula (text : String)
  deriving Inhabited

structure Reason where
  hence : Bool := false
  facts : Scope Reference := .all
  results : Scope Name := .all
  deriving Inhabited

/-- A proposition spread over the opening lines of a chain. The operands of
each displayed relation have already been delimited by the sentence grammar. -/
inductive DisplayedFormula where
  | line (text : String)
  | relate (left : DisplayedFormula) (symbol : String) (right : DisplayedFormula)
  deriving Inhabited, ToJson

/-- An unambiguous spelling for occurrence records and diagnostics. -/
def DisplayedFormula.spelling : DisplayedFormula → String
  | .line text => text
  | .relate left symbol right => s!"({left.spelling}) {symbol} ({right.spelling})"

/-- The cases a split on propositions states (S16), kept as written until the headings of its two
arms are read beside them in the context. -/
inductive StatedCases where
  /-- `the cases p and ¬ p`, with no reason: the second must be the negation of the first. -/
  | excludedMiddle (first second : String)
  /-- `the cases p and q := j`. -/
  | justified (first second : String)
  deriving Inhabited

/-- Supplied expressions use the leaf convention: abstract over the whole telescope. -/
inductive Written where
  | text (source : String)
  /-- A surface claim whose Have mark or contradiction witness comes from its checked telescope. -/
  | authoredClaim (formula : Written)
  /-- A final written claim or chain with no explicit ending. Core Show is unchanged. -/
  | bareEnding (ref : Syntax) (formula : Written)
  /-- Both parts of an explicitly typed local definition are written. -/
  | typedDefinition (type value : String)
  /-- The first parameter of a split on propositions, before the headings of its arms, which
  replace it once the context shows which formula each states. -/
  | statedCases (cases : StatedCases)
  /-- The subject of `the cases of e`, which a manuscript refuses, and what to write where it is a
  proposition. -/
  | refusedSubject (subject message : String)
  /-- The type of the earlier local fact a pointwise choice cites. -/
  | factType (fact : Name)
  /-- Read the witness range under the index, before introducing the function. -/
  | pointwiseRange (asCollection : Bool) (range : String)
  /-- The index's type comes from the cited universal fact. -/
  | pointwiseProperty (functionName index fact : Name) (property : String)
  | supplied (term : Expr)
  /-- Surface membership binders compute their carrier; core domains are read without an expected type. -/
  | carrier (source : String)
  /-- The collection in a membership supposition is written before its element is bound. -/
  | binderMembership (binder : Name) (collection : String)
  | chain (previous : Name) (suffix : String)
  | chainFormula (links : Array String)
  | chainEntry (links : Array String) (index : Nat)
  | displayedFormula (first : DisplayedFormula)
  | displayedChain (first : DisplayedFormula) (later : Array String) (entry : Option Nat)
  | operationResult (functionText : String) (operand : Option Reference := none)
  /-- The G printed in the surface elaboration of a contradiction ending. -/
  | contradictionGoal
  /-- The single written subject shared by the three components of expression induction. -/
  | inductionSubject (source : String)
  | inductionEquation
  /-- The current goal supplies the omitted type in a binder sentence. -/
  | goalBinderDomain
  /-- The intermediate statement in a proof by contradiction is determined by its goal. -/
  | doubleNegatedGoal
  /-- S23 supplies the goal where its Show occurs. -/
  | currentGoal
  /-- The left side of `Take x = a` names the exposed existential binder. -/
  | namedWitness (binder : Name) (value : String)
  deriving Inhabited

def Written.chainSource? : Written → Option (Array String × Option DisplayedFormula)
  | .authoredClaim formula | .bareEnding _ formula => formula.chainSource?
  | .chainFormula links => some (links, none)
  | .displayedChain first later none => some (#[first.spelling] ++ later, some first)
  | _ => none

def Written.isChainFormula (value : Written) : Bool := value.chainSource?.isSome

instance : Coe String Written := ⟨Written.text⟩

/-- A bridge records only existential data and projections of in-scope facts. -/
inductive BridgeWitness where
  | fact (reference : Reference) (path : Array Bool)
  | exists (data : Expr) (rest : BridgeWitness)
  | conjunction (left right : BridgeWitness)
  deriving Inhabited

mutual
inductive Justification where
  | term (text : String)
  | supplied (term : Expr)
  | operation (functionText : String) (operand : Option Reference := none)
  | bridge (witness : BridgeWitness)
  | contradiction (partner : Reference) (order : Bool)
      (latestPath partnerPath : Array Bool)
  /-- S41 cites `this` followed by the written opponents. The negator is an index
  in that list. Its positive premise is all the others, or the one recorded index. -/
  | contradictionList (partners : Array Reference) (negator : Nat) (positive : Option Nat)
  /-- C9's recorded evident closer. Its witness determines the auxiliary facts. -/
  | contradictionByInspection
  | closerSupplied (name : Name) (premises : Array Expr)
  | app (head : Reference) (arguments : Array Argument)
  | tuple (components : Array Argument)
  | closer (name : Name) (premises : Array String)
  | block (body : Proof)
  | inductionBridge
  deriving Inhabited
inductive Argument where
  | term (text : String)
  | supplied (term : Expr)
  | hole
  | closer (name : Name) (premises : Array String)
  | closerSupplied (name : Name) (premises : Array Expr)
  | justification (value : Justification)
  deriving Inhabited
/-- The ten proof constructs of *The Core Semantics of Arta*, with the printed
textbook names: `have`, `show`, `suffices`, `let x : A`, `suppose`, `choose`,
`take`, `let x = a` (`letDef`), `split` and `cases` (`casesFor` is `cases` with
its `for` list). There is no construct for proof by contradiction: the surface
elaborates it into `suffices` and `suppose`. -/
inductive Proof where
  | «have» (remark : Bool) (reason : Reason) (label : Name) (formula : Written)
      (justification : Justification) (rest : Proof)
  | show (reason : Reason) (formula : Written) (justification : Justification)
  | suffices (reason : Reason) (formula : Written) (justification : Justification) (rest : Proof)
  | «let» (name : Name) (type : Written) (rest : Proof)
  | suppose (name : Name) (formula : Written) (rest : Proof)
  | choose (reason : Reason) (name : Name) (type : Written) (label : Name)
      (formula : Written) (justification : Justification) (rest : Proof)
  | take (term : Written) (rest : Proof)
  | letDef (name : Name) (term : Written) (rest : Proof)
  | split (parts : Array (Name × Proof))
  | cases (targets : Array Name) (eliminator : Name) (parameters : Array Written)
      (side : Option (Reason × Justification)) (arms : Array (Name × Array Name × Proof))
  | casesFor (targets generalized : Array Name) (eliminator : Name) (parameters : Array Written)
      (side : Option (Reason × Justification)) (arms : Array (Name × Array Name × Proof))
  deriving Inhabited
end

/-- The rule that checks each construct, by the printed name. -/
def Proof.ruleName : Proof → String
  | .have .. => "Have" | .show .. => "Show" | .suffices .. => "Suffices"
  | .let .. => "Let" | .suppose .. => "Suppose" | .choose .. => "Choose"
  | .take .. => "Take" | .letDef .. => "LetDef" | .split .. => "Split"
  | .cases .. | .casesFor .. => "Cases"

structure Closer where
  name : Name
  theory : Array Name
  deriving Inhabited, BEq

structure Eliminator where
  name : Name
  cases : Array (Name × Nat)
  /-- Canonical argument positions: parameters, motive, minors, targets, major. -/
  positions : Array Nat
  hasMajor : Bool := true
  /-- Induction in the surface language assigns conventional names to recursive hypotheses. -/
  scopesHypotheses : Bool := false
  deriving Inhabited, BEq

/-- These are untrusted leaf records. Explicit arguments and all proof nodes are reread. -/
structure Leaf where
  path : Array Nat
  term : Expr
  deriving Inhabited

structure Interface where
  ambient : Environment
  signature : Signature
  base : Signature
  results : NameSet
  closers : Array Closer := #[]
  eliminators : Array Eliminator := #[]
  /-- Induction schemas reflected from the signature fixed by the manifest. Explicit
  rule declarations retain the order in which the manifest lists them. -/
  inductionSchemas : Array Eliminator := #[]
  /-- The surface language may inspect the native term and trace an original node
  through the same elaboration. Only the original term goes into the record. -/
  checkStatedText : Syntax → Bool → Array Syntax → PersistentArray Elab.InfoTree → Expr →
    Elab.Term.TermElabM Expr → Elab.Term.TermElabM Unit := fun _ _ _ _ _ _ => pure ()
  rawKinds : NameSet := {}
  equations : Array (Name × Array Name) := #[]

def Interface.eliminatorRules (i : Interface) : Array Eliminator := i.eliminators ++ i.inductionSchemas

structure Result where
  term : Expr
  theory : Signature := {}
  contradiction : Option ContradictionSelection := none
  inductionSubject : Option RecordedReading := none
  deriving Inhabited

end ArtaCore
