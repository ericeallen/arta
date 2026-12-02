import ArtaReader.Sentence
import ArtaReader.Vocabulary

/-!
# The general sentence's registries

The general sentence is a
lead, its reasons and its move. Its elaborator reads each reason, and elaborates the move given
what the reasons ask of it, through two registries keyed by syntax kind, so that a library adds a
reason (an operation) or a move in a module of its own, with no edit to a shared list
:

- `@[arta_reason_elab kind]`: what a reason of the syntax kind `kind` gives (`ReasonElab`): a
  word, what it cites, or a proposition it presents as known;
- `@[arta_move_elab kind]`: how a move of the syntax kind `kind` elaborates given the sentence's
  reasons (`MoveElab`). A move with no obligation registers none: a reason before it is an error,
  since nothing it says could be checked (abstract-syntax.md §5, row 2).

The validator, the translator to the core text, and the tokenizer have registries of their own,
beside their readings of each form (`Arta.Validate.moveWalkerAttribute`,
`Arta.Certify.Core.coreClauseAttribute`, `Arta.Certify.tokenClauseAttribute`).
-/

namespace Arta

open Lean Elab Tactic

/-- What one reason of a sentence gives (G6), as its elaborator reads it, before the move:
- `word w`: a reason word, `Thus` (`.consequence`), `Clearly`, `That is`; `By definition` and `By
  assumption` give the words `.definition` and `.recall`;
- `cited items`: what `By X` and a subject (`3.21 implies that`) cite, as written, each to be used
  by every obligation of the move;
- `known p`: `Because p` (also `Since p`), the proposition `p` presented as known, which the move's
  obligations must use;
- `proof reason proof name hidden`: a reason with a proof the reason's own elaborator found, as an
  operation's derived fact: the proposition, its proof, the name it is bound under, and
  the facts the move's obligations do not see. -/
inductive ReasonRead where
  | word (w : Word) (ref : Syntax)
  | cited (items : Array Syntax) (ref : Syntax)
  | known (p : Syntax) (ref : Syntax)
  | proof (reason proof : Expr) (name : Name) (hidden : Array FVarId) (ref : Syntax)
  deriving Inhabited

/-- The syntax a reason was read from. -/
def ReasonRead.ref : ReasonRead → Syntax
  | .word _ ref | .cited _ ref | .known _ ref | .proof _ _ _ _ ref => ref

/-- How a reason of a registered syntax kind is read (`ReasonRead`). -/
abbrev ReasonElab := Syntax → TacticM ReasonRead

/-- `@[arta_reason_elab kind]`: how a reason (`arta_reason`) of the syntax kind `kind` is
read (`ReasonElab`). -/
initialize reasonElabAttribute : KeyedDeclsAttribute ReasonElab ←
  unsafe KeyedDeclsAttribute.init {
    name := `arta_reason_elab
    descr := "how a ArtaReader reason of this syntax kind is read"
    valueTypeName := ``ReasonElab
    evalKey := fun _ stx => syntaxNodeKindOfAttrParam `Arta stx
  }

/-- What a sentence's reasons ask of its move, gathered from its `ReasonRead`s: the words, what is
cited, and a reason with a proof, which the move's elaborator binds (`Arta.withReason`) and its
obligations use. -/
structure MoveReasons where
  /-- The general sentence, for messages and its justifications. -/
  sentence : Syntax
  /-- The reasons' syntax, in order. -/
  refs : Array Syntax := #[]
  /-- The words, in order. -/
  words : Array (Word × Syntax) := #[]
  /-- What the reasons cite, as written, in order. -/
  cited : Array Syntax := #[]
  /-- `Because p`: the proposition, and the reason's syntax. -/
  known? : Option (Syntax × Syntax) := none
  /-- A reason with a proof its elaborator found (`ReasonRead.proof`). -/
  proof? : Option (Expr × Expr × Name × Array FVarId × Syntax) := none
  deriving Inhabited

/-- Whether the sentence gives no reason. -/
def MoveReasons.isEmpty (r : MoveReasons) : Bool := r.refs.isEmpty

/-- The one word the reasons give, `.note` if none; the first, if they give several. -/
def MoveReasons.word (r : MoveReasons) : Word :=
  (r.words[0]?.map (·.1)).getD .note

/-- How a move of a registered syntax kind elaborates, given the sentence's reasons
(`MoveReasons`), which it checks of its obligations. -/
abbrev MoveElab := Syntax → MoveReasons → TacticM Unit

/-- `@[arta_move_elab kind]`: how a move of the syntax kind `kind` elaborates after reasons
(`MoveElab`): a `arta_move` form, or a sentence form (`arta_sentence`) read as a move. -/
initialize moveElabAttribute : KeyedDeclsAttribute MoveElab ←
  unsafe KeyedDeclsAttribute.init {
    name := `arta_move_elab
    descr := "how a ArtaReader move of this syntax kind elaborates after a sentence's reasons"
    valueTypeName := ``MoveElab
    evalKey := fun _ stx => syntaxNodeKindOfAttrParam `Arta stx
  }

/-- The parts of a general sentence: its lead, if any, its reasons, and its move. -/
structure GeneralParts where
  lead? : Option Syntax
  reasons : Array Syntax
  move : Syntax

/-- The parts of the general sentence `stx` (`Arta.generalSentence`). -/
def generalParts (stx : Syntax) : GeneralParts :=
  { lead? := stx[0].getOptional?, reasons := stx[1].getArgs, move := stx[2] }

/-- Whether `stx` is a general sentence. -/
def isGeneralSentence (stx : Syntax) : Bool := stx.getKind == generalSentenceKind

/-- The syntax kind of a general sentence's lead, if it has one: `Arta.Lead.Note_that` for `Note
that q`. -/
def leadKind? (stx : Syntax) : Option Name :=
  if isGeneralSentence stx then (generalParts stx).lead?.map (·.getKind) else none

/-- The syntax kinds of a general sentence's reasons, in order: `Arta.ReasonWord.Hence` for
`Hence q`. -/
def reasonKinds (stx : Syntax) : Array Name :=
  if isGeneralSentence stx then (generalParts stx).reasons.map (·.getKind) else #[]

/-- The claim of a general sentence whose move is the claim (`Arta.claimMove`): its chain. -/
def claimOfGeneral? (stx : Syntax) : Option Syntax :=
  if isGeneralSentence stx && stx[2].getKind == `Arta.claimMove then some stx[2][0] else none

/-- The claim of the general sentence `stx` if it is a claim after the lead of kind `lead`, as
`Note that q` is after `Arta.Lead.Note_that`; otherwise `stx` is not the caller's
(`throwUnsupportedSyntax`), so that an elaborator registered for the general sentence, as a test's
mutant, reads one lead's claims and leaves the rest to the others. -/
def claimAfterLead {m : Type → Type} [Monad m] [MonadExceptOf Exception m] (stx : Syntax)
    (lead : Name) : m Syntax := do
  unless leadKind? stx == some lead do throwUnsupportedSyntax
  let some chain := claimOfGeneral? stx | throwUnsupportedSyntax
  return chain

end Arta
