import ArtaReader.ProofLocal
import ArtaReader.ProofPartsSyntax

/-!
# Blocks

A block of a proof is the text that proves a goal of its own: a claim's, `We claim that p` with
its indented block; a case's, `Case p` with its block; and a part's, the sentences from `(a)` to
the next part's label. `Similarly, q` replays the block that ends just before it at its own
level, or, as the first sentence of a block, the block before that one, as "Case y ≤ x.
Similarly, …" replays the case x ≤ y; `As in (A), q` and `By the argument for 6.3, q` name a
block by its label or number.

The elaborator records each block as it completes, with the goal its sentences proved, and the
validator records each as it walks it. Both find the block a replay names by one rule, from
where the blocks are in the source (`find?`), so that the two agree on which block that is.
-/

namespace Arta.Blocks

open Lean Meta Elab Tactic

/-- What a block proves. -/
inductive Kind where
  /-- `We claim that p`, with its block. -/
  | claim
  /-- A `Case` of an induction or a case analysis, with its block. -/
  | case
  /-- A part `(a)` of a result, to the next part's label. -/
  | part
  deriving DecidableEq, Inhabited, Repr

/-- Where a block is in the source, and what names it. -/
structure Site where
  kind : Kind
  /-- The label or number that names it: `(A)`, `(a)`, `(6.3)`. -/
  label? : Option Name := none
  /-- Where the sentence that opens it begins: `We claim`, `Case`, or the part's label. -/
  sentence : String.Pos.Raw
  /-- Where the line on which it opens begins its code, that line's first token. -/
  opening : String.Pos.Raw
  /-- That line's indentation: the block's level. -/
  indent : Nat
  /-- Where its first sentence begins. -/
  first : String.Pos.Raw
  /-- Where its text ends: its last token's end, or, for a part, the next part's label. -/
  stop : String.Pos.Raw
  deriving Inhabited

/-- Where the code of the line on which `pos` lies begins, and its column. -/
def lineOpening (fileMap : FileMap) (pos : String.Pos.Raw) : String.Pos.Raw × Nat :=
  let start := fileMap.lineStart (fileMap.toPosition pos).line
  let text := String.Pos.Raw.extract fileMap.source start pos
  -- Indentation is ASCII whitespace, a byte a character.
  let indent := text.length - text.trimAsciiStart.toString.length
  (⟨start.byteIdx + indent⟩, indent)

/-- The input context of the file being elaborated, ending at `stop`. -/
def fileInput (stop : String.Pos.Raw) : CoreM Parser.InputContext := do
  let fileMap ← getFileMap
  let source := fileMap.source
  if h : stop ≤ source.rawEndPos then
    return .mk source (← getFileName) stop h fileMap
  throwError "position {stop} is past the end of the file"

/-- Where the first token at or after `pos` begins: past whitespace and comments, as Lean's
lexer skips them. -/
def nextToken (pos : String.Pos.Raw) : CoreM String.Pos.Raw := do
  let env ← getEnv
  let input ← fileInput (← getFileMap).source.rawEndPos
  let s := Parser.whitespace.run input { env, options := ← getOptions } (Parser.getTokenTable env)
    ((Parser.mkParserState input.inputString).setPos pos)
  return s.pos

/-- The syntax kind of a sentence that opens a scope with its block beneath it
(`Arta.scopedSentence`, ArtaReader/Sentence.lean). -/
def scopedKind : Name := `Arta.scopedSentence

/-- The sentences of a tactic block, in order. A sentence that opens a scope with its block
indented beneath it (`scopedKind`) is the opening sentence, then the block's sentences: the proof
means what the same sentences mean flat, and every reader of a proof's sentences reads them so. -/
partial def sentencesOf (stx : Syntax) : List Syntax :=
  if (stx.find? (·.isOfKind ``Arta.ProofParts.blocks)).isSome then
    (ProofParts.sentences stx).toList.flatMap flatten
  else if stx.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented then
    stx[0].getSepArgs.toList.flatMap flatten
  else if stx.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then
    stx[1].getSepArgs.toList.flatMap flatten
  else stx.getArgs.toList.flatMap sentencesOf
where
  /-- A block's item: itself, or a scoped sentence's opener and then its block's sentences. -/
  flatten (item : Syntax) : List Syntax :=
    if item.isOfKind scopedKind then item[0] :: sentencesOf item[1] else [item]

/-- The items of a tactic block, in order, each a sentence or a scoped sentence whole: what the
elaborator runs one by one, as it runs a proof's own items, so that a scope nested in a block is
elaborated as the scoped sentence it is (`ArtaReader.Scopes`). Every other reader reads the sentences
flat (`sentencesOf`). -/
partial def itemsOf (stx : Syntax) : List Syntax :=
  if (stx.find? (·.isOfKind ``Arta.ProofParts.blocks)).isSome then sentencesOf stx
  else if stx.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented then stx[0].getSepArgs.toList
  else if stx.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then stx[1].getSepArgs.toList
  else stx.getArgs.toList.flatMap itemsOf

/-- The sentences from `start` to `stop`, one level of a proof, read again by Lean's parser as
the proof's own were read: a part's sentences after its label's, which no syntax the elaborator
holds contains. -/
def sentencesBetween (start stop : String.Pos.Raw) : CoreM (List Syntax) := do
  if stop ≤ start then return []
  let env ← getEnv
  let input ← fileInput stop
  let context : Parser.ParserModuleContext :=
    { env, options := ← getOptions, currNamespace := ← getCurrNamespace,
      openDecls := ← getOpenDecls }
  let s := Parser.Tactic.tacticSeq1Indented.fn.run input context (Parser.getTokenTable env)
    ((Parser.mkParserState input.inputString).setPos start)
  if s.hasError then
    throwError "the sentences from line {(← getFileMap).toPosition start |>.line} do not read \
      again as they were read: {s.toErrorMsg input}"
  return sentencesOf s.stxStack.back

/-- Which earlier block a replay names. -/
inductive Reference where
  /-- `Similarly`, `By symmetry`: the block just completed at the sentence's level. -/
  | previous
  /-- `As in (A)`, `By the argument for 6.3`: the latest block labeled so. -/
  | named (label : Name)

/--
The index among `completed` of the block a replay at `sentence` names (`reference`), the blocks
`opened` being those the replay is in. A block named by its label is the latest labeled so. The
block just completed is the one whose text ends where the sentence's line begins, nothing but
whitespace and comments between, at the sentence's level, its line's indentation; or, if the
sentence is the first of a block, the one that ends so before that block opens, at that block's
level. Of several, as a part whose last sentence opens a block at the part's level, the
outermost, which opens first.
-/
def find? (completed opened : Array Site) (reference : Reference) (sentence : String.Pos.Raw) :
    CoreM (Option Nat) := do
  match reference with
  | .named label =>
    return (completed.zipIdx.filter (·.1.label? == some label)).back?.map (·.2)
  | .previous =>
    let fileMap ← getFileMap
    let (opening, indent) := match opened.find? (·.first == sentence) with
      | some block => (block.opening, block.indent)
      | none => lineOpening fileMap sentence
    let mut found : Option Nat := none
    for (site, i) in completed.zipIdx do
      unless site.indent == indent && (← nextToken site.stop) == opening do continue
      if found.all (site.sentence < completed[·]!.sentence) then found := some i
    return found

/-! ## The elaborator's record -/

/-- A block the elaborator has completed: where it is, its sentences, and the goal they
proved, whose context is the block's and whose type is its conclusion. A part's sentences after
its label's line are read from the source when a replay needs them (`more?`). -/
structure Completed where
  site : Site
  sentences : List Syntax
  /-- Where a part's sentences after its label's line begin and end. -/
  more? : Option (String.Pos.Raw × String.Pos.Raw) := none
  goal : MVarId
  deriving Inhabited

/-- A block's sentences: those it holds, then those read from the source after them. -/
def Completed.allSentences (block : Completed) : CoreM (List Syntax) := do
  match block.more? with
  | none => return block.sentences
  | some (start, stop) => return block.sentences ++ (← sentencesBetween start stop)

/-- A part being proved, which completes when the next part's label begins its goal, `next?`. -/
structure OpenPart where
  site : Site
  /-- The sentence on the label's line, as `(a) Let x ∈ V`, if there is one. -/
  inline? : Option Syntax
  /-- Where the label's sentence ends, after which the part's other sentences begin. -/
  labelEnd : String.Pos.Raw
  goal : MVarId
  /-- The goal the rest of the result is, which the next part's label begins. -/
  next? : Option MVarId
  deriving Inhabited

/-- The blocks of the proof being elaborated, as each completed. -/
initialize completedBlocks : ProofLocal (Array Completed) ← ProofLocal.register #[]

/-- The claims' and cases' blocks being elaborated, innermost last. -/
initialize openBlocks : ProofLocal (Array Site) ← ProofLocal.register #[]

/-- The parts begun and not yet completed. -/
initialize openParts : ProofLocal (Array OpenPart) ← ProofLocal.register #[]

/-- Whether `goal` is the proof's being elaborated: another declaration's goals are gone. -/
def isLive (goal : MVarId) : MetaM Bool :=
  return ((← getMCtx).findDecl? goal).isSome

/-- The blocks this proof has completed. -/
def liveCompleted : MetaM (Array Completed) := do
  (← completedBlocks.get).filterM (isLive ·.goal)

/-- The blocks this proof has open, the parts among them. -/
def liveOpened : MetaM (Array Site) := do
  let parts ← (← openParts.get).filterM (isLive ·.goal)
  return (← openBlocks.get) ++ parts.map (·.site)

/-- The site of a block opened by `sentence`, its first sentence at `first`, ending at `stop`. -/
def siteAt (kind : Kind) (sentence : String.Pos.Raw) (first stop : String.Pos.Raw)
    (label? : Option Name := none) : CoreM Site := do
  let (opening, indent) := lineOpening (← getFileMap) sentence
  return { kind, label?, sentence, opening, indent, first, stop }

/-- The site of the block `block` of the claim or case `sentence`; none for text without
positions, which no replay can name. -/
def blockSite? (kind : Kind) (sentence block : Syntax) : CoreM (Option Site) := do
  let (some start, some first, some stop) := (sentence.getPos?, block.getPos?, sentence.getTailPos?)
    | return none
  return some (← siteAt kind start first stop)

/-- The site of the part `label` that `sentence` begins, its first sentence at `first`, its end
not yet known; none for text without positions. -/
def partSite? (sentence : Syntax) (label : Name) (first : Option String.Pos.Raw) :
    CoreM (Option Site) := do
  let (some start, some first) := (sentence.getPos?, first) | return none
  return some (← siteAt .part start first start label)

/-- Run `k`, the proof of `goal` by `block`, the block of the claim or case `sentence` opens:
open while it runs, and completed after, unless it fails. -/
def withBlock {α : Type} (kind : Kind) (sentence block : Syntax) (goal : MVarId)
    (k : TacticM α) : TacticM α := do
  let some site ← blockSite? kind sentence block | k
  openBlocks.modify (·.push site)
  let result ← try k finally openBlocks.modify (·.filter (·.sentence != site.sentence))
  completedBlocks.modify (·.push { site, sentences := sentencesOf block, goal })
  return result

/-- Begin the part `label`, whose label's sentence is `sentence`, with the sentence `inline?`
on its line, proving `goal`, the rest of the result being `next?`: the part whose rest began
with `previous`, the goal before this label, is completed here. -/
def beginPart (sentence : Syntax) (label : Name) (inline? : Option Syntax) (previous : MVarId)
    (goal : MVarId) (next? : Option MVarId) : TacticM Unit := do
  let some labelEnd := sentence.getTailPos? | return
  let first ← match inline? >>= (·.getPos?) with
    | some first => pure first
    | none => nextToken labelEnd
  let some site ← partSite? sentence label first | return
  let parts ← openParts.get
  if let some done := parts.find? (·.next? == some previous) then
    let more ← nextToken done.labelEnd
    completedBlocks.modify (·.push
      { site := { done.site with stop := site.opening }, sentences := done.inline?.toList,
        more? := some (more, site.opening), goal := done.goal })
  openParts.set ((← parts.filterM (isLive ·.goal)).filter (·.next? != some previous) |>.push
    { site, inline?, labelEnd, goal, next? })

/-- Label the block that `sentence` opens, as `(A) We claim that p` and `(6.3) …` label theirs. -/
def labelBlock (sentence : Syntax) (label : Name) : TacticM Unit := do
  let some start := sentence.getPos? | return
  let blocks ← completedBlocks.get
  if let some i := (blocks.zipIdx.filter (·.1.site.sentence == start)).back?.map (·.2) then
    completedBlocks.set (blocks.modify i fun b => { b with site.label? := some label })

/-- How many replays the sentences being elaborated are inside: a replay elaborates sentences of
the text a second time, as `Similarly` replays a block and `In each case` gives its block for
every case after the first, and what the text's layout says of them was read the first time
(`ArtaReader/Scopes.lean`). -/
initialize replaying : ProofLocal Nat ← ProofLocal.register 0

/-- Run `k`, a replay of sentences the text has already given (`replaying`). -/
def asReplay {α : Type} (k : TacticM α) : TacticM α := do
  replaying.modify (· + 1)
  try k finally replaying.modify (· - 1)

/-- Run `k` with the record of blocks as it is, whatever `k` records: a replay's blocks are
the replayed block's, which no later sentence names. -/
def preservingRecord {α : Type} (k : TacticM α) : TacticM α := do
  let (completed, opened, parts) := (← completedBlocks.get, ← openBlocks.get, ← openParts.get)
  try asReplay k finally
    completedBlocks.set completed
    openBlocks.set opened
    openParts.set parts

end Arta.Blocks
