import ArtaReader.StatementParts
import ArtaReader.AsWritten

/-! The headings of a partitioned proof. Their descriptors are resolved against the obligation,
after parsing; a descriptor cannot accidentally become a Lean term application. -/
namespace Arta.ProofParts
open Lean Parser

/-- The rest of a heading's line, retained with its source range. -/
def descriptorFn : ParserFn := fun c s => Id.run do
  let start := s.pos
  let mut stop := start
  while !c.atEnd stop && String.Pos.Raw.get c.inputString stop != '\n' do
    if (String.Pos.Raw.extract c.inputString stop c.endPos).startsWith "--" then break
    stop := String.Pos.Raw.next c.inputString stop
  let trimmed := AsWritten.trimmedEnd c.inputString start stop
  if trimmed == start then return s.mkError "a part of the obligation"
  return s.setPos trimmed

def descriptor : Parser := { fn := rawFn descriptorFn (trailingWs := true) }

@[combinator_formatter descriptor] def descriptor.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom Name.anonymous
@[combinator_parenthesizer descriptor] def descriptor.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken
attribute [run_parser_attribute_hooks] descriptor

/-- `Proof of A and B`, `Proof that p`, `Base case`, or `Inductive step`. -/
def heading := leading_parser
  (nonReservedSymbol "Proof" >> (nonReservedSymbol "of" <|> nonReservedSymbol "that") >> descriptor) <|>
  (nonReservedSymbol "Base" >> nonReservedSymbol "case") <|>
  (nonReservedSymbol "Inductive" >> nonReservedSymbol "step")

@[combinator_formatter heading] def heading.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitArgs (PrettyPrinter.Formatter.visitAtom Name.anonymous)
@[combinator_parenthesizer heading] def heading.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken
attribute [run_parser_attribute_hooks] heading

/-- One heading and its indented proof, ending at the next heading. -/
def partBlock := leading_parser heading >> Tactic.tacticSeqIndentGt

@[combinator_formatter partBlock] def partBlock.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitArgs (PrettyPrinter.Formatter.visitAtom Name.anonymous)
@[combinator_parenthesizer partBlock] def partBlock.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken
attribute [run_parser_attribute_hooks] partBlock

/-- The whole partition is one tactic, so coverage is checked before any block runs. -/
def blocks := leading_parser
  withPosition (many1 (checkColEq >> partBlock))

@[combinator_formatter blocks] def blocks.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitArgs (PrettyPrinter.Formatter.visitAtom Name.anonymous)
@[combinator_parenthesizer blocks] def blocks.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken
attribute [run_parser_attribute_hooks] blocks

/-- The `(heading, block)` pairs of a partitioned proof (`Arta.ProofParts.blocks`). -/
def partBlocks? (stx : Syntax) : Option (Array (Syntax × Syntax)) :=
  if stx.getKind == ``Arta.ProofParts.blocks then
    some (stx[0].getArgs.map fun part => (part[0], part[1]))
  else none

/-- Readers see the heading as an aim followed by its block's sentences, and a scope's block as its
opener followed by the block's sentences. The first aim retains the complete partition for
independent validation. No source sentence is synthesized. -/
partial def sentences (stx : Syntax) : Array Syntax :=
  if let some partPairs := partBlocks? stx then
    partPairs.zipIdx.flatMap fun ((h, body), i) =>
      #[mkNode `Arta.proofPartAim #[h, if i == 0 then stx[0] else mkNullNode]] ++
        sentences body
  else if stx.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented then
    stx[0].getSepArgs.flatMap sentences
  else if stx.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed then
    stx[1].getSepArgs.flatMap sentences
  -- A scope's opener, then its block's sentences (`Arta.scopedSentence`).
  else if stx.getKind == `Arta.scopedSentence then #[stx[0]] ++ sentences stx[1]
  else if stx.getNumArgs == 1 then sentences stx[0]
  else #[stx]

/-- A definition may declare a single whole obligation, such as its recursion's termination.
The declaration is confined to that written proof's range. -/
structure WholeObligation where
  start : Nat
  stop : Nat
  name : String
  deriving Inhabited

initialize wholeObligations : SimpleScopedEnvExtension WholeObligation (Array WholeObligation) ←
  registerSimpleScopedEnvExtension { addEntry := Array.push, initial := #[] }

def declareWhole {m : Type → Type} [Monad m] [MonadEnv m] (proof : Syntax) (name : String) : m Unit :=
  modifyEnv (wholeObligations.addLocalEntry ·
    ⟨(proof.getPos?.getD 0).byteIdx, (proof.getTailPos?.getD 0).byteIdx, name⟩)

/-- Lean records every function compiled by well-founded recursion. An explicit termination
proof forces that path; nonrecursive equations have no such obligation, even if Lean merely
warned that their `decreasing_by` was unused. -/
def hasTerminationObligation (env : Environment) (names : Array Name) : Bool :=
  names.any fun name => (Lean.Elab.WF.eqnInfoExt.find? env name).isSome

/-- What to do about a recursion that Lean does not see end: a certificate covers a theorem's proof, and a proof of
termination is part of a definition. -/
def recursionAdvice : String :=
  "`check` accepts no proof that a recursion ends. Define the function by one that Lean sees end: each call takes a \
    part of its argument, as `f (n + 1)` by `f n`"

def isPartitioned (proof : Syntax) : Bool :=
  (proof.find? (·.isOfKind ``Arta.ProofParts.blocks)).isSome

end Arta.ProofParts
