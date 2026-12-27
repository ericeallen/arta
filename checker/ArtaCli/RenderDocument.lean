import ArtaCli
import ArtaRender.Document
import ArtaEngine.Modules.Digest
import ArtaReader.AuthorReading
import ArtaReader.Certify.SentenceParts
import ArtaReader.Definitions
import ArtaReader.Structures
import ArtaReader.Theories
import ArtaReader.Setup
import ArtaReader.ProseReason
import ArtaReader.WordFormulas
import ArtaReader.Structure
import ArtaReader.ForEach
import ArtaReader.Formulas
import ArtaReader.Properties
import ArtaReader.Operations
import ArtaReader.Similarly

/-!
# Checker-Written Render Document (`ArtaCli.RenderDocument`)

Builds a verified, byte-exact, linear-size `ArtaRender.Document` (`arta-render-doc/1`) directly
from the parse that `arta-lean check` accepted in the same run, plus the commands that
`arta-lean render` asks: `dev chapters`, `dev render-document` and `dev verify-digests`.
-/

namespace ArtaCli.RenderDocument

open Lean Elab Parser ArtaRender

/-! ## Exhaustive heading kind mapping -/

/-- Total compile-time exhaustive mapping from `Arta.Theorems.HeadingKind` to `ArtaRender.ResultKind`. -/
def ofHeadingKind : Arta.Theorems.HeadingKind → ResultKind
  | .theorem => .theorem
  | .lemma => .lemma
  | .proposition => .proposition
  | .corollary => .corollary
  | .example => .example
  | .exercise => .exercise
  | .conjecture => .conjecture
  | .definition => .definition

/-! ## Raw-byte snippet offset map (LF, CRLF, CRCRLF) -/

/-- Exact mapping between a comment/pattern snippet's CR-free parsed form and its raw UTF-8 bytes.
    Collapses any `\r+\n` sequence (including `\r\n` and `\r\r\n`) to one `\n` so
    `Parser.runParserCategory` (which runs `crlfToLf` internally) is an exact identity on `clean`. -/
structure SnippetMap where
  raw : String
  clean : String
  rawOffsets : Array Nat
  deriving Repr, Inhabited

def SnippetMap.ofRaw (raw : String) : SnippetMap := Id.run do
  let bytes := raw.toUTF8
  let mut out := ByteArray.empty
  let mut offsets : Array Nat := #[]
  let mut i := 0
  while i < bytes.size do
    if bytes[i]! == '\r'.toUInt8 then
      let runStart := i
      let mut j := i
      while j < bytes.size && bytes[j]! == '\r'.toUInt8 do
        j := j + 1
      if j < bytes.size && bytes[j]! == '\n'.toUInt8 then
        out := out.push '\n'.toUInt8
        offsets := offsets.push runStart
        i := j + 1
      else
        out := out.push '\n'.toUInt8
        offsets := offsets.push runStart
        i := j
    else
      out := out.push bytes[i]!
      offsets := offsets.push i
      i := i + 1
  offsets := offsets.push bytes.size
  return { raw, clean := String.fromUTF8! out, rawOffsets := offsets }

def SnippetMap.rawOffset (sm : SnippetMap) (offset : Nat) : Nat :=
  if sm.rawOffsets.isEmpty then 0
  else sm.rawOffsets[min offset (sm.rawOffsets.size - 1)]!

/-! ## Pre-gate module classification -/

inductive ModuleKind where
  | pureAggregator (imports : Array Name)
  | substantive (imports : Array Name) (transcribed : Array Name)
  deriving BEq, Repr

/-- Classify a single-read `SourceSnapshot` header as `.pureAggregator` vs `.substantive` without
    panicking on malformed headers (`"import\n"`), via `ArtaCli.parseFileHeader`. -/
def classifySnapshot (path : System.FilePath) (snapshot : ArtaCli.SourceSnapshot) :
    IO ModuleKind := do
  let (inputCtx, header, parserState, headerMsgs) ←
    ArtaCli.parseFileHeader path snapshot.sourceFile.raw
  if headerMsgs.hasErrors then
    return .substantive #[] #[]
  let imports := (Elab.headerToImports header (includeInit := false)).map (·.module)
  if !imports.isEmpty && inputCtx.atEnd parserState.pos then
    return .pureAggregator imports
  return .substantive imports #[]

/-- Classify a substantive `SourceSnapshot` and discover its `Arta.Prerequisites.transcribedLibraries`
    record via `ArtaCli.discoverTranscribedLibraries` (never discarding header, import, premature
    `#exit`, or `arta_book` errors; reconciled with `ArtaCli.transcribedLibrariesOf`). -/
def classifySnapshotWithTranscribed (path : System.FilePath) (snapshot : ArtaCli.SourceSnapshot)
    (setup : ArtaCli.FileSetup) : IO (Except String ModuleKind) := do
  let (inputCtx, header, parserState, headerMsgs) ←
    ArtaCli.parseFileHeader path snapshot.sourceFile.raw
  if headerMsgs.hasErrors then
    let mut errs : Array String := #[]
    for m in headerMsgs.toList do
      if m.severity == .error then
        errs := errs.push s!"line {m.pos.line}: {← m.data.toString}"
    return .error ("; ".intercalate errs.toList)
  let imports := (Elab.headerToImports header (includeInit := false)).map (·.module)
  if !imports.isEmpty && inputCtx.atEnd parserState.pos then
    return .ok (.pureAggregator imports)
  match ← ArtaCli.discoverTranscribedLibraries path snapshot setup with
  | .ok transcribed => return .ok (.substantive imports transcribed)
  | .error err => return .error err

/-! ## Raw byte slicing and trivia partitioning -/

private def rawSlice (raw : ByteArray) (lo hi : Nat) : String :=
  if lo < hi && hi ≤ raw.size then
    String.fromUTF8! (raw.extract lo hi)
  else ""

private def lineOfRawByte (raw : ByteArray) (offset : Nat) : Nat := Id.run do
  let limit := min offset raw.size
  let mut line := 1
  for i in [:limit] do
    if raw[i]! == '\n'.toUInt8 then line := line + 1
  return line

private def indentOfRawByte (raw : ByteArray) (offset : Nat) : Nat := Id.run do
  let mut i := min offset raw.size
  while i > 0 && raw[i - 1]! != '\n'.toUInt8 do
    i := i - 1
  let mut col := 0
  while i + col < offset && i + col < raw.size && raw[i + col]! == ' '.toUInt8 do
    col := col + 1
  return col

/-- Partition `[lo, hi)` using precomputed comment spans sourced strictly from Lean's original
    token trivia (`ArtaCli.triviaComments`). Never scans raw code, string literals, or quoted
    identifiers. -/
private def partitionByComments (comments : Array (CommentKind × ByteSpan)) (lo hi : Nat) :
    Array (Option CommentKind × ByteSpan) := Id.run do
  if lo ≥ hi then return #[]
  let mut out : Array (Option CommentKind × ByteSpan) := #[]
  let mut cur := lo
  for (ck, span) in comments do
    if span.stop ≤ cur then continue
    if span.start ≥ hi then break
    if cur ≤ span.start && span.stop ≤ hi then
      if cur < span.start then
        out := out.push (none, ⟨cur, span.start⟩)
      out := out.push (some ck, span)
      cur := span.stop
  if cur < hi then
    out := out.push (none, ⟨cur, hi⟩)
  return out

private def isLicenseHeaderText (text : String) : Bool :=
  let body :=
    if text.startsWith "--" then (text.drop 2).toString
    else if text.startsWith "/-" then
      let inner := (text.drop 2).toString
      if inner.endsWith "-/" then (inner.dropEnd 2).toString else inner
    else text
  let low := body.trimAsciiStart.toString.toLower
  low.startsWith "copyright" || low.startsWith "©" || low.startsWith "(c)" ||
    low.startsWith "spdx-" || low.startsWith "licensed under" ||
    low.startsWith "licenced under" || low.startsWith "released under"

/-! ## Environment parser descriptions & FormulaNode lowering -/

/-- Whether `kind` is a non-core `/` infix operator declared in `env`'s `ParserDescr`
    (e.g., `Corpus.Axler.QuotientNotation.«term_/_»`), resolved strictly by `env.find? kind`. -/
private def declaredNonCoreSlashPrec? (env : Environment) (kind : Name) : Option Nat :=
  if kind == `«term_/_» then none
  else match Arta.Definitions.declaredParserOp? env kind with
    | some (.infix "/" prec) => some prec
    | _ => none

/-- Exact normalized byte bounds `[start, stop)` of original (non-synthetic) tokens in `stx`,
    selecting a single branch on `choiceKind` nodes. -/
partial def origBounds? : Syntax → Option (Nat × Nat)
  | .atom (.original _ pos _ endPos) _ =>
    if pos.byteIdx < endPos.byteIdx then some (pos.byteIdx, endPos.byteIdx) else none
  | .ident (.original _ pos _ endPos) .. =>
    if pos.byteIdx < endPos.byteIdx then some (pos.byteIdx, endPos.byteIdx) else none
  | .node _ kind args =>
    if kind == choiceKind && args.size > 0 then
      let chosen := (args.find? fun a => a.getKind == `Corpus.Axler.QuotientNotation.«term_/_»).getD args[0]!
      origBounds? chosen
    else
      args.foldl (init := none) fun acc child =>
        match acc, origBounds? child with
        | none, r => r
        | some a, none => some a
        | some (a1, a2), some (b1, b2) => some (min a1 b1, max a2 b2)
  | _ => none

private def classifySymbolRole (text : String) (parentKind : Name) : SymbolRole × Option Nat :=
  let t := text.trimAscii.toString
  if ["(", "[", "{", "⟨", "⟪", "⦃", "‹", "⌈", "⌊"].contains t then (.openDelim, none)
  else if [")", "]", "}", "⟩", "⟫", "⦄", "›", "⌉", "⌋"].contains t then (.closeDelim, none)
  else if [",", ";", ":", "|"].contains t then (.separator, none)
  else if (bigOperatorPrec? t).isSome || ["∀", "∃", "fun", "↦", "=>", "λ"].contains t then (.binderOp, none)
  else if ["=", "≠", "<", ">", "≤", "≥", "≮", "≯", "≰", "≱", "∈", "∉",
           "⊆", "⊂", "⊇", "⊃", "⊈", "⊄", "⊉", "⊅", "≡", "≢", "≃", "≃*", "≃ₐ",
           "≈", "∼", "∣", "∤", "↔", "→", "→+*", "→ₗ", "→ₐ", "↪", "⇒", "⇔", "⊥", "∥"].contains t then
    let prec? := match t with
      | "=" | "≠" | "<" | ">" | "≤" | "≥" | "≮" | "≯" | "≰" | "≱"
      | "∈" | "∉" | "⊆" | "⊂" | "⊇" | "⊃" | "⊈" | "⊄" | "⊉" | "⊅"
      | "∣" | "∤" | "≡" | "≢" => some 50
      | "↔" => some 20
      | "→" => some 25
      | _ => none
    (.infixRel, prec?)
  else if ["+", "-", "⋅", "*", "/", "^", "•", "∘", "×", "⊗", "⊕", "∪", "∩", "\\", "∧", "∨",
           "⬝ᵥ", "*ᵥ"].contains t then
    if t == "-" && parentKind == `«term-_» then (.prefixOp, some 75)
    else
      let prec? := match t with
        | "∨" => some 30
        | "∧" => some 35
        | "+" | "-" => some 65
        | "⋅" | "*" | "/" => some 70
        | "•" => some 73
        | "^" => some 80
        | "∘" => some 90
        | _ => none
      (.infixOp, prec?)
  else if ["¬", "↑"].contains t then (.prefixOp, some 40)
  else if ["⁻¹", "ᵀ", "ᴴ", "ˣ", "∗"].contains t then (.postfixOp, some 1024)
  else if ["let", "in", "match", "with", "if", "then", "else", "by", "where", "have", "show",
           "do", "of", "such", "that", "for", "all", "there", "exists", "is", "not", "and", "or",
           "iff"].contains t then (.keyword, none)
  else (.other, none)

/-- Whether `stx` is a word of a form, as `is` and `basis` are in `v is a basis`: two letters or more that the
    grammar reads as they stand. -/
private def isSpelledWord (stx : Syntax) : Bool :=
  stx.isAtom && stx.getAtomVal.length > 1 && stx.getAtomVal.all Char.isAlpha

private def knownInfixSpec? (kind : Name) : Option (String × Nat) :=
  match kind with
  | `«term_=_» => some ("=", 50)
  | `«term_≠_» => some ("≠", 50)
  | `«term_<_» => some ("<", 50)
  | `«term_>_» => some (">", 50)
  | `«term_≤_» => some ("≤", 50)
  | `«term_≥_» => some ("≥", 50)
  | `«term_∈_» => some ("∈", 50)
  | `«term_∉_» => some ("∉", 50)
  | `«term_⊆_» => some ("⊆", 50)
  | `«term_⊂_» => some ("⊂", 50)
  | `«term_⊇_» => some ("⊇", 50)
  | `«term_⊃_» => some ("⊃", 50)
  | `«term_∣_» => some ("∣", 50)
  | `«term_∤_» => some ("∤", 50)
  | `«term_⊈_» => some ("⊈", 50)
  | `«term_⊄_» => some ("⊄", 50)
  | `«term_⊉_» => some ("⊉", 50)
  | `«term_⊅_» => some ("⊅", 50)
  | `«term_≮_» => some ("≮", 50)
  | `«term_≯_» => some ("≯", 50)
  | `«term_≰_» => some ("≰", 50)
  | `«term_≱_» => some ("≱", 50)
  | `«term_↔_» => some ("↔", 20)
  | `«term_∨_» => some ("∨", 30)
  | `«term_∧_» => some ("∧", 35)
  | `«term_+_» => some ("+", 65)
  | `«term_-_» => some ("-", 65)
  | `Arta.«term_⋅_» => some ("⋅", 70)
  | `«term_*_» => some ("*", 70)
  | `«term_•_» => some ("•", 73)
  | `«term_∘_» => some ("∘", 90)
  | `«term_×_» => some ("×", 35)
  | `«term_∪_» => some ("∪", 65)
  | `«term_∩_» => some ("∩", 70)
  | `«term_\_» => some ("\\", 70)
  | _ => none

private def isExactPostfixScriptKind (kind : Name) : Bool :=
  kind == `«term_⁻¹» ||
  kind == `«term_ˣ» ||
  kind == `«term_ᶜ» ||
  kind == `Matrix.«term_ᵀ» ||
  kind == `DMatrix.«term_ᵀ» ||
  kind == `Matrix.SpecialLinearGroup.«term_ᵀ» ||
  kind == `SpecialLinearGroup.«term_ᵀ» ||
  kind == `Matrix.«term_ᴴ» ||
  kind == `Submodule.«term_ᗮ» ||
  kind == `ClosedSubmodule.«term_ᗮ» ||
  kind == `Computability.«term_∗» ||
  kind == `InnerProduct.«term_†» ||
  kind == `LinearPMap.«term_†» ||
  kind == `nonZeroDivisors.«term_⁰» ||
  kind == `Ring.«term_⁻¹ʳ»

private def restrictionSpec? (kind : Name) : Option (String × Nat) :=
  match kind with
  | `Corpus.Axler.«term_|___» => some ("|_", 80)
  | `AlgebraicGeometry.«term_|__» => some ("|_", 80)
  | `Matroid.«term_↾_» => some ("↾", 65)
  | _ => none

private def isExactQuantKind (kind : Name) : Bool :=
  kind == ``Lean.Parser.Term.forall ||
  kind == ``Lean.Parser.Term.fun ||
  kind == ``Lean.Parser.Term.basicFun ||
  kind == `«term∃_,_» ||
  kind == `«termExists_,_» ||
  kind == `Lean.«term∀__,_» ||
  kind == `Lean.«term∃__,_» ||
  kind == `Mathlib.Notation.«term∃!_,_» ||
  kind == `«termΣ_,_» ||
  kind == `PiNotation.piNotation ||
  kind == `«term∑'[_]_,_» ||
  kind == `«term∏'[_]_,_» ||
  kind == `«term∑ᶠ_,_» ||
  kind == `«term∏ᶠ_,_» ||
  kind == `Set.«term⋃₀_» ||
  kind == `Set.«term⋂₀_» ||
  kind == `MeasureTheory.«term∫_,_∂_» ||
  kind == `Filter.«term∀ᶠ_In_,_» ||
  kind == `Filter.«term∃ᶠ_In_,_»

private def isExactSetBuilderKind (kind : Name) : Bool :=
  kind == `Lean.Parser.Term.subtype ||
  kind == `Mathlib.Meta.setBuilder ||
  kind == `Mathlib.Meta.«term{_|_}» ||
  kind == `Mathlib.Meta.«term{_|_}_1» ||
  kind == `«term{_:_//_}»

private def coeSymbol? (kind : Name) : Option String :=
  match kind with
  | `coeNotation => some "↑"
  | `coeFunNotation => some "⇑"
  | `coeSortNotation => some "↥"
  | _ => none

private def isExactRingArrowKind (kind : Name) : Bool :=
  kind == `«term_→+*_» ||
  kind == `«term_→+*o_» ||
  kind == `«term_→+*ᵍ_» ||
  kind == `«term_→ₗ[_]_» ||
  kind == `«term_→ₗc[_]_» ||
  kind == `«term_→ₗc_» ||
  kind == `«term_→ₐ[_]_» ||
  kind == `«term_→ₐ_» ||
  kind == `«term_→ₐc[_]_» ||
  kind == `«term_→ₐc_» ||
  kind == `«term_≃*_» ||
  kind == `«term_≃*o_» ||
  kind == `«term_≃ₐ[_]_» ||
  kind == `«term_≃ₐc[_]_» ||
  kind == `Function.«term_↪_»

private def isExactDelimKind (kind : Name) : Bool :=
  kind == `«term{_}» ||
  kind == `«term{}» ||
  kind == `«term[_]» ||
  kind == `«term⟨_,⟩» ||
  kind == `«term‖_‖» ||
  kind == `«term|___|» ||
  kind == `Corpus.Axler.«term⟪_,_⟫_1» ||
  kind == `InnerProductSpace.«term⟪_,_⟫__» ||
  kind == `RealInnerProductSpace.«term⟪_,_⟫» ||
  kind == `ComplexInnerProductSpace.«term⟪_,_⟫»

private def classifyCompoundKind (env : Environment) (kind : Name) (forceSlashInfix : Bool) :
    FormulaNodeKind × Option String × Option Nat :=
  if let some prec := declaredNonCoreSlashPrec? env kind then
    (.infix, some "/", some prec)
  else if kind == `«term_/_» then
    if forceSlashInfix then (.infix, some "/", some 70)
    else (.div, some "/", some 70)
  else if kind == ``Lean.Parser.Term.app then (.app, none, none)
  else if kind == ``Lean.Parser.Term.arrow || kind == ``Lean.Parser.Term.depArrow then
    (.infix, some "→", some 25)
  else if kind == `«term_^_» then (.pow, some "^", some 80)
  else if kind == `Set.term_''_ then (.image, some "''", none)
  else if kind == ``Lean.Parser.Term.paren then (.paren, none, none)
  else if kind == ``Lean.Parser.Term.typeAscription then (.ascribe, some ":", none)
  else if kind == ``Lean.Parser.Term.byTactic || kind == ``Lean.Parser.Tactic.tacticSeq ||
          kind == ``Lean.Parser.Tactic.tacticSeq1Indented then (.tacticBlock, none, none)
  else if kind == ``Lean.Parser.Term.match then (.matchExpr, none, none)
  else if kind == ``Lean.Parser.Term.let || kind == ``Lean.Parser.Term.have then (.letExpr, none, none)
  else if isExactQuantKind kind then (.quant, none, none)
  else if isExactSetBuilderKind kind then (.setBuilder, none, none)
  else if let some coeSym := coeSymbol? kind then (.coe, some coeSym, none)
  else if isExactPostfixScriptKind kind then (.postfixScript, none, none)
  else if let some (sym, prec) := restrictionSpec? kind then (.restriction, some sym, some prec)
  else if isExactRingArrowKind kind then (.ringArrow, none, none)
  else if isExactDelimKind kind then (.delim, none, none)
  else if kind == `«term-_» then (.prefix, some "-", some 75)
  else if kind == `«term¬_» then (.prefix, some "¬", some 40)
  else if kind == `«term!_» then (.prefix, some "!", some 40)
  else match knownInfixSpec? kind with
    | some (sym, prec) => (.infix, some sym, some prec)
    | none =>
      match Arta.Definitions.declaredParserOp? env kind with
      | some (.infix sym prec) => (.infix, some sym, some prec)
      | _ => (.group, none, none)

/-- Where a notation writes a big operator: its sign, and the bytes at which the sign starts, the range ends
    and the body ends. -/
private structure WrittenOperator where
  sign : String
  start : Nat
  rangeStop : Nat
  stop : Nat

/-- The big operator that a notation writes, given the parsed notation's arguments. Among the notation's own
    tokens stand one sign of `bigOperators`, then a range, one comma and one body; only words may stand before
    the sign and after the body, as in `the series ∑ n ≥ 1, a n converges`. A notation of any other shape is no
    big operator, and the page shows each of its signs as itself. Books declare ranges of their own, so the
    tokens decide, and not the syntax kind, as it does for every other kind of node. -/
private def bigOperator? (args : Array Syntax) : Option WrittenOperator := do
  let token? : Syntax → Option String
    | .atom _ text => some text.trimAscii.toString
    | _ => none
  let isSign (arg : Syntax) := (token? arg).any (bigOperatorPrec? · |>.isSome)
  let isComma (arg : Syntax) := token? arg == some ","
  let isWord (arg : Syntax) := (token? arg).any fun t => t.all fun c => c.isAlpha || c == ' '
  guard (args.any isSign)
  let written := args.toList.filter (origBounds? · |>.isSome)
  let (before, rest) := written.span (!isSign ·)
  let sign :: rest := rest | none
  let (range, rest) := rest.span (!isComma ·)
  let comma :: body :: after := rest | none
  guard (before.all isWord && !range.isEmpty && after.all isWord)
  guard !((range ++ body :: after).any fun arg => isSign arg || isComma arg)
  return {
    sign := ← token? sign, start := (← origBounds? sign).1
    rangeStop := (← origBounds? comma).1, stop := (← origBounds? body).2 }

/-- The page sets the range of a big operator as one row of signs, in the order typed. So a
    comparison that stands in such a row is a run of signs and no node of its own, whichever way Lean grouped
    them: the range `1 ≤ n ≤ y` is five signs to a book's own notation, and `1 ≤ (n ≤ y)` to Mathlib's. -/
private def nodeKindOf (env : Environment) (kind : Name) (forceSlashInfix inRow : Bool) :
    FormulaNodeKind × Option String × Option Nat :=
  let classified := classifyCompoundKind env kind forceSlashInfix
  match classified with
  | (.infix, _, some 50) => if inRow then (.group, none, none) else classified
  | _ => classified

/-- Which parts of a notation stand in such a row: those in the range of its own big operator, or all of them
    if the notation stands in a row and is itself a run of signs. An integral's range is no row, since the page
    sets its limits one by one. -/
private def partsInRow (env : Environment) (kind : Name) (args : Array Syntax) (inRow : Bool) : Syntax → Bool :=
  match bigOperator? args with
  | some written => fun part => written.sign != "∫" && (origBounds? part).any (·.2 ≤ written.rangeStop)
  | none => fun _ => inRow && (nodeKindOf env kind false inRow).1 == .group

/-- `node`, lowered from the notation `args`, with the big operator that the notation writes, if it writes one,
    as a node of its own. Any words around it stay with `node`. -/
private def nameBigOperator (mapPos : Nat → Nat) (args : Array Syntax) (node : FormulaNode) : FormulaNode :=
  match node, bigOperator? args with
  | .node span _ _ _ children, some written =>
    let own : ByteSpan := ⟨mapPos written.start, mapPos written.stop⟩
    let operator : FormulaNode := .node own .bigOperator (some written.sign) (bigOperatorPrec? written.sign)
      (children.filter fun child => own.start ≤ child.span.start && child.span.stop ≤ own.stop)
    if own == span then operator
    else .node span .group none none <|
      (children.filter (·.span.stop ≤ own.start)).push operator ++ children.filter (own.stop ≤ ·.span.start)
  | _, _ => node

/-- Formatter-sensitive classification of a syntax node: every node kind
    on which the formatter may add or drop a parenthesis, reorder (`EuclideanTuple`), or change
    `--table` `#^` parenthesization via precedence. -/
inductive FormatterSensitiveTag where
  | pow
  | image
  | postfixScript
  | restriction
  | app
  | paren
  | proj
  | quant
  | letExpr
  | matchExpr
  | ascribe
  | coe
  | ringArrow
  | bigOperator
  | prec (p : Nat)
  | neutral
  deriving BEq, Repr

/-- Formatter-sensitive tag of one syntax node. `div` vs `infix` with identical `--table`
    precedence (e.g., `Corpus.Axler.QuotientNotation.«term_/_»` vs `«term_/_»`, both `prec = 70`)
    map to the same `.prec 70` tag because neither adds/drops parentheses or reorders. -/
def sensitiveTagOf (env : Environment) (stx : Syntax) (inRow : Bool := false) : FormatterSensitiveTag :=
  match stx with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Term.proj && args.size == 3 then .proj
    else if (bigOperator? args).isSome then .bigOperator
    else
      let (nk, _, prec?) := nodeKindOf env kind false inRow
      match nk with
      | .pow => .pow
      | .image => .image
      | .postfixScript => .postfixScript
      | .restriction => .restriction
      | .app => .app
      | .paren => .paren
      | .quant => .quant
      | .letExpr => .letExpr
      | .matchExpr => .matchExpr
      | .ascribe => .ascribe
      | .coe => .coe
      | .ringArrow => .ringArrow
      | .propArrow => .prec 25
      | .infix | .prefix | .div =>
        match prec? with
        | some p => .prec p
        | none => .neutral
      | .bigOperator => .bigOperator
      | .delim | .setBuilder | .tacticBlock | .group => .neutral
  | _ => .neutral

private partial def sensitiveProfile (env : Environment) (stx : Syntax) (inRow : Bool := false) :
    Array (Option (Nat × Nat) × FormatterSensitiveTag) :=
  match stx with
  | .node _ kind args =>
    if kind == choiceKind then
      match args.toList with
      | first :: _ => sensitiveProfile env first inRow
      | [] => #[]
    else
      let tag := sensitiveTagOf env stx inRow
      let here := if tag == .neutral then #[] else #[(origBounds? stx, tag)]
      let standsInRow := partsInRow env kind args inRow
      args.foldl (init := here) fun acc child => acc ++ sensitiveProfile env child (standsInRow child)
  | _ => #[]

/-- Whether a `choiceKind` node's branches disagree on any formatter-sensitive kind or `--table`
    precedence. -/
def choiceBranchesConflict (env : Environment) (args : Array Syntax) : Bool :=
  match args.toList with
  | [] | [_] => false
  | first :: rest =>
    let base := sensitiveProfile env first
    rest.any fun other => sensitiveProfile env other != base

/-- Whether `stx` contains any `choiceKind` node whose branches disagree on a formatter-sensitive
    kind or `--table` precedence. -/
partial def hasConflictingChoice (env : Environment) (stx : Syntax) : Bool :=
  match stx with
  | .node _ kind args =>
    if kind == choiceKind then
      choiceBranchesConflict env args || args.any (hasConflictingChoice env)
    else
      args.any (hasConflictingChoice env)
  | _ => false

private def formulaTriviaNodes (raw : ByteArray) (comments : Array (CommentKind × ByteSpan))
    (lo hi : Nat) : Array FormulaNode :=
  (partitionByComments comments lo hi).map fun (ck?, span) =>
    match ck? with
    | some ck => .comment span ck
    | none =>
      if isAllAsciiWs raw span.start span.stop then .whitespace span
      else .symbol span .other none

/-- Lower a Lean `Syntax` term into a byte-exact `FormulaNode` covering `[targetLo, targetHi)`.
    Resolves `choiceKind` to a single branch; preserves ambiguous slashes as `.infix`;
    emits `.rawSource` (unclassified source) if any `choiceKind` branch disagrees on a
    formatter-sensitive kind or `--table` precedence; preserves comments and
    whitespace inside formulas using Lean's original token trivia only. `inRow` says that `stx` stands in a
    range that is one row of signs (`partsInRow`), and `besideWord` that a word stands beside it in its form
    (`isSpelledWord`): a single letter there is the article of `v is a basis`, a word as well, while one that stands
    alone may be a constant's sign. -/
partial def lowerFormula (env : Environment) (raw : ByteArray)
    (comments : Array (CommentKind × ByteSpan)) (mapPos : Nat → Nat)
    (inTactic : Bool) (forceSlashInfix : Bool) (parentKind : Name)
    (stx : Syntax) (checkChoices : Bool := true) (inRow : Bool := false) (besideWord : Bool := false) :
    Option FormulaNode :=
  if checkChoices && hasConflictingChoice env stx then
    match origBounds? stx with
    | some (p, e) =>
      let lo := mapPos p; let hi := mapPos e
      if lo < hi && hi ≤ raw.size then some (.rawSource ⟨lo, hi⟩) else none
    | none => none
  else
  match stx with
  | .missing => none
  | .atom (.original _ pos _ endPos) text =>
    let lo := mapPos pos.byteIdx
    let hi := mapPos endPos.byteIdx
    if lo < hi && hi ≤ raw.size then
      let (role, prec?) := classifySymbolRole text parentKind
      let prec? := match Arta.Definitions.declaredParserOp? env parentKind with
        | some (.infix _ p) => some p
        | _ => prec?
      let sign := text.trimAscii.toString
      let role :=
        if sign == "/" && (forceSlashInfix || (declaredNonCoreSlashPrec? env parentKind).isSome) then .infixOp
        else if besideWord && sign.length == 1 && sign.all Char.isAlpha then .keyword
        else role
      some (.symbol ⟨lo, hi⟩ role prec?)
    else none
  | .atom .. => none
  | .ident (.original _ pos _ endPos) _ val _ =>
    let lo := mapPos pos.byteIdx
    let hi := mapPos endPos.byteIdx
    if lo < hi && hi ≤ raw.size then
      let slice := rawSlice raw lo hi
      let quoted := slice.startsWith "«"
      some (.ident ⟨lo, hi⟩ val.eraseMacroScopes.toString quoted inTactic)
    else none
  | .ident .. => none
  | .node _ kind args =>
    -- Single-branch `choiceKind` resolution
    if kind == choiceKind then
      if args.isEmpty then none
      else
        match args.find? (fun a => (declaredNonCoreSlashPrec? env a.getKind).isSome) with
        | some nonCoreSlash =>
          lowerFormula env raw comments mapPos inTactic true parentKind nonCoreSlash (checkChoices := false)
            (inRow := inRow)
        | none =>
          lowerFormula env raw comments mapPos inTactic forceSlashInfix parentKind args[0]! (checkChoices := false)
            (inRow := inRow)
    else if kind == numLitKind || kind == scientificLitKind then
      match origBounds? stx with
      | some (p, e) =>
        let lo := mapPos p; let hi := mapPos e
        if lo < hi && hi ≤ raw.size then some (.num ⟨lo, hi⟩) else none
      | none => none
    else if kind == strLitKind then
      match origBounds? stx with
      | some (p, e) =>
        let lo := mapPos p; let hi := mapPos e
        if lo < hi && hi ≤ raw.size then
          some (.str ⟨lo, hi⟩ (stx.isStrLit?.getD (rawSlice raw lo hi)))
        else none
      | none => none
    else if kind == charLitKind then
      match origBounds? stx with
      | some (p, e) =>
        let lo := mapPos p; let hi := mapPos e
        if lo < hi && hi ≤ raw.size then
          let v := (stx.isCharLit?.map toString).getD (rawSlice raw lo hi)
          some (.char ⟨lo, hi⟩ v)
        else none
      | none => none
    else if kind == ``Lean.Parser.Term.quotedName || kind == ``Lean.Parser.Term.doubleQuotedName then
      match origBounds? stx with
      | some (p, e) =>
        let lo := mapPos p; let hi := mapPos e
        if lo < hi && hi ≤ raw.size then
          let nm := (args.findSome? fun a => if a.isIdent then some a.getId.toString else none).getD
            (rawSlice raw lo hi)
          some (.quotedName ⟨lo, hi⟩ nm)
        else none
      | none => none
    else if kind == ``Lean.Parser.Term.proj && args.size == 3 then
      match origBounds? stx, origBounds? args[0]!, origBounds? args[1]!, origBounds? args[2]! with
      | some (p, e), some (tLo, tHi), some (dotLo, _), some (fLo, fHi) =>
        let lo := mapPos p; let hi := mapPos e
        let rDotLo := mapPos dotLo; let rFHi := mapPos fHi
        let rFLo := mapPos fLo
        let rTLo := mapPos tLo; let rTHi := mapPos tHi
        if lo < hi && rTLo == lo && rTHi ≤ rDotLo && rDotLo < rFHi && rFHi == hi then
          match lowerFormula env raw comments mapPos inTactic forceSlashInfix kind args[0]! (checkChoices := false) with
          | some targetNode =>
            let fieldText := rawSlice raw rFLo rFHi
            -- The parser's field-index kind, not the field's digits.
            let numeric := args[2]!.isOfKind fieldIdxKind
            let children := #[targetNode] ++ formulaTriviaNodes raw comments rTHi rDotLo ++
              #[.proj ⟨rDotLo, rFHi⟩ fieldText numeric]
            some (.node ⟨lo, hi⟩ .group none none children)
          | none => none
        else none
      | _, _, _, _ => none
    else
      match origBounds? stx with
      | none => none
      | some (p, e) =>
        let lo := mapPos p; let hi := mapPos e
        if !(lo < hi && hi ≤ raw.size) then none
        else Id.run do
          let childInTactic := inTactic || kind == ``Lean.Parser.Term.byTactic ||
            kind == ``Lean.Parser.Tactic.tacticSeq || kind == ``Lean.Parser.Tactic.tacticSeq1Indented
          let (nodeKind, op?, prec?) := nodeKindOf env kind forceSlashInfix inRow
          let standsInRow := partsInRow env kind args inRow
          let besideWord := args.any isSpelledWord
          let childForceSlash := forceSlashInfix || (declaredNonCoreSlashPrec? env kind).isSome
          let mut rawChildren : Array FormulaNode := #[]
          for arg in args do
            if let some child := lowerFormula env raw comments mapPos childInTactic childForceSlash kind arg
                (checkChoices := false) (inRow := standsInRow arg) (besideWord := besideWord) then
              rawChildren := rawChildren.push child
          -- Unwrap transparent single-child nullKind / paren-less wrappers spanning the exact same range
          if kind == nullKind && rawChildren.size == 1 && rawChildren[0]!.span == ⟨lo, hi⟩ then
            return some rawChildren[0]!
          else if rawChildren.isEmpty then
            return some (.symbol ⟨lo, hi⟩ .other none)
          else
            let mut filled : Array FormulaNode := #[]
            let mut cur := lo
            for child in rawChildren do
              let cs := child.span
              if cs.start < cur || cs.stop > hi then continue
              if cur < cs.start then
                filled := filled ++ formulaTriviaNodes raw comments cur cs.start
              filled := filled.push child
              cur := cs.stop
            if cur < hi then
              filled := filled ++ formulaTriviaNodes raw comments cur hi
            if filled.size == 1 && nodeKind == .group && filled[0]!.span == ⟨lo, hi⟩ then
              return some filled[0]!
            else
              return some (nameBigOperator mapPos args (.node ⟨lo, hi⟩ nodeKind op? prec? filled))

/-- Wrap `node` with any leading/trailing whitespace/comment trivia so the returned `FormulaNode`
    covers `[lo, hi)` exactly. Unclassified `.rawSource` stays unclassified across `[lo, hi)`. -/
private def padFormulaToSpan (raw : ByteArray) (comments : Array (CommentKind × ByteSpan))
    (lo hi : Nat) (node : FormulaNode) : FormulaNode :=
  match node with
  | .rawSource _ => .rawSource ⟨lo, hi⟩
  | _ =>
    let s := node.span
    if s.start == lo && s.stop == hi then node
    else
      let pre := if lo < s.start then formulaTriviaNodes raw comments lo s.start else #[]
      let post := if s.stop < hi then formulaTriviaNodes raw comments s.stop hi else #[]
      .node ⟨lo, hi⟩ .group none none (pre ++ #[node] ++ post)

/-! ## Comment & docstring backquoted span parsing -/

private def greekNames : Array String :=
  #["alpha", "beta", "gamma", "delta", "epsilon", "zeta", "eta", "theta", "iota", "kappa",
    "lambda", "mu", "nu", "xi", "omicron", "pi", "rho", "sigma", "tau", "upsilon", "phi",
    "chi", "psi", "omega"]

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '.'

private def isCodeSpan (s : String) : Bool :=
  let trimmed := s.trimAscii.toString
  if trimmed.isEmpty || trimmed == "^" then true
  else if [".lean", ".py", ".toml", ".json", ".html", ".tex", ".md"].any (fun ext =>
      trimmed.endsWith ext || trimmed.contains (ext ++ ":")) then true
  else if trimmed.endsWith "/" && !trimmed.contains ' ' && trimmed.length > 1 then true
  else if ["arta ", "arta-lean ", "lake ", "python ", "python3 ", "git "].any (trimmed.startsWith ·) then true
  else
    let chars := trimmed.toList
    match chars with
    | [] => true
    | c :: rest =>
      if (c.isAlpha || c == '_') && rest.all isIdentChar then
        trimmed.contains '.' || trimmed.contains '_' || greekNames.contains trimmed
      else false

private def isCommentTexSpan (s : String) : Bool := Id.run do
  let bytes := s.toUTF8
  let mut i := 0
  while i + 1 < bytes.size do
    if bytes[i]! == '\\'.toUInt8 then
      let b := bytes[i + 1]!
      if ('A'.toUInt8 ≤ b && b ≤ 'Z'.toUInt8) || ('a'.toUInt8 ≤ b && b ≤ 'z'.toUInt8) then
        return true
    i := i + 1
  return false

/-- A comment formula: its tree, and each syntax tree it lowered as a formula entry with the map
    from that tree's positions to raw bytes (the choice counter counts these). -/
structure CommentFormula where
  tree : FormulaNode
  entries : Array (Syntax × (Nat → Nat))

/-- Parse a backquoted comment interior using `env` via direct `term`, `fun <s >` (unwrapped),
    or `(<s >)` type ascription with non-empty type slot (unwrapped), rebasing every byte via
    `SnippetMap`. -/
private def tryParseCommentFormula (env : Environment) (raw : ByteArray)
    (sm : SnippetMap) (innerStart innerStop : Nat) : Option CommentFormula :=
  let cleanLen := sm.clean.utf8ByteSize
  let mapDirect (p : Nat) : Nat := innerStart + sm.rawOffset p
  -- 1. Direct term
  match Parser.runParserCategory env `term sm.clean "<comment>" with
  | .ok stx =>
    let stxComments := ArtaCli.triviaComments env raw mapDirect #[stx]
    match lowerFormula env raw stxComments mapDirect false false .anonymous stx with
    | some tree => some ⟨padFormulaToSpan raw stxComments innerStart innerStop tree, #[(stx, mapDirect)]⟩
    | none => none
  | .error _ =>
    -- 2. Maps-to: `fun <s>` unwrapped to `Lean.Parser.Term.basicFun`
    match Parser.runParserCategory env `term ("fun " ++ sm.clean) "<comment>" with
    | .ok stx =>
      if stx.isOfKind ``Lean.Parser.Term.fun && stx.getNumArgs ≥ 2 &&
          stx[1].isOfKind ``Lean.Parser.Term.basicFun then
        match origBounds? stx[1] with
        | some (bLo, bHi) =>
          if 4 ≤ bLo && bHi ≤ 4 + cleanLen then
            let mapFun (p : Nat) : Nat := innerStart + sm.rawOffset (p - 4)
            let stxComments := ArtaCli.triviaComments env raw mapFun #[stx[1]]
            match lowerFormula env raw stxComments mapFun false false .anonymous stx[1] with
            | some tree => some ⟨padFormulaToSpan raw stxComments innerStart innerStop tree, #[(stx, mapFun)]⟩
            | none => none
          else none
        | none => none
      else none
    | .error _ =>
      -- 3. Type ascription: `(<s>)` with non-empty type slot (`!stx[3].getArgs.isEmpty`)
      match Parser.runParserCategory env `term ("(" ++ sm.clean ++ ")") "<comment>" with
      | .ok stx =>
        if stx.isOfKind ``Lean.Parser.Term.typeAscription && stx.getNumArgs == 5 &&
            !stx[3].getArgs.isEmpty then
          match origBounds? stx[1], origBounds? stx[2], origBounds? stx[3] with
          | some (lhsLo, _), some (_, _), some (_, rhsHi) =>
            if 1 ≤ lhsLo && rhsHi ≤ 1 + cleanLen then
              let mapParen (p : Nat) : Nat := innerStart + sm.rawOffset (p - 1)
              let stxComments := ArtaCli.triviaComments env raw mapParen #[stx[1], stx[2], stx[3]]
              let c1? := lowerFormula env raw stxComments mapParen false false ``Lean.Parser.Term.typeAscription stx[1]
              let c2? := lowerFormula env raw stxComments mapParen false false ``Lean.Parser.Term.typeAscription stx[2]
              let c3? := lowerFormula env raw stxComments mapParen false false ``Lean.Parser.Term.typeAscription stx[3]
              match c1?, c2?, c3? with
              | some n1, some n2, some n3 =>
                let entries := #[(stx, mapParen)]
                if (n1 matches .rawSource _) || (n2 matches .rawSource _) || (n3 matches .rawSource _) then
                  some ⟨.rawSource ⟨innerStart, innerStop⟩, entries⟩
                else
                let s1 := n1.span; let s2 := n2.span; let s3 := n3.span
                if innerStart ≤ s1.start && s1.stop ≤ s2.start && s2.stop ≤ s3.start && s3.stop ≤ innerStop then
                  let children :=
                    (if innerStart < s1.start then formulaTriviaNodes raw stxComments innerStart s1.start else #[]) ++
                    #[n1] ++
                    (if s1.stop < s2.start then formulaTriviaNodes raw stxComments s1.stop s2.start else #[]) ++
                    #[n2] ++
                    (if s2.stop < s3.start then formulaTriviaNodes raw stxComments s2.stop s3.start else #[]) ++
                    #[n3] ++
                    (if s3.stop < innerStop then formulaTriviaNodes raw stxComments s3.stop innerStop else #[])
                  some ⟨.node ⟨innerStart, innerStop⟩ .ascribe (some ":") none children, entries⟩
                else none
              | _, _, _ => none
            else none
          | _, _, _ => none
        else none
      | .error _ => none

/-- The comment formula a backquoted interior `[innerStart, innerStop)` reads as: in `localEnv`,
    else in `fallbackEnv?`. The writer's one entry for comment notation, shared with the choice
    counter. -/
def commentFormula? (localEnv : Environment) (fallbackEnv? : Option Environment)
    (raw : ByteArray) (innerStart innerStop : Nat) : Option CommentFormula :=
  let sm := SnippetMap.ofRaw (rawSlice raw innerStart innerStop)
  match tryParseCommentFormula localEnv raw sm innerStart innerStop with
  | some f => some f
  | none => fallbackEnv?.bind fun modEnv => tryParseCommentFormula modEnv raw sm innerStart innerStop

/-- Push non-empty plain text in `[lo, hi)` as `.whitespace` if all ASCII whitespace, else `.prose`. -/
private def pushPlainInline (raw : ByteArray) (out : Array Inline) (lo hi : Nat) : Array Inline :=
  if lo < hi then
    if isAllAsciiWs raw lo hi then out.push (.whitespace ⟨lo, hi⟩)
    else out.push (.prose ⟨lo, hi⟩)
  else out

/-- Partition comment/docComment/moduleDoc bytes `[start, stop)` into `Inline` items, parsing
    backquoted spans in `localEnv` (with optional `fallbackEnv?` for top-level/moduleDoc comments). -/
private def parseCommentInline (localEnv : Environment) (fallbackEnv? : Option Environment)
    (raw : ByteArray) (start stop : Nat) : Array Inline := Id.run do
  if start ≥ stop || stop > raw.size then return #[]
  let slice := rawSlice raw start stop
  let (openLen, closeLen) :=
    if slice.startsWith "/-!" || slice.startsWith "/--" then
      (3, if slice.endsWith "-/" && stop - start ≥ 5 then 2 else 0)
    else if slice.startsWith "/-" then
      (2, if slice.endsWith "-/" && stop - start ≥ 4 then 2 else 0)
    else if slice.startsWith "--" then (2, 0)
    else (0, 0)
  let mut out : Array Inline := #[]
  let bodyStart := start + openLen
  let bodyStop := stop - closeLen
  if openLen > 0 then
    out := out.push (.commentDelim ⟨start, bodyStart⟩)
  let mut i := bodyStart
  let mut plainStart := bodyStart
  while i < bodyStop do
    if raw[i]! == '`'.toUInt8 then
      -- Count opening backtick fence length `k`
      let btStart := i
      let mut k := 0
      while i + k < bodyStop && raw[i + k]! == '`'.toUInt8 do
        k := k + 1
      -- Search for matching closing fence of exact length `k`
      let mut j := btStart + k
      let mut closePos? : Option Nat := none
      while j < bodyStop && closePos?.isNone do
        if raw[j]! == '`'.toUInt8 then
          let mut m := 0
          while j + m < bodyStop && raw[j + m]! == '`'.toUInt8 do
            m := m + 1
          if m == k then
            closePos? := some j
          else
            j := j + m
        else
          j := j + 1
      match closePos? with
      | none =>
        -- Unclosed backticks stay prose
        i := btStart + k
      | some cPos =>
        let btStop := cPos + k
        let innerStart := btStart + k
        let innerStop := cPos
        if innerStart < innerStop then
          out := pushPlainInline raw out plainStart btStart
          let rawInner := rawSlice raw innerStart innerStop
          if k ≥ 3 || isCodeSpan rawInner then
            out := out.push (.code ⟨btStart, btStop⟩)
          else if isCommentTexSpan rawInner then
            out := out.push (.commentTex ⟨btStart, btStop⟩ rawInner)
          else
            match commentFormula? localEnv fallbackEnv? raw innerStart innerStop with
            | some f => out := out.push (.formula ⟨btStart, btStop⟩ .notationSpan none f.tree)
            | none => out := out.push (.code ⟨btStart, btStop⟩)
          plainStart := btStop
          i := btStop
        else
          i := btStop
    else
      i := i + 1
  out := pushPlainInline raw out plainStart bodyStop
  if closeLen > 0 then
    out := out.push (.commentDelim ⟨bodyStop, stop⟩)
  return out

/-! ## Module notation environment construction -/

/-- Build `moduleNotationEnv` by activating every post-command `activeScope` captured across
    the file on top of `finalEnv`. Command-local `open scoped ... in` scopes are NOT in
    `postEnv`'s `activeScopes`, so they never leak into `moduleNotationEnv`. -/
def buildModuleNotationEnv (finalEnv : Environment)
    (snapshots : Array ArtaCli.CommandSnapshot) : Environment := Id.run do
  let mut scopes : Array Name := #[]
  for snap in snapshots do
    for s in snap.activeScopes do
      unless scopes.contains s do scopes := scopes.push s
  return scopes.foldl (init := finalEnv) fun env scopeName =>
    Parser.parserExtension.activateScoped env scopeName

/-! ## Inline gap filler & syntax-driven sentence/clause builders -/

private def inlineGap (env : Environment) (raw : ByteArray)
    (comments : Array (CommentKind × ByteSpan)) (lo hi : Nat) : Array Inline :=
  (partitionByComments comments lo hi).map fun (ck?, span) =>
    match ck? with
    | some ck => .comment span ck (parseCommentInline env none raw span.start span.stop)
    | none =>
      if isAllAsciiWs raw span.start span.stop then .whitespace span
      else .prose span

/-- Splice pre-computed non-overlapping `Inline` items across `[lo, hi)`, filling every gap
    with `whitespace`, `comment`, or `prose` so the output strictly partitions `[lo, hi)`. -/
private def spliceInlines (env : Environment) (raw : ByteArray)
    (comments : Array (CommentKind × ByteSpan)) (lo hi : Nat)
    (items : Array Inline) : Array Inline := Id.run do
  let sorted := items.qsort fun a b =>
    a.span.start < b.span.start || (a.span.start == b.span.start && a.span.stop > b.span.stop)
  let mut out : Array Inline := #[]
  let mut cur := lo
  for item in sorted do
    let s := item.span
    if s.start < cur || s.stop > hi || !(s.start < s.stop) then continue
    if cur < s.start then
      out := out ++ inlineGap env raw comments cur s.start
    out := out.push item
    cur := s.stop
  if cur < hi then
    out := out ++ inlineGap env raw comments cur hi
  return out

/-- Emit formulas for a structure's `carrierText` (`set V`, `function T : V → W`,
    `vector space V over F`) directly from the `Arta.Structures.CarrierSpan` recorded during
    `Arta.Structures.elabStructure`. -/
private def lowerCarrier (env : Environment) (carrier? : Option Arta.Structures.CarrierSpan)
    (raw : ByteArray) (comments : Array (CommentKind × ByteSpan))
    (mapPos : Nat → Nat) : Array Inline := Id.run do
  let some cs := carrier? | return #[]
  let mut out : Array Inline := #[]
  let rLo := mapPos cs.nameStart
  let rHi := mapPos cs.nameStop
  if rLo < rHi && rHi ≤ raw.size then
    let nameStr := match cs.carrier with
      | .set nm | .parent nm _ | .function nm _ => nm.getId.eraseMacroScopes.toString
    let quoted := (rawSlice raw rLo rHi).startsWith "«"
    out := out.push (.formula ⟨rLo, rHi⟩ .binder none (.ident ⟨rLo, rHi⟩ nameStr quoted false))
  match cs.carrier with
  | .set _ => pure ()
  | .function _ type =>
    if let some tree := lowerFormula env raw comments mapPos false false .anonymous type.raw then
      out := out.push (.formula tree.span .type none tree)
  | .parent _ _ =>
    for (hLo, hHi, hStx) in cs.parentHoles do
      let rhLo := mapPos hLo
      let rhHi := mapPos hHi
      if rhLo < rhHi && rhHi ≤ raw.size then
        match lowerFormula env raw comments mapPos false false .anonymous hStx with
        | some tree =>
          let padded := padFormulaToSpan raw comments rhLo rhHi tree
          out := out.push (.formula padded.span .term none padded)
        | none =>
          let txt := rawSlice raw rhLo rhHi
          out := out.push (.formula ⟨rhLo, rhHi⟩ .term none
            (.ident ⟨rhLo, rhHi⟩ txt (txt.startsWith "«") false))
  return out

/-- Combine ordered `FormulaNode` parts covering `[rLo, rHi)` into one compound `FormulaNode`
    with exact `formulaTriviaNodes` gaps. -/
private def buildCompoundFormula (raw : ByteArray) (comments : Array (CommentKind × ByteSpan))
    (rLo rHi : Nat) (nodeKind : FormulaNodeKind) (op? : Option String) (prec? : Option Nat)
    (parts : Array FormulaNode) : Option FormulaNode := Id.run do
  if !(rLo < rHi && rHi ≤ raw.size) || parts.isEmpty then return none
  let mut filled : Array FormulaNode := #[]
  let mut cur := rLo
  for part in parts do
    let s := part.span
    if s.start < cur || s.stop > rHi then return none
    if cur < s.start then
      filled := filled ++ formulaTriviaNodes raw comments cur s.start
    filled := filled.push part
    cur := s.stop
  if cur < rHi then
    filled := filled ++ formulaTriviaNodes raw comments cur rHi
  return some (.node ⟨rLo, rHi⟩ nodeKind op? prec? filled)

/-- Named presentation join: combine consecutive reader-supplied `FormulaNode` pieces
    into one compound `FormulaNode` iff:
    1. Only ASCII whitespace appears between consecutive pieces (no comments, no prose, no gaps),
    2. Every piece's kind came from the reader (no source-text inspection), and
    3. Every piece's node span equals its exact reader `expectedSpan` and is kept verbatim as a
       child node of the returned tree. -/
private def joinReaderPieces (raw : ByteArray) (nodeKind : FormulaNodeKind)
    (op? : Option String) (prec? : Option Nat)
    (parts : Array (FormulaNode × ByteSpan)) : Option FormulaNode := Id.run do
  if parts.size < 2 then return none
  let mut children : Array FormulaNode := #[]
  let mut firstStart? : Option Nat := none
  let mut lastStop := 0
  for (node, expectedSpan) in parts do
    if node matches .rawSource _ then return none
    if node.span != expectedSpan then return none
    if !(expectedSpan.start < expectedSpan.stop && expectedSpan.stop ≤ raw.size) then return none
    match firstStart? with
    | none =>
      firstStart? := some expectedSpan.start
    | some _ =>
      if expectedSpan.start < lastStop then return none
      if lastStop < expectedSpan.start then
        if !isAllAsciiWs raw lastStop expectedSpan.start then return none
        children := children.push (.whitespace ⟨lastStop, expectedSpan.start⟩)
    children := children.push node
    lastStop := expectedSpan.stop
  match firstStart? with
  | some firstStart =>
    return some (.node ⟨firstStart, lastStop⟩ nodeKind op? prec? children)
  | none => return none

/-- Whether a term syntax node is a prose-structured Arta term (word formula, phrase, label
    formula, or labelled list) that should keep its English words as `Inline.prose` rather than
    lowering them into one monolithic `FormulaNode`. -/
private partial def isProseStructuredTerm (stx : Syntax) : Bool :=
  let kind := stx.getKind
  if kind == nullKind && stx.getNumArgs == 1 then
    match stx.getOptional? with
    | some inner => isProseStructuredTerm inner
    | none => false
  else
    kind == ``Arta.WordFormulas.forAll ||
    kind == ``Arta.WordFormulas.thereExists ||
    kind == ``Arta.WordFormulas.ifThen ||
    kind == ``Arta.WordFormulas.desiredResult ||
    kind == ``Arta.Phrases.phrase ||
    kind == ``Arta.Structures.withPhrase ||
    Arta.isLabelFormula stx ||
    kind == ``Arta.labelRef ||
    kind == ``Arta.labelRefs ||
    kind == ``Arta.label ||
    kind == ``Arta.LabelledLists.labelledBody

/-- Emit pre-resolved `Inline.citation` spans captured from `Arta.ProseReason.resolveIn` and
    `Arta.Prerequisites.Scope.moduleOf` inside normalized bounds `[lo, hi)`. -/
private def citationsInBounds (resolvedCitations : Array ArtaCli.ResolvedCitationSpan)
    (raw : ByteArray) (mapPos : Nat → Nat) (lo hi : Nat) : Array Inline := Id.run do
  let mut out : Array Inline := #[]
  for entry in resolvedCitations do
    if lo ≤ entry.start && entry.stop ≤ hi && !entry.targets.isEmpty then
      let rLo := mapPos entry.start
      let rHi := mapPos entry.stop
      if rLo < rHi && rHi ≤ raw.size then
        out := out.push (.citation ⟨rLo, rHi⟩ entry.targets)
  return out

private structure InlineCtx where
  env : Environment
  postEnv : Environment
  resolvedCitations : Array ArtaCli.ResolvedCitationSpan
  inScopeVars : Array Name
  recordedPatterns : Array Arta.Definitions.RecordedPattern := #[]
  raw : ByteArray
  comments : Array (CommentKind × ByteSpan)
  mapPos : Nat → Nat

private def lowerOneFormula (ctx : InlineCtx) (role : FormulaRole) (stx : Syntax) : Array Inline :=
  match lowerFormula ctx.env ctx.raw ctx.comments ctx.mapPos false false .anonymous stx with
  | some tree => #[.formula tree.span role none tree]
  | none => #[]

private def lowerExpectedNode (ctx : InlineCtx) (stx : Syntax)
    (parentKind : Name := .anonymous) : Option (FormulaNode × ByteSpan) := do
  let (lo, hi) ← origBounds? stx
  let sp : ByteSpan := ⟨ctx.mapPos lo, ctx.mapPos hi⟩
  let node ← lowerFormula ctx.env ctx.raw ctx.comments ctx.mapPos false false parentKind stx
  guard (node.span == sp)
  return (node, sp)

private def lowerBinderGroupNames (ctx : InlineCtx) (g : Arta.Binders.Group) :
    Option (FormulaNode × ByteSpan) := do
  let items ← g.nameItems?
  let mut pieces : Array (FormulaNode × ByteSpan) := #[]
  for (ident, sep?) in items do
    pieces := pieces.push (← lowerExpectedNode ctx ident.raw)
    if let some sep := sep? then
      pieces := pieces.push (← lowerExpectedNode ctx sep)
  match pieces.toList with
  | [single] => some single
  | _ =>
    let tree ← joinReaderPieces ctx.raw .group none none pieces
    return (tree, tree.span)

private def flatMapArrM {α β : Type} (xs : Array α) (f : α → CoreM (Array β)) :
    CoreM (Array β) := do
  let mut out : Array β := #[]
  for x in xs do
    out := out ++ (← f x)
  return out

/-- Lower a binder group parsed by `Arta.Binders.groupOf`:
    - `.noun` (`V be a vector space over F`, `a basis v of V`): bound names as `.binder` and
      holes via `onTerm .term`, keeping English words as prose;
    - `.none` / `.type` / `.pred` (`n ∈ Nat`, `a, b, c ∈ G`, `A, B : Fin n → Fin n → F`): join
      consecutive reader pieces strictly via `joinReaderPieces` (only ASCII whitespace between
      pieces; every binder ident, comma, operator/colon, and RHS kept as a node with its exact
      reader span), falling back to unjoined pieces if a comment or prose-structured term appears. -/
private def lowerBinderGroup (ctx : InlineCtx) (onTerm : FormulaRole → Syntax → CoreM (Array Inline))
    (stx : Syntax) : CoreM (Array Inline) := do
  let g := Arta.Binders.groupOf stx
  let fallbackNames := g.names.flatMap fun nm => lowerOneFormula ctx .binder nm.raw
  match g.domain with
  | .noun _ _ holes =>
    return fallbackNames ++ (← flatMapArrM holes fun hole => onTerm .term hole.raw)
  | .none =>
    match lowerBinderGroupNames ctx g with
    | some (tree, _) => return #[.formula tree.span .binder none tree]
    | none => return fallbackNames
  | .type τ =>
    if isProseStructuredTerm τ.raw then
      return fallbackNames ++ (← onTerm .type τ.raw)
    let combined? : Option Inline := do
      let nNames ← lowerBinderGroupNames ctx g
      let colonStx ← g.typeColon?
      let nOp ← lowerExpectedNode ctx colonStx ``Lean.Parser.Term.typeAscription
      let nType ← lowerExpectedNode ctx τ.raw
      let tree ← joinReaderPieces ctx.raw .ascribe (some ":") none #[nNames, nOp, nType]
      return .formula tree.span .binder none tree
    match combined? with
    | some inl => return #[inl]
    | none => return fallbackNames ++ (← onTerm .type τ.raw)
  | .pred pred _ side =>
    if isProseStructuredTerm side.raw then
      return fallbackNames ++ (← onTerm .term side.raw)
    let combined? : Option Inline := do
      let nNames ← lowerBinderGroupNames ctx g
      match g.predRelation? with
      | some (relAtom, relStr) =>
        let (_, prec?) := classifySymbolRole relStr .anonymous
        let nOp ← lowerExpectedNode ctx relAtom
        let nSide ← lowerExpectedNode ctx side.raw
        let tree ← joinReaderPieces ctx.raw .infix (some relStr) prec? #[nNames, nOp, nSide]
        return .formula tree.span .binder none tree
      | none =>
        let nPred ← lowerExpectedNode ctx pred
        let tree ← joinReaderPieces ctx.raw .group none none #[nNames, nPred]
        return .formula tree.span .binder none tree
    match combined? with
    | some inl => return #[inl]
    | none => return fallbackNames ++ (← onTerm .term side.raw)

/-- Lower a parsed term/type slot (`sentenceTerm`, `statementTerm`, `formula`, `term`, `type`),
    unwrapping Arta word formulas and phrases via the reader's own accessors (`WordFormulas`,
    `Phrases`, `Structures`, `Definitions`) so English words remain prose and every Lean term
    lowers whole. -/
private partial def collectTermInlinesCore (ctx : InlineCtx) (onSent : Syntax → CoreM (Array Inline))
    (role : FormulaRole) (stx : Syntax) : CoreM (Array Inline) := do
  let recTerm (r : FormulaRole) (s : Syntax) := collectTermInlinesCore ctx onSent r s
  let k := stx.getKind
  if k == nullKind && stx.getNumArgs == 1 then
    match stx.getOptional? with
    | some inner => recTerm role inner
    | none => pure #[]
  else if let some (groups, condBody?, body) := Arta.WordFormulas.forAllParts? stx then
    let gInl ← onSent groups
    let cInl ← match condBody? with | some c => recTerm .term c | none => pure #[]
    let bInl ← recTerm .term body
    pure (gInl ++ cInl ++ bInl)
  else if let some (groups, body) := Arta.WordFormulas.thereExistsParts? stx then
    pure ((← onSent groups) ++ (← recTerm .term body))
  else if let some (premise, conclusion) := Arta.WordFormulas.ifThenParts? stx then
    pure ((← recTerm .term premise) ++ (← recTerm .term conclusion))
  else if let some (premise, conclusion) := Arta.Definitions.ifClauseParts? stx then
    pure ((← recTerm .term premise) ++ (← recTerm .term conclusion))
  else if k == ``Arta.WordFormulas.desiredResult then
    match Arta.WordFormulas.desiredResultValue? stx with
    | some (_, target) => recTerm .term target
    | none => pure #[]
  else if k == ``Arta.Phrases.phrase then
    flatMapArrM (Arta.Phrases.phraseTerms stx) (recTerm .term)
  else if k == ``Arta.Structures.withPhrase then
    let subs ← Arta.Certify.SentenceParts.withPhraseSubterms stx
    flatMapArrM subs (recTerm .term)
  else if Arta.isLabelFormula stx ||
      k == ``Arta.labelRef || k == ``Arta.labelRefs || k == ``Arta.label then
    pure #[]
  else if k == ``Arta.LabelledLists.labelledBody then
    onSent stx
  else
    return lowerOneFormula ctx role (← Arta.Certify.SentenceParts.openWithClauses stx)

private def mkIdentLeaf (raw : ByteArray) (rLo rHi : Nat) (name : String) : FormulaNode :=
  let quoted := (rawSlice raw rLo rHi).startsWith "«"
  .ident ⟨rLo, rHi⟩ name quoted false

private def spannedPartToFormulaNode (ctx : InlineCtx) (basePos : Nat)
    (sp : Arta.Pattern.SpannedPart) : Option FormulaNode :=
  let rLo := ctx.mapPos (basePos + sp.start)
  let rHi := ctx.mapPos (basePos + sp.stop)
  if !(rLo < rHi && rHi ≤ ctx.raw.size) then none
  else
    match sp.part with
    | .hole nm => some (mkIdentLeaf ctx.raw rLo rHi nm.eraseMacroScopes.toString)
    | .fixed text _ _ =>
      if sp.isIdent then some (mkIdentLeaf ctx.raw rLo rHi text)
      else if !text.isEmpty && text.all Char.isDigit then some (.num ⟨rLo, rHi⟩)
      else
        let (sRole, sPrec?) := classifySymbolRole text .anonymous
        some (.symbol ⟨rLo, rHi⟩ sRole sPrec?)

/-- Lower a `Definitions.RecordedPattern` (from `Pattern.classifyWithSpan`, `Definitions.readLeft`,
    `Structures.readDatum`, `Structures.declareStructure`, or `Definitions.analyzePattern`) into
    exact `Inline.formula` items with zero reparsing in the writer. -/
private def lowerRecordedPattern (ctx : InlineCtx) (rec_ : Arta.Definitions.RecordedPattern) :
    Array Inline := Id.run do
  let baseStart := rec_.baseStart
  let patBase := baseStart + rec_.patternStart
  let rPLo := ctx.mapPos patBase
  let rPHi := ctx.mapPos (baseStart + rec_.patternStop)
  match rec_.classified with
  | .infixOp left (aLo, aHi) sym (sLo, sHi) right (bLo, bHi) prec? model? =>
    let mut out : Array Inline := #[]
    let raLo := ctx.mapPos (baseStart + aLo); let raHi := ctx.mapPos (baseStart + aHi)
    let rsLo := ctx.mapPos (baseStart + sLo); let rsHi := ctx.mapPos (baseStart + sHi)
    let rbLo := ctx.mapPos (baseStart + bLo); let rbHi := ctx.mapPos (baseStart + bHi)
    let (symRole0, symPrec0?) := classifySymbolRole sym .anonymous
    let effRole := match symRole0 with | .other => .infixOp | r => r
    let effPrec? := prec? <|> symPrec0?
    if raLo < raHi && rsLo < rsHi && rbLo < rbHi && rPLo < rPHi && rPHi ≤ ctx.raw.size then
      let nA := mkIdentLeaf ctx.raw raLo raHi left.eraseMacroScopes.toString
      let nSym : FormulaNode := .symbol ⟨rsLo, rsHi⟩ effRole effPrec?
      let nB := mkIdentLeaf ctx.raw rbLo rbHi right.eraseMacroScopes.toString
      if let some tree := buildCompoundFormula ctx.raw ctx.comments rPLo rPHi .infix (some sym) effPrec? #[nA, nSym, nB] then
        out := out.push (.formula tree.span .pattern none tree)
    if let some (mSym, mLo, mHi) := model? then
      let rmLo := ctx.mapPos (baseStart + mLo); let rmHi := ctx.mapPos (baseStart + mHi)
      if rmLo < rmHi && rmHi ≤ ctx.raw.size then
        let (mRole0, mPrec0?) := classifySymbolRole mSym .anonymous
        let mRole := match mRole0 with | .other => .infixOp | r => r
        let mPrec? := prec? <|> mPrec0?
        out := out.push (.formula ⟨rmLo, rmHi⟩ .term none (.symbol ⟨rmLo, rmHi⟩ mRole mPrec?))
    return out
  | .owned _ _ termStx spParts =>
    if !(rPLo < rPHi && rPHi ≤ ctx.raw.size) then return #[]
    let mapTerm (p : Nat) : Nat := ctx.mapPos (patBase + p)
    let stxComments := ArtaCli.triviaComments ctx.env ctx.raw mapTerm #[termStx]
    match lowerFormula ctx.env ctx.raw stxComments mapTerm false true .anonymous termStx with
    | some tree =>
      let padded := padFormulaToSpan ctx.raw stxComments rPLo rPHi tree
      return #[.formula padded.span .pattern none padded]
    | none =>
      let nodes := spParts.filterMap (spannedPartToFormulaNode ctx patBase)
      match buildCompoundFormula ctx.raw ctx.comments rPLo rPHi .group none none nodes with
      | some tree => return #[.formula tree.span .pattern none tree]
      | none => return #[]
  | .application head (hLo, hHi) args =>
    if !(rPLo < rPHi && rPHi ≤ ctx.raw.size) then return #[]
    let rhLo := ctx.mapPos (patBase + hLo); let rhHi := ctx.mapPos (patBase + hHi)
    if !(rhLo < rhHi && rhHi ≤ ctx.raw.size) then return #[]
    let nHead := mkIdentLeaf ctx.raw rhLo rhHi head.eraseMacroScopes.toString
    if args.isEmpty then
      return #[.formula nHead.span .pattern none nHead]
    else
      let mut nodes : Array FormulaNode := #[nHead]
      for (aNm, aLo, aHi) in args do
        let raLo := ctx.mapPos (patBase + aLo); let raHi := ctx.mapPos (patBase + aHi)
        if raLo < raHi && raHi ≤ ctx.raw.size then
          nodes := nodes.push (mkIdentLeaf ctx.raw raLo raHi aNm.eraseMacroScopes.toString)
      match buildCompoundFormula ctx.raw ctx.comments rPLo rPHi .app none none nodes with
      | some tree => return #[.formula tree.span .pattern none tree]
      | none => return #[]
  | .delimited spParts =>
    if !(rPLo < rPHi && rPHi ≤ ctx.raw.size) then return #[]
    let nodes := spParts.filterMap (spannedPartToFormulaNode ctx patBase)
    match buildCompoundFormula ctx.raw ctx.comments rPLo rPHi .delim none none nodes with
    | some tree => return #[.formula tree.span .pattern none tree]
    | none => return #[]
  | .phrase subject (sLo, sHi) spParts =>
    let mut out : Array Inline := #[]
    let rsLo := ctx.mapPos (patBase + sLo); let rsHi := ctx.mapPos (patBase + sHi)
    if rsLo < rsHi && rsHi ≤ ctx.raw.size then
      out := out.push (.formula ⟨rsLo, rsHi⟩ .term none
        (mkIdentLeaf ctx.raw rsLo rsHi subject.eraseMacroScopes.toString))
    for sp in spParts do
      if let .hole nm := sp.part then
        let rLo := ctx.mapPos (patBase + sp.start); let rHi := ctx.mapPos (patBase + sp.stop)
        if rLo < rHi && rHi ≤ ctx.raw.size then
          out := out.push (.formula ⟨rLo, rHi⟩ .term none
            (mkIdentLeaf ctx.raw rLo rHi nm.eraseMacroScopes.toString))
    return out
  | .holesOnly holes =>
    let mut out : Array Inline := #[]
    for (nm, hLo, hHi) in holes do
      let rLo := ctx.mapPos (patBase + hLo); let rHi := ctx.mapPos (patBase + hHi)
      if rLo < rHi && rHi ≤ ctx.raw.size then
        out := out.push (.formula ⟨rLo, rHi⟩ .term none
          (mkIdentLeaf ctx.raw rLo rHi nm.eraseMacroScopes.toString))
    return out

private def lookupRecordedPattern (ctx : InlineCtx) (stx : Syntax) :
    Option Arta.Definitions.RecordedPattern := do
  let pos ← stx.getPos?
  (ctx.recordedPatterns.filter fun r => r.baseStart == pos.byteIdx).back?

/-- A pattern as the checker recorded it; with no record, nothing, so the source shows as written
    (never a second reading of the pattern). -/
private def lowerPatternSpan (ctx : InlineCtx) (stx : Syntax) : Array Inline :=
  match lookupRecordedPattern ctx stx with
  | some rec_ => lowerRecordedPattern ctx rec_
  | none => #[]

private def lowerChainHead (ctx : InlineCtx) (onTerm : FormulaRole → Syntax → CoreM (Array Inline))
    (relStx : Syntax) (relSym : String) (relLo relHi : Nat)
    (opStx : Syntax) (opLo opHi : Nat) : CoreM (Array Inline) := do
  if isProseStructuredTerm opStx then
    return lowerOneFormula ctx .chainLink relStx ++ (← onTerm .term opStx)
  else
    let opStx ← Arta.Certify.SentenceParts.openWithClauses opStx
    let combined? : Option Inline := do
      let relSpan : ByteSpan := ⟨ctx.mapPos relLo, ctx.mapPos relHi⟩
      let opSpan : ByteSpan := ⟨ctx.mapPos opLo, ctx.mapPos opHi⟩
      let relN ← lowerFormula ctx.env ctx.raw ctx.comments ctx.mapPos false false .anonymous relStx
      let opN ← lowerFormula ctx.env ctx.raw ctx.comments ctx.mapPos false false .anonymous opStx
      let (_, prec?) := classifySymbolRole relSym .anonymous
      let tree ← joinReaderPieces ctx.raw .group (some relSym) prec? #[(relN, relSpan), (opN, opSpan)]
      return .formula tree.span .chainLink none tree
    match combined? with
    | some inl => return #[inl]
    | none => return lowerOneFormula ctx .chainLink relStx ++ (← onTerm .term opStx)

/-- Collect inline formulas and citations from an Arta statement, definition, structure, or standing
    syntax node via the reader's own accessors (Groups 2 & 3). Proof sentences are handled
    separately via `Arta.Certify.SentenceParts` (`extractedToInlines`). -/
private partial def collectSentenceInlinesCore (ctx : InlineCtx) (stx : Syntax) :
    CoreM (Array Inline) := do
  let onSent := collectSentenceInlinesCore ctx
  let onTerm := collectTermInlinesCore ctx onSent
  match stx.getKind with
  -- Skip justifications & nested tactic blocks (handled by `buildProofSteps`)
  | ``Arta.justification
  | ``Lean.Parser.Tactic.tacticSeq
  | ``Lean.Parser.Tactic.tacticSeq1Indented
  | ``Lean.Parser.Tactic.tacticSeqBracketed => pure #[]
  -- Citations from `Arta.ProseReason.resolveIn` + `Scope.moduleOf`
  | ``Arta.citedList =>
    match origBounds? stx with
    | some (lo, hi) => pure (citationsInBounds ctx.resolvedCitations ctx.raw ctx.mapPos lo hi)
    | none => pure #[]
  -- Labels and plural notes stay prose
  | ``Arta.label
  | ``Arta.labelRef
  | ``Arta.labelRefs
  | ``Arta.Definitions.pluralNote => pure #[]
  -- Binder groups via `Arta.Binders.groupOf`
  | ``Arta.Binders.group
  | ``Arta.Binders.nameGroup
  | ``Arta.Preamble.binding => lowerBinderGroup ctx onTerm stx
  -- Binder conditions (`such that p`) via `Arta.Binders.suchThatBody?`
  | ``Arta.Binders.suchThat
  | ``Arta.Binders.letSuchThat =>
    match Arta.Binders.suchThatBody? stx with
    | some body => onTerm .term body
    | none => pure #[]
  -- Preamble & statement clauses (Group 2)
  | ``Arta.Preamble.supposition =>
    match Arta.Preamble.suppositionFormula? stx with
    | some f => onTerm .term f
    | none => pure #[]
  | ``Arta.Preamble.notedSentence =>
    match Arta.Preamble.notedSentenceParts? stx with
    | some (reason, formula) => pure ((← onSent reason) ++ (← onTerm .term formula))
    | none => pure #[]
  | ``Arta.Preamble.conclusion
  | ``Arta.Preamble.conventionConclusion
  | ``Arta.LabelledLists.labelledConclusion =>
    onTerm .term (Arta.Preamble.conclusionBody stx)
  | ``Arta.LabelledLists.iffLeft =>
    match Arta.LabelledLists.iffLeftFormula? stx with
    | some f => onTerm .term f
    | none => pure #[]
  | ``Arta.LabelledLists.statementItem =>
    match Arta.LabelledLists.statementItemParts? stx with
    | some (_, f) => onTerm .term f
    | none => pure #[]
  -- Definitions (Group 2)
  | ``Arta.Definitions.explicitSentence =>
    match Arta.Definitions.explicitParts? stx with
    | some (left, val) => pure (lowerPatternSpan ctx left ++ (← onTerm .term val))
    | none => pure #[]
  | ``Arta.Definitions.uniqueSentence =>
    match Arta.Definitions.uniqueParts? stx with
    | some (left, binding, cond) =>
      pure (lowerPatternSpan ctx left ++ (← onSent binding) ++ (← onTerm .term cond))
    | none => pure #[]
  | ``Arta.Definitions.propertySentence =>
    match Arta.Definitions.propertyParts? stx with
    | some (left, _, _, val) =>
      pure (lowerPatternSpan ctx left ++ (← onTerm .term val))
    | none => pure #[]
  | ``Arta.Definitions.formulaSentence =>
    match Arta.Definitions.formulaSentenceParts? stx with
    | some (nameStx, paramStxs, typeStx, bodyStx) =>
      pure (lowerOneFormula ctx .binder nameStx ++
        paramStxs.flatMap (lowerOneFormula ctx .binder) ++
        (← onTerm .type typeStx) ++ (← onTerm .term bodyStx))
    | none => pure #[]
  | ``Arta.Definitions.recursionSentence =>
    match Arta.Definitions.recursionParts? stx with
    | some (fns, eqs) =>
      pure (fns.flatMap (lowerOneFormula ctx .binder) ++
        (← flatMapArrM eqs (onTerm .term)))
    | none => pure #[]
  | ``Arta.Definitions.inductiveSentence =>
    match Arta.Definitions.inductiveParts? stx with
    | some (rangeNode, left, _, _) =>
      pure ((← onSent rangeNode) ++ lowerPatternSpan ctx left)
    | none => pure #[]
  -- Structure field result & existential axiom (Group 2)
  | ``Arta.Structures.fieldResult =>
    match Arta.Structures.fieldResultTerm? stx with
    | some f => onTerm .term f
    | none => pure #[]
  | ``Arta.Structures.existentialItem =>
    match Arta.Structures.existentialItemParts? stx with
    | some (patStx, setStx, bodyStx) =>
      pure (lowerPatternSpan ctx patStx ++ (← onTerm .term setStx) ++ (← onTerm .term bodyStx))
    | none => pure #[]
  | k =>
    if k == Arta.Binders.nounFirstKind || k == Arta.Binders.nounBeKind then
      lowerBinderGroup ctx onTerm stx
    else
      flatMapArrM stx.getArgs onSent

private def collectSentenceInlines (env postEnv : Environment)
    (resolvedCitations : Array ArtaCli.ResolvedCitationSpan) (inScopeVars : Array Name)
    (recordedPatterns : Array Arta.Definitions.RecordedPattern)
    (raw : ByteArray) (comments : Array (CommentKind × ByteSpan)) (mapPos : Nat → Nat)
    (stx : Syntax) : CoreM (Array Inline) :=
  collectSentenceInlinesCore
    { env, postEnv, resolvedCitations, inScopeVars, recordedPatterns, raw, comments, mapPos } stx

private def collectTermInlines (env postEnv : Environment)
    (resolvedCitations : Array ArtaCli.ResolvedCitationSpan) (inScopeVars : Array Name)
    (recordedPatterns : Array Arta.Definitions.RecordedPattern)
    (raw : ByteArray) (comments : Array (CommentKind × ByteSpan)) (mapPos : Nat → Nat)
    (role : FormulaRole) (stx : Syntax) : CoreM (Array Inline) :=
  let ctx : InlineCtx :=
    { env, postEnv, resolvedCitations, inScopeVars, recordedPatterns, raw, comments, mapPos }
  collectTermInlinesCore ctx (collectSentenceInlinesCore ctx) role stx

/-! ## Proof-sentence inline assembly from `Arta.Certify.SentenceParts` -/

private inductive ExtractedPiece where
  | binder  (stx : Syntax) (lo hi : Nat)
  | formula (stx : Syntax) (role : Arta.Certify.Core.FormulaRole) (lo hi : Nat)
  | op      (stx : Syntax) (sym : String) (isColon isRel : Bool) (lo hi : Nat)
  | comma   (stx : Syntax) (lo hi : Nat)
  | barrier (lo hi : Nat)
  deriving Inhabited

private def ExtractedPiece.start : ExtractedPiece → Nat
  | .binder _ lo _ | .formula _ _ lo _ | .op _ _ _ _ lo _ | .comma _ lo _ | .barrier lo _ => lo

private def ExtractedPiece.stop : ExtractedPiece → Nat
  | .binder _ _ hi | .formula _ _ _ hi | .op _ _ _ _ _ hi | .comma _ _ hi | .barrier _ hi => hi

private def lowerBinderNode (ctx : InlineCtx) (bStx : Syntax) (bLo bHi : Nat) : Option FormulaNode :=
  match lowerFormula ctx.env ctx.raw ctx.comments ctx.mapPos false false .anonymous bStx with
  | some n => some n
  | none =>
    if bStx.isIdent then
      let rLo := ctx.mapPos bLo
      let rHi := ctx.mapPos bHi
      if rLo < rHi && rHi ≤ ctx.raw.size then
        let slice := rawSlice ctx.raw rLo rHi
        let quoted := slice.startsWith "«"
        some (.ident ⟨rLo, rHi⟩ bStx.getId.eraseMacroScopes.toString quoted false)
      else none
    else none

private def lowerBinderInline (ctx : InlineCtx) (bStx : Syntax) (bLo bHi : Nat) : Array Inline :=
  match lowerBinderNode ctx bStx bLo bHi with
  | some tree => #[.formula tree.span .binder none tree]
  | none => #[]

private def lowerBinderListNode (ctx : InlineCtx) (items : Array (Syntax × Nat × Nat)) :
    Option (FormulaNode × ByteSpan) := do
  let mut pieces : Array (FormulaNode × ByteSpan) := #[]
  for (stx, lo, hi) in items do
    let sp : ByteSpan := ⟨ctx.mapPos lo, ctx.mapPos hi⟩
    let node ←
      if stx.isIdent then lowerBinderNode ctx stx lo hi
      else lowerFormula ctx.env ctx.raw ctx.comments ctx.mapPos false false .anonymous stx
    guard (node.span == sp)
    pieces := pieces.push (node, sp)
  match pieces.toList with
  | [single] => some single
  | _ =>
    let tree ← joinReaderPieces ctx.raw .group none none pieces
    return (tree, tree.span)

private partial def collectCommaBinders (isWsBetween : Nat → Nat → Bool)
    (accStxs : Array (Syntax × Nat × Nat)) (lastHi : Nat) :
    List ExtractedPiece → Array (Syntax × Nat × Nat) × Nat × List ExtractedPiece
  | .comma cStx cLo cHi :: .binder bStx bLo bHi :: rest =>
    if isWsBetween lastHi cLo && isWsBetween cHi bLo then
      collectCommaBinders isWsBetween ((accStxs.push (cStx, cLo, cHi)).push (bStx, bLo, bHi)) bHi rest
    else (accStxs, lastHi, .comma cStx cLo cHi :: .binder bStx bLo bHi :: rest)
  | rem => (accStxs, lastHi, rem)

private def extractedToInlines (ctx : InlineCtx)
    (sent : Arta.Certify.SentenceParts.ExtractedSentence)
    (clipStop? : Option Nat := none) : CoreM (Array Inline) := do
  let onSent := collectSentenceInlinesCore ctx
  let onTerm := collectTermInlinesCore ctx onSent
  let inClip (lo hi : Nat) : Bool :=
    lo < hi && match clipStop? with | some c => hi ≤ c | none => true

  let cites := match sent.extent? with
    | some sp =>
      let hi := match clipStop? with | some c => min sp.stop c | none => sp.stop
      citationsInBounds ctx.resolvedCitations ctx.raw ctx.mapPos sp.start hi
    | none => #[]

  let mut activeFormulas : Array (Syntax × Arta.Certify.Core.FormulaRole × Nat × Nat) := #[]
  for f in sent.formulas do
    if f.role == .justification || f.role == .fact then continue
    let bounds? := match f.span? with
      | some sp => some (sp.start, sp.stop)
      | none => origBounds? f.stx
    if let some (lo, hi) := bounds? then
      if inClip lo hi then
        activeFormulas := activeFormulas.push (f.stx, f.role, lo, hi)

  let mut pieces : Array ExtractedPiece := #[]
  for (stx, role, lo, hi) in activeFormulas do
    pieces := pieces.push (.formula stx role lo hi)

  for b in sent.binders do
    let bounds? := match b.span? with
      | some sp => some (sp.start, sp.stop)
      | none => origBounds? b.stx
    if let some (lo, hi) := bounds? then
      if inClip lo hi && !activeFormulas.any (fun (_, _, fLo, fHi) => fLo ≤ lo && hi ≤ fHi) then
        pieces := pieces.push (.binder b.stx lo hi)

  -- Classify every non-formula piece strictly from `SentenceParts`'s `PhraseKind`, with
  -- zero source-text inspection in the writer.
  for p in sent.phrases do
    match p.singleToken? with
    | some (partStx, sp) =>
      if inClip sp.start sp.stop then
        match p.kind with
        | .binderComma =>
          pieces := pieces.push (.comma partStx sp.start sp.stop)
        | .punct .colon =>
          pieces := pieces.push (.op partStx ":" true false sp.start sp.stop)
        | .punct .equals =>
          pieces := pieces.push (.op partStx "=" false false sp.start sp.stop)
        | .relation r =>
          pieces := pieces.push (.op partStx r.spelling false true sp.start sp.stop)
        | _ =>
          pieces := pieces.push (.barrier sp.start sp.stop)
    | none =>
      for sp in p.spans do
        if inClip sp.start sp.stop then
          pieces := pieces.push (.barrier sp.start sp.stop)

  for c in sent.citations do
    if let some sp := c.span? then
      if inClip sp.start sp.stop then
        pieces := pieces.push (.barrier sp.start sp.stop)

  let sorted := pieces.qsort fun a b =>
    a.start < b.start || (a.start == b.start && a.stop < b.stop)

  let isWsBetween (hi1 lo2 : Nat) : Bool :=
    let r1 := ctx.mapPos hi1
    let r2 := ctx.mapPos lo2
    r1 ≤ r2 && r2 ≤ ctx.raw.size && isAllAsciiWs ctx.raw r1 r2

  let mut out : Array Inline := #[]
  let mut rem := sorted.toList
  let mut prevWasBareBinder := false

  while !rem.isEmpty do
    match rem with
    | .binder bStx bLo bHi :: rest =>
      if !prevWasBareBinder then
        let (bItems, lastHi, afterBinders) := collectCommaBinders isWsBetween #[(bStx, bLo, bHi)] bHi rest
        match afterBinders with
        | .op opStx sym isColon _ opLo opHi :: .formula fStx _ fLo fHi :: after =>
          if !isProseStructuredTerm fStx && isWsBetween lastHi opLo && isWsBetween opHi fLo then
            let combined? : Option Inline := do
              let nNames ← lowerBinderListNode ctx bItems
              let opParentKind := if isColon then ``Lean.Parser.Term.typeAscription else .anonymous
              let opSpan : ByteSpan := ⟨ctx.mapPos opLo, ctx.mapPos opHi⟩
              let fSpan : ByteSpan := ⟨ctx.mapPos fLo, ctx.mapPos fHi⟩
              let nOp ← lowerFormula ctx.env ctx.raw ctx.comments ctx.mapPos false false opParentKind opStx
              let nRhs ← lowerFormula ctx.env ctx.raw ctx.comments ctx.mapPos false false .anonymous fStx
              let (nk, prec?) :=
                if isColon then (FormulaNodeKind.ascribe, none)
                else (.infix, (classifySymbolRole sym .anonymous).2)
              let tree ← joinReaderPieces ctx.raw nk (some sym) prec?
                #[nNames, (nOp, opSpan), (nRhs, fSpan)]
              return .formula tree.span .binder none tree
            match combined? with
            | some inl =>
              out := out.push inl
              rem := after
              prevWasBareBinder := false
            | none =>
              out := out ++ lowerBinderInline ctx bStx bLo bHi
              rem := rest
              prevWasBareBinder := match rest with
                | .binder _ nextLo _ :: _ => isWsBetween bHi nextLo
                | _ => false
          else
            out := out ++ lowerBinderInline ctx bStx bLo bHi
            rem := rest
            prevWasBareBinder := match rest with
              | .binder _ nextLo _ :: _ => isWsBetween bHi nextLo
              | _ => false
        | _ =>
          out := out ++ lowerBinderInline ctx bStx bLo bHi
          rem := rest
          prevWasBareBinder := match rest with
            | .binder _ nextLo _ :: _ => isWsBetween bHi nextLo
            | _ => false
      else
        out := out ++ lowerBinderInline ctx bStx bLo bHi
        rem := rest
        prevWasBareBinder := match rest with
          | .binder _ nextLo _ :: _ => isWsBetween bHi nextLo
          | _ => false
    | .op opStx sym _ true opLo opHi :: .formula fStx fRole fLo fHi :: after =>
      if !prevWasBareBinder && sent.form != ``Arta.eachChoose && isWsBetween opHi fLo then
        out := out ++ (← lowerChainHead ctx onTerm opStx sym opLo opHi fStx fLo fHi)
        rem := after
        prevWasBareBinder := false
      else
        rem := .formula fStx fRole fLo fHi :: after
        prevWasBareBinder := false
    | .formula fStx fRole _ _ :: rest =>
      let renderRole := match fRole with
        | .type => FormulaRole.type
        | _ => FormulaRole.term
      out := out ++ (← onTerm renderRole fStx)
      rem := rest
      prevWasBareBinder := false
    | _ :: rest =>
      rem := rest
      prevWasBareBinder := false
    | [] => break

  return cites ++ out

/-- Build a `Justification` strictly from `ArtaCli.Extent.of` and the shared root `byTactic`
    predicate `Arta.Reading.Author.justificationIsTactic`. -/
private def justificationOfSyntax (raw : ByteArray) (mapPos : Nat → Nat) (jStx : Syntax) :
    Option Justification :=
  let ext := ArtaCli.Extent.of jStx
  let rLo := mapPos ext.assign
  let rHi := mapPos ext.stop
  if rLo < rHi && rHi ≤ raw.size then
    some {
      span := ⟨rLo, rHi⟩
      indent := indentOfRawByte raw rLo
      isTactic := Arta.Reading.Author.justificationIsTactic jStx
    }
  else none

/-- Advance past whitespace and Lean token-trivia comments in `[lo, hi)` to find the next
    non-trivia byte (e.g., the start of a chain link or consequence clause). -/
private def skipTriviaStart (raw : ByteArray) (comments : Array (CommentKind × ByteSpan))
    (lo hi : Nat) : Nat := Id.run do
  for (ck?, span) in partitionByComments comments lo hi do
    match ck? with
    | some _ => continue
    | none =>
      let mut i := span.start
      while i < span.stop && isAsciiWs raw[i]! do
        i := i + 1
      if i < span.stop then return i
  return hi

private def resultPartGap (env : Environment) (raw : ByteArray)
    (comments : Array (CommentKind × ByteSpan)) (lo hi : Nat) : Array ResultPart :=
  (partitionByComments comments lo hi).map fun (ck?, span) =>
    match ck? with
    | some ck => .comment span ck (parseCommentInline env none raw span.start span.stop)
    | none =>
      if isAllAsciiWs raw span.start span.stop then .whitespace span
      else .rawProof span

private def fillResultPartGaps (env : Environment) (raw : ByteArray)
    (comments : Array (CommentKind × ByteSpan)) (lo hi : Nat)
    (parts : Array ResultPart) : Array ResultPart := Id.run do
  let sorted := parts.qsort fun a b =>
    a.span.start < b.span.start || (a.span.start == b.span.start && a.span.stop > b.span.stop)
  let mut out : Array ResultPart := #[]
  let mut cur := lo
  for p in sorted do
    let s := p.span
    if s.start < cur || s.stop > hi || !(s.start < s.stop) then continue
    if cur < s.start then
      out := out ++ resultPartGap env raw comments cur s.start
    out := out.push p
    cur := s.stop
  if cur < hi then
    out := out ++ resultPartGap env raw comments cur hi
  return out

private def otherPartGap (env : Environment) (raw : ByteArray)
    (comments : Array (CommentKind × ByteSpan)) (lo hi : Nat) : Array OtherPart :=
  (partitionByComments comments lo hi).map fun (ck?, span) =>
    match ck? with
    | some ck => .comment span ck (parseCommentInline env none raw span.start span.stop)
    | none =>
      if isAllAsciiWs raw span.start span.stop then .whitespace span
      else .body span

private structure StepItem where
  sent : Arta.Obligations.Sentence
  sLo : Nat
  effStop : Nat
  just? : Option Justification

/-- The relations in `stx` that the links of its chains stand under, as the reader aligns them. -/
private def chainRelations (env : Environment) (mapPos : Nat → Nat) (stx : Syntax) : Array ByteSpan :=
  (chainHeads env stx).filterMap fun chain => do
    let (lo, hi) ← origBounds? (← chain.relation?)
    return ⟨mapPos lo, mapPos hi⟩

/-- Split a non-block proof sentence (or block opener) over `[rLo, rHi)` into independent
    `ResultPart.proofStep`s using `Arta.Obligations.sentences`, `ArtaCli.Extent.of`, and
    `Arta.splitChoiceConsequences` so every chain link, consequence, and choice justification
    can be hidden independently. -/
private def splitSentenceSteps (env : Environment)
    (raw : ByteArray) (comments : Array (CommentKind × ByteSpan)) (mapPos : Nat → Nat)
    (rLo rHi : Nat) (stx : Syntax) (sents : Array Arta.Obligations.Sentence)
    (rawInl : Array Inline) : Array ResultPart := Id.run do
  let mut items : Array StepItem := #[]
  for s in sents do
    let j? := s.justification?.bind (justificationOfSyntax raw mapPos)
    let (sLo, sHi) := match origBounds? s.stx with
      | some (a, b) => (mapPos a, mapPos b)
      | none => match j? with
        | some j => (j.span.start, j.span.stop)
        | none => (rLo, rHi)
    -- For `chooseSentence`/`existSentence`/`choiceMove` without a justification (`--unchecked`),
    -- end the head before its consequences via `Arta.splitChoiceConsequences`.
    let headHi :=
      if j?.isNone then
        let (bare, conseqs) := Arta.splitChoiceConsequences s.stx
        if conseqs.isEmpty then sHi
        else match origBounds? bare with
          | some (_, b) => mapPos b
          | none => sHi
      else sHi
    let effStop := match j? with
      | some j => j.span.stop
      | none => headHi
    if rLo ≤ sLo && effStop ≤ rHi && sLo < effStop then
      items := items.push { sent := s, sLo, effStop, just? := j? }
  if items.isEmpty then
    let inl := spliceInlines env raw comments rLo rHi rawInl
    let aligned := stx.getKind == `Arta.chainStep || stx.getKind == `Arta.iffStep
    return #[.proofStep ⟨rLo, rHi⟩ (indentOfRawByte raw rLo) aligned none inl none #[]]
  let sorted := items.qsort fun a b =>
    a.effStop < b.effStop || (a.effStop == b.effStop && a.sLo < b.sLo)
  let relations := chainRelations env mapPos stx
  let mut steps : Array ResultPart := #[]
  let mut cur := rLo
  for (item, idx) in sorted.zipIdx do
    let s := item.sent
    let sLo := item.sLo
    let effStop := item.effStop
    let j? := item.just?
    if effStop ≤ cur then continue
    let stepStart :=
      if idx == 0 then rLo
      else
        let nextContent := skipTriviaStart raw comments cur (min sLo effStop)
        min nextContent sLo
    let stepStop :=
      if idx + 1 == sorted.size then
        match j? with
        | some j => j.span.stop
        | none => rHi
      else effStop
    if !(stepStart < stepStop) then continue
    let aligned :=
      (s.stx.getKind == `Arta.chainStep || s.stx.getKind == `Arta.iffStep) && stepStart == sLo
    let (stepJust?, inlEnd) := match j? with
      | some j =>
        if stepStart < j.span.start && j.span.stop == stepStop then (some j, j.span.start)
        else (none, stepStop)
      | none => (none, stepStop)
    let inl := spliceInlines env raw comments stepStart inlEnd rawInl
    let relation? := if aligned then none else relations.find? fun r => inl.any (·.hasSymbolAt r)
    steps := steps.push (.proofStep ⟨stepStart, stepStop⟩ (indentOfRawByte raw stepStart)
      aligned relation? inl stepJust? #[])
    cur := stepStop
  if cur < rHi then
    let tailStart := skipTriviaStart raw comments cur rHi
    if tailStart < rHi then
      let inl := spliceInlines env raw comments tailStart rHi rawInl
      steps := steps.push (.proofStep ⟨tailStart, rHi⟩ (indentOfRawByte raw tailStart)
        false none inl none #[])
  return steps

private def emitRefusedPart (raw : ByteArray) (mapPos : Nat → Nat)
    (ref : Arta.Certify.SentenceParts.RefusedSentence) : Array ResultPart :=
  let bounds? := match ref.extent? with
    | some sp => some (sp.start, sp.stop)
    | none => origBounds? ref.stx
  match bounds? with
  | some (lo, hi) =>
    let rLo := mapPos lo; let rHi := mapPos hi
    if rLo < rHi && rHi ≤ raw.size then
      #[.refusedSentence ⟨rLo, rHi⟩ (indentOfRawByte raw rLo) ref.form.toString
        ref.reason.tag ref.why]
    else #[]
  | none => #[]

private def renderOpenerWithBlock (ctx : InlineCtx)
    (rLo rHi rBLo _rBHi blockNormStart : Nat)
    (opener : Arta.Certify.SentenceParts.ExtractedSentence)
    (blockChildren : Array ResultPart) : CoreM (Array ResultPart) := do
  let raw := ctx.raw
  let env := ctx.env
  let comments := ctx.comments
  let mapPos := ctx.mapPos
  let openerSents := (Arta.Obligations.sentences env opener.stx).filter fun s =>
    match s.justification?.bind (justificationOfSyntax raw mapPos) with
    | some j => j.span.stop ≤ rBLo
    | none =>
      match origBounds? s.stx with
      | some (_, e) => mapPos e ≤ rBLo
      | none => false
  let hasOpenerJust := openerSents.any (·.justification?.isSome)
  let blockStart :=
    if h : 0 < blockChildren.size then blockChildren[0].span.start else rBLo
  let rawInl ← extractedToInlines ctx opener (clipStop? := some blockNormStart)
  if !hasOpenerJust then
    let inl := spliceInlines env raw comments rLo blockStart rawInl
    let fullChildren := fillResultPartGaps env raw comments blockStart rHi blockChildren
    return #[.proofStep ⟨rLo, rHi⟩ (indentOfRawByte raw rLo) false none inl none fullChildren]
  else
    let openerEnd := match (openerSents.filterMap (·.justification?.bind (justificationOfSyntax raw mapPos))).back? with
      | some j => j.span.stop
      | none => rBLo
    let openerSteps := splitSentenceSteps env raw comments mapPos rLo openerEnd opener.stx openerSents rawInl
    match openerSteps.toList with
    | (.proofStep firstSpan firstIndent _ relation? firstInl firstJust? _) :: restOpener =>
      let childCur := match firstJust? with
        | some j => j.span.stop
        | none => firstSpan.stop
      let fullChildren := fillResultPartGaps env raw comments childCur rHi
        (restOpener.toArray ++ blockChildren)
      return #[.proofStep ⟨rLo, rHi⟩ firstIndent false relation? firstInl firstJust? fullChildren]
    | _ =>
      let inl := spliceInlines env raw comments rLo blockStart rawInl
      let fullChildren := fillResultPartGaps env raw comments blockStart rHi blockChildren
      return #[.proofStep ⟨rLo, rHi⟩ (indentOfRawByte raw rLo) false none inl none fullChildren]

/-- Render `Arta.Certify.SentenceParts.BlockItem`s into `ResultPart`s without reading any proof
    syntax children by position. -/
private partial def renderBlockItems (ctx : InlineCtx)
    (items : Array Arta.Certify.SentenceParts.BlockItem) : CoreM (Array ResultPart) := do
  let mut out : Array ResultPart := #[]
  for item in items do
    match item with
    | .proofPart headingSpan? childItems =>
      if let some hSp := headingSpan? then
        let rLo := ctx.mapPos hSp.start; let rHi := ctx.mapPos hSp.stop
        if rLo < rHi && rHi ≤ ctx.raw.size then
          let inl := spliceInlines ctx.env ctx.raw ctx.comments rLo rHi #[]
          out := out.push (.proofHeader ⟨rLo, rHi⟩ .proofOf (indentOfRawByte ctx.raw rLo) inl)
      out := out ++ (← renderBlockItems ctx childItems)
    | .caseHeader headingSpan? childItems =>
      if let some hSp := headingSpan? then
        let rLo := ctx.mapPos hSp.start; let rHi := ctx.mapPos hSp.stop
        if rLo < rHi && rHi ≤ ctx.raw.size then
          let inl := spliceInlines ctx.env ctx.raw ctx.comments rLo rHi #[]
          out := out.push (.proofHeader ⟨rLo, rHi⟩ .caseHeading (indentOfRawByte ctx.raw rLo) inl)
      out := out ++ (← renderBlockItems ctx childItems)
    | .scoped stx extent? openerOut blockSpan? childItems =>
      let blockChildren ← renderBlockItems ctx childItems
      match openerOut with
      | .refused ref =>
        out := out ++ emitRefusedPart ctx.raw ctx.mapPos ref ++ blockChildren
      | .ok opener =>
        let bounds? := match extent? with
          | some sp => some (sp.start, sp.stop)
          | none => origBounds? stx
        match bounds?, blockSpan? with
        | some (sLo, sHi), some bSp =>
          let rLo := ctx.mapPos sLo; let rHi := ctx.mapPos sHi
          let rBLo := ctx.mapPos bSp.start; let rBHi := ctx.mapPos bSp.stop
          if rLo < rBLo && rBHi == rHi && rHi ≤ ctx.raw.size then
            out := out ++ (← renderOpenerWithBlock ctx rLo rHi rBLo rBHi bSp.start opener blockChildren)
          else
            let rawInl ← extractedToInlines ctx opener
            let sents := Arta.Obligations.sentences ctx.env opener.stx
            if let some oSp := opener.extent? then
              let oLo := ctx.mapPos oSp.start; let oHi := ctx.mapPos oSp.stop
              if oLo < oHi && oHi ≤ ctx.raw.size then
                out := out ++ splitSentenceSteps ctx.env ctx.raw ctx.comments ctx.mapPos oLo oHi opener.stx sents rawInl
            out := out ++ blockChildren
        | _, _ =>
          out := out ++ blockChildren
    | .sentence outcome nestedSpan? nestedItems =>
      match outcome with
      | .refused ref =>
        out := out ++ emitRefusedPart ctx.raw ctx.mapPos ref
      | .ok sent =>
        let bounds? := match sent.extent? with
          | some sp => some (sp.start, sp.stop)
          | none => origBounds? sent.stx
        if let some (sLo, sHi) := bounds? then
          let rLo := ctx.mapPos sLo; let rHi := ctx.mapPos sHi
          if rLo < rHi && rHi ≤ ctx.raw.size then
            match nestedSpan? with
            | some bSp =>
              let rBLo := ctx.mapPos bSp.start; let rBHi := ctx.mapPos bSp.stop
              if rLo < rBLo && rBHi == rHi then
                let blockChildren ← renderBlockItems ctx nestedItems
                out := out ++ (← renderOpenerWithBlock ctx rLo rHi rBLo rBHi bSp.start sent blockChildren)
              else
                let rawInl ← extractedToInlines ctx sent
                let sents := Arta.Obligations.sentences ctx.env sent.stx
                out := out ++ splitSentenceSteps ctx.env ctx.raw ctx.comments ctx.mapPos rLo rHi sent.stx sents rawInl
            | none =>
              let rawInl ← extractedToInlines ctx sent
              let sents := Arta.Obligations.sentences ctx.env sent.stx
              out := out ++ splitSentenceSteps ctx.env ctx.raw ctx.comments ctx.mapPos rLo rHi sent.stx sents rawInl
  return out

/-- Build `ResultPart`s for proof sentences inside a tactic sequence via
    `Arta.Certify.SentenceParts.extractBlockTree`, `Arta.Obligations.sentences`, and
    `ArtaCli.Extent.of`. -/
private def buildProofSteps (env postEnv : Environment)
    (resolvedCitations : Array ArtaCli.ResolvedCitationSpan) (inScopeVars : Array Name)
    (raw : ByteArray) (comments : Array (CommentKind × ByteSpan)) (mapPos : Nat → Nat)
    (stx : Syntax) : CoreM (Array ResultPart) := do
  let (items, _) ← Arta.Certify.SentenceParts.extractBlockTree stx
  let ctx : InlineCtx := { env, postEnv, resolvedCitations, inScopeVars, raw, comments, mapPos }
  renderBlockItems ctx items

/-- Extract `@[ref ...]` and `@[junk_convention "..."]` directly from parsed `declModifiers` syntax
    via the reader's attribute accessors (ignoring comments inside `@[...]`). -/
private def extractAttrMeta (modifiers : Syntax) : Option String × Array String := Id.run do
  let mut ref? : Option String := none
  let mut conventions : Array String := #[]
  for attr in Arta.Theorems.attributeItems modifiers do
    if let some num := Arta.Numbering.refAttrNumber? attr then
      ref? := some num
    else if let some c := Arta.Junk.junkConventionAttrName? attr then
      unless conventions.contains c do conventions := conventions.push c
  return (ref?, conventions)

private def sanitizeAnchor (s : String) : String :=
  let cleaned := s.replace "." "-" |>.replace " " "-" |>.replace "#" "-"
  if cleaned.isEmpty then "decl" else cleaned

/-- A declaration's full name: the constant the elaborator declared (`CommandSnapshot.declaredName?`),
    else the reader's qualification of the written name. The written spelling stays for display. -/
private def declaredFullName (snap : ArtaCli.CommandSnapshot) (written : Name) : String :=
  (snap.declaredName?.getD (Arta.DeclarationNames.qualify snap.currNamespace written)).eraseMacroScopes.toString

/-- Extract heading metadata, modifiers, heading span, body, and proof syntax from an Arta heading.
    Returns `none` when neither `Heading.ofSyntax?` nor `numberedTheoremParts?` recognizes `inner`
    (never invent a name). -/
private def extractResultHeader (snap : ArtaCli.CommandSnapshot) (docModule : String)
    (raw : ByteArray) (mapPos : Nat → Nat) (cmdLo line : Nat) (inner : Syntax) :
    Option (ResultMeta × Syntax × Option (Nat × Nat × String) × Option Syntax × Option Syntax) :=
  match Arta.Theorems.Heading.ofSyntax? inner with
  | some h =>
    let shortName := h.name.getId.eraseMacroScopes.toString
    let fullName := declaredFullName snap h.name.getId
    let (attrRef?, attrConvs) := extractAttrMeta h.modifiers
    let headingRef? := h.number?.bind Arta.Numbering.numberText?
    let ref? := headingRef? <|> attrRef?
    let title? : Option String := h.title?.map fun (t : Syntax) =>
      let s := if t.isAtom then t.getAtomVal else (origBounds? t).map (fun (a, b) => rawSlice raw (mapPos a) (mapPos b)) |>.getD ""
      if s.startsWith "(" && s.endsWith ")" && s.length ≥ 2 then
        ((s.drop 1).dropEnd 1).toString.trimAscii.toString
      else s.trimAscii.toString
    let citedPremise? : Option PremiseKey :=
      (Arta.Theories.citedStatementParts? h.body).bind fun (citStx, _) =>
        (Arta.Theories.citationParts citStx).map fun ((src : Name), (itm : String)) => ⟨src.toString, itm⟩
    let selectors := Id.run do
      let mut s : Array String := #[fullName]
      unless s.contains shortName do s := s.push shortName
      if let some r := ref? then
        unless s.contains r do s := s.push r
      return s
    let declKind := ofHeadingKind h.kind
    let hLo : Nat := match origBounds? h.word with | some (a, _) => mapPos a | none => cmdLo
    let hEndStx := h.title?.getD h.declId
    let hHi : Nat := match origBounds? hEndStx with | some (_, b) => mapPos b | none => hLo
    let hSpan? : Option (Nat × Nat × String) :=
      if Nat.blt hLo hHi then some (hLo, hHi, h.kind.word) else none
    let metadata : ResultMeta := {
      declKind, fullName, shortName, module := docModule, ref?, title?,
      conventions := attrConvs, selectors, citedPremise?,
      anchor := sanitizeAnchor fullName, line
    }
    some (metadata, h.modifiers, hSpan?, some h.body, h.proof?)
  | none =>
    match Arta.Theorems.numberedTheoremParts? inner with
    | some nt =>
      let shortName := if nt.name.isIdent then nt.name.getId.eraseMacroScopes.toString else "theorem"
      let fullName := if nt.name.isIdent then declaredFullName snap nt.name.getId
        else (snap.declaredName?.map (·.eraseMacroScopes.toString)).getD shortName
      let (attrRef?, attrConvs) := extractAttrMeta nt.modifiers
      let ref? := Arta.Numbering.numberText? nt.number <|> attrRef?
      let selectors := Id.run do
        let mut s : Array String := #[fullName]
        unless s.contains shortName do s := s.push shortName
        if let some r := ref? then
          unless s.contains r do s := s.push r
        return s
      let hLo : Nat := match origBounds? nt.word with | some (a, _) => mapPos a | none => cmdLo
      let hHi : Nat := match origBounds? nt.declSig with | some (_, b) => mapPos b | none => hLo
      let hSpan? : Option (Nat × Nat × String) :=
        if Nat.blt hLo hHi then some (hLo, hHi, "Theorem") else none
      let metadata : ResultMeta := {
        declKind := .theorem, fullName, shortName, module := docModule, ref?, title? := none,
        conventions := attrConvs, selectors, citedPremise? := none,
        anchor := sanitizeAnchor fullName, line
      }
      some (metadata, nt.modifiers, hSpan?, none, some nt.value)
    | none => none

/-- Extract bound variable names from what elaboration recorded (`snap.recordedPreambles`),
    falling back to `Arta.Preamble.letSentenceBinders?` + `Arta.Binders.groupsOf` only when
    elaboration did not run (e.g., `--unchecked` drafts or manuscript replay). -/
private def preambleBinderNames (snap : ArtaCli.CommandSnapshot) (body : Syntax)
    (preambleSentences : Array Syntax) : Array Name := Id.run do
  let bodyPos? := body.getPos?
  if let some rec_ := snap.recordedPreambles.find? (fun r => r.body.getPos? == bodyPos?) then
    return rec_.varNames
  let mut out : Array Name := #[]
  for p in preambleSentences do
    if let some binders := Arta.Preamble.letSentenceBinders? p then
      for id in Arta.Binders.namesOf (Arta.Binders.groupsOf binders) do
        let nm := id.getId.eraseMacroScopes
        unless out.contains nm do out := out.push nm
  return out

private def runCoreIn {α : Type} (env : Environment) (fileName : String) (fileMap : FileMap)
    (currNamespace : Name) (openDecls : List OpenDecl) (action : CoreM α) : IO α := do
  let ctx : Core.Context := {
    fileName
    fileMap
    currNamespace
    openDecls
    maxHeartbeats := 0
  }
  let (a, _) ← action.toIO ctx { env }
  return a

/-- Build `ResultPart`s strictly partitioning `[cmdLo, cmdHi)` for an Arta heading/result command. -/
private def buildResultElement (snap : ArtaCli.CommandSnapshot)
    (raw : ByteArray) (comments : Array (CommentKind × ByteSpan)) (mapPos : Nat → Nat)
    (cmdLo cmdHi : Nat)
    (disclosures : Array OptOutNote) (prefixes : Array Syntax)
    (hdr : ResultMeta × Syntax × Option (Nat × Nat × String) × Option Syntax × Option Syntax) :
    CoreM Element := do
  let env := snap.innerEnv
  let postEnv := snap.postEnv
  let text := rawSlice raw cmdLo cmdHi
  let mut parts : Array ResultPart := #[]
  let mut inScopeVars : Array Name := snap.standingBinders
  -- 1. Command prefixes (`set_option ... in`, `open scoped ... in`)
  for pfx in prefixes do
    if let some (pLo, pHi) := origBounds? pfx then
      let rLo := mapPos pLo; let rHi := mapPos pHi
      if rLo < rHi && rHi ≤ cmdHi then
        parts := parts.push (.commandPrefix ⟨rLo, rHi⟩)
  -- 2. Heading metadata & parts (already extracted by `extractResultHeader`)
  let (resultMeta, modifiers, headingSpan?, bodyOpt?, proofOpt?) := hdr
  -- Modifiers: docComment & attributes
  let (docOpt?, attrOpt?) := Arta.Theorems.modifierParts modifiers
  if let some docStx := docOpt? then
    if let some (dLo, dHi) := origBounds? docStx then
      let rLo := mapPos dLo; let rHi := mapPos dHi
      if rLo < rHi && rHi ≤ cmdHi then
        parts := parts.push (.docComment ⟨rLo, rHi⟩ (parseCommentInline env none raw rLo rHi))
  if let some attrStx := attrOpt? then
    if let some (aLo, aHi) := origBounds? attrStx then
      let rLo := mapPos aLo; let rHi := mapPos aHi
      if rLo < rHi && rHi ≤ cmdHi then
        parts := parts.push (.attributes ⟨rLo, rHi⟩)
  -- Heading part
  if let some (hLo, hHi, lead) := headingSpan? then
    let inl := spliceInlines env raw comments hLo hHi #[]
    parts := parts.push (.heading ⟨hLo, hHi⟩ lead inl)
  -- Helper for preamble sentences shared across statements, definitions, and structures
  let pushPreambleClauses (preambleSentences : Array Syntax) (vars : Array Name)
      (acc : Array ResultPart) : CoreM (Array ResultPart) := do
    let mut out := acc
    for p in preambleSentences do
      if let some (pLo, pHi) := origBounds? p then
        let rLo := mapPos pLo; let rHi := mapPos pHi
        if rLo < rHi && rHi ≤ cmdHi then
          let cKind : ClauseKind := if p.isOfKind ``Arta.Preamble.notedSentence then .noted else .preamble
          let just? := (Arta.Obligations.sentences env p).findSome? fun s =>
            s.justification?.bind (justificationOfSyntax raw mapPos)
          let (just?, inlEnd) := match just? with
            | some j => if j.span.stop == rHi && rLo < j.span.start then (some j, j.span.start) else (none, rHi)
            | none => (none, rHi)
          let rawInl ← collectSentenceInlines env postEnv snap.resolvedCitations vars snap.recordedPatterns raw comments mapPos p
          let inl := spliceInlines env raw comments rLo inlEnd rawInl
          out := out.push (.statementClause ⟨rLo, rHi⟩ cKind (indentOfRawByte raw rLo) none false inl just?)
    return out
  -- Statement / definition body
  if let some body := bodyOpt? then
    let (citation?, stmtNode) := match Arta.Theories.citedStatementParts? body with
      | some (citation, statement) => (some citation, statement)
      | none => (none, body)
    if let some (cLo, cHi) := citation?.bind origBounds? then
      let rLo := mapPos cLo; let rHi := mapPos cHi
      if rLo < rHi && rHi ≤ cmdHi then
        parts := parts.push (.headingCitation ⟨rLo, rHi⟩ (spliceInlines env raw comments rLo rHi #[]))
    if let some (preambleSentences, conclStx) := Arta.Theorems.statementParts? stmtNode then
      inScopeVars := snap.standingBinders ++ preambleBinderNames snap stmtNode preambleSentences
      parts ← pushPreambleClauses preambleSentences inScopeVars parts
      if let some (cLo, cHi) := origBounds? conclStx then
        let rLo := mapPos cLo; let rHi := mapPos cHi
        if rLo < rHi && rHi ≤ cmdHi then
          let rawInl ← collectSentenceInlines env postEnv snap.resolvedCitations inScopeVars snap.recordedPatterns raw comments mapPos conclStx
          let inl := spliceInlines env raw comments rLo rHi rawInl
          parts := parts.push (.statementClause ⟨rLo, rHi⟩ .conclusion (indentOfRawByte raw rLo) none false inl none)
    else if let some (preambleSentences, defStx) := Arta.Definitions.definitionParts? stmtNode then
      inScopeVars := snap.standingBinders ++ preambleBinderNames snap stmtNode preambleSentences
      parts ← pushPreambleClauses preambleSentences inScopeVars parts
      if let some (dLo, dHi) := origBounds? defStx then
        let rLo := mapPos dLo; let rHi := mapPos dHi
        if rLo < rHi && rHi ≤ cmdHi then
          let mut rawInl ← collectSentenceInlines env postEnv snap.resolvedCitations inScopeVars snap.recordedPatterns raw comments mapPos defStx
          if let some (_, _, _, listNode) := Arta.Definitions.inductiveParts? defStx then
            if let some (listLo, listHi) := origBounds? listNode then
              let rListLo := mapPos listLo; let rListHi := mapPos listHi
              for (rCtx, rStx) in snap.readTexts do
                if let some (rtLo, rtHi) := origBounds? rStx then
                  let rrtLo := mapPos rtLo; let rrtHi := mapPos rtHi
                  if rListLo ≤ rrtLo && rrtHi ≤ rListHi then
                    rawInl := rawInl ++ (← withEnv rCtx.env <| collectTermInlines rCtx.env postEnv snap.resolvedCitations inScopeVars snap.recordedPatterns raw comments mapPos .term rStx)
          let inl := spliceInlines env raw comments rLo rHi rawInl
          parts := parts.push (.statementClause ⟨rLo, rHi⟩ .definitionBody (indentOfRawByte raw rLo) none false inl none)
    else if let some (preambleSentences, structStx) := Arta.Structures.structureBodyParts? stmtNode then
      inScopeVars := snap.standingBinders ++ preambleBinderNames snap stmtNode preambleSentences
      parts ← pushPreambleClauses preambleSentences inScopeVars parts
      if let some sp := Arta.Structures.structureSentenceParts? structStx then
        -- Structure head: `A <noun> is a <carrier> [together with]`
        let headEndStx := sp.togetherWithEnd?.getD sp.carrierText
        if let (some (hLo, _), some (_, hHi)) := (origBounds? sp.articleStx, origBounds? headEndStx) then
          let rLo := mapPos hLo; let rHi := mapPos hHi
          if rLo < rHi && rHi ≤ cmdHi then
            let headCtx : InlineCtx := {
              env, postEnv, resolvedCitations := snap.resolvedCitations,
              inScopeVars, recordedPatterns := snap.recordedPatterns,
              raw, comments, mapPos
            }
            let mut hInl : Array Inline := lowerPatternSpan headCtx sp.noun
            hInl := hInl ++ lowerCarrier env snap.structureCarrier? raw comments mapPos
            let inl := spliceInlines env raw comments rLo rHi hInl
            parts := parts.push (.statementClause ⟨rLo, rHi⟩ .structureHead (indentOfRawByte raw rLo) none false inl none)
        -- Structure data fields, attaching each trailing `,` / `, and` separator
        for (fc, sepOpt?) in sp.fields do
          if let some (fLo, fHi0) := origBounds? fc then
            let fHi := match sepOpt?.bind origBounds? with
              | some (_, sHi) => max fHi0 sHi
              | none => fHi0
            let rLo := mapPos fLo; let rHi := mapPos fHi
            if rLo < rHi && rHi ≤ cmdHi then
              let fieldCtx : InlineCtx := {
                env, postEnv, resolvedCitations := snap.resolvedCitations,
                inScopeVars, recordedPatterns := snap.recordedPatterns,
                raw, comments, mapPos
              }
              let mut fInl : Array Inline := #[]
              if let some fp := Arta.Structures.fieldClauseParts? fc then
                fInl := fInl ++ lowerPatternSpan fieldCtx fp.pattern
                if let some resStx := fp.result? then
                  fInl := fInl ++ (← collectSentenceInlines env postEnv snap.resolvedCitations inScopeVars snap.recordedPatterns raw comments mapPos resStx)
                if let some bindStx := fp.binders? then
                  fInl := fInl ++ (← collectSentenceInlines env postEnv snap.resolvedCitations inScopeVars snap.recordedPatterns raw comments mapPos bindStx)
              parts := parts.push (.statementClause ⟨rLo, rHi⟩ .structureField (indentOfRawByte raw rLo)
                none true (spliceInlines env raw comments rLo rHi fInl) none)
        -- Structure axioms (`such that ...`) using `snap.readTexts` for re-parsed syntax
        if let some (suchStx, thatStx) := sp.axiomsIntro? then
          if let (some (stLo, _), some (_, stHi)) := (origBounds? suchStx, origBounds? thatStx) then
            let rLo := mapPos stLo; let rHi := mapPos stHi
            if rLo < rHi && rHi ≤ cmdHi then
              parts := parts.push (.statementClause ⟨rLo, rHi⟩ .structureHead (indentOfRawByte raw rLo)
                none false (spliceInlines env raw comments rLo rHi #[]) none)
          for (item, sepOpt?) in sp.axioms do
            if let some (iLo, iHi0) := origBounds? item then
              let iHi := match sepOpt?.bind origBounds? with
                | some (_, sHi) => max iHi0 sHi
                | none => iHi0
              let rLo := mapPos iLo; let rHi := mapPos iHi
              if rLo < rHi && rHi ≤ cmdHi then
                let labelStr := match Arta.LabelledLists.labelledItemParts? item with
                  | some (lbl, _) => " ".intercalate (Arta.LabelledLists.itemLabelWords lbl)
                  | none => ""
                let label? := if labelStr.isEmpty then none else some labelStr
                -- Match re-parsed syntax from `snap.readTexts` inside `[rLo, rHi)`
                let mut aInl : Array Inline := #[]
                for (rCtx, rStx) in snap.readTexts do
                  if let some (rtLo, rtHi) := origBounds? rStx then
                    let rrtLo := mapPos rtLo; let rrtHi := mapPos rtHi
                    if rLo ≤ rrtLo && rrtHi ≤ rHi then
                      if rStx.isOfKind ``Arta.Structures.existentialItem then
                        aInl := aInl ++ (← withEnv rCtx.env <| collectSentenceInlines rCtx.env postEnv snap.resolvedCitations inScopeVars snap.recordedPatterns raw comments mapPos rStx)
                      else
                        aInl := aInl ++ (← withEnv rCtx.env <| collectTermInlines rCtx.env postEnv snap.resolvedCitations inScopeVars snap.recordedPatterns raw comments mapPos .term rStx)
                parts := parts.push (.statementClause ⟨rLo, rHi⟩ .structureAxiom (indentOfRawByte raw rLo)
                  label? true (spliceInlines env raw comments rLo rHi aInl) none)
    else if let some (bLo, bHi) := origBounds? body then
      let rLo := mapPos bLo; let rHi := mapPos bHi
      if rLo < rHi && rHi ≤ cmdHi then
        let rawInl ← collectSentenceInlines env postEnv snap.resolvedCitations inScopeVars snap.recordedPatterns raw comments mapPos body
        let inl := spliceInlines env raw comments rLo rHi rawInl
        parts := parts.push (.statementClause ⟨rLo, rHi⟩ .definitionBody (indentOfRawByte raw rLo) none false inl none)
  -- Proof and proof suffixes (`termination_by`, `decreasing_by`, `where`)
  if let some proof := proofOpt? then
    if let some ps := Arta.Theorems.proofSyntaxParts? proof then
      if proof.isOfKind ``Arta.Theorems.proof then
        match ps.byTactic? with
        | some (kwStx, tacSeq) =>
          if let some (kwLo, kwHi) := origBounds? kwStx then
            let rLo := mapPos kwLo; let rHi := mapPos kwHi
            if rLo < rHi && rHi ≤ cmdHi then
              parts := parts.push (.proofHeader ⟨rLo, rHi⟩ .proof (indentOfRawByte raw rLo) (spliceInlines env raw comments rLo rHi #[]))
          parts := parts ++ (← buildProofSteps env postEnv snap.resolvedCitations inScopeVars raw comments mapPos tacSeq)
        | none =>
          if let some (bLo, bHi) := origBounds? ps.rawBody then
            let rLo := mapPos bLo; let rHi := mapPos bHi
            if rLo < rHi && rHi ≤ cmdHi then parts := parts.push (.rawProof ⟨rLo, rHi⟩)
      else
        if let some (vLo, vHi) := origBounds? ps.rawBody then
          let rLo := mapPos vLo; let rHi := mapPos vHi
          if rLo < rHi && rHi ≤ cmdHi then parts := parts.push (.rawProof ⟨rLo, rHi⟩)
      let s1? := origBounds? ps.terminationSuffix
      let s2? := origBounds? ps.whereDecls
      let sufSpan? := match s1?, s2? with
        | some (lo₁, hi₁), some (lo₂, hi₂) => some (min lo₁ lo₂, max hi₁ hi₂)
        | some p, none | none, some p => some p
        | none, none => none
      if let some (sLo, sHi) := sufSpan? then
        let rLo := mapPos sLo; let rHi := mapPos sHi
        if rLo < rHi && rHi ≤ cmdHi then
          parts := parts.push (.proofSuffix ⟨rLo, rHi⟩)
    else if let some (pLo, pHi) := origBounds? proof then
      let rLo := mapPos pLo; let rHi := mapPos pHi
      if rLo < rHi && rHi ≤ cmdHi then parts := parts.push (.rawProof ⟨rLo, rHi⟩)
  -- Strictly partition `[cmdLo, cmdHi)` using sorted non-overlapping `parts` + trivia gaps
  let sorted := parts.qsort fun a b =>
    a.span.start < b.span.start || (a.span.start == b.span.start && a.span.stop > b.span.stop)
  let mut finalParts : Array ResultPart := #[]
  let mut cur := cmdLo
  for part in sorted do
    let s := part.span
    if s.start < cur || s.stop > cmdHi || !(s.start < s.stop) then continue
    if cur < s.start then
      finalParts := finalParts ++ resultPartGap env raw comments cur s.start
    finalParts := finalParts.push part
    cur := s.stop
  if cur < cmdHi then
    finalParts := finalParts ++ resultPartGap env raw comments cur cmdHi
  return .result ⟨cmdLo, cmdHi⟩ text resultMeta disclosures finalParts

/-- Build `Element.otherDecl` strictly partitioning `[cmdLo, cmdHi)` for an ordinary Lean declaration
    (`def`, `abbrev`, `theorem`, `structure`, `instance`, etc.), parsing its `docComment` in
    `snap.innerEnv` (`test_command_local_scope`). -/
private def buildOtherDeclElement (snap : ArtaCli.CommandSnapshot)
    (raw : ByteArray) (comments : Array (CommentKind × ByteSpan)) (mapPos : Nat → Nat)
    (cmdLo cmdHi : Nat)
    (disclosures : Array OptOutNote) (prefixes : Array Syntax) (inner : Syntax) : Element := Id.run do
  let env := snap.innerEnv
  let text := rawSlice raw cmdLo cmdHi
  let line := lineOfRawByte raw cmdLo
  let (modifiers, _, keyword, nameStx?) := match Arta.Setup.declarationHeader? inner with
    | some parts => parts
    | none => (mkNullNode #[], inner, "decl", none)
  -- The declared constant, never the first identifier of the body.
  -- Omit the optional anchor when no declared name is known.
  let (fullName, anchor?) : String × Option String :=
    match nameStx?.filter (·.isIdent) with
    | some nm =>
      let fn := declaredFullName snap nm.getId
      (fn, some (sanitizeAnchor fn))
    | none =>
      match snap.declaredName? with
      | some declName =>
        let fn := declName.eraseMacroScopes.toString
        (fn, some (sanitizeAnchor fn))
      | none => (keyword, none)
  let mut parts : Array OtherPart := #[]
  for pfx in prefixes do
    if let some (pLo, pHi) := origBounds? pfx then
      let rLo := mapPos pLo; let rHi := mapPos pHi
      if rLo < rHi && rHi ≤ cmdHi then
        parts := parts.push (.commandPrefix ⟨rLo, rHi⟩)
  let (docOpt?, attrOpt?) := Arta.Theorems.modifierParts modifiers
  if let some docStx := docOpt? then
    if let some (dLo, dHi) := origBounds? docStx then
      let rLo := mapPos dLo; let rHi := mapPos dHi
      if rLo < rHi && rHi ≤ cmdHi then
        parts := parts.push (.docComment ⟨rLo, rHi⟩ (parseCommentInline env none raw rLo rHi))
  if let some attrStx := attrOpt? then
    if let some (aLo, aHi) := origBounds? attrStx then
      let rLo := mapPos aLo; let rHi := mapPos aHi
      if rLo < rHi && rHi ≤ cmdHi then
        parts := parts.push (.attributes ⟨rLo, rHi⟩)
  let sorted := parts.qsort fun a b =>
    a.span.start < b.span.start || (a.span.start == b.span.start && a.span.stop > b.span.stop)
  let mut finalParts : Array OtherPart := #[]
  let mut cur := cmdLo
  for part in sorted do
    let s := part.span
    if s.start < cur || s.stop > cmdHi || !(s.start < s.stop) then continue
    if cur < s.start then
      finalParts := finalParts ++ otherPartGap env raw comments cur s.start
    finalParts := finalParts.push part
    cur := s.stop
  if cur < cmdHi then
    finalParts := finalParts ++ otherPartGap env raw comments cur cmdHi
  return .otherDecl ⟨cmdLo, cmdHi⟩ text line keyword fullName anchor? disclosures finalParts

private def isSetupCommandKind (kind : Name) : Bool :=
  #[``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end,
    ``Lean.Parser.Command.open, ``Lean.Parser.Command.universe, ``Lean.Parser.Command.variable,
    ``Lean.Parser.Command.set_option, ``Lean.Parser.Command.attribute, ``Lean.Parser.Command.export,
    `Arta.Prerequisites.artaBook, `Arta.Prerequisites.artaChunk,
    `Arta.Counterparts.artaCounterparts, `Arta.Prerequisites.artaPlumbingNames,
    `Arta.Identification.declareIdentification, `Arta.Application.declareApplication,
    `Arta.Statements.registerJunkConvention, `Arta.Transcription.transcriptionsComplete
  ].contains kind

/-! ## Top-level document assembly -/

private def pushTopTrivia (localEnv : Environment) (fallbackEnv? : Option Environment)
    (raw : ByteArray) (comments : Array (CommentKind × ByteSpan)) (seenCode : Bool)
    (lo hi : Nat) (elems : Array Element) : Array Element := Id.run do
  let mut out := elems
  for (ck?, span) in partitionByComments comments lo hi do
    let text := rawSlice raw span.start span.stop
    match ck? with
    | some ck =>
      let isLic := !seenCode && isLicenseHeaderText text
      let inl := parseCommentInline localEnv fallbackEnv? raw span.start span.stop
      out := out.push (.comment span text ck isLic inl)
    | none =>
      if isAllAsciiWs raw span.start span.stop then
        out := out.push (.whitespace span text)
      else
        out := out.push (.commandCode span text (lineOfRawByte raw span.start) #[])
  return out

/-- Collect the raw byte spans `(start, stop)` of the parts of `stx` whose kind is `wanted`. -/
private partial def collectSpans (mapPos : Nat → Nat) (wanted : Name → Bool) (stx : Syntax)
    (acc : Std.HashSet (Nat × Nat)) : Std.HashSet (Nat × Nat) :=
  match stx with
  | .node _ kind args =>
    let acc :=
      if wanted kind then
        match origBounds? stx with
        | some (lo, hi) => acc.insert (mapPos lo, mapPos hi)
        | none => acc
      else acc
    args.foldl (init := acc) fun s child => collectSpans mapPos wanted child s
  | _ => acc

/-- What Lean made of the arrows and the `∀`s of a command, each by its raw byte span `(start, stop)`.
    One that Lean did not elaborate is in neither set. -/
private structure ElaboratedPis where
  /-- Every non-dependent `A → B` (`Lean.Parser.Term.arrow`; no `depArrow`, and no limit of a big operator) between
      propositions. An arrow of types is not here: `ℕ → ℕ`, `Fin n → ℚ`, `ℕ → Prop`, `P → ℕ`, `ℕ → 0 = 0`. -/
  propArrows : Std.HashSet (Nat × Nat) := {}
  /-- Every `∀` that is no proposition but a type of functions: `∀ m : ℕ, Fin m → Bool`. -/
  typeForalls : Std.HashSet (Nat × Nat) := {}

/-- The arrows and the `∀`s in `snap` as `snap.infoTrees` has them. -/
private def elaboratedPis (snap : ArtaCli.CommandSnapshot) (mapPos : Nat → Nat) : IO ElaboratedPis := do
  let spansOf (wanted : Name → Bool) : Std.HashSet (Nat × Nat) :=
    snap.readTexts.foldl (init := collectSpans mapPos wanted snap.cmd {}) fun s (_, rt) =>
      collectSpans mapPos wanted rt s
  let arrowSpans := spansOf (· == ``Lean.Parser.Term.arrow)
  let forallSpans := spansOf fun kind => kind == ``Lean.Parser.Term.forall || kind == `Lean.«term∀__,_»
  if arrowSpans.isEmpty && forallSpans.isEmpty then return {}
  let mut candidates : Array ((Nat × Nat) × ContextInfo × TermInfo) := #[]
  for tree in snap.infoTrees do
    candidates := tree.foldInfo (init := candidates) fun ctx info acc =>
      match info with
      | .ofTermInfo ti =>
        let bounds? : Option (Nat × Nat) :=
          match ti.stx.getPos?, ti.stx.getTailPos? with
          | some lo, some hi =>
            if lo.byteIdx < hi.byteIdx then some (lo.byteIdx, hi.byteIdx)
            else origBounds? ti.stx
          | _, _ => origBounds? ti.stx
        match bounds? with
        | some (lo, hi) =>
          let span := (mapPos lo, mapPos hi)
          if arrowSpans.contains span || forallSpans.contains span then acc.push (span, ctx, ti) else acc
        | none => acc
      | _ => acc
  let mut sawProp : Std.HashSet (Nat × Nat) := {}
  let mut sawNonProp : Std.HashSet (Nat × Nat) := {}
  for (span, ctx, ti) in candidates do
    if sawNonProp.contains span then continue
    let verdict : Option Bool ← ctx.runMetaM ti.lctx do
      let isProp? (type : Lean.Expr) : Lean.MetaM (Option Bool) := do
        let sort ← Lean.Meta.whnfR (← Lean.instantiateMVars (← Lean.Meta.inferType type))
        return if sort.isSort then some sort.isProp else none
      try
        let e := (← Lean.instantiateMVars ti.expr).consumeMData
        match e with
        | .forallE _ dom body _ =>
          if forallSpans.contains span then return ← isProp? e
          if body.hasLooseBVars then return some false
          let some domIsProp ← isProp? dom | return none
          let some wholeIsProp ← isProp? e | return none
          return some (domIsProp && wholeIsProp)
        | _ => return none
      catch _ => return none
    match verdict with
    | some true => sawProp := sawProp.insert span
    | some false => sawNonProp := sawNonProp.insert span
    | none => pure ()
  return {
    propArrows := sawProp.filter fun span => arrowSpans.contains span && !sawNonProp.contains span
    typeForalls := sawNonProp.filter forallSpans.contains }

/-- Upgrade every binary `.infix "→"` node of `pis.propArrows` to `.propArrow`, and lower every `.quant` node of
    `pis.typeForalls` to a `.group`: its `∀` quantifies no claim, so a page prints no words for it. -/
private partial def markFormulaPis (raw : ByteArray) (pis : ElaboratedPis) : FormulaNode → FormulaNode
  | .node span kind op? prec? children =>
    let children' := children.map (markFormulaPis raw pis)
    let isBinaryArrow : Bool :=
      let sig := children'.filter fun
        | .whitespace _ | .comment .. => false
        | _ => true
      match sig.toList with
      | [_, .symbol s .., _] => raw.extract s.start s.stop == "→".toUTF8
      | _ => false
    let kind' :=
      if kind == .infix && op? == some "→" && prec? == some 25 && isBinaryArrow &&
          pis.propArrows.contains (span.start, span.stop) then
        .propArrow
      else if kind == .quant && pis.typeForalls.contains (span.start, span.stop) then .group
      else kind
    .node span kind' op? prec? children'
  | other => other

private def markInlinePis (raw : ByteArray) (pis : ElaboratedPis) : Inline → Inline
  | .formula span role disp tree =>
    .formula span role disp (markFormulaPis raw pis tree)
  | other => other

private partial def markResultPartPis (raw : ByteArray) (pis : ElaboratedPis) : ResultPart → ResultPart
  | .heading span lead inl =>
    .heading span lead (inl.map (markInlinePis raw pis))
  | .headingCitation span inl =>
    .headingCitation span (inl.map (markInlinePis raw pis))
  | .statementClause span ck ind lbl isList inl just? =>
    .statementClause span ck ind lbl isList (inl.map (markInlinePis raw pis)) just?
  | .proofHeader span hk ind inl =>
    .proofHeader span hk ind (inl.map (markInlinePis raw pis))
  | .proofStep span ind aligned rel? inl just? children =>
    .proofStep span ind aligned rel? (inl.map (markInlinePis raw pis)) just?
      (children.map (markResultPartPis raw pis))
  | other => other

private def markElementPis (raw : ByteArray) (pis : ElaboratedPis) : Element → Element
  | .result span text meta_ discl parts =>
    .result span text meta_ discl (parts.map (markResultPartPis raw pis))
  | .standing span text line discl inl =>
    .standing span text line discl (inl.map (markInlinePis raw pis))
  | other => other

/-- Assemble a verified `ArtaRender.Document` from a single-read `SourceSnapshot`, parsed `header`,
    per-command `CommandSnapshot`s, and `OptOutNote`s. Fails closed if `verifyPartition` fails.
    `mapPos` defaults to `snapshot.sourceFile.rawOffset` for normalized file parses; callers
    supplying a tree whose positions are already raw byte offsets (e.g., `ofCommand` from
    `ArtaCore.Input.Parser.parseProof`) pass `id`. -/
def buildDocument (snapshot : ArtaCli.SourceSnapshot) (moduleName : String) (sourceLabel : String)
    (header : TSyntax ``Lean.Parser.Module.header) (snapshots : Array ArtaCli.CommandSnapshot)
    (optOutNotes : Array OptOutNote) (finalEnv : Environment)
    (mapPos : Nat → Nat := snapshot.sourceFile.rawOffset)
    (sourceText : String := snapshot.sourceFile.normalized) : IO (Except String Document) := do
  let raw := snapshot.rawBytes
  let fileMap := FileMap.ofString sourceText
  let modEnv := buildModuleNotationEnv finalEnv snapshots
  -- Extract every comment span strictly from Lean's original token trivia (header, commands incl. eoi,
  -- and re-parsed readTexts).
  let allSyntaxTrees : Array Syntax := Id.run do
    let mut ts : Array Syntax := #[header.raw]
    for snap in snapshots do
      ts := ts.push snap.cmd
      for (_, rt) in snap.readTexts do
        ts := ts.push rt
    return ts
  let docComments := ArtaCli.triviaComments finalEnv raw mapPos allSyntaxTrees
  let mut elems : Array Element := #[]
  let mut cur := 0
  let mut seenCode := false
  let mut firstNamespace? : Option String := none
  let initialEnv := if h : 0 < snapshots.size then snapshots[0].postEnv else finalEnv

  -- 1. Header items (`prelude`, `module`, each `import` item)
  let headerItems : Array Syntax := Id.run do
    let mut items : Array Syntax := #[]
    for arg in header.raw.getArgs do
      if arg.isOfKind nullKind then
        for sub in arg.getArgs do
          if (origBounds? sub).isSome then items := items.push sub
      else if (origBounds? arg).isSome then
        items := items.push arg
    return items
  for hItem in headerItems do
    if let some (hLo, hHi) := origBounds? hItem then
      let rLo := mapPos hLo; let rHi := mapPos hHi
      if cur ≤ rLo && rLo < rHi && rHi ≤ raw.size then
        if cur < rLo then
          elems := pushTopTrivia initialEnv (some modEnv) raw docComments seenCode cur rLo elems
        elems := elems.push (.headerItem ⟨rLo, rHi⟩ (rawSlice raw rLo rHi) (lineOfRawByte raw rLo))
        seenCode := true
        cur := rHi

  -- 2. Commands in source order
  let mut lastEnv := initialEnv
  let mut lastNs := Name.anonymous
  for snap in snapshots do
    let cmd := snap.cmd
    if Parser.isTerminalCommand cmd then continue
    let some (cLo, cHi) := origBounds? cmd | continue
    let rLo := mapPos cLo; let rHi := mapPos cHi
    if rLo < cur || !(rLo < rHi) || rHi > raw.size then continue
    if cur < rLo then
      let fallback? := if lastNs.isAnonymous then some modEnv else none
      elems := pushTopTrivia lastEnv fallback? raw docComments seenCode cur rLo elems
    let cmdDisclosures := optOutNotes.filter fun n => rLo ≤ n.span.start && n.span.stop ≤ rHi
    let (prefixes, inner) := ArtaCli.splitCommandIn cmd
    let innerKind := inner.getKind
    if firstNamespace?.isNone then
      if let some ns := Arta.Setup.namespaceName? inner then
        firstNamespace? := some ns.toString
    let text := rawSlice raw rLo rHi
    let line := lineOfRawByte raw rLo
    let elem : Element ←
      -- Standalone `set_option arta.…` opt-out
      if prefixes.isEmpty && innerKind == ``Lean.Parser.Command.set_option &&
          cmdDisclosures.size == 1 && cmdDisclosures[0]!.span == ⟨rLo, rHi⟩ then
        pure (.optOut ⟨rLo, rHi⟩ text cmdDisclosures[0]!)
      -- Module docstring `/-! ... -/` (never the license header), with `modEnv` as a fallback
      else if prefixes.isEmpty && innerKind == ``Lean.Parser.Command.moduleDoc then
        pure (.moduleDoc ⟨rLo, rHi⟩ text (parseCommentInline snap.innerEnv (some modEnv) raw rLo rHi))
      -- Arta result/definition/numbered theorem heading; fall through to `commandCode`
      -- when both result accessors fail (invent no name).
      else if let some hdr :=
          if innerKind == ``Arta.Theorems.resultHeading ||
             innerKind == ``Arta.Theorems.definitionHeading ||
             innerKind == ``Arta.Theorems.numberedTheorem then
            extractResultHeader snap moduleName raw mapPos rLo line inner
          else none then
        runCoreIn snap.innerEnv sourceLabel fileMap snap.currNamespace snap.openDecls <|
          buildResultElement snap raw docComments mapPos rLo rHi cmdDisclosures prefixes hdr
      -- Standing assumptions (`Throughout, ...`)
      else if innerKind == ``Arta.Standing.throughout then do
        let mut rawInl : Array Inline := #[]
        for pfx in prefixes do
          if let some (pLo, pHi) := origBounds? pfx then
            let prLo := mapPos pLo; let prHi := mapPos pHi
            if prLo < prHi && prHi ≤ rHi then rawInl := rawInl.push (.commandPrefix ⟨prLo, prHi⟩)
        let sentInl ← runCoreIn snap.innerEnv sourceLabel fileMap snap.currNamespace snap.openDecls <|
          collectSentenceInlines snap.innerEnv snap.postEnv snap.resolvedCitations snap.standingBinders snap.recordedPatterns raw docComments mapPos inner
        rawInl := rawInl ++ sentInl
        pure (.standing ⟨rLo, rHi⟩ text line cmdDisclosures (spliceInlines snap.innerEnv raw docComments rLo rHi rawInl))
      -- Convention adoption (`Throughout, we think of ...` / `Throughout, we apply ...`)
      else if innerKind == ``Arta.Identification.adoptIdentification ||
              innerKind == ``Arta.Application.adoptApplication then pure (Id.run do
        let mut rawInl : Array Inline := #[]
        for pfx in prefixes do
          if let some (pLo, pHi) := origBounds? pfx then
            let prLo := mapPos pLo; let prHi := mapPos pHi
            if prLo < prHi && prHi ≤ rHi then rawInl := rawInl.push (.commandPrefix ⟨prLo, prHi⟩)
        return .convention ⟨rLo, rHi⟩ text line cmdDisclosures (spliceInlines snap.innerEnv raw docComments rLo rHi rawInl))
      -- Discharge adaptor line (`Theorem 3.8 of Source is proved by thm`), captured inside
      -- `Arta.Theories.elabAdaptorLine`'s live scope. Unresolved
      -- draft adaptor lines (where `snap.recordedAdaptor?` is `none`) stay `commandCode`.
      else if let some adaptor := snap.recordedAdaptor? then pure (Id.run do
        let provedMod := if adaptor.module.isAnonymous then "_stdin" else adaptor.module.toString
        let mut rawInl : Array Inline := #[]
        for pfx in prefixes do
          if let some (pLo, pHi) := origBounds? pfx then
            let prLo := mapPos pLo; let prHi := mapPos pHi
            if prLo < prHi && prHi ≤ rHi then rawInl := rawInl.push (.commandPrefix ⟨prLo, prHi⟩)
        return .discharge ⟨rLo, rHi⟩ text line ⟨adaptor.source.toString, adaptor.item⟩
          provedMod adaptor.proof.toString
          cmdDisclosures (spliceInlines snap.innerEnv raw docComments rLo rHi rawInl))
      -- Ordinary Lean declarations (`def`, `theorem`, `structure`, `instance`, etc.)
      else if innerKind == ``Lean.Parser.Command.declaration then
        pure (buildOtherDeclElement snap raw docComments mapPos rLo rHi cmdDisclosures prefixes inner)
      -- Setup commands (`namespace`, `section`, `end`, `open`, `variable`, `set_option`, `arta_book`, etc.)
      else if isSetupCommandKind innerKind then
        pure (.setup ⟨rLo, rHi⟩ text line cmdDisclosures)
      -- All other commands (`#guard_msgs`, `realize_cases`, `notation`, etc.)
      else
        pure (.commandCode ⟨rLo, rHi⟩ text line cmdDisclosures)
    let elem := markElementPis raw (← elaboratedPis snap mapPos) elem
    elems := elems.push elem
    seenCode := true
    cur := rHi
    lastEnv := snap.postEnv
    lastNs := snap.currNamespace

  -- 3. Trailing trivia (whitespace / comments after last command / `end`)
  if cur < raw.size then
    let fallback? := if lastNs.isAnonymous then some modEnv else none
    elems := pushTopTrivia lastEnv fallback? raw docComments seenCode cur raw.size elems

  let doc : Document := {
    schema := schemaVersion
    module := if moduleName.isEmpty then "_stdin" else moduleName
    namespace? := firstNamespace?
    sourceLabel
    sourceBytes := raw.size
    sourceSha256 := snapshot.sha256
    elements := elems
  }
  match Document.verifyPartition raw snapshot.sha256 doc with
  | .ok () => return .ok doc
  | .error e => return .error e

/-! ## Single-command entry point for manuscript replay -/

/-- Build and verify a `Document` for a single parsed command (e.g., `ArtaCore.Input.Parser.ParsedProof.syntaxTree`). -/
def ofCommand (env : Environment) (rawBytes : ByteArray) (moduleName sourceLabel : String)
    (cmd : Syntax) (namespace? : Option String := none) : IO (Except String Document) := do
  match ArtaCli.SourceSnapshot.ofBytes rawBytes with
  | .error e => return .error e
  | .ok snapshot =>
    let snap : ArtaCli.CommandSnapshot := {
      cmd
      postEnv := env
      innerEnv := env
      activeScopes := ArtaCli.activeParserScopesOf env
      currNamespace := namespace?.map String.toName |>.getD .anonymous
      openDecls := []
      standingBinders := #[]
      readTexts := #[]
      infoTrees := {}
    }
    let emptyHeader : TSyntax ``Lean.Parser.Module.header := ⟨mkNullNode #[]⟩
    -- `ArtaCore.Input.Parser.parseProof` already restores raw byte offsets (including CRLF and BOM)
    -- on `ParsedProof.syntaxTree`, so pass the identity position map and raw source text.
    buildDocument snapshot moduleName sourceLabel emptyHeader #[snap] #[] env
      (mapPos := id) (sourceText := snapshot.sourceFile.raw)

/-! ## Checked and unchecked document generation -/

/-- Run `ArtaCli.checkCore` on an already-read `SourceSnapshot` and emit a verified `Document`
    plus what the check captured, its `transcribedLibraries` record among it, **iff** `check` accepts
    (a refused file always gives `none`). -/
def checkWithDocument (path : System.FilePath) (snapshot : ArtaCli.SourceSnapshot)
    (setup : ArtaCli.FileSetup) (certify : Bool := ArtaCli.certificationPipelineComplete)
    (junk : Arta.Junk.Mode := .fail) (notABook : Bool := false)
    (trust : Arta.Prerequisites.TrustPolicy := {}) :
    IO (ArtaCli.CheckResult × Option (ArtaCli.CheckCapture × Except String Document)) := do
  let (result, captured?) ← ArtaCli.checkCore path snapshot setup certify junk notABook
    (trust := trust) (capture := true)
  match captured? with
  | none => return (result, none)
  | some cap =>
    let label := path.fileName.getD path.toString
    let docRes ← buildDocument snapshot setup.module.toString label cap.header cap.snapshots
      cap.optOutNotes cap.state.commandState.env
    return (result, some (cap, docRes))

/-- Parse a file in `--unchecked` mode without running proof validation and emit a verified `Document`.
    Shares `ArtaCli.processCommands` (and therefore `ArtaCli.processCommand` / `terminalCommandError?`
    and `ArtaCli.captureCommandState`) with `checkCore` so end-of-input enforcement and scoped option
    capture match `check`. -/
def uncheckedDocument (path : System.FilePath) (snapshot : ArtaCli.SourceSnapshot)
    (setup : ArtaCli.FileSetup) : IO (Except String Document) := do
  let snapshotsRef ← IO.mkRef #[]
  ArtaCli.noteOptOuts
  let { header, state, messages, .. } ←
    ArtaCli.elaborateWith path setup (input? := some snapshot.sourceFile.raw)
      (ArtaCli.processCommands (validate := false) (snapshots? := some snapshotsRef)
        (keepElabMessages := false))
  if messages.hasErrors then
    let mut errs : Array String := #[]
    for m in messages.toList do
      if m.severity == .error then
        errs := errs.push s!"line {m.pos.line}: {← m.data.toString}"
    return .error ("; ".intercalate errs.toList)
  let optOuts ← ArtaCli.optOutsNoted snapshot.sourceFile (← Language.Lean.reparseOptions setup.options)
  let label := path.fileName.getD path.toString
  buildDocument snapshot setup.module.toString label header (← snapshotsRef.get) optOuts.inText
    state.commandState.env

/-! ## CLI entry points (`dev render-document` and `dev verify-digests`) -/

/-- Create `outPath` exclusively (atomic `O_CREAT | O_EXCL` via `IO.FS.Mode.writeNew`) and write
    `content` as UTF-8. Refuses same-file, aliases (symlinks, dangling symlinks, hard links,
    symlinked parent directories, relative/dotdot aliases), and any pre-existing file or directory
    without modifying any existing path. -/
def writeDocumentExclusive (inputPath outPath : System.FilePath) (content : String) :
    IO (Except String Unit) := do
  -- Reject explicit symbolic links (live or dangling); `.writeNew` also refuses them atomically.
  let isSym ← try
      let meta_ ← outPath.symlinkMetadata
      pure (meta_.type == .symlink)
    catch _ => pure false
  if isSym then
    return .error s!"refused: output path {outPath} is an existing symbolic link; refusing to overwrite"
  -- Guard against same-file / parent-directory aliases even if the input were concurrently unlinked.
  let inputReal? ← try some <$> IO.FS.realPath inputPath catch _ => pure none
  if let some inReal := inputReal? then
    let outReal? ← try some <$> IO.FS.realPath outPath catch _ => pure none
    if outReal? == some inReal then
      return .error s!"refused: output path {outPath} aliases input file {inputPath}"
    if let some name := outPath.fileName then
      let parent := outPath.parent.getD "."
      let parentReal? ← try some <$> IO.FS.realPath parent catch _ => pure none
      if let some pReal := parentReal? then
        if pReal / name == inReal then
          return .error s!"refused: output path {outPath} aliases input file {inputPath}"
  try
    let handle ← IO.FS.Handle.mk outPath .writeNew
    handle.write content.toUTF8
    handle.flush
    return .ok ()
  catch e =>
    match e with
    | .alreadyExists .. =>
      return .error s!"refused: output path {outPath} already exists; refusing to overwrite"
    | _ =>
      return .error s!"refused: cannot create output file {outPath}: {e}"

/-- The envelope of a file that has no document: `check`'s exact `CheckResult` record, the text that `check`
    prints of it as `report`, and what is known of the file that was read. -/
def checkedRefusal (result : ArtaCli.CheckResult) (modName : Name := `_stdin)
    (snapshot? : Option ArtaCli.SourceSnapshot := none) : String :=
  let shaJson : Json := match snapshot? with | some s => toJson s.sha256 | none => Json.null
  let bytesJson : Json := match snapshot? with | some s => toJson s.rawBytes.size | none => Json.null
  (json% {
    "kind": "checked",
    "check": $(result.toJson),
    "report": $("\n".intercalate result.report),
    "module": $(modName.toString),
    "sourceSha256": $(shaJson),
    "sourceBytes": $(bytesJson),
    "documentWritten": false,
    "document": null
  }).compress ++ "\n"

/-- The envelope of a file that `check` accepted: its exact `CheckResult` record and the version of Lean that
    checked it, the cited results that its declarations take as given and the conjectures that they suppose
    (`ArtaCli.assumptions`), the file it read, and `written`, what became of the document. -/
def acceptedEnvelope (result : ArtaCli.CheckResult) (modName : Name) (captured : ArtaCli.CheckCapture)
    (snapshot? : Option ArtaCli.SourceSnapshot) (written : List (String × Json)) : Json :=
  let record : List (String × Json) := [
    ("kind", "checked"),
    ("check", result.toJson),
    ("leanVersion", Lean.versionString),
    ("assumes", toJson (captured.assumptions.cited.map fun (name, citation) => json% {
      "declaration": $(name.toString),
      "source": $(citation.source.toString),
      "item": $(citation.item)
    })),
    ("supposes", toJson (captured.assumptions.conjectures.map fun (name, conjecture) => json% {
      "declaration": $(name.toString),
      "conjecture": $(conjecture.toString)
    })),
    ("module", modName.toString),
    ("transcribed", toJson (captured.transcribed.map Name.toString)),
    ("sourceSha256", toJson (snapshot?.map (·.sha256))),
    ("sourceBytes", toJson (snapshot?.map (·.rawBytes.size)))]
  Json.mkObj (record ++ written)

/-- `arta-lean dev render-document FILE [--output PATH] [--not-a-book] [--prose-strict]
    [--junk=report|fail] [--trust-chunks PFX[,PFX…]] [--unchecked] [--classify-only]`, with its envelope
    on `report`: the file's code can print to standard output. `loadSetup` gives the file's module and
    options, strict prose among them if the command asks for it. A file of imports alone is known without a
    workspace, which only names its module. -/
def renderDocumentCommand (report : IO.FS.Stream) (file : String) (output? : Option String)
    (loadSetup : IO ArtaCli.FileSetup) (junk : Arta.Junk.Mode)
    (notABook unchecked classifyOnly : Bool) (trust : Arta.Prerequisites.TrustPolicy) : IO UInt32 := do
  let path := System.FilePath.mk file
  let moduleOfAggregator : IO Name := do
    try return (← loadSetup).module catch _ => return `_stdin
  if classifyOnly then
    let snapshot ← ArtaCli.SourceSnapshot.read path
    let headerKind ← classifySnapshot path snapshot
    match headerKind with
    | .pureAggregator imps =>
      let modName ← moduleOfAggregator
      report.putStrLn (json% {
        "kind": "classified",
        "module": $(modName.toString),
        "isAggregator": true,
        "imports": $(imps.map Name.toString),
        "transcribed": [],
        "sourceSha256": $(snapshot.sha256),
        "sourceBytes": $(snapshot.rawBytes.size)
      }).compress
      return 0
    | .substantive headerImps _ =>
      let setup ← loadSetup
      let modName := setup.module
      match ← classifySnapshotWithTranscribed path snapshot setup with
      | .ok (.pureAggregator imps) =>
        report.putStrLn (json% {
          "kind": "classified",
          "module": $(modName.toString),
          "isAggregator": true,
          "imports": $(imps.map Name.toString),
          "transcribed": [],
          "sourceSha256": $(snapshot.sha256),
          "sourceBytes": $(snapshot.rawBytes.size)
        }).compress
        return 0
      | .ok (.substantive imps tr) =>
        report.putStrLn (json% {
          "kind": "classified",
          "module": $(modName.toString),
          "isAggregator": false,
          "imports": $(imps.map Name.toString),
          "transcribed": $(tr.map Name.toString),
          "sourceSha256": $(snapshot.sha256),
          "sourceBytes": $(snapshot.rawBytes.size)
        }).compress
        return 0
      | .error err =>
        report.putStrLn (json% {
          "kind": "classified",
          "module": $(modName.toString),
          "isAggregator": false,
          "imports": $(headerImps.map Name.toString),
          "transcribed": [],
          "sourceSha256": $(snapshot.sha256),
          "sourceBytes": $(snapshot.rawBytes.size),
          "error": $(err)
        }).compress
        return 1
  if unchecked then
    let snapshotRef ← IO.mkRef (none : Option ArtaCli.SourceSnapshot)
    let modNameRef ← IO.mkRef `_stdin
    let docRes ← try
        let snapshot ← ArtaCli.SourceSnapshot.read path
        snapshotRef.set (some snapshot)
        let setup ← loadSetup
        modNameRef.set setup.module
        uncheckedDocument path snapshot setup
      catch e =>
        pure (.error e.toString)
    let modName ← modNameRef.get
    let snapshot? ← snapshotRef.get
    let shaJson : Json := match snapshot? with | some s => toJson s.sha256 | none => Json.null
    let bytesJson : Json := match snapshot? with | some s => toJson s.rawBytes.size | none => Json.null
    match docRes with
    | .ok doc =>
      match output? with
      | some outPath =>
        match ← writeDocumentExclusive path (System.FilePath.mk outPath) (toJson doc).compress with
        | .ok () =>
          report.putStrLn (json% {
            "kind": "unchecked",
            "module": $(modName.toString),
            "sourceSha256": $(shaJson),
            "sourceBytes": $(bytesJson),
            "documentWritten": true,
            "documentPath": $(outPath),
            "document": null
          }).compress
          return 0
        | .error err =>
          IO.eprintln s!"arta-lean dev render-document: {err}"
          report.putStrLn (json% {
            "kind": "unchecked",
            "module": $(modName.toString),
            "sourceSha256": $(shaJson),
            "sourceBytes": $(bytesJson),
            "documentWritten": false,
            "document": null,
            "error": $(err)
          }).compress
          return 1
      | none =>
        report.putStrLn (json% {
          "kind": "unchecked",
          "module": $(modName.toString),
          "sourceSha256": $(shaJson),
          "sourceBytes": $(bytesJson),
          "documentWritten": false,
          "document": $(toJson doc)
        }).compress
        return 0
    | .error err =>
      report.putStrLn (json% {
        "kind": "unchecked",
        "module": $(modName.toString),
        "sourceSha256": $(shaJson),
        "sourceBytes": $(bytesJson),
        "documentWritten": false,
        "document": null,
        "error": $(err)
      }).compress
      return 1
  -- Checked mode: run snapshot reading, import-only classification and checking inside
  -- `ArtaCli.catchCheckError` so refusals keep `check`'s exact record and exit code while
  -- preserving single-read and the import-only aggregator shortcut. As in `check`, a workspace that
  -- does not load is reported before a file that cannot be read.
  let snapshotRef ← IO.mkRef (none : Option ArtaCli.SourceSnapshot)
  let modNameRef ← IO.mkRef `_stdin
  let aggregatorRef ← IO.mkRef (none : Option (Array Name))
  let (result, docRes?) ← ArtaCli.catchCheckError .author file do
    let snapshotRes ← (ArtaCli.SourceSnapshot.read path).toBaseIO
    if let .ok snapshot := snapshotRes then
      snapshotRef.set (some snapshot)
      let modKind ← classifySnapshot path snapshot
      if let .pureAggregator imps := modKind then
        modNameRef.set (← moduleOfAggregator)
        aggregatorRef.set (some imps)
        return (ArtaCli.failedCheck .author file "", none)
    let setup ← loadSetup
    modNameRef.set setup.module
    let snapshot ← MonadExcept.ofExcept snapshotRes
    checkWithDocument path snapshot setup (junk := junk) (notABook := notABook) (trust := trust)
  let modName ← modNameRef.get
  let snapshot? ← snapshotRef.get
  if let some imps ← aggregatorRef.get then
    let shaJson : Json := match snapshot? with | some s => toJson s.sha256 | none => Json.null
    let bytesJson : Json := match snapshot? with | some s => toJson s.rawBytes.size | none => Json.null
    report.putStrLn (json% {
      "kind": "aggregator",
      "module": $(modName.toString),
      "imports": $(imps.map Name.toString),
      "sourceSha256": $(shaJson),
      "sourceBytes": $(bytesJson),
      "document": null
    }).compress
    return 0
  match docRes? with
  | none =>
    report.putStr (checkedRefusal result modName snapshot?)
    return result.outcome.exitCode
  | some (captured, .error err) =>
    IO.eprintln s!"arta-lean dev render-document: partition verification failed for {file}: {err}"
    report.putStrLn (acceptedEnvelope result modName captured snapshot? [
      ("documentWritten", false), ("document", .null), ("documentError", err)]).compress
    return 1
  | some (captured, .ok doc) =>
    match output? with
    | some outPath =>
      match ← writeDocumentExclusive path (System.FilePath.mk outPath) (toJson doc).compress with
      | .ok () =>
        report.putStrLn (acceptedEnvelope result modName captured snapshot? [
          ("documentWritten", true), ("documentPath", outPath), ("document", .null)]).compress
        return result.outcome.exitCode
      | .error err =>
        IO.eprintln s!"arta-lean dev render-document: {err}"
        report.putStrLn (acceptedEnvelope result modName captured snapshot? [
          ("documentWritten", false), ("document", .null), ("documentError", err)]).compress
        return 1
    | none =>
      report.putStrLn (acceptedEnvelope result modName captured snapshot? [
        ("documentWritten", false), ("document", toJson doc)]).compress
      return result.outcome.exitCode

/-! ## The chapters of a book (`dev chapters`) -/

/-- A chapter of a book, and what its header imports. -/
private structure Chapter where
  module : Name
  path : System.FilePath
  imports : Array Name

/-- A file of a book that holds nothing but imports, with the digest of what was read. The file that the
    author gave goes without its module. -/
private structure ImportFile where
  module? : Option Name := none
  path : System.FilePath
  sha256 : String

/-- What the walk along a book's imports has found so far. -/
private structure BookFiles where
  /-- The modules that the walk has met. -/
  met : NameSet := {}
  /-- The chapters, and the files of imports that lead to one. -/
  leads : NameSet := {}
  chapters : Array Chapter := #[]
  importFiles : Array ImportFile
  /-- The modules that the project does not build. -/
  elsewhere : Array Name := #[]

/-- Whether `module` can be an author's chapter. Arta's, Lean's and Mathlib's own modules are none. -/
private def mayBeChapter (module : Name) : Bool :=
  !Arta.Prerequisites.reservedExternalRoots.contains module.getRoot

/-- Whether Lean finds `module` built, on its search path. -/
private def isBuilt (module : Name) : IO Bool :=
  return (← (← searchPathRef.get).findModuleWithExt "olean" module).isSome

/-- Follow `imports`, those of the file at `importer`, in their order, each module once. A module of
    `package` is a chapter, but one that holds nothing but imports stands for what it imports. A module
    that `package` does not have is one of another project, which has built it, or a mistake. -/
private partial def findChapters (package : Lake.Package) (importer : System.FilePath)
    (imports : Array Name) : StateT BookFiles IO Unit := do
  for module in imports do
    if (← get).met.contains module || !mayBeChapter module then continue
    modify fun found => { found with met := found.met.insert module }
    match package.findModule? module with
    | none =>
      unless ← isBuilt module do
        throw <| IO.userError s!"{importer} imports {module}, which this project does not have, and no \
          project that it requires has built"
      modify fun found => { found with elsewhere := found.elsewhere.push module }
    | some source =>
      let (path, snapshot) ← try
          let path ← ArtaCli.placeOf source.leanFile
          pure (path, ← ArtaCli.SourceSnapshot.read path)
        catch why =>
          throw <| IO.userError s!"{importer} imports {module}, which cannot be read: {why}"
      match ← classifySnapshot path snapshot with
      | .substantive imports _ =>
        modify fun found => { found with
          leads := found.leads.insert module
          chapters := found.chapters.push { module, path, imports } }
      | .pureAggregator imports =>
        modify fun found => { found with
          importFiles := found.importFiles.push { module? := module, path, sha256 := snapshot.sha256 } }
        findChapters package path imports
        if imports.any (← get).leads.contains then
          modify fun found => { found with leads := found.leads.insert module }

/-- `arta-lean dev chapters FILE`: whether the file is a chapter or, if it holds nothing but imports, a
    book. Of a book it gives, each in the order of the imports,
    * `chapters`, each with `leftOut`, the project's modules that it imports and the book does not;
    * `importFiles`, the files that hold nothing but imports, FILE first, and in `pageless` the modules of
      those others that lead to no chapter;
    * `elsewhere`, the modules of other projects.

    `project` loads the project, and leaves Lean's search path as an import in it needs. Only headers are
    read. A file that cannot be read counts as a chapter, whose check then says why. -/
def chaptersCommand (report : IO.FS.Stream) (file : String) (project : IO Lake.Package) :
    IO UInt32 := do
  let path := System.FilePath.mk file
  let book? ← try
      let snapshot ← ArtaCli.SourceSnapshot.read path
      match ← classifySnapshot path snapshot with
      | .pureAggregator imports =>
        pure (some (imports, { path := ← ArtaCli.placeOf path, sha256 := snapshot.sha256 : ImportFile }))
      | .substantive .. => pure none
    catch _ => pure none
  let some (imports, book) := book?
    | report.putStrLn (json% {"kind": "chapter"}).compress
      return 0
  try
    let package ← project
    let (_, found) ← (findChapters package path imports).run { importFiles := #[book] }
    let leftOut (chapter : Chapter) : Array Name := chapter.imports.filter fun module =>
      mayBeChapter module && !found.met.contains module && (package.findModule? module).isSome
    let pageless := (found.importFiles.filterMap (·.module?)).filter (!found.leads.contains ·)
    report.putStrLn (json% {
      "kind": "book",
      "chapters": $(found.chapters.map fun chapter => json% {
        "module": $(chapter.module.toString),
        "path": $(chapter.path.toString),
        "leftOut": $((leftOut chapter).map Name.toString)
      }),
      "importFiles": $(found.importFiles.map fun file => json% {
        "path": $(file.path.toString),
        "sha256": $(file.sha256)
      }),
      "pageless": $(pageless.map Name.toString),
      "elsewhere": $(found.elsewhere.map Name.toString)
    }).compress
    return 0
  catch why =>
    report.putStrLn (json% {"error": $(why.toString)}).compress
    return 1

private structure DigestEntry where
  path : String
  sha256 : String
  kind : String

private def parseDigestEntries (text : String) : Except String (Array DigestEntry) := do
  let j ← Json.parse text
  let arr ← j.getArr?
  arr.mapM fun item => do
    let kvs ← item.getObj?
    for (k, _) in kvs do
      unless k == "path" || k == "sha256" || k == "kind" do
        throw s!"unexpected key '{k}' in verify-digests entry"
    let path ← (← item.getObjVal? "path").getStr?
    let sha256 ← (← item.getObjVal? "sha256").getStr?
    let _ ← ArtaEngine.Modules.Digest.parse sha256
    let kind ← match item.getObjVal? "kind" with
      | .ok v => v.getStr?
      | .error _ => pure "source"
    unless kind == "source" || kind == "chapter" || kind == "aggregator" do
      throw s!"invalid verify-digests kind '{kind}'"
    return { path, sha256, kind }

/-- `arta-lean dev verify-digests`: lightweight raw-byte SHA-256 recheck of all checked
    chapters and skipped pure aggregators. Loads zero Mathlib / `.olean` modules. The paths of the changed
    files are on standard output, as `{"changed": [PATH, …]}`, and why each counts as one on standard
    error. -/
def verifyDigestsCommand : IO UInt32 := do
  let stdinText ← (← IO.getStdin).readToEnd
  let entries ← match parseDigestEntries stdinText with
    | .ok es => pure es
    | .error err =>
      IO.eprintln s!"arta-lean dev verify-digests: invalid input: {err}"
      return 2
  let mut stale : Array (String × String) := #[]
  for entry in entries do
    let p := System.FilePath.mk entry.path
    let readRes? ← try
        let raw ← IO.FS.readBinFile p
        pure (some raw)
      catch _ =>
        pure none
    match readRes? with
    | none =>
      let tag := if entry.kind == "aggregator" then "StaleAggregator" else "StaleSource"
      stale := stale.push (entry.path, s!"{tag}: {entry.path}: unreadable or missing")
    | some raw =>
      let actual := (ArtaEngine.Modules.Digest.ofBytes raw).hex
      if actual != entry.sha256 then
        let tag ←
          if entry.kind == "aggregator" then pure "StaleAggregator"
          else if entry.kind == "chapter" then pure "StaleSource"
          else
            match ArtaCli.SourceSnapshot.ofBytes raw with
            | .ok snap =>
              match ← classifySnapshot p snap with
              | .pureAggregator _ => pure "StaleAggregator"
              | .substantive .. => pure "StaleSource"
            | .error _ => pure "StaleSource"
        stale := stale.push (entry.path,
          s!"{tag}: {entry.path}: expected {entry.sha256}, got {actual}")
  for (_, why) in stale do IO.eprintln why
  IO.println (json% {"changed": $(stale.map (·.1))}).compress
  return if stale.isEmpty then 0 else 1

end ArtaCli.RenderDocument
