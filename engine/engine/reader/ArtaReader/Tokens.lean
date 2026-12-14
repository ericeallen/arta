module
public import ArtaReader.SourceText

/-!
# Spacing-Aware Formula Lexer

Two-phase lexer for Arta formulas and notation declarations:
1. `scan` turns screened `SourceText` into raw tokens (`Raw`), recording exact byte/line/column
   positions, whether whitespace or comments bordered each side (`gapBefore`, `gapAfter`), and
   sub-token component spans for subscripts and compact products.
2. `classify` assigns each token a grammatical `TokenRole` (`opening`, `closing`, `leading`,
   `binary`, `trailing`, `separator`, `word`, `superscript`) from its spacing and left/right
   context while matching paired delimiters and generator headers.

**Design choices:**
- **Spacing-driven operator roles.** Symmetric spacing (`gapBefore == gapAfter`) yields a `.binary`
  operator; tight left with trailing gap yields `.trailing` (postfix); after an operator or frame
  yields `.leading` (unary). Symmetric bars (`|`, `‖`) can branch into both opening and closing
  assignments; `classify` returns all valid token streams so the parser decides which reading
  completes.
- **Closed symbol alphabet.** `scanOne` rejects unknown symbol runs and ASCII stand-ins (`<=`,
  `->`, `!=`, `||`, `|->`), suggesting the canonical Unicode glyph.
- **Shared token-kind oracle (`literalKind`, `closerOf`).** Admission's R6 rule queries the exact
  same scanner classification (`literalKind`) and delimiter pairing (`closerOf`) used here.

**Map:**
- `delimiterPairs`, `symmetricBars`, `fixedSymbols`, `isOrdinarySymbol`, `operatorSpelling`:
  fixed lexical character classes.
- `LexKind`, `TokenRole`, `Token`: raw scanner kinds and classified tokens.
- `Tokens.literalKind`, `Tokens.closerOf`, `Tokens.readPattern`, `Tokens.readFormula`,
  `Tokens.readSource`, `Tokens.oneWord`: public scanning and classification entry points.
-/

public section
namespace ArtaReader
open Lean

/-- Lexical pairs and symbol runs precede scope activation. A book may select
an installed character or pair, but cannot change its character class. -/
def delimiterPairs : List (String × String) :=
  [("(", ")"), ("[", "]"), ("{", "}"), ("⟨", "⟩"), ("⟪", "⟫"), ("⟦", "⟧"),
   ("⌊", "⌋"), ("⌈", "⌉"), ("〈", "〉"), ("⟬", "⟭"), ("‹", "›")]

def symmetricBars := ["‖", "|"]

def fixedSymbols := ["√", "¬", "→", "↔", "∨", "∧", "=", "≠", "≤", "<", "+", "-", "⋅", "/", "•", "^", "*"]

def isOrdinarySymbol (c : Char) : Bool :=
  "+-*/^=<>~&%¬†".contains c ||
    ((0x2190 ≤ c.toNat && c.toNat ≤ 0x22ff) || (0x25a0 ≤ c.toNat && c.toNat ≤ 0x25ff) ||
     (0x27c0 ≤ c.toNat && c.toNat ≤ 0x27ef) || (0x2a00 ≤ c.toNat && c.toNat ≤ 0x2aff) || c == '•') &&
    !("←↦∀∃∈∑∏⋯⟨⟩⟪⟫⟦⟧⟬⟭".contains c)

def operatorSpelling (s : String) : Bool := s == "|_" || !s.isEmpty && s.toList.all isOrdinarySymbol

/-- The kind the scanner gives a token's text. An opening records whether it begins a bounded header,
`∑_{` or `∏_{`. `terminal` is the period that ends the input: the scanner reads a period outside a word
only where nothing but whitespace follows it, so no row can hold one, and R6 gives the kind no step.
The reader sees it as a separator. This is the one definition of a token's kind: the scanner reads
texts into it, and Admission's R6 reads a literal's kind through `Tokens.literalKind`. -/
inductive LexKind where
  | word | symbol | opening (header : Bool) | closing | bar | separator | superscript | terminal
  deriving DecidableEq, Repr

/-- Grammatical role assigned to a token after spacing and delimiter classification. -/
inductive TokenRole where
  | word | superscript | opening | closing | separator | leading | binary | trailing
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

/-- A classified token with its UTF-8 byte interval, 1-based line, 0-based column, bordering
whitespace/comment flags, and optional sub-token byte intervals (`components`). -/
structure Token where
  text : String
  role : TokenRole
  startByte : Nat
  endByte : Nat
  line : Nat
  column : Nat
  gapBefore : Bool
  gapAfter : Bool
  components : List (Nat × Nat) := []
  deriving BEq, DecidableEq, Hashable, Repr, Inhabited

namespace Tokens

private structure Raw where
  text : String
  kind : LexKind
  startByte : Nat
  endByte : Nat
  line : Nat
  column : Nat
  gapBefore : Bool
  gapAfter : Bool
  components : List (Nat × Nat) := []

private def whitespace (c : Char) := " \t\r\n".contains c
def raisedChars := "⁰¹²³⁴⁵⁶⁷⁸⁹⁻⁺"
private def raised (c : Char) := raisedChars.contains c

/-- Compound openings with their closer and whether they begin a bounded header. -/
def compoundOpeners : List (String × String × Bool) :=
  [("![", "]", false), ("∑_{", "}", true), ("∏_{", "}", true)].mergeSort
    fun a b => a.1.length ≥ b.1.length

private def word (s : List Char) : List Char × List Char :=
  let (first, tail) := s.span (fun c => Lexicon.wordChar c && !raised c)
  match tail with
  | '.' :: rest =>
    if !first.isEmpty && !first.head!.isDigit && rest.head?.any Lexicon.wordChar then
      let (more, after) := rest.span (fun c => c == '.' || Lexicon.wordChar c && !raised c)
      (first ++ '.' :: more, after)
    else (first, tail)
  | '*' :: rest => if first == "Type".toList then (first ++ ['*'], rest) else (first, tail)
  | _ => (first, tail)

private def commentStart : List Char → Bool
  | '-' :: '-' :: _ | '/' :: '-' :: _ => true
  | _ => false

private def gapStart (cs : List Char) : Bool := cs.head?.any whitespace || commentStart cs

private def symbolTail : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if isOrdinarySymbol c && !commentStart (c :: cs) then
      let (tail, rest) := symbolTail cs
      (c :: tail, rest)
    else ([], c :: cs)

private def block : List Char → Nat → List Char → Read (List Char × List Char)
  | [], _, _ => throw "unclosed block comment"
  | '-' :: '/' :: cs, 0, rev => return (('/' :: '-' :: rev).reverse, cs)
  | '-' :: '/' :: cs, d+1, rev => block cs d ('/' :: '-' :: rev)
  | '/' :: '-' :: cs, d, rev => block cs (d+1) ('-' :: '/' :: rev)
  | c :: cs, d, rev => block cs d (c :: rev)

private def comment : List Char → Read (List Char × List Char)
  | '-' :: '-' :: cs =>
    let (content, rest) := cs.span (· != '\n')
    return ('-' :: '-' :: content, rest)
  | '/' :: '-' :: cs => do
    let (content, rest) ← block cs 0 []
    return ('/' :: '-' :: content, rest)
  | _ => throw "expected comment"

private def scanOne (symbols : List String) (c : Char) (cs : List Char) :
    Read (LexKind × List Char × List Char) := do
  let one := String.singleton c
  if c == '|' && cs.head? == some '|' then throw "write ‖ in place of ||"
  if c == '|' && cs.take 2 == ['-', '>'] then throw "write ↦ in place of |->"
  if c == '|' && cs.head? == some '_' then return (.symbol, ['|','_'], cs.drop 1)
  if c == ':' && cs.head? == some '=' then return (.separator, [':','='], cs.drop 1)
  if let some (opener, _, header) := compoundOpeners.find? (fun p => p.1.toList.isPrefixOf (c :: cs)) then
    return (.opening header, opener.toList, (c :: cs).drop opener.length)
  if c == '!' then
    if cs.head? == some '=' then throw "write ≠ in place of !="
    throw "the reserved ! is available only in !["
  if c == '}' && cs.take 2 == ['^','{'] then return (.separator, ['}','^','{'], cs.drop 2)
  if c == '+' && cs.take 4 == [' ','⋯',' ','+'] then return (.symbol, ['+',' ','⋯',' ','+'], cs.drop 4)
  if "…⋯".contains c then return (.separator, [c], cs)
  if c == '.' && cs.all whitespace then return (.terminal, [c], cs)
  if isInvalidSubscript c then throw s!"invalid list subscript {repr c}"
  if symmetricBars.contains one then return (.bar, [c], cs)
  if delimiterPairs.any (·.1 == one) then return (.opening false, [c], cs)
  if delimiterPairs.any (·.2 == one) then return (.closing, [c], cs)
  if ",:;←↦∀∈∑∏".contains c then return (.separator, [c], cs)
  if c == '∃' then
    if cs.head? == some '!' then return (.separator, ['∃','!'], cs.drop 1)
    return (.separator, [c], cs)
  if raised c then
    let (tail, rest) := cs.span raised
    return (.superscript, c :: tail, rest)
  if c == '·' then throw "write ⋅ in place of ·"
  if c == '−' then throw "write - in place of −"
  if isOrdinarySymbol c then
    let (tail, rest) := symbolTail cs
    let run := String.ofList (c :: tail)
    if let some correction := [("<=","≤"),(">=","≥"),("=>","↦"),("->","→"),("!=","≠")].lookup run then
      throw s!"write {correction} in place of {run}"
    unless symbols.contains run do throw s!"unknown symbol run '{run}'"
    return (.symbol, c :: tail, rest)
  if Lexicon.wordChar c then
    let (text, rest) := word (c :: cs)
    return (.word, text, rest)
  throw s!"unknown character {repr c}"

/-- The kind the scanner gives `s` read alone as one token. `none`: it reads no token, more than one, or
a comment, or it refuses the text. A symbol run counts as installed, since the declaration that spells it
installs it. -/
private def tokenKind (s : String) : Option LexKind :=
  match s.toList with
  | [] => none
  | c :: cs =>
    if commentStart (c :: cs) then none
    else match scanOne [s] c cs with
      | .ok (kind, _, []) => some kind
      | _ => none

/-- The kind the scanner gives a literal's text: the kind of the one token it reads, or `word` for a
declared run, two or more words that the lexer joins across single spaces and tight hyphens. `none`:
the scanner reads the text neither way. -/
def literalKind (s : String) : Option LexKind :=
  (tokenKind s).orElse fun _ =>
    let parts := Lexicon.runParts s
    if parts.length ≥ 2 && parts.all (tokenKind · == some .word) then some .word else none

/-- Word parts keep the original byte offsets even when a compact product is one token. -/
private def indexSpans (text : String) (pos stop : Nat) : List (Nat × Nat) :=
  if let .ok (some (first, _)) := compactProduct? text then
    let split := pos + first.utf8ByteSize
    [(pos, split), (split, stop)]
  else
    let (stem, suffix) := splitSubscript text
    if stem.isEmpty || suffix.isEmpty then [] else
      let split := pos + stem.utf8ByteSize
      [(pos, split), (split, stop)]

private def scan (symbols : List String) : Nat → List Char → Nat → Nat → Nat → Bool → List Raw → Search (List Raw)
  | _, [], _, _, _, _, rev => return rev.reverse
  | 0, _ :: _, _, _, _, _, _ => liftM Search.exhausted
  | fuel+1, c :: cs, pos, line, col, gap, rev => do
    if whitespace c then
      return ← scan symbols fuel cs (pos + c.utf8Size) (if c == '\n' then line+1 else line)
        (if c == '\n' then 0 else col+1) true rev
    if commentStart (c :: cs) then
      let (chars, rest) ← (comment (c :: cs)).mapError fun e => s!"byte {pos}: {e}"
      let (line, col) := chars.foldl (init := (line, col)) fun (l, k) ch =>
        if ch == '\n' then (l+1, 0) else (l, k+1)
      return ← scan symbols fuel rest (pos + (String.ofList chars).utf8ByteSize) line col true rev
    let (kind, chars, rest) ← (scanOne symbols c cs).mapError fun e => s!"byte {pos}: {e}"
    let text := String.ofList chars
    let stop := pos + text.utf8ByteSize
    let parts := if kind == .word then indexSpans text pos stop else []
    let next : Raw := ⟨text, kind, pos, stop, line, col, gap, gapStart rest, parts⟩
    scan symbols fuel rest stop line (col + chars.length) false (next :: rev)

private inductive Left where | operand | operator | frame
  deriving BEq

private def leftOfNext (r : TokenRole) (s : String) : Left :=
  match r with
  | .word => if Lexicon.reserved s then .frame else .operand
  | .superscript | .closing | .trailing => .operand
  | .leading | .binary => .operator
  | .opening | .separator => .frame

private def relativeRole (left : Left) (rightEnd : Bool) (t : Raw) : Read TokenRole := do
  let before := t.gapBefore
  let after := t.gapAfter
  match t.kind with
  | .opening _ => return .opening
  | .closing => return .closing
  | .word => return .word
  | .superscript =>
    if before || left != .operand then throw "superscript needs an adjacent operand"
    return .superscript
  | .separator | .terminal => return .separator
  | .bar =>
    if left == .operand then
      if !before && (rightEnd || after) then return .closing
      if before && !after && !rightEnd then return .opening
    else if !rightEnd && (left == .frame || !after) then return .opening
    throw s!"invalid spacing at bar '{t.text}'"
  | .symbol =>
    if left == .operand then
      if !rightEnd && before == after then return .binary
      if !before && (rightEnd || after) then return .trailing
    else if !rightEnd then return .leading
    throw s!"invalid operator spacing at '{t.text}'"

private inductive Header where
  | ordinary | boundedLower | boundedUpper | binder | arrow | lower (seen : Bool) | upper (seen : Bool) | partLabel
  deriving BEq

private def Header.step : Header → TokenRole → String → Header
  | .boundedLower, .separator, "}^{" => .boundedUpper
  | .boundedLower, _, _ => .boundedLower
  | .boundedUpper, _, _ => .boundedUpper
  | .ordinary, _, _ => .ordinary
  | .partLabel, _, _ => .partLabel
  | .binder, .word, s => if (Lexicon.check .binder s).isOk then .arrow else .ordinary
  | .arrow, .separator, "←" => .lower false
  | .lower true, .separator, ":" => .upper false
  | .lower _, .separator, ":" | .upper _, .separator, ":" => .ordinary
  | .lower _, _, _ => .lower true
  | .upper _, _, _ => .upper true
  | _, _, _ => .ordinary

private inductive HoldStage where
  | idle | sawThe | sawFollowing | sawHold | afterColon | afterSemi | afterSemiAnd
  deriving BEq

private structure Frame where
  close : String
  header : Header
  inHoldList : Bool := false

private def advanceFrame (stack : List Frame) (r : TokenRole) (s : String) : List Frame :=
  match stack with
  | f :: fs => {f with header := f.header.step r s} :: fs
  | [] => []

private def inHoldList (stack : List Frame) (topHoldList : Bool) : Bool :=
  match stack with
  | f :: _ => f.inHoldList
  | [] => topHoldList

private def markHoldList (stack : List Frame) (topHoldList : Bool) : List Frame × Bool :=
  match stack with
  | f :: fs => ({f with inHoldList := true} :: fs, topHoldList)
  | [] => ([], true)

/-- The closer that ends what an opening of this kind and text begins: `}` for a bounded header, `]` for `![`, a
bar's own text, and the other half of a delimiter pair otherwise. R6 asks a row's closers for the same
(`Grammar.Literal.lexStep`), so a row it reads closes each delimiter as a text must. -/
@[expose] def closerOf (kind : LexKind) (text : String) : String :=
  if kind == .bar then text
  else if let some (close, _) := compoundOpeners.lookup text then close
  else (delimiterPairs.lookup text).getD ""

private def matchDelimiter (t : Raw) (role : TokenRole) (stack : List Frame) (afterBig expectLabel : Bool) :
    Read (List Frame × Bool) := do
  match role with
  | .opening =>
    let bounded := t.kind == .opening true
    let header := if bounded then Header.boundedLower
      else if afterBig && !t.gapBefore && t.text == "[" then Header.binder
      else if expectLabel && t.text == "(" then Header.partLabel
      else .ordinary
    return (⟨closerOf t.kind t.text, header, false⟩ :: advanceFrame stack role t.text, false)
  | .closing =>
    let frame :: more := stack | throw s!"unmatched closer '{t.text}'"
    unless t.text == frame.close do throw s!"expected closer '{frame.close}'"
    return (more, frame.header == .lower true || frame.header == .upper true ||
      frame.header == .boundedUpper || frame.header == .partLabel)
  | _ => return (advanceFrame stack role t.text, false)

/-- Only the role of a following symmetric bar can make right context depend
on the reading. Keep a conditional assignment until that bar has been matched. -/
private def classify (bigSymbols : List String) : List Raw → Left → List Frame → Option Bool → Bool →
    (topHoldList : Bool := false) → (holdStage : HoldStage := .idle) → Search (List (List Token))
  | [], _, [], _, _, _, _ => return [[]]
  | [], _, frame :: _, _, _, _, _ => throw s!"missing closer '{frame.close}'"
  | t :: rest, left, stack, predicted, afterBig, topHoldList, holdStage => do
    let nextBar := rest.head?.any (·.kind == .bar)
    let nextEnd := rest.head?.all fun n => n.kind == .closing || [",",";",":",":=","↦","←"].contains n.text ||
        (t.kind == .bar && n.kind == .superscript)
    let predictBar := nextBar && (t.kind == .symbol || t.kind == .bar)
    let ends := if predictBar then [false, true] else [nextEnd]
    let beforeCall := t.kind == .symbol && left == .operand && !t.gapBefore && !t.gapAfter &&
      rest.head?.any (·.text == "(")
    let choices := (ends.map (·, false)) ++ (if beforeCall then [(false, true)] else [])
    let branching := !choices.tail.isEmpty
    let mut results := []
    let mut reason := s!"invalid token '{t.text}'"
    let expectLabel := holdStage == .afterColon || holdStage == .afterSemi || holdStage == .afterSemiAnd
    let insidePartLabel := stack.head?.any (·.header == .partLabel)
    let inList := inHoldList stack topHoldList
    let nextHold : HoldStage :=
      if insidePartLabel then .idle
      else if t.text == "the" then .sawThe
      else if holdStage == .sawThe && t.text == "following" then .sawFollowing
      else if holdStage == .sawFollowing && t.text == "hold" then .sawHold
      else if holdStage == .sawHold && t.text == ":" then .afterColon
      else if inList && t.text == ";" then .afterSemi
      else if holdStage == .afterSemi && t.text == "and" then .afterSemiAnd
      else .idle
    for (rightEnd, asPostfix) in choices do
      if branching then Search.step
      let trial : Search (List (List Token)) := do
        let role ← if asPostfix then pure .trailing else
          (relativeRole left rightEnd t).mapError fun e => s!"byte {t.startByte}: {e}"
        if predicted.any (· != (role == .closing)) then throw s!"inconsistent bar roles at byte {t.startByte}"
        -- Only the opening '(' immediately after 'the following hold:' activates list context at the enclosing frame.
        let (stack, nextTopHold) :=
          if holdStage == .afterColon && role == .opening && t.text == "(" then
            markHoldList stack topHoldList
          else (stack, topHoldList)
        let (stack, startsBody) ← matchDelimiter t role stack afterBig expectLabel
        let token : Token := ⟨t.text, role, t.startByte, t.endByte, t.line, t.column, t.gapBefore, t.gapAfter, t.components⟩
        let pending := if predictBar then some rightEnd else none
        let tails ← classify bigSymbols rest (if startsBody then .frame else leftOfNext role t.text) stack pending
          (bigSymbols.contains t.text) nextTopHold nextHold
        return tails.map (token :: ·)
      match ← observing trial with
      | .ok paths => results := results ++ paths
      | .error e => reason := e
    if results.isEmpty then throw reason
    return results

/-- The names on either side of a hyphen are whole scanner words. The candidate
contains every tight component before the lexer assigns any operator role. -/
private def compoundTail (fields : List String) : List Raw → List Raw
  | hyphen :: word :: more =>
    if hyphen.text == "-" && !hyphen.gapBefore && !hyphen.gapAfter && word.kind == .word && !fields.contains word.text
    then hyphen :: word :: compoundTail fields more else []
  | _ => []

private def joined (first : Raw) (tail : List Raw) : Raw :=
  let last := tail.getLast?.getD first
  {first with
    text := first.text ++ String.join (tail.map (·.text))
    endByte := last.endByte
    gapAfter := last.gapAfter
    components := (first :: tail).map fun r => (r.startByte, r.endByte)}

private def declarationWords (fields : List String) : Nat → List Raw → Search (List Raw)
  | _, [] => pure []
  | 0, _ :: _ => liftM Search.exhausted
  | n+1, t :: ts => do
    if t.kind == .word && !fields.contains t.text then
      let tail := compoundTail fields ts
      unless tail.isEmpty do
        let token := joined t tail
        Lexicon.compound (token.text.splitOn "-")
        return token :: (← declarationWords fields n (ts.drop tail.length))
    return t :: (← declarationWords fields n ts)

private def activeWords (compounds : List String) : Nat → List Raw → Search (List (List Raw))
  | _, [] => pure [[]]
  | 0, _ :: _ => liftM Search.exhausted
  | n+1, t :: ts => do
    if t.kind == .word then
      let tail := compoundTail [] ts
      let mut readings := []
      for length in [1:tail.length/2+1] do
        let word := joined t (tail.take (2*length))
        if compounds.contains word.text then
          Search.step
          readings := readings ++ (← activeWords compounds n (ts.drop (2*length))).map (word :: ·)
      unless readings.isEmpty do return readings
    return (← activeWords compounds n ts).map (t :: ·)

private def scanSource (symbols : List String) (src : SourceText) : Search (List Raw) :=
  scan symbols (src.contents.length+1) src.contents.toList src.firstByte 1 0 false []

def generatorHeader (text : α → String) (gap word : α → Bool) : List α → Bool
  | opener :: binder :: arrow :: _ => text opener == "[" && !gap opener && word binder && text arrow == "←"
  | _ => false

def conditionalWord (s : String) := ["if", "then", "else"].contains s.toLower

private def wordQuantifier (s next : String) : Bool :=
  match s.toLower with
  | "for" =>
    if (s == "for" || s == "For") && next == "all" then false
    else ["all", "every", "each", "some"].contains next.toLower
  | "there" => ["exists", "exist", "is", "are"].contains next.toLower
  | _ => false

/-- Screen whole words and fixed productions before choosing token roles or rows.
A word-quantifier introduction can also occur literally inside a book phrase.
Keep both byte boundaries until the parser has matched its literals. -/
private def screenFormula : List Raw → Std.HashMap Nat Nat → Read (Std.HashMap Nat Nat)
  | [], ends => return ends
  | t :: rest, ends => do
    let s := t.text
    let form := if s == "∃!" then some "unique existence (∃!)"
      else if conditionalWord s then some "conditional (if)"
      else none
    if let some name := form then throw s!"byte {t.startByte}: {name} is unavailable in this reader"
    if t.kind == .word && s != "Type*" && s.toNat?.isNone && !Lexicon.reserved s && !s.contains '.' then
      let named : Read Unit := do
        if (← compactProduct? s).isNone then discard <| Lexicon.check .publicName s
      discard <| named.mapError fun why => s!"byte {t.startByte}: {why}"
    let ends := match rest with
      | next :: _ => if wordQuantifier s next.text then ends.insert t.startByte next.endByte else ends
      | [] => ends
    screenFormula rest ends

/-- Scans and classifies a book-row pattern declaration, joining hyphenated phrase words that are
not listed in `fields`. -/
def readPattern (text : String) (symbols fields : List String) : Search (List (List Token)) := do
  let raw ← scanSource (fixedSymbols ++ symbols) (← SourceText.fragment text)
  classify [] (← declarationWords fields (raw.length+1) raw) .frame [] none false

private def assignments (raw : List Raw) (bigSymbols compounds : List String) : Search (List (List Token)) := do
  if compounds.isEmpty then return ← classify bigSymbols raw .frame [] none false
  let alternatives ← activeWords compounds (raw.length+1) raw
  let trials ← alternatives.mapM fun ts => observing (classify bigSymbols ts .frame [] none false)
  let readings := (trials.filterMap Except.toOption).flatten
  if readings.isEmpty then throw ((trials.findSome? fun | .error e => some e | _ => none).getD "no lexical reading")
  return readings

def readSource (src : SourceText) (extraSymbols : List String := []) (bigSymbols : List String := [])
    (compounds : List String := []) : Search (List (List Token)) := do
  assignments (← scanSource (fixedSymbols ++ extraSymbols ++ bigSymbols) src) bigSymbols compounds

/-- Scans, screens, and classifies a formula string against active book `symbols`, `generators`,
and hyphenated `compounds`, returning both word-quantifier spans and all valid token streams. -/
def readFormula (text : String) (symbols generators compounds : List String) :
    Search (Std.HashMap Nat Nat × List (List Token)) := do
  let raw ← scanSource (fixedSymbols ++ symbols ++ generators) (← SourceText.fragment text)
  return (← screenFormula raw {}, ← assignments raw generators compounds)

def read (text : String) (extraSymbols : List String := []) (bigSymbols : List String := [])
    (compounds : List String := []) : Search (List (List Token)) := do
  readSource (← SourceText.fragment text) extraSymbols bigSymbols compounds

/-- The text is one word to the scanner: the source screen admits it, and scanning it gives one word token
that is the whole text. A host name is one Lean string, which need not be: `x₁ + y₂` scans as three tokens,
and a combining grapheme joiner, which `word` would consume, is refused by the source screen. -/
def oneWord (text : String) : Bool :=
  match Search.evaluate (do scanSource [] (← SourceText.fragment text)) with
  | .ok [token] => token.kind == .word && token.text == text
  | _ => false

end Tokens
end ArtaReader
