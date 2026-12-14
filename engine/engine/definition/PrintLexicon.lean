module
public import DefinitionPrint
import all ArtaReader.Parser
meta import all ArtaReader.Parser
import all ArtaReader.Tokens
import all ArtaReader.SourceText
import all ArtaReader.Lexicon
import all ArtaReader.Unicode

/-! # Definition printer for the lexicon and formula scanner

Generate the LaTeX blocks documenting Arta's lexical layer (`ArtaReader.SourceText`, `Unicode`,
`Lexicon`, `Tokens`, and their boundary into `Parser`), while mechanically checking completeness.

**Boundary and completeness guards.** Three definitional `example ... := rfl` lemmas pin the exact
implementations of `Tokens.readFormula`, `completeReadings`, and `ArtaReader.parse`. `checkScanner`
walks every lexical definition reachable from `Tokens.readFormula`, `SourceText.decode`, and
`ident`, failing if any reachable helper is absent from the printed blocks or if `Tokens.scanOne`
stops consulting the active symbol table and character-class guards.

**Parts.** Boundary `rfl` examples; `probe` (live tokenization table of edge-case spellings);
`guardConditions`, `lexicalDefinition`, and `checkScanner` (completeness audit); Unicode range and
correspondence formatters; `blocks` (entry point returning all 19 lexicon blocks).
-/
namespace DefinitionPrint.Lexicon
open Lean Meta ArtaReader

/-- The two boundaries of the formula lexer. The scanner uses the active
symbols and the parser runs on each assignment of those same source tokens. -/
example (text : String) (symbols generators compounds : List String) :
    Tokens.readFormula text symbols generators compounds = (do
      let raw ← Tokens.scanSource (fixedSymbols ++ symbols ++ generators) (← SourceText.fragment text)
      return (← Tokens.screenFormula raw {}, ← Tokens.assignments raw generators compounds)) := rfl

example (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) (text : String) (table : BookTable) :
    completeReadings scope Γ idx text table = (do
      let (wordQuantifierEnds, assignments) ← Tokens.readFormula text table.operators table.generators table.compounds
      let trials ← liftM <| assignments.zipIdx.flatMapM (m := SearchWork) fun (tokens, assignment) => do
        Search.step
        let whole : Parse (CompleteTrial (Library.atScope scope) table Γ) := do
          let (tree, _) ← parseAt table scope Γ idx (6 * tokens.length + 6) .full []
          let st ← get
          if let tok :: _ := st.rest then throw s!"byte {tok.startByte}: unconsumed token '{tok.text}'"
          return ⟨tree, assignment, tokens, st.nodes⟩
        Parse.trials whole {rest := tokens, wordQuantifierEnds}
      let distinct ← liftM <| distinctReadings (trials.filterMap fun (r, _) => r.toOption)
      if distinct.isEmpty then
        let best := trials.foldl (init := none) fun best (result, cursor) =>
          match result with
          | .error why => if best.all (fun (pos, _) => pos < cursor.endByte) then some (cursor.endByte, why) else best
          | .ok _ => best
        let (pos, why) := best.getD (0, "no reading")
        -- A matched book phrase can contain both words literally. A partial match
        -- cannot claim the second word or hide the introduction at the first one.
        let pending := wordQuantifierEnds.fold (init := none) fun first start stop =>
          if pos < stop then some (min start (first.getD start)) else first
        if let some start := pending then throw s!"byte {start}: word quantifier is unavailable in this reader"
        throw why
      return distinct) := rfl

private def readingNote : String :=
  code "distinctReadings" ++ " keeps the first of each group of complete readings with equal tokens " ++
    "and equal written nodes, in order, using hashes only to index comparisons and charging each " ++
    "comparison to the search allowance."

-- Exercise every list of up to four trials over two tokens and two node logs.
-- Each position gets a fresh assignment and a numeral marking which occurrence survived.
private def keepsFirstReadings (keys : List (String × Nat)) : Bool :=
  let trials : List (CompleteTrial (Library.atScope {}) .empty []) :=
    keys.zipIdx.map fun ((text, node), i) =>
      ⟨.numeral i, i, [⟨text, .word, 0, 1, 1, 0, false, false, []⟩],
        [⟨⟨0, 1⟩, some (.numeral node)⟩, ⟨⟨0, 1⟩, none⟩]⟩
  let expected := (trials.eraseDupsBy fun a b => a.tokens == b.tokens && a.nodes == b.nodes).map (·.reading)
  match (distinctReadings trials).run' Search.defaultFuel with
  | none => false
  | some actual => actual.isEqv expected fun a b =>
    match a.formula, b.formula with
    | .numeral i, .numeral j => i == j && a.tokens == b.tokens && a.nodes == b.nodes
    | _, _ => false

#guard (List.range 5).all fun n =>
  let keys := [("x", 0), ("x", 1), ("y", 0), ("y", 1)]
  let inputs := (List.range n).foldr (fun _ lists =>
    keys.flatMap fun key => lists.map (key :: ·)) [[]]
  inputs.all keepsFirstReadings

example (scope : Scope) (Γ : Binders) (text : String) (table : BookTable) :
    parse scope Γ text table = (do
      let idx := BinderIndex.ofBinders Γ
      let reading ← parseReadingWith scope Γ idx text table
      unless Insertion.separated table reading.tokens do
        checkInsertions (uncheckedIntervals reading.nodes) scope Γ idx text table reading
      reading.formula.checkCompounds false
      return ⟨reading.formula, ← operandTree reading.tokens reading.nodes⟩) := rfl

private def probe (text : String) : String :=
  let outcome := match Search.evaluate (Tokens.readFormula text [] [] []) with
    | .ok (_, readings) => " or ".intercalate <| (readings.map fun tokens =>
        if tokens.isEmpty then "no tokens" else ", ".intercalate (tokens.map (glyph ∘ Token.text))).eraseDups
    | .error (.grammar message) => "refused (" ++ code (literalText message.toList false) ++ ")"
    | .error .exhausted => "no verdict"
  glyph text ++ " & " ++ outcome ++ " \\\\"

/-- Only a predicate in a decision contributes to the guard dependencies. -/
private partial def guardConditions (e : Expr) (found : Array Expr) : Array Expr := Id.run do
  match e with
  | .letE _ _ value body _ => return guardConditions (body.instantiate1 value) found
  | .lam _ _ body _ | .forallE _ _ body _ | .mdata _ body | .proj _ _ body => return guardConditions body found
  | .app fn arg =>
    if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then
      let args := e.getAppArgs
      return guardConditions args[4]! (guardConditions args[3]! (found.push args[1]!))
    return guardConditions arg (guardConditions fn found)
  | _ => return found

private def lexicalDefinition (n : Name) : MetaM Bool := do
  let some mod ← findModuleOf? n | return false
  unless [`ArtaReader.Tokens, `ArtaReader.Lexicon, `ArtaReader.SourceText, `ArtaReader.Unicode].contains mod do
    return false
  let env ← getEnv
  return (env.find? n).any (·.isDefinition) && !isMatcherCore env n && !isAuxRecursor env n &&
    (env.getProjectionFnInfo? n).isNone && !isInstanceCore env n && !isStructure env n

/-- Verify `parseReadingWith`, which `parseReading` and `parse` call, binds `completeReadings`, every
lexical definition reachable from `readFormula`/`decode`/`ident` is in `sources`, and `scanOne`
branches on its symbol table. -/
private def checkScanner (sources : List Name) : MetaM Unit := do
  for eq in ← equations ``parseReadingWith do
    forallTelescope eq fun _ t => do
      let some (_, _, rhs) := t.eq? | throwError "parseReadingWith: expected a defining equation"
      unless rhs.isAppOfArity ``Bind.bind 6 && rhs.getAppArgs[4]!.isAppOf ``completeReadings do
        throwError "parseReadingWith: expected the complete readings of the supplied tokens"
  let mut guards : NameSet := {}
  let mut seen : NameSet := {}
  let mut pending := [[``Tokens.readFormula], [``SourceText.decode], [``ident]]
  while let path :: rest := pending do
    pending := rest
    let n := path.head!
    if seen.contains n then continue
    seen := seen.insert n
    unless sources.contains n do throwError "lexicon: no block for {path.reverse.map privateToUserName}"
    for eq in ← equations n do
      for used in eq.getUsedConstants do
        if ← lexicalDefinition used then pending := (used :: path) :: pending
      if n == ``Tokens.scanOne then
        guards ← forallTelescope eq fun xs t => do
          let some (_, _, rhs) := t.eq? | throwError "{n}: expected a defining equation"
          let conditions := guardConditions rhs #[]
          unless conditions.any (·.containsFVar xs[0]!.fvarId!) do
            throwError "scanOne: the active symbol table does not decide the token"
          return conditions.foldl (fun set e => e.getUsedConstants.foldl (·.insert ·) set) guards
  for n in [``Lexicon.wordChar, ``isOrdinarySymbol, ``Tokens.raised, ``delimiterPairs, ``symmetricBars] do
    unless guards.contains n do throwError "scanOne: printed {n} is absent from scanner guards"
  -- Change only the active symbol table. This also detects a scanner that
  -- mentions the table yet decides the token independently of its argument.
  unless (Tokens.scanOne ["⊕"] '⊕' []).isOk && !(Tokens.scanOne [] '⊕' []).isOk do
    throwError "scanOne: the active symbol table does not decide the token"

private def scalar (c : Char) : String :=
  let digits := Nat.toDigits 16 c.toNat
  "U+" ++ String.ofList (List.replicate (4 - digits.length) '0' ++ digits) |>.toUpper

private def ranges (chars : String) : String := Id.run do
  let mut runs : List (Char × Char) := []
  for c in chars.toList.mergeSort (· ≤ ·) do
    match runs with
    | (a,b) :: tail =>
      runs := if c.toNat == b.toNat+1 then (a,c) :: tail else (c,c) :: runs
    | [] => runs := [(c,c)]
  return ", ".intercalate (runs.reverse.map fun (a,b) =>
    if a == b then scalar a else scalar a ++ "--" ++ scalar b) ++ "."

private def scalars (s : String) := " ".intercalate (s.toList.map scalar)

private def correspondences (pairs : List (Char × String)) : String :=
  "\\begin{flushleft}\n" ++ String.join (pairs.zipIdx.map fun ((c,s),i) =>
    (if i == 0 then "" else if i % 2 == 0 then "\\\\\n" else "\\qquad ") ++
    "\\mbox{" ++ code (scalar c ++ " = " ++ scalars s) ++ "}") ++ "\n\\end{flushleft}"

private def rules (id title : String) (ns : List Name) : MetaM Block := do
  let equations ← ns.mapM fun n => do
    let text ← equationText n
    return if n == ``completeReadings then text ++ "\n\n" ++ readingNote else text
  return ⟨"lexicon/" ++ id, title, ns, "\n\n".intercalate equations⟩

/-- Build all 19 lexicon Definition blocks (tables, Unicode ranges, equations, and tokenization
probes) and run `checkScanner` to verify complete coverage. -/
public def blocks : MetaM (List Block) := do
  let samples := [" ", "\t", "\n", "\r", "′", "″", "‴", "⟪", "₀", "⋯", "…", "x′", "x″", "x′′",
    "x‴", "x′′′", "x″′", "x₀", "xₖ", "a₁v₁", "!", "![x]", "x.y", "Type*", "fun", "x y"]
  let table := "\\begin{tabular}{ll}\nInput & Tokens or diagnostic \\\\\n" ++
    "\n".intercalate (samples.map probe) ++ "\n\\end{tabular}"
  let output : List Block := [
    ⟨"lexicon/initial", "Initial letters", [``Lexicon.base, ``Unicode.plain, ``Unicode.faces],
      (← equationText ``Lexicon.base) ++ "\n\n" ++ ranges Unicode.plain ++ "\n\n" ++ ranges Unicode.faces⟩,
    ← rules "tail" "Scanning a name" [``Lexicon.wordChar, ``Lexicon.primeCount],
    ⟨"lexicon/decorations", "Accents and subscripts", [``Lexicon.accents, ``Lexicon.subscripts, ``Lexicon.subAscii],
      scalars Lexicon.accents ++ ".\n\n" ++ correspondences
        (Lexicon.subAscii.toList.zip (Lexicon.subscripts.toList.map String.singleton))⟩,
    ⟨"lexicon/normalization", "Canonical letter spellings",
      [``Unicode.compositions, ``Unicode.alternativeFaces, ``Lexicon.confusables, ``Unicode.doubleStruck],
      correspondences Unicode.compositions ++ "\n\n" ++ correspondences Unicode.alternativeFaces ++ "\n\n" ++
      correspondences (Lexicon.confusables.map fun (c, d) => (c, String.singleton d)) ++ "\n\n" ++ scalars Unicode.doubleStruck ++ "."⟩,
    ← rules "canonical" "Checking decorations and spelling" [``Lexicon.nfcAccents, ``Lexicon.substituteChar,
      ``Lexicon.subscriptText, ``Lexicon.doubled, ``Lexicon.shortcut, ``Lexicon.letterSpelling],
    ⟨"lexicon/words", "Reserved words and Greek letter names", [``Lexicon.reservedWords, ``Lexicon.greekNames],
      ", ".intercalate Lexicon.reservedWords ++ ".\n\n" ++ ", ".intercalate Lexicon.greekNames ++ "."⟩,
    ← rules "identifier" "Identifier tokens and name roles" [``ident, ``Lexicon.reserved, ``Lexicon.legalPart,
      ``Lexicon.legalPublic, ``Lexicon.check],
    ⟨"lexicon/symbols", "Fixed symbols, paired delimiters and bars", [``fixedSymbols, ``delimiterPairs, ``symmetricBars],
      ", ".intercalate (fixedSymbols.map glyph) ++ ".\n\n" ++ ", ".intercalate
        (delimiterPairs.map fun (a,b) => scalars a ++ " and " ++ scalars b) ++ ".\n\n" ++
      ", ".intercalate (symmetricBars.map glyph) ++ "."⟩,
    ← rules "source" "Source bytes and formula slices" [``SourceText.decode, ``SourceText.fragment, ``SourceText.screen,
      ``SourceText.screen.check, ``SourceText.bidi, ``SourceText.defaultIgnorable],
    ← rules "scanner" "Token boundaries and spacing" [``Tokens.scanSource, ``Tokens.scan, ``Tokens.scanOne],
    ← rules "flush" "Completing a token" [``Tokens.word, ``Tokens.raised, ``Tokens.raisedChars, ``isOrdinarySymbol, ``Tokens.symbolTail],
    ← rules "comments" "Whitespace and comments" [``Tokens.whitespace, ``Tokens.gapStart, ``Tokens.commentStart,
      ``Tokens.comment, ``Tokens.block],
    ← rules "indices" "List subscripts and compact products" [``Tokens.indexSpans, ``subscriptLetters, ``subscriptDigit,
      ``isListSubscript, ``isInvalidSubscript, ``splitSubscript, ``parseSubscript, ``compoundParts, ``compactProduct?],
    ← rules "roles" "Token roles" [``Tokens.assignments, ``Tokens.classify, ``Tokens.inHoldList, ``Tokens.markHoldList,
      ``Tokens.relativeRole, ``Tokens.leftOfNext],
    ← rules "delimiters" "Delimiter matching" [``Tokens.matchDelimiter, ``Tokens.closerOf, ``Tokens.compoundOpeners, ``Tokens.advanceFrame,
      ``Tokens.Header.step],
    ← rules "phrases" "Compound phrase words" [``Tokens.activeWords, ``Tokens.compoundTail, ``Tokens.joined],
    ← rules "screening" "Screening formula tokens" [``Tokens.screenFormula, ``Tokens.wordQuantifier,
      ``Tokens.conditionalWord, ``Tokens.generatorHeader],
    ← rules "entry" "Tokens supplied to the formula parser" [``Tokens.readFormula, ``completeReadings, ``ArtaReader.parse],
    ⟨"lexicon/spellings", "Tokenization of individual spellings", [``Tokens.readFormula], table⟩]
  checkScanner (output.flatMap (·.sources))
  return output

end DefinitionPrint.Lexicon
