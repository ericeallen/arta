module
public import Lean

/-! # Offline Definition LaTeX printer and source-span recorder

Shared infrastructure for the offline Definition printers (`PrintLexicon`, `PrintPilot`,
`PrintSentences`, `PrintModules`, `PrintModuleJobs`). Converts elaborated Lean declarations and
kernel-checked defining equations into `\ArtaDeclTarget` / `\ArtaBlockTarget` LaTeX pages and
optionally records half-open source byte spans in `source-spans.json`.

**Comment-stripped source spans (`commandStart` / `quotedRange`).** When recording spans for
source-hash verification (`engine/definition/source_hashes.py`), `commandStart` parses past any
leading `/-- ... -/` docstring so comment edits do not alter a quoted command's body, and
`quotedRange` truncates theorems to their `declId >> declSig` signature (excluding proofs).

**Parts.** `Edition`, `glyph`, `escape`, `literalText`, and `code` format LaTeX text and Unicode
scalars; `sourceSlice`, `commandStart`, `quotedRange`, `Source`, and `writeSpans` resolve and emit
source ranges; `Block` and `page` assemble pages; `equations`, `mathCode`, and `equationText`
pretty-print kernel-checked defining equations.
-/

public section
namespace DefinitionPrint
open Lean Meta

/-- Git commit pins for the `engine` and `metatheory` repositories embedded in `\ArtaDeclTarget`. -/
structure Edition where
  engine : String
  metatheory : String

private def hex (width n : Nat) : String :=
  let digits := Nat.toDigits 16 n
  String.ofList (List.replicate (width - digits.length) '0' ++ digits)

/-- Render a string as `\ArtaGlyph{U+XXXX ...}` using uppercase Unicode code points. -/
def glyph (s : String) : String :=
  "\\ArtaGlyph{" ++ " ".intercalate (s.toList.map fun c => "U+" ++ (hex 4 c.toNat).toUpper) ++ "}"

/-- Escape TeX active characters (`\`, `{`, `}`, `$`, `&`, `#`, `_`, `%`, `~`, `^`). -/
def escape (s : String) : String := String.join <| s.toList.map fun
  | '\\' => "\\textbackslash{}" | '{' => "\\{" | '}' => "\\}" | '$' => "\\$"
  | '&' => "\\&" | '#' => "\\#" | '_' => "\\_" | '%' => "\\%"
  | '~' => "\\textasciitilde{}" | '^' => "\\textasciicircum{}" | c => String.singleton c

private def literalChar (c : Char) : String :=
  if 127 < c.toNat && c.toNat ≤ 65535 then "\\u" ++ hex 4 c.toNat else String.singleton c

/-- Use scalar escapes in literals even for visually identical or unprintable characters. -/
def literalText : List Char → Bool → String
  | [], _ => ""
  | '\\' :: c :: rest, true => "\\" ++ String.singleton c ++ literalText rest true
  | '"' :: rest, quoted => "\"" ++ literalText rest (!quoted)
  | '\'' :: c :: '\'' :: rest, false => "'" ++ literalChar c ++ "'" ++ literalText rest false
  | c :: rest, quoted => (if quoted then literalChar c else String.singleton c) ++ literalText rest quoted

/-- Wrap TeX-escaped code in `\ArtaCode{...}`. -/
def code (s : String) : String := "\\ArtaCode{" ++ escape s ++ "}"

private def nameParts : Name → List String
  | .anonymous => []
  | .str parent s => nameParts parent ++ ["s" ++ String.join
      (s.toUTF8.data.toList.map fun b => (hex 2 b.toNat).toLower)]
  | .num parent n => nameParts parent ++ ["n" ++ toString n]

/-- Extract the substring of `file` covered by a Lean `DeclarationRange`. -/
def sourceSlice (file : FileMap) (r : DeclarationRange) : String :=
  String.Pos.Raw.extract file.source (file.ofPosition r.pos) (file.ofPosition r.endPos)

/-- Keep the complete command, starting with its attributes or modifiers.
The compiler's range can also include a leading documentation comment. -/
private def commandStart (file : FileMap) (r : DeclarationRange) : MetaM Position := do
  let text := sourceSlice file r
  let mut pos := file.ofPosition r.pos
  if text.startsWith "/--" then
    let env ← getEnv
    let ctx := Parser.mkInputContext text "<declaration>" (normalizeLineEndings := false)
    let result := Parser.Command.plainDocComment.fn.run ctx { env, options := {} }
      (Parser.getTokenTable env) (Parser.mkParserState text)
    unless result.allErrors.isEmpty do throwError "{result.toErrorMsg ctx}"
    pos := ⟨pos.byteIdx + result.pos.byteIdx⟩
  let start := file.toPosition pos
  let indent := String.Pos.Raw.extract file.source (file.lineStart start.line) pos
  return if indent.trimAscii.isEmpty then ⟨start.line, 0⟩ else start

/-- A theorem contributes its written signature. Its proof is outside the quotation. -/
def quotedRange (file : FileMap) (ranges : DeclarationRanges) (isTheorem : Bool) : MetaM (Position × Position) := do
  let start ← commandStart file ranges.range
  unless isTheorem do return (start, ranges.range.endPos)
  let fromPos := file.ofPosition ranges.selectionRange.pos
  let text := String.Pos.Raw.extract file.source fromPos (file.ofPosition ranges.range.endPos)
  let ctx := Parser.mkInputContext text "<theorem signature>" (normalizeLineEndings := false)
  let env ← getEnv
  let header := Parser.Command.declId >> Parser.Command.declSig
  let result := header.fn.run ctx { env, options := {} } (Parser.getTokenTable env) (Parser.mkParserState text)
  unless result.allErrors.isEmpty do throwError "{result.toErrorMsg ctx}"
  let some stop := result.stxStack.back.getTailPos? | throwError "missing theorem signature range"
  return (start, file.toPosition ⟨fromPos.byteIdx + stop.byteIdx⟩)

/-- Resolved repository, path, LaTeX link target, and compiler ranges for one cited declaration. -/
structure Source where
  key : String
  binding : String
  display : String
  repo : String
  path : String
  mod : Name
  ranges : DeclarationRanges

private def source (pins : Edition) (n : Name) : MetaM Source := do
  let some mod ← findModuleOf? n | throwError "no introducing module for {n}"
  let some range ← findDeclarationRanges? n | throwError "no source range for {n} in {mod}"
  let (repo, rev, path) ← match mod with
    | `Arta.Rules | `Arta.Syntax | `Arta.Term | `Arta.Host => pure ("metatheory", pins.metatheory,
        "metatheory/" ++ mod.toString.replace "." "/" ++ ".lean")
    | `Pilot => pure ("engine", pins.engine, "validation/arta-engine/definition/Pilot.lean")
    | m =>
      if (`ArtaReader).isPrefixOf m then
        pure ("engine", pins.engine, "engine/reader/" ++ m.toString.replace "." "/" ++ ".lean")
      else if (`ArtaEngine).isPrefixOf m then
        pure ("engine", pins.engine, m.toString.replace "." "/" ++ ".lean")
      else if (`ArtaModules).isPrefixOf m || (`ArtaEngineSoundness).isPrefixOf m then
        pure ("engine", pins.engine, "engine/modules/" ++ m.toString.replace "." "/" ++ ".lean")
      else throwError "{n}: no edition source for {mod}"
  let key := "--".intercalate (["decl", repo] ++ nameParts n)
  let binding := "\\ArtaDeclTarget{" ++ key ++ "}{" ++ repo ++ "}{" ++ rev ++ "}{" ++
    escape path ++ "}{" ++ escape n.toString ++ "}{" ++ toString range.selectionRange.pos.line ++ "}"
  return ⟨key, binding, (privateToUserName n).toString, repo, path, mod, range⟩

/-- Emit the compiler locations of the distinct cited names alongside the page.
The driver hashes these half-open ranges in the original Git or working-tree bytes. -/
private def writeSpans (cited : NameMap Source) : MetaM Unit := do
  let root := (System.FilePath.mk (← getFileName)).parent.getD "."
  let mut files : NameMap FileMap := {}
  let mut spans : Array Json := #[]
  for (n, s) in cited do
    let file ← match files.find? s.mod with
      | some f => pure f
      | none => do
        let localPath := root / (s.mod.toString.replace "." "/" ++ ".lean")
        pure (FileMap.ofString (← IO.FS.readFile localPath))
    files := files.insert s.mod file
    let (start, stop) ← quotedRange file s.ranges (← getConstInfo n).isTheorem
    let byteColumn := fun (p : Position) => (file.ofPosition p).byteIdx - (file.lineStart p.line).byteIdx
    spans := spans.push (.arr #[toJson s.repo, toJson s.path, toJson n.toString,
      toJson start.line, toJson (byteColumn start), toJson stop.line, toJson (byteColumn stop)])
  IO.FS.writeFile (root / "source-spans.json") (Json.arr spans).compress

/-- One titled Definition page block carrying its anchor `id`, cited `sources`, and LaTeX `body`. -/
structure Block where
  id : String
  title : String
  sources : List Name
  body : String

/-- Emit `\ArtaBlockTarget` / `\ArtaDeclTarget` bindings followed by every block body, checking
for duplicate block IDs and optionally writing `source-spans.json`. -/
def page (pins : Edition) (blocks : List Block) (recordSpans := false) : MetaM String := do
  let ids := blocks.map (·.id)
  unless ids != [] && ids == ids.eraseDups do throwError "missing or duplicate block ID: {ids}"
  let mut bindings := #[]
  let mut bodies := #[]
  let mut cited : NameMap Source := {}
  for b in blocks do
    let key := "block--" ++ b.id
    bindings := bindings.push ("\\ArtaBlockTarget{" ++ key ++ "}{" ++ b.id ++ "}")
    let mut refs := #[]
    for n in b.sources do
      let s ← (cited.find? n).elim (source pins n) pure
      unless cited.contains n do
        cited := cited.insert n s
        bindings := bindings.push s.binding
      refs := refs.push ("\\ArtaRef{" ++ s.key ++ "}{" ++ escape s.display ++ "}")
    bodies := bodies.push ("% BLOCK " ++ b.id ++ "\n\\ArtaAnchor{" ++ b.id ++ "}\n" ++
      "\\paragraph{" ++ escape b.title ++ "}\n" ++ b.body ++
      "\n\n" ++ ", ".intercalate refs.toList ++ ".\n")
  if recordSpans then writeSpans cited
  return "\n".intercalate bindings.toList ++ "\n\n" ++ "\n".intercalate bodies.toList

/-- Render kernel-checked equations with stable names for the equation compiler's
anonymous binders. An inaccessible definition is an error in a documentation build. -/
def equations (n : Name) : MetaM (Array Expr) := do
  if let some ns ← getEqnsFor? n then
    unless ns.isEmpty do return ← ns.mapM fun eqn => do return (← getConstInfo eqn).type
  let .defnInfo info ← getConstInfo n | throwError "{n}: expected an available definition"
  let head := mkConst n (info.levelParams.map .param)
  lambdaTelescope info.value fun xs body => do
    return #[← mkForallFVars xs (← mkEq (mkAppN head xs) body)]

private def withBinderNames (xs : Array Expr) (action : MetaM α) : MetaM α := do
  let mut ctx ← getLCtx
  for x in xs do
    let d ← x.fvarId!.getDecl
    if d.userName.isInaccessibleUserName || d.userName.hasMacroScopes then
      ctx := ctx.setUserName d.fvarId (ctx.getUnusedName `x)
  withLCtx ctx (← getLocalInstances) action

/-- Format multi-line equation code in a `flushleft` TeX block with breakable `\u` escapes. -/
def mathCode (text : String) : String :=
  let lines := text.splitOn "\n"
  "\\begin{flushleft}\n" ++ "\\\\\n".intercalate (lines.map fun line =>
    let trimmed := line.trimAsciiStart.toString
    let indent := line.length - trimmed.length
    -- A long string of scalar escapes may occupy more than a whole line.
    -- Preserve the literal and let TeX break between complete scalars.
    let literal := literalText trimmed.toList false
    let parts := literal.splitOn "\\u"
    let spans := parts.head! :: parts.tail.map ("\\u" ++ ·)
    (if indent == 0 then "" else "\\hspace*{" ++ toString indent ++ "ex}") ++
      "\\allowbreak{}".intercalate ((spans.filter (!·.isEmpty)).map code)) ++
    "\n\\end{flushleft}"

/-- Pretty-print every kernel-checked defining equation of `n` (with hygienic binder names) using
`mathCode`. -/
def equationText (n : Name) : MetaM String := do
  let eqs ← equations n
  let lines ← eqs.mapM fun eqn => forallTelescope eqn fun xs eq => withBinderNames xs do
    unless (eq.eq?).isSome do throwError "{n}: expected an equation"
    withOptions (fun o => o.setBool `pp.deepTerms true |>.setBool `pp.proofs true
      |>.set `pp.maxSteps (10000000 : Nat)) do
      return (← ppExpr eq).pretty 88
  return mathCode ("\n".intercalate lines.toList)

end DefinitionPrint
