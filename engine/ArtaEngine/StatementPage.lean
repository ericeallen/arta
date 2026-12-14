module
public import ArtaEngine.StatementPage.Labels

public section
namespace ArtaEngine.StatementPage
open ArtaEngine.Core (Refusal Result)

/-- These are roles in the two visible editions. The chapter shaper owns their
mathematical content and reconstructs it from the displayed source. -/
inductive Role where
  | statement | scope | declaration | authorLabels | reading | domain | holes | trusted | commentary
  | object | reference | scopeChange | rowDeclaration | rewordedHeading | printedHeading
  deriving BEq, Repr

def Role.heading : Role → String
  | .statement => "Statement"
  | .scope => "Scope"
  | .declaration => "Declaration"
  | .authorLabels => "Author labels (UTF-8 byte ranges)"
  | .reading => "Reading"
  | .domain => "Domain"
  | .holes => "Cited assumptions"
  | .trusted => "Trusted input"
  | .commentary => "Commentary"
  | .object => "Declaration name"
  | .reference => "See declaration"
  | .scopeChange => "Scope change"
  | .rowDeclaration => "Row declaration"
  | .rewordedHeading => "Reworded heading"
  | .printedHeading => "Printed heading"

structure Block where
  role : Role
  content : String
  deriving BEq, Repr

structure Editions where
  plain : ByteArray
  html : ByteArray

private def roles : List Role :=
  [.statement, .scope, .declaration, .authorLabels, .reading, .domain, .holes, .trusted, .commentary,
   .object, .reference, .scopeChange, .rowDeclaration, .rewordedHeading, .printedHeading]

private def heading? (text : String) := roles.find? (fun role => role.heading == text)

private def lines (b : Block) : String :=
  b.role.heading ++ "\n" ++ "\n".intercalate ((b.content.splitOn "\n").map ("  " ++ ·))

private def escape (s : String) : String :=
  s.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;"

private def frame (role : Role) : String :=
  "<pre class=\"" ++ role.heading.toLower.replace " " "-" ++ "\">"

private def fragment (spelling : String) := "decl-" ++ (Modules.Digest.ofBytes spelling.toUTF8).hex

private def htmlBlock (b : Block) :=
  let visible := escape (lines b)
  let node := match b.role with
    | .object => "<a id=\"" ++ fragment b.content ++ "\">" ++ visible ++ "</a>"
    | .reference => "<a href=\"#" ++ fragment b.content ++ "\">" ++ visible ++ "</a>"
    | .statement | .scope | .declaration | .authorLabels | .reading | .domain | .holes |
      .trusted | .commentary | .scopeChange | .rowDeclaration | .rewordedHeading | .printedHeading => visible
  frame b.role ++ node ++ "</pre>"

private def header :=
  "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\"><title>Arta statement</title>" ++
  "<style>body{max-width:52rem;margin:2rem auto;padding:0 1rem;color:#202b30;background:#fff}" ++
  "pre{white-space:pre-wrap;overflow-wrap:anywhere;font:1rem/1.6 ui-monospace,monospace;" ++
  "font-variant-ligatures:none;margin:1.25rem 0}.statement{border-bottom:2px solid #38545d;" ++
  "padding-bottom:1rem}.commentary{font-family:system-ui,sans-serif}</style></head><body>"

private def footer := "</body></html>\n"

def render (blocks : List Block) : Editions :=
  { plain := ("\n\n".intercalate (blocks.map lines) ++ "\n").toUTF8
    html := (header ++ "\n\n".intercalate (blocks.map htmlBlock) ++ "\n" ++ footer).toUTF8 }

private def between (before after s : String) : Except Refusal String := do
  unless s.startsWith before do throw ⟨s!"expected {before.quote}"⟩
  let rest := s.drop before.length
  unless rest.endsWith after do throw ⟨s!"expected {after.quote}"⟩
  return (rest.dropEnd after.length).toString

private def readBlock (s : String) : Except Refusal Block := do
  if s.any (fun c =>
    let n := c.toNat
    (n < 32 && c != '\n') || (127 ≤ n && n ≤ 159) || n == 0x061c ||
    (0x200b ≤ n && n ≤ 0x200f) || (0x2028 ≤ n && n ≤ 0x202e) ||
    (0x2060 ≤ n && n ≤ 0x206f) || n == 0xfeff) then
    throw ⟨"control or invisible formatting in the visible text"⟩
  let heading :: body := s.splitOn "\n" | throw ⟨"missing block"⟩
  let some role := heading? heading | throw ⟨s!"unknown block {heading.quote}"⟩
  if body.isEmpty then throw ⟨s!"missing body of {heading}"⟩
  let parts ← body.mapM fun line => between "  " "" line
  return ⟨role, "\n".intercalate parts⟩

private def readHtmlBlock (s : String) : Except Refusal Block := do
  let some role := roles.find? (fun r => s.startsWith (frame r)) | throw ⟨"unexpected HTML element"⟩
  let node ← between (frame role) "</pre>" s
  let text ← match role with
    | .object | .reference => do
      let [_, contents] := node.splitOn "\">" | throw ⟨"invalid HTML navigation"⟩
      between "" "</a>" contents
    | .statement | .scope | .declaration | .authorLabels | .reading | .domain | .holes |
      .trusted | .commentary | .scopeChange | .rowDeclaration | .rewordedHeading | .printedHeading => pure node
  let visible := text.replace "&lt;" "<" |>.replace "&gt;" ">" |>.replace "&amp;" "&"
  let b ← readBlock visible
  -- This exact grammar has one text node per block. Markup, attributes and
  -- alternative entity spellings cannot introduce another visible reading.
  unless b.role == role && htmlBlock b == s do throw ⟨s!"unexpected HTML in {role.heading}"⟩
  return b

private def checkNavigation (blocks : List Block) : Except Refusal Unit := do
  let mut destinations : Lean.NameSet := {}
  let mut fragments : Std.HashSet String := {}
  let mut references := #[]
  for b in blocks do
    match b.role with
    | .object =>
      let n ← readObjectName b.content
      let id := fragment b.content
      if fragments.contains id then throw ⟨s!"duplicate destination {b.content}"⟩
      fragments := fragments.insert id
      destinations := destinations.insert n
    | .reference => references := references.push (← readObjectName b.content)
    | .statement | .scope | .declaration | .authorLabels | .reading | .domain | .holes |
      .trusted | .commentary | .scopeChange | .rowDeclaration | .rewordedHeading | .printedHeading => pure ()
  for n in references do
    unless destinations.contains n do throw ⟨s!"missing destination {objectName n}"⟩

/-- A reworded statement page must both announce that its heading is reworded and carry the
book's non-empty printed form; either block alone or a blank block is refused. -/
private def checkRewording (blocks : List Block) : Except Refusal Unit := do
  let notices := blocks.filter (·.role == .rewordedHeading)
  let printed := blocks.filter (·.role == .printedHeading)
  if !notices.isEmpty && printed.isEmpty then
    throw ⟨"reworded page is missing the printed form"⟩
  if notices.isEmpty && !printed.isEmpty then
    throw ⟨"printed form without a reworded heading notice"⟩
  if notices.length > 1 || printed.length > 1 then
    throw ⟨"duplicate reworded heading or printed form block"⟩
  for b in notices do
    if b.content.trimAscii.isEmpty then
      throw ⟨"reworded page has an empty rewording notice"⟩
  for b in printed do
    if b.content.trimAscii.isEmpty then
      throw ⟨"reworded page has an empty printed form"⟩

private def decode (bytes : ByteArray) (html : Bool) : Except Refusal (List Block) := do
  let some text := String.fromUTF8? bytes | throw ⟨"invalid UTF-8"⟩
  let contents ← if html then between header ("\n" ++ footer) text else between "" "\n" text
  contents.splitOn "\n\n" |>.mapIdxM fun i b => do
    let read := if html then readHtmlBlock else readBlock
    (read b).mapError (fun why => ⟨s!"block {i + 1}: {why.message}"⟩)

private def readText (bytes : ByteArray) (html : Bool) : Except Refusal (List Block) := do
  let blocks ← decode bytes html
  checkNavigation blocks
  checkRewording blocks
  return blocks

/-- Read one edition's finished bytes, with its navigation, and check its blocks. A defect in the
text is refused; `check` decides the class of its own failures. -/
private def readEdition (bytes : ByteArray) (html : Bool) (edition : String)
    (check : List Block → Result Unit) : Result (List Block) :=
  match readText bytes html with
  | .error why => .refused ⟨s!"{edition}: {why.message}"⟩
  | .ok blocks => match check blocks with
    | .ok () => .ok blocks
    | .refused why => .refused ⟨s!"{edition}: {why.message}"⟩
    | .unavailable why => .unavailable why

/-- Read the finished bytes of each edition independently. The consumer shapes the displayed
declarations afresh and checks the remaining displays against that reading. Even identical changes
to both editions must pass that comparison. -/
def readback (editions : Editions) (check : List Block → Result Unit) : Result Unit :=
  match readEdition editions.plain false "plain text" check with
  | .ok plain => match readEdition editions.html true "HTML" check with
    | .ok html => if plain == html then .ok () else .refused ⟨"the editions have different visible blocks"⟩
    | .refused why => .refused why
    | .unavailable why => .unavailable why
  | .refused why => .refused why
  | .unavailable why => .unavailable why

/-- The formal blocks carry their own source maps. Display-only repetitions of the
heading and supporting facts cannot supply a missing formal declaration. -/
def bundleBytes (blocks : List Block) : Except Refusal ByteArray := do
  let source ← collect blocks
  unless blocks.any (·.role == .declaration) do throw ⟨"missing formal declarations"⟩
  return ("\n".intercalate source ++ "\n").toUTF8
where
  collect : List Block → Except Refusal (List String)
    | [] => pure []
    | ⟨.declaration, source⟩ :: ⟨.authorLabels, labels⟩ :: rest |
      ⟨.scopeChange, source⟩ :: ⟨.authorLabels, labels⟩ :: rest |
      ⟨.rowDeclaration, source⟩ :: ⟨.authorLabels, labels⟩ :: rest => do
      let decl ← unmarkLabels ⟨source, ← readLabelMap labels⟩
      return decl :: (← collect rest)
    | ⟨.declaration, _⟩ :: _ | ⟨.scopeChange, _⟩ :: _ | ⟨.rowDeclaration, _⟩ :: _ =>
      throw ⟨"missing declaration label map"⟩
    | ⟨.authorLabels, _⟩ :: _ => throw ⟨"orphaned declaration label map"⟩
    | ⟨.statement, _⟩ :: rest | ⟨.scope, _⟩ :: rest | ⟨.reading, _⟩ :: rest |
      ⟨.domain, _⟩ :: rest | ⟨.holes, _⟩ :: rest | ⟨.trusted, _⟩ :: rest |
      ⟨.commentary, _⟩ :: rest | ⟨.object, _⟩ :: rest | ⟨.reference, _⟩ :: rest |
      ⟨.rewordedHeading, _⟩ :: rest | ⟨.printedHeading, _⟩ :: rest => collect rest

/-- The visible blocks against the displays regenerated from the fresh reading. -/
private def sameDisplays (blocks expected : List Block) : Except Refusal Unit := do
  for ((a, b), index) in (blocks.zip expected).zipIdx do
    unless a == b do throw ⟨s!"unexpected {a.role.heading} display at block {index + 1}"⟩
  unless blocks.length == expected.length do throw ⟨"missing or extra display block"⟩

/-- Only the driver publishes these bytes. It obtains the constructor after both
decodings, the fresh comparison, and regeneration of every visible display. -/
structure CheckedEditions (bytes : Editions) where
  private mk ::

/-- Each failure keeps the class its producer gave it: the page text refuses, and the fresh
shaping, the comparison and the display each say for themselves. -/
def verify {α : Type} (finished : Editions) (shapeDisplayed : ByteArray → Result α)
    (compareFrozen : α → Result Unit) (display : α → Result (List Block)) :
    Result (CheckedEditions finished) :=
  match readback finished fresh with
  | .ok () => .ok ⟨⟩
  | .refused why => .refused why
  | .unavailable why => .unavailable why
where
  fresh (blocks : List Block) : Result Unit :=
    match bundleBytes blocks with
    | .error why => .refused why
    | .ok bytes => match shapeDisplayed bytes with
      | .refused why => .refused why
      | .unavailable why => .unavailable why
      | .ok reading => match compareFrozen reading with
        | .refused why => .refused why
        | .unavailable why => .unavailable why
        | .ok () => match display reading with
          | .refused why => .refused why
          | .unavailable why => .unavailable why
          | .ok expected => match sameDisplays blocks expected with
            | .error why => .refused why
            | .ok () => .ok ()

end ArtaEngine.StatementPage
