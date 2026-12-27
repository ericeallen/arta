import Lean.Data.Json

/-!
# Shared Render Document (`arta-render-doc/1`)

Standalone, zero-Mathlib Lean data definition, closed-object JSON codec, and linear-size
cursor partition verifier for the checker-written Render Document. Imports **only** `Lean.Data.Json`.
-/

namespace ArtaRender

open Lean

def schemaVersion : String := "arta-render-doc/1"

/-- Half-open raw UTF-8 byte span `[start, stop)` in the original file (`start < stop`). -/
structure ByteSpan where
  start : Nat
  stop  : Nat
  deriving BEq, Repr, Inhabited

inductive CommentKind where
  | line   -- `-- ...`
  | block  -- `/- ... -/`
  deriving BEq, Repr, Inhabited

inductive OptOutKind where
  | setOption  -- `set_option arta.…`
  | waiver     -- `@[junk_ok "…"]` or `@[degenerate_witness "…"]`
  deriving BEq, Repr, Inhabited

/-- An opt-out or waiver annotating an existing element's span (never an overlapping element). -/
structure OptOutNote where
  span       : ByteSpan
  line       : Nat
  optKind    : OptOutKind
  tag        : String
  name       : String
  disclosure : String
  deriving BEq, Repr, Inhabited

inductive FormulaRole where
  | term | binder | type | chainLink | pattern | notationSpan
  deriving BEq, Repr, Inhabited

/-- Operator/token role from Lean's `Syntax` kind and `Environment` parser description. -/
inductive SymbolRole where
  | infixOp | infixRel | prefixOp | postfixOp | binderOp
  | openDelim | closeDelim | separator | keyword | other
  deriving BEq, Repr, Inhabited

/-- Compound layout node kinds derived directly from Lean's `Syntax` kinds. -/
inductive FormulaNodeKind where
  | app | pow | div | image | postfixScript | restriction | ringArrow | propArrow
  | paren | delim | setBuilder | matchExpr | letExpr | quant
  | infix | prefix | ascribe | coe | tacticBlock
  | bigOperator  -- `op` is its sign, one of `bigOperators`; then come a range, one comma and one body
  | group  -- transparent container for any other non-choice Lean syntax kind; never drops tokens
  deriving BEq, Repr, Inhabited

/-- The signs of the big operators, and each one's level: the precedence of the operation it repeats, `+` for
`∑` and `∪` for `⋃`. `lim` and `∫` repeat none and are read as a sum is. A reader takes the tighter operations
into the body and leaves the looser ones out. This is the only list of these signs: a node of a
document carries its sign and its level, and the page reads them there. -/
def bigOperators : List (String × Nat) := [
  ("∑", 65), ("∑'", 65), ("∏", 70), ("∏'", 70), ("⋃", 65), ("⋂", 70), ("⨆", 68), ("⨅", 69), ("lim", 65), ("∫", 65)]

/-- The level of the big operator `sign`, if it is the sign of one. -/
def bigOperatorPrec? (sign : String) : Option Nat := bigOperators.lookup sign

/-- Checker-owned formula tree so downstream formatting never tokenizes Lean.
    Stores no duplicate `text`; slices its enclosing `Element.text` via `span`.
    `choiceKind` nodes resolve to one written branch before constructing `FormulaNode`. -/
inductive FormulaNode where
  | ident      (span : ByteSpan) (name : String) (quoted inTactic : Bool)
  | proj       (span : ByteSpan) (field : String) (numeric : Bool)
  | num        (span : ByteSpan)
  | str        (span : ByteSpan) (value : String)
  | char       (span : ByteSpan) (value : String)
  | quotedName (span : ByteSpan) (name : String)
  | symbol     (span : ByteSpan) (role : SymbolRole) (prec? : Option Nat)
  | comment    (span : ByteSpan) (commentKind : CommentKind)
  | whitespace (span : ByteSpan)
  | rawSource  (span : ByteSpan)  -- unclassified source when `choiceKind` branches disagree
  | node       (span : ByteSpan) (kind : FormulaNodeKind)
               (op? : Option String) (prec? : Option Nat) (children : Array FormulaNode)
  deriving Repr, Inhabited

structure PremiseKey where
  source : String
  item   : String
  deriving BEq, Repr, Inhabited

inductive TargetKind where
  | decl | localDisplay | localHyp
  deriving BEq, Repr, Inhabited

structure ResolvedTarget where
  kind    : TargetKind
  name    : String
  module? : Option String   -- non-empty declaring module iff `kind == .decl`, exact `none` for locals
  deriving BEq, Repr, Inhabited

/-- Exact nullability invariant for `ResolvedTarget`:
    declarations require a non-empty module; locals require exact `none` (never `some ""`). -/
def ResolvedTarget.isValid (t : ResolvedTarget) : Bool :=
  !t.name.isEmpty &&
  match t.kind with
  | .decl =>
    match t.module? with
    | some m => !m.isEmpty
    | none => false
  | .localDisplay | .localHyp => t.module?.isNone

/-- Inline partition of any sentence, standing, convention, heading, or comment.
    Stores no duplicate `text`; slices its enclosing `Element.text` via `span`. -/
inductive Inline where
  | prose         (span : ByteSpan)
  | formula       (span : ByteSpan) (role : FormulaRole) (display? : Option Bool) (tree : FormulaNode)
  | citation      (span : ByteSpan) (targets : Array ResolvedTarget)
  | commentTex    (span : ByteSpan) (tex : String)      -- TeX in backticks; validated by `comment_tex.py`
  | code          (span : ByteSpan)                     -- inline code in backticks
  | commandPrefix (span : ByteSpan)                     -- e.g. `set_option ... in` wrapping standing/convention/discharge
  | commentDelim  (span : ByteSpan)                     -- `/-!`, `/--`, `/-`, `-/`, `--`
  | comment       (span : ByteSpan) (commentKind : CommentKind) (inline : Array Inline)
  | whitespace    (span : ByteSpan)
  deriving Repr, Inhabited

structure Justification where
  span     : ByteSpan
  indent   : Nat
  isTactic : Bool
  deriving Repr, Inhabited

/-- Exhaustive mirror of `Arta.Theorems.HeadingKind` (`ArtaReader/Theorems.lean:86-98`). -/
inductive ResultKind where
  | theorem | lemma | proposition | corollary | example | exercise | conjecture | definition
  deriving BEq, Repr, Inhabited

inductive ClauseKind where
  | preamble | noted | conclusion | structureHead | structureField | structureAxiom | definitionBody
  deriving BEq, Repr, Inhabited

inductive ProofHeaderKind where
  | proof | proofOf | caseHeading
  deriving BEq, Repr, Inhabited

/-- Ordered partition of a `result` declaration's raw bytes. No duplicated `text`. -/
inductive ResultPart where
  | commandPrefix   (span : ByteSpan)                                    -- e.g. `set_option ... in`
  | docComment      (span : ByteSpan) (inline : Array Inline)
  | attributes      (span : ByteSpan)
  | heading         (span : ByteSpan) (lead : String) (inline : Array Inline)
  | headingCitation (span : ByteSpan) (inline : Array Inline)            -- `(cited: Source, Item)` after a heading
  | statementClause (span : ByteSpan) (clauseKind : ClauseKind) (indent : Nat)
                    (label? : Option String) (isListItem : Bool)
                    (inline : Array Inline) (justification? : Option Justification)
  | proofHeader     (span : ByteSpan) (headerKind : ProofHeaderKind) (indent : Nat)
                    (inline : Array Inline)
  /-- `aligned` marks a link of a chain. `relation?` is, for a chain's first claim, the relation that the
  links stand under: a sign that a formula of the step writes. -/
  | proofStep       (span : ByteSpan) (indent : Nat) (aligned : Bool) (relation? : Option ByteSpan)
                    (inline : Array Inline) (justification? : Option Justification)
                    (children : Array ResultPart)
  | refusedSentence (span : ByteSpan) (indent : Nat) (form : String) (reason : String)
                    (message : String)
  | rawProof        (span : ByteSpan)
  | proofSuffix     (span : ByteSpan)                                    -- `where`, `termination_by`, `decreasing_by`
  | comment         (span : ByteSpan) (commentKind : CommentKind) (inline : Array Inline)
  | whitespace      (span : ByteSpan)
  deriving Repr, Inhabited

structure ResultMeta where
  declKind      : ResultKind
  fullName      : String
  shortName     : String
  module        : String
  ref?          : Option String       -- from parsed `Arta.Numbering.ref` or heading `bookNumber`
  title?        : Option String
  conventions   : Array String        -- from parsed `@[junk_convention "..."]` attrs only
  selectors     : Array String        -- exact `--only` keys (`fullName`, `shortName`, `ref`)
  citedPremise? : Option PremiseKey
  anchor        : String
  line          : Nat
  deriving Repr, Inhabited

/-- Ordered partition of an ordinary Lean `otherDecl` (`def`, `structure`, `instance`, etc.). -/
inductive OtherPart where
  | commandPrefix (span : ByteSpan)                                      -- e.g. `set_option ... in`
  | docComment    (span : ByteSpan) (inline : Array Inline)
  | attributes    (span : ByteSpan)
  | body          (span : ByteSpan)
  | comment       (span : ByteSpan) (commentKind : CommentKind) (inline : Array Inline)
  | whitespace    (span : ByteSpan)
  deriving Repr, Inhabited

/-- Closed set of top-level document elements partitioning `[0, sourceBytes)`.
    Only top-level `Element` carries `text` (each raw file byte stored once, O(N)).
    Nested opt-outs/waivers annotate existing elements via `disclosures` (zero span overlap). -/
inductive Element where
  | whitespace  (span : ByteSpan) (text : String)
  | comment     (span : ByteSpan) (text : String) (commentKind : CommentKind)
                (isLicenseHeader : Bool) (inline : Array Inline)
  | moduleDoc   (span : ByteSpan) (text : String) (inline : Array Inline)
  | headerItem  (span : ByteSpan) (text : String) (line : Nat)    -- `prelude`, `module`, `import`
  | setup       (span : ByteSpan) (text : String) (line : Nat) (disclosures : Array OptOutNote)
  | optOut      (span : ByteSpan) (text : String) (note : OptOutNote)    -- standalone `set_option arta.…`
  | commandCode (span : ByteSpan) (text : String) (line : Nat) (disclosures : Array OptOutNote)
  | standing    (span : ByteSpan) (text : String) (line : Nat) (disclosures : Array OptOutNote) (inline : Array Inline)
  | convention  (span : ByteSpan) (text : String) (line : Nat) (disclosures : Array OptOutNote) (inline : Array Inline)
  | discharge   (span : ByteSpan) (text : String) (line : Nat) (premise : PremiseKey)
                (provedByModule provedByFullName : String) (disclosures : Array OptOutNote) (inline : Array Inline)
  | result      (span : ByteSpan) (text : String) (metadata : ResultMeta)
                (disclosures : Array OptOutNote) (parts : Array ResultPart)
  | otherDecl   (span : ByteSpan) (text : String) (line : Nat) (keyword name : String)
                (anchor? : Option String) (disclosures : Array OptOutNote) (parts : Array OtherPart)
  deriving Repr, Inhabited

structure Document where
  schema        : String := schemaVersion
  module        : String
  namespace?    : Option String
  sourceLabel   : String
  sourceBytes   : Nat
  sourceSha256  : String
  elements      : Array Element
  deriving Repr, Inhabited

/-! ## Span accessors -/

def FormulaNode.span : FormulaNode → ByteSpan
  | .ident s .. | .proj s .. | .num s | .str s .. | .char s ..
  | .quotedName s .. | .symbol s .. | .comment s .. | .whitespace s
  | .rawSource s | .node s .. => s

/-- Whether the tree writes one sign, a leaf of its own, at `span`. -/
partial def FormulaNode.hasSymbolAt (span : ByteSpan) : FormulaNode → Bool
  | .symbol s .. => s == span
  | .node s _ _ _ children => s.start ≤ span.start && span.stop ≤ s.stop && children.any (hasSymbolAt span)
  | _ => false

def Inline.hasSymbolAt (span : ByteSpan) : Inline → Bool
  | .formula _ _ _ tree => tree.hasSymbolAt span
  | _ => false

def Inline.span : Inline → ByteSpan
  | .prose s | .formula s .. | .citation s .. | .commentTex s .. | .code s
  | .commandPrefix s | .commentDelim s | .comment s .. | .whitespace s => s

def ResultPart.span : ResultPart → ByteSpan
  | .commandPrefix s | .docComment s .. | .attributes s | .heading s .. | .headingCitation s ..
  | .statementClause s .. | .proofHeader s .. | .proofStep s ..
  | .refusedSentence s .. | .rawProof s | .proofSuffix s | .comment s .. | .whitespace s => s

def OtherPart.span : OtherPart → ByteSpan
  | .commandPrefix s | .docComment s .. | .attributes s | .body s
  | .comment s .. | .whitespace s => s

def Element.span : Element → ByteSpan
  | .whitespace s .. | .comment s .. | .moduleDoc s .. | .headerItem s ..
  | .setup s .. | .optOut s .. | .commandCode s .. | .standing s ..
  | .convention s .. | .discharge s .. | .result s .. | .otherDecl s .. => s

def Element.text : Element → String
  | .whitespace _ t | .comment _ t .. | .moduleDoc _ t .. | .headerItem _ t ..
  | .setup _ t .. | .optOut _ t .. | .commandCode _ t .. | .standing _ t ..
  | .convention _ t .. | .discharge _ t .. | .result _ t .. | .otherDecl _ t .. => t

/-! ## Closed-object JSON codec -/

private def optToJson {α : Type} [ToJson α] : Option α → Json
  | none => Json.null
  | some v => toJson v

private def requireClosedObj (ctx : String) (j : Json) (keys : Array String) : Except String Json := do
  let kvs ← j.getObj?
  let mut actualCount := 0
  for (k, _) in kvs do
    actualCount := actualCount + 1
    unless keys.contains k do
      throw s!"{ctx}: unexpected key '{k}'"
  for k in keys do
    match j.getObjVal? k with
    | .ok _ => pure ()
    | .error _ => throw s!"{ctx}: missing required key '{k}'"
  if actualCount != keys.size then
    throw s!"{ctx}: expected {keys.size} keys, got {actualCount}"
  return j

private def reqField {α : Type} [FromJson α] (ctx : String) (j : Json) (k : String) : Except String α := do
  let v ← j.getObjVal? k
  if v.isNull then
    throw s!"{ctx}.{k}: unexpected null"
  fromJson? v

private def optField {α : Type} [FromJson α] (ctx : String) (j : Json) (k : String) : Except String (Option α) := do
  let v ← j.getObjVal? k
  if v.isNull then
    return none
  match fromJson? v with
  | .ok a => return some a
  | .error e => throw s!"{ctx}.{k}: {e}"

private def reqArr {α : Type} [FromJson α] (ctx : String) (j : Json) (k : String) : Except String (Array α) := do
  let v ← j.getObjVal? k
  let arr ← match v.getArr? with
    | .ok a => pure a
    | .error e => throw s!"{ctx}.{k}: {e}"
  arr.mapM fun item => match fromJson? item with
    | .ok a => pure a
    | .error e => throw s!"{ctx}.{k}: {e}"

private def reqKind (ctx : String) (j : Json) : Except String String := do
  let v ← match j.getObjVal? "kind" with
    | .ok v => pure v
    | .error e => throw s!"{ctx}.kind: {e}"
  match v.getStr? with
  | .ok s => pure s
  | .error e => throw s!"{ctx}.kind: {e}"

instance : ToJson ByteSpan where
  toJson s := Json.mkObj [("start", toJson s.start), ("end", toJson s.stop)]

instance : FromJson ByteSpan where
  fromJson? j := do
    let j ← requireClosedObj "ByteSpan" j #["start", "end"]
    return { start := ← reqField "ByteSpan" j "start", stop := ← reqField "ByteSpan" j "end" }

instance : ToJson CommentKind where
  toJson
    | .line => toJson "line"
    | .block => toJson "block"

instance : FromJson CommentKind where
  fromJson? j := do
    match ← j.getStr? with
    | "line" => return .line
    | "block" => return .block
    | other => throw s!"invalid CommentKind '{other}'"

instance : ToJson OptOutKind where
  toJson
    | .setOption => toJson "setOption"
    | .waiver => toJson "waiver"

instance : FromJson OptOutKind where
  fromJson? j := do
    match ← j.getStr? with
    | "setOption" => return .setOption
    | "waiver" => return .waiver
    | other => throw s!"invalid OptOutKind '{other}'"

instance : ToJson OptOutNote where
  toJson n := Json.mkObj [
    ("span", toJson n.span),
    ("line", toJson n.line),
    ("optKind", toJson n.optKind),
    ("tag", toJson n.tag),
    ("name", toJson n.name),
    ("disclosure", toJson n.disclosure)
  ]

instance : FromJson OptOutNote where
  fromJson? j := do
    let j ← requireClosedObj "OptOutNote" j #["span", "line", "optKind", "tag", "name", "disclosure"]
    return {
      span := ← reqField "OptOutNote" j "span"
      line := ← reqField "OptOutNote" j "line"
      optKind := ← reqField "OptOutNote" j "optKind"
      tag := ← reqField "OptOutNote" j "tag"
      name := ← reqField "OptOutNote" j "name"
      disclosure := ← reqField "OptOutNote" j "disclosure"
    }

instance : ToJson FormulaRole where
  toJson
    | .term => toJson "term"
    | .binder => toJson "binder"
    | .type => toJson "type"
    | .chainLink => toJson "chainLink"
    | .pattern => toJson "pattern"
    | .notationSpan => toJson "notationSpan"

instance : FromJson FormulaRole where
  fromJson? j := do
    match ← j.getStr? with
    | "term" => return .term
    | "binder" => return .binder
    | "type" => return .type
    | "chainLink" => return .chainLink
    | "pattern" => return .pattern
    | "notationSpan" => return .notationSpan
    | other => throw s!"invalid FormulaRole '{other}'"

instance : ToJson SymbolRole where
  toJson
    | .infixOp => toJson "infixOp"
    | .infixRel => toJson "infixRel"
    | .prefixOp => toJson "prefixOp"
    | .postfixOp => toJson "postfixOp"
    | .binderOp => toJson "binderOp"
    | .openDelim => toJson "openDelim"
    | .closeDelim => toJson "closeDelim"
    | .separator => toJson "separator"
    | .keyword => toJson "keyword"
    | .other => toJson "other"

instance : FromJson SymbolRole where
  fromJson? j := do
    match ← j.getStr? with
    | "infixOp" => return .infixOp
    | "infixRel" => return .infixRel
    | "prefixOp" => return .prefixOp
    | "postfixOp" => return .postfixOp
    | "binderOp" => return .binderOp
    | "openDelim" => return .openDelim
    | "closeDelim" => return .closeDelim
    | "separator" => return .separator
    | "keyword" => return .keyword
    | "other" => return .other
    | other => throw s!"invalid SymbolRole '{other}'"

instance : ToJson FormulaNodeKind where
  toJson
    | .app => toJson "app"
    | .pow => toJson "pow"
    | .div => toJson "div"
    | .image => toJson "image"
    | .postfixScript => toJson "postfixScript"
    | .restriction => toJson "restriction"
    | .ringArrow => toJson "ringArrow"
    | .propArrow => toJson "propArrow"
    | .paren => toJson "paren"
    | .delim => toJson "delim"
    | .setBuilder => toJson "setBuilder"
    | .matchExpr => toJson "matchExpr"
    | .letExpr => toJson "letExpr"
    | .quant => toJson "quant"
    | .infix => toJson "infix"
    | .prefix => toJson "prefix"
    | .ascribe => toJson "ascribe"
    | .coe => toJson "coe"
    | .tacticBlock => toJson "tacticBlock"
    | .bigOperator => toJson "bigOperator"
    | .group => toJson "group"

instance : FromJson FormulaNodeKind where
  fromJson? j := do
    match ← j.getStr? with
    | "app" => return .app
    | "pow" => return .pow
    | "div" => return .div
    | "image" => return .image
    | "postfixScript" => return .postfixScript
    | "restriction" => return .restriction
    | "ringArrow" => return .ringArrow
    | "propArrow" => return .propArrow
    | "paren" => return .paren
    | "delim" => return .delim
    | "setBuilder" => return .setBuilder
    | "matchExpr" => return .matchExpr
    | "letExpr" => return .letExpr
    | "quant" => return .quant
    | "infix" => return .infix
    | "prefix" => return .prefix
    | "ascribe" => return .ascribe
    | "coe" => return .coe
    | "tacticBlock" => return .tacticBlock
    | "bigOperator" => return .bigOperator
    | "group" => return .group
    | other => throw s!"invalid FormulaNodeKind '{other}'"

partial def FormulaNode.toJsonAux : FormulaNode → Json
  | .ident span name quoted inTactic =>
    Json.mkObj [
      ("kind", toJson "ident"),
      ("span", toJson span),
      ("name", toJson name),
      ("quoted", toJson quoted),
      ("inTactic", toJson inTactic)
    ]
  | .proj span field numeric =>
    Json.mkObj [
      ("kind", toJson "proj"),
      ("span", toJson span),
      ("field", toJson field),
      ("numeric", toJson numeric)
    ]
  | .num span =>
    Json.mkObj [("kind", toJson "num"), ("span", toJson span)]
  | .str span value =>
    Json.mkObj [("kind", toJson "str"), ("span", toJson span), ("value", toJson value)]
  | .char span value =>
    Json.mkObj [("kind", toJson "char"), ("span", toJson span), ("value", toJson value)]
  | .quotedName span name =>
    Json.mkObj [("kind", toJson "quotedName"), ("span", toJson span), ("name", toJson name)]
  | .symbol span role prec? =>
    Json.mkObj [
      ("kind", toJson "symbol"),
      ("span", toJson span),
      ("role", toJson role),
      ("prec", optToJson prec?)
    ]
  | .comment span commentKind =>
    Json.mkObj [
      ("kind", toJson "comment"),
      ("span", toJson span),
      ("commentKind", toJson commentKind)
    ]
  | .whitespace span =>
    Json.mkObj [("kind", toJson "whitespace"), ("span", toJson span)]
  | .rawSource span =>
    Json.mkObj [("kind", toJson "rawSource"), ("span", toJson span)]
  | .node span kind op? prec? children =>
    Json.mkObj [
      ("kind", toJson "node"),
      ("nodeKind", toJson kind),
      ("op", optToJson op?),
      ("prec", optToJson prec?),
      ("span", toJson span),
      ("children", Json.arr (children.map FormulaNode.toJsonAux))
    ]

instance : ToJson FormulaNode where
  toJson := FormulaNode.toJsonAux

partial def FormulaNode.fromJsonAux (j : Json) : Except String FormulaNode := do
  match ← reqKind "FormulaNode" j with
  | "ident" =>
    let j ← requireClosedObj "FormulaNode.ident" j #["kind", "span", "name", "quoted", "inTactic"]
    return .ident (← reqField "FormulaNode.ident" j "span")
      (← reqField "FormulaNode.ident" j "name")
      (← reqField "FormulaNode.ident" j "quoted")
      (← reqField "FormulaNode.ident" j "inTactic")
  | "proj" =>
    let j ← requireClosedObj "FormulaNode.proj" j #["kind", "span", "field", "numeric"]
    return .proj (← reqField "FormulaNode.proj" j "span")
      (← reqField "FormulaNode.proj" j "field")
      (← reqField "FormulaNode.proj" j "numeric")
  | "num" =>
    let j ← requireClosedObj "FormulaNode.num" j #["kind", "span"]
    return .num (← reqField "FormulaNode.num" j "span")
  | "str" =>
    let j ← requireClosedObj "FormulaNode.str" j #["kind", "span", "value"]
    return .str (← reqField "FormulaNode.str" j "span") (← reqField "FormulaNode.str" j "value")
  | "char" =>
    let j ← requireClosedObj "FormulaNode.char" j #["kind", "span", "value"]
    return .char (← reqField "FormulaNode.char" j "span") (← reqField "FormulaNode.char" j "value")
  | "quotedName" =>
    let j ← requireClosedObj "FormulaNode.quotedName" j #["kind", "span", "name"]
    return .quotedName (← reqField "FormulaNode.quotedName" j "span") (← reqField "FormulaNode.quotedName" j "name")
  | "symbol" =>
    let j ← requireClosedObj "FormulaNode.symbol" j #["kind", "span", "role", "prec"]
    return .symbol (← reqField "FormulaNode.symbol" j "span")
      (← reqField "FormulaNode.symbol" j "role")
      (← optField "FormulaNode.symbol" j "prec")
  | "comment" =>
    let j ← requireClosedObj "FormulaNode.comment" j #["kind", "span", "commentKind"]
    return .comment (← reqField "FormulaNode.comment" j "span")
      (← reqField "FormulaNode.comment" j "commentKind")
  | "whitespace" =>
    let j ← requireClosedObj "FormulaNode.whitespace" j #["kind", "span"]
    return .whitespace (← reqField "FormulaNode.whitespace" j "span")
  | "rawSource" =>
    let j ← requireClosedObj "FormulaNode.rawSource" j #["kind", "span"]
    return .rawSource (← reqField "FormulaNode.rawSource" j "span")
  | "node" =>
    let j ← requireClosedObj "FormulaNode.node" j #["kind", "nodeKind", "op", "prec", "span", "children"]
    let childrenVal ← j.getObjVal? "children"
    let childrenArr ← childrenVal.getArr?
    let children ← childrenArr.mapM FormulaNode.fromJsonAux
    return .node (← reqField "FormulaNode.node" j "span")
      (← reqField "FormulaNode.node" j "nodeKind")
      (← optField "FormulaNode.node" j "op")
      (← optField "FormulaNode.node" j "prec")
      children
  | other => throw s!"invalid FormulaNode.kind '{other}'"

instance : FromJson FormulaNode where
  fromJson? := FormulaNode.fromJsonAux

instance : ToJson PremiseKey where
  toJson p := Json.mkObj [("source", toJson p.source), ("item", toJson p.item)]

instance : FromJson PremiseKey where
  fromJson? j := do
    let j ← requireClosedObj "PremiseKey" j #["source", "item"]
    return { source := ← reqField "PremiseKey" j "source", item := ← reqField "PremiseKey" j "item" }

instance : ToJson TargetKind where
  toJson
    | .decl => toJson "decl"
    | .localDisplay => toJson "localDisplay"
    | .localHyp => toJson "localHyp"

instance : FromJson TargetKind where
  fromJson? j := do
    match ← j.getStr? with
    | "decl" => return .decl
    | "localDisplay" => return .localDisplay
    | "localHyp" => return .localHyp
    | other => throw s!"invalid TargetKind '{other}'"

instance : ToJson ResolvedTarget where
  toJson t := Json.mkObj [
    ("kind", toJson t.kind),
    ("name", toJson t.name),
    ("module", optToJson t.module?)
  ]

instance : FromJson ResolvedTarget where
  fromJson? j := do
    let j ← requireClosedObj "ResolvedTarget" j #["kind", "name", "module"]
    let t : ResolvedTarget := {
      kind := ← reqField "ResolvedTarget" j "kind"
      name := ← reqField "ResolvedTarget" j "name"
      module? := ← optField "ResolvedTarget" j "module"
    }
    unless t.isValid do
      throw s!"invalid ResolvedTarget: kind={repr t.kind} name={repr t.name} module={repr t.module?}"
    return t

partial def Inline.toJsonAux : Inline → Json
  | .prose span => Json.mkObj [("kind", toJson "prose"), ("span", toJson span)]
  | .formula span role display? tree =>
    Json.mkObj [
      ("kind", toJson "formula"),
      ("span", toJson span),
      ("role", toJson role),
      ("display", optToJson display?),
      ("tree", toJson tree)
    ]
  | .citation span targets =>
    Json.mkObj [
      ("kind", toJson "citation"),
      ("span", toJson span),
      ("targets", toJson targets)
    ]
  | .commentTex span tex =>
    Json.mkObj [("kind", toJson "commentTex"), ("span", toJson span), ("tex", toJson tex)]
  | .code span => Json.mkObj [("kind", toJson "code"), ("span", toJson span)]
  | .commandPrefix span => Json.mkObj [("kind", toJson "commandPrefix"), ("span", toJson span)]
  | .commentDelim span => Json.mkObj [("kind", toJson "commentDelim"), ("span", toJson span)]
  | .comment span commentKind inline =>
    Json.mkObj [
      ("kind", toJson "comment"),
      ("span", toJson span),
      ("commentKind", toJson commentKind),
      ("inline", Json.arr (inline.map Inline.toJsonAux))
    ]
  | .whitespace span => Json.mkObj [("kind", toJson "whitespace"), ("span", toJson span)]

instance : ToJson Inline where
  toJson := Inline.toJsonAux

partial def Inline.fromJsonAux (j : Json) : Except String Inline := do
  match ← reqKind "Inline" j with
  | "prose" =>
    let j ← requireClosedObj "Inline.prose" j #["kind", "span"]
    return .prose (← reqField "Inline.prose" j "span")
  | "formula" =>
    let j ← requireClosedObj "Inline.formula" j #["kind", "span", "role", "display", "tree"]
    return .formula (← reqField "Inline.formula" j "span")
      (← reqField "Inline.formula" j "role")
      (← optField "Inline.formula" j "display")
      (← reqField "Inline.formula" j "tree")
  | "citation" =>
    let j ← requireClosedObj "Inline.citation" j #["kind", "span", "targets"]
    return .citation (← reqField "Inline.citation" j "span")
      (← reqArr "Inline.citation" j "targets")
  | "commentTex" =>
    let j ← requireClosedObj "Inline.commentTex" j #["kind", "span", "tex"]
    return .commentTex (← reqField "Inline.commentTex" j "span")
      (← reqField "Inline.commentTex" j "tex")
  | "code" =>
    let j ← requireClosedObj "Inline.code" j #["kind", "span"]
    return .code (← reqField "Inline.code" j "span")
  | "commandPrefix" =>
    let j ← requireClosedObj "Inline.commandPrefix" j #["kind", "span"]
    return .commandPrefix (← reqField "Inline.commandPrefix" j "span")
  | "commentDelim" =>
    let j ← requireClosedObj "Inline.commentDelim" j #["kind", "span"]
    return .commentDelim (← reqField "Inline.commentDelim" j "span")
  | "comment" =>
    let j ← requireClosedObj "Inline.comment" j #["kind", "span", "commentKind", "inline"]
    let inlVal ← j.getObjVal? "inline"
    let inlArr ← inlVal.getArr?
    let inl ← inlArr.mapM Inline.fromJsonAux
    return .comment (← reqField "Inline.comment" j "span")
      (← reqField "Inline.comment" j "commentKind")
      inl
  | "whitespace" =>
    let j ← requireClosedObj "Inline.whitespace" j #["kind", "span"]
    return .whitespace (← reqField "Inline.whitespace" j "span")
  | other => throw s!"invalid Inline.kind '{other}'"

instance : FromJson Inline where
  fromJson? := Inline.fromJsonAux

instance : ToJson Justification where
  toJson j := Json.mkObj [
    ("span", toJson j.span),
    ("indent", toJson j.indent),
    ("isTactic", toJson j.isTactic)
  ]

instance : FromJson Justification where
  fromJson? j := do
    let j ← requireClosedObj "Justification" j #["span", "indent", "isTactic"]
    return {
      span := ← reqField "Justification" j "span"
      indent := ← reqField "Justification" j "indent"
      isTactic := ← reqField "Justification" j "isTactic"
    }

instance : ToJson ResultKind where
  toJson
    | .theorem => toJson "theorem"
    | .lemma => toJson "lemma"
    | .proposition => toJson "proposition"
    | .corollary => toJson "corollary"
    | .example => toJson "example"
    | .exercise => toJson "exercise"
    | .conjecture => toJson "conjecture"
    | .definition => toJson "definition"

instance : FromJson ResultKind where
  fromJson? j := do
    match ← j.getStr? with
    | "theorem" => return .theorem
    | "lemma" => return .lemma
    | "proposition" => return .proposition
    | "corollary" => return .corollary
    | "example" => return .example
    | "exercise" => return .exercise
    | "conjecture" => return .conjecture
    | "definition" => return .definition
    | other => throw s!"invalid ResultKind '{other}'"

instance : ToJson ClauseKind where
  toJson
    | .preamble => toJson "preamble"
    | .noted => toJson "noted"
    | .conclusion => toJson "conclusion"
    | .structureHead => toJson "structureHead"
    | .structureField => toJson "structureField"
    | .structureAxiom => toJson "structureAxiom"
    | .definitionBody => toJson "definitionBody"

instance : FromJson ClauseKind where
  fromJson? j := do
    match ← j.getStr? with
    | "preamble" => return .preamble
    | "noted" => return .noted
    | "conclusion" => return .conclusion
    | "structureHead" => return .structureHead
    | "structureField" => return .structureField
    | "structureAxiom" => return .structureAxiom
    | "definitionBody" => return .definitionBody
    | other => throw s!"invalid ClauseKind '{other}'"

instance : ToJson ProofHeaderKind where
  toJson
    | .proof => toJson "proof"
    | .proofOf => toJson "proofOf"
    | .caseHeading => toJson "caseHeading"

instance : FromJson ProofHeaderKind where
  fromJson? j := do
    match ← j.getStr? with
    | "proof" => return .proof
    | "proofOf" => return .proofOf
    | "caseHeading" => return .caseHeading
    | other => throw s!"invalid ProofHeaderKind '{other}'"

partial def ResultPart.toJsonAux : ResultPart → Json
  | .commandPrefix span => Json.mkObj [("kind", toJson "commandPrefix"), ("span", toJson span)]
  | .docComment span inline =>
    Json.mkObj [("kind", toJson "docComment"), ("span", toJson span), ("inline", toJson inline)]
  | .attributes span => Json.mkObj [("kind", toJson "attributes"), ("span", toJson span)]
  | .heading span lead inline =>
    Json.mkObj [
      ("kind", toJson "heading"),
      ("span", toJson span),
      ("lead", toJson lead),
      ("inline", toJson inline)
    ]
  | .headingCitation span inline =>
    Json.mkObj [("kind", toJson "headingCitation"), ("span", toJson span), ("inline", toJson inline)]
  | .statementClause span clauseKind indent label? isListItem inline justification? =>
    Json.mkObj [
      ("kind", toJson "statementClause"),
      ("span", toJson span),
      ("clauseKind", toJson clauseKind),
      ("indent", toJson indent),
      ("label", optToJson label?),
      ("isListItem", toJson isListItem),
      ("inline", toJson inline),
      ("justification", optToJson justification?)
    ]
  | .proofHeader span headerKind indent inline =>
    Json.mkObj [
      ("kind", toJson "proofHeader"),
      ("span", toJson span),
      ("headerKind", toJson headerKind),
      ("indent", toJson indent),
      ("inline", toJson inline)
    ]
  | .proofStep span indent aligned relation? inline justification? children =>
    Json.mkObj [
      ("kind", toJson "proofStep"),
      ("span", toJson span),
      ("indent", toJson indent),
      ("aligned", toJson aligned),
      ("relation", optToJson relation?),
      ("inline", toJson inline),
      ("justification", optToJson justification?),
      ("children", Json.arr (children.map ResultPart.toJsonAux))
    ]
  | .refusedSentence span indent form reason message =>
    Json.mkObj [
      ("kind", toJson "refusedSentence"),
      ("span", toJson span),
      ("indent", toJson indent),
      ("form", toJson form),
      ("reason", toJson reason),
      ("message", toJson message)
    ]
  | .rawProof span => Json.mkObj [("kind", toJson "rawProof"), ("span", toJson span)]
  | .proofSuffix span => Json.mkObj [("kind", toJson "proofSuffix"), ("span", toJson span)]
  | .comment span commentKind inline =>
    Json.mkObj [
      ("kind", toJson "comment"),
      ("span", toJson span),
      ("commentKind", toJson commentKind),
      ("inline", toJson inline)
    ]
  | .whitespace span => Json.mkObj [("kind", toJson "whitespace"), ("span", toJson span)]

instance : ToJson ResultPart where
  toJson := ResultPart.toJsonAux

partial def ResultPart.fromJsonAux (j : Json) : Except String ResultPart := do
  match ← reqKind "ResultPart" j with
  | "commandPrefix" =>
    let j ← requireClosedObj "ResultPart.commandPrefix" j #["kind", "span"]
    return .commandPrefix (← reqField "ResultPart.commandPrefix" j "span")
  | "docComment" =>
    let j ← requireClosedObj "ResultPart.docComment" j #["kind", "span", "inline"]
    return .docComment (← reqField "ResultPart.docComment" j "span")
      (← reqArr "ResultPart.docComment" j "inline")
  | "attributes" =>
    let j ← requireClosedObj "ResultPart.attributes" j #["kind", "span"]
    return .attributes (← reqField "ResultPart.attributes" j "span")
  | "heading" =>
    let j ← requireClosedObj "ResultPart.heading" j #["kind", "span", "lead", "inline"]
    return .heading (← reqField "ResultPart.heading" j "span")
      (← reqField "ResultPart.heading" j "lead")
      (← reqArr "ResultPart.heading" j "inline")
  | "headingCitation" =>
    let j ← requireClosedObj "ResultPart.headingCitation" j #["kind", "span", "inline"]
    return .headingCitation (← reqField "ResultPart.headingCitation" j "span")
      (← reqArr "ResultPart.headingCitation" j "inline")
  | "statementClause" =>
    let j ← requireClosedObj "ResultPart.statementClause" j
      #["kind", "span", "clauseKind", "indent", "label", "isListItem", "inline", "justification"]
    return .statementClause
      (← reqField "ResultPart.statementClause" j "span")
      (← reqField "ResultPart.statementClause" j "clauseKind")
      (← reqField "ResultPart.statementClause" j "indent")
      (← optField "ResultPart.statementClause" j "label")
      (← reqField "ResultPart.statementClause" j "isListItem")
      (← reqArr "ResultPart.statementClause" j "inline")
      (← optField "ResultPart.statementClause" j "justification")
  | "proofHeader" =>
    let j ← requireClosedObj "ResultPart.proofHeader" j #["kind", "span", "headerKind", "indent", "inline"]
    return .proofHeader (← reqField "ResultPart.proofHeader" j "span")
      (← reqField "ResultPart.proofHeader" j "headerKind")
      (← reqField "ResultPart.proofHeader" j "indent")
      (← reqArr "ResultPart.proofHeader" j "inline")
  | "proofStep" =>
    let j ← requireClosedObj "ResultPart.proofStep" j
      #["kind", "span", "indent", "aligned", "relation", "inline", "justification", "children"]
    let childrenVal ← j.getObjVal? "children"
    let childrenArr ← childrenVal.getArr?
    let children ← childrenArr.mapM ResultPart.fromJsonAux
    return .proofStep (← reqField "ResultPart.proofStep" j "span")
      (← reqField "ResultPart.proofStep" j "indent")
      (← reqField "ResultPart.proofStep" j "aligned")
      (← optField "ResultPart.proofStep" j "relation")
      (← reqArr "ResultPart.proofStep" j "inline")
      (← optField "ResultPart.proofStep" j "justification")
      children
  | "refusedSentence" =>
    let j ← requireClosedObj "ResultPart.refusedSentence" j
      #["kind", "span", "indent", "form", "reason", "message"]
    return .refusedSentence (← reqField "ResultPart.refusedSentence" j "span")
      (← reqField "ResultPart.refusedSentence" j "indent")
      (← reqField "ResultPart.refusedSentence" j "form")
      (← reqField "ResultPart.refusedSentence" j "reason")
      (← reqField "ResultPart.refusedSentence" j "message")
  | "rawProof" =>
    let j ← requireClosedObj "ResultPart.rawProof" j #["kind", "span"]
    return .rawProof (← reqField "ResultPart.rawProof" j "span")
  | "proofSuffix" =>
    let j ← requireClosedObj "ResultPart.proofSuffix" j #["kind", "span"]
    return .proofSuffix (← reqField "ResultPart.proofSuffix" j "span")
  | "comment" =>
    let j ← requireClosedObj "ResultPart.comment" j #["kind", "span", "commentKind", "inline"]
    return .comment (← reqField "ResultPart.comment" j "span")
      (← reqField "ResultPart.comment" j "commentKind")
      (← reqArr "ResultPart.comment" j "inline")
  | "whitespace" =>
    let j ← requireClosedObj "ResultPart.whitespace" j #["kind", "span"]
    return .whitespace (← reqField "ResultPart.whitespace" j "span")
  | other => throw s!"invalid ResultPart.kind '{other}'"

instance : FromJson ResultPart where
  fromJson? := ResultPart.fromJsonAux

instance : ToJson ResultMeta where
  toJson m := Json.mkObj [
    ("declKind", toJson m.declKind),
    ("fullName", toJson m.fullName),
    ("shortName", toJson m.shortName),
    ("module", toJson m.module),
    ("ref", optToJson m.ref?),
    ("title", optToJson m.title?),
    ("conventions", toJson m.conventions),
    ("selectors", toJson m.selectors),
    ("citedPremise", optToJson m.citedPremise?),
    ("anchor", toJson m.anchor),
    ("line", toJson m.line)
  ]

instance : FromJson ResultMeta where
  fromJson? j := do
    let j ← requireClosedObj "ResultMeta" j
      #["declKind", "fullName", "shortName", "module", "ref", "title",
        "conventions", "selectors", "citedPremise", "anchor", "line"]
    return {
      declKind := ← reqField "ResultMeta" j "declKind"
      fullName := ← reqField "ResultMeta" j "fullName"
      shortName := ← reqField "ResultMeta" j "shortName"
      module := ← reqField "ResultMeta" j "module"
      ref? := ← optField "ResultMeta" j "ref"
      title? := ← optField "ResultMeta" j "title"
      conventions := ← reqArr "ResultMeta" j "conventions"
      selectors := ← reqArr "ResultMeta" j "selectors"
      citedPremise? := ← optField "ResultMeta" j "citedPremise"
      anchor := ← reqField "ResultMeta" j "anchor"
      line := ← reqField "ResultMeta" j "line"
    }

instance : ToJson OtherPart where
  toJson
    | .commandPrefix span => Json.mkObj [("kind", toJson "commandPrefix"), ("span", toJson span)]
    | .docComment span inline =>
      Json.mkObj [("kind", toJson "docComment"), ("span", toJson span), ("inline", toJson inline)]
    | .attributes span => Json.mkObj [("kind", toJson "attributes"), ("span", toJson span)]
    | .body span => Json.mkObj [("kind", toJson "body"), ("span", toJson span)]
    | .comment span commentKind inline =>
      Json.mkObj [
        ("kind", toJson "comment"),
        ("span", toJson span),
        ("commentKind", toJson commentKind),
        ("inline", toJson inline)
      ]
    | .whitespace span => Json.mkObj [("kind", toJson "whitespace"), ("span", toJson span)]

instance : FromJson OtherPart where
  fromJson? j := do
    match ← reqKind "OtherPart" j with
    | "commandPrefix" =>
      let j ← requireClosedObj "OtherPart.commandPrefix" j #["kind", "span"]
      return .commandPrefix (← reqField "OtherPart.commandPrefix" j "span")
    | "docComment" =>
      let j ← requireClosedObj "OtherPart.docComment" j #["kind", "span", "inline"]
      return .docComment (← reqField "OtherPart.docComment" j "span")
        (← reqArr "OtherPart.docComment" j "inline")
    | "attributes" =>
      let j ← requireClosedObj "OtherPart.attributes" j #["kind", "span"]
      return .attributes (← reqField "OtherPart.attributes" j "span")
    | "body" =>
      let j ← requireClosedObj "OtherPart.body" j #["kind", "span"]
      return .body (← reqField "OtherPart.body" j "span")
    | "comment" =>
      let j ← requireClosedObj "OtherPart.comment" j #["kind", "span", "commentKind", "inline"]
      return .comment (← reqField "OtherPart.comment" j "span")
        (← reqField "OtherPart.comment" j "commentKind")
        (← reqArr "OtherPart.comment" j "inline")
    | "whitespace" =>
      let j ← requireClosedObj "OtherPart.whitespace" j #["kind", "span"]
      return .whitespace (← reqField "OtherPart.whitespace" j "span")
    | other => throw s!"invalid OtherPart.kind '{other}'"

instance : ToJson Element where
  toJson
    | .whitespace span text =>
      Json.mkObj [("kind", toJson "whitespace"), ("span", toJson span), ("text", toJson text)]
    | .comment span text commentKind isLicenseHeader inline =>
      Json.mkObj [
        ("kind", toJson "comment"),
        ("span", toJson span),
        ("text", toJson text),
        ("commentKind", toJson commentKind),
        ("isLicenseHeader", toJson isLicenseHeader),
        ("inline", toJson inline)
      ]
    | .moduleDoc span text inline =>
      Json.mkObj [
        ("kind", toJson "moduleDoc"),
        ("span", toJson span),
        ("text", toJson text),
        ("inline", toJson inline)
      ]
    | .headerItem span text line =>
      Json.mkObj [
        ("kind", toJson "headerItem"),
        ("span", toJson span),
        ("text", toJson text),
        ("line", toJson line)
      ]
    | .setup span text line disclosures =>
      Json.mkObj [
        ("kind", toJson "setup"),
        ("span", toJson span),
        ("text", toJson text),
        ("line", toJson line),
        ("disclosures", toJson disclosures)
      ]
    | .optOut span text note =>
      Json.mkObj [
        ("kind", toJson "optOut"),
        ("span", toJson span),
        ("text", toJson text),
        ("note", toJson note)
      ]
    | .commandCode span text line disclosures =>
      Json.mkObj [
        ("kind", toJson "commandCode"),
        ("span", toJson span),
        ("text", toJson text),
        ("line", toJson line),
        ("disclosures", toJson disclosures)
      ]
    | .standing span text line disclosures inline =>
      Json.mkObj [
        ("kind", toJson "standing"),
        ("span", toJson span),
        ("text", toJson text),
        ("line", toJson line),
        ("disclosures", toJson disclosures),
        ("inline", toJson inline)
      ]
    | .convention span text line disclosures inline =>
      Json.mkObj [
        ("kind", toJson "convention"),
        ("span", toJson span),
        ("text", toJson text),
        ("line", toJson line),
        ("disclosures", toJson disclosures),
        ("inline", toJson inline)
      ]
    | .discharge span text line premise provedByModule provedByFullName disclosures inline =>
      Json.mkObj [
        ("kind", toJson "discharge"),
        ("span", toJson span),
        ("text", toJson text),
        ("line", toJson line),
        ("premise", toJson premise),
        ("provedByModule", toJson provedByModule),
        ("provedByFullName", toJson provedByFullName),
        ("disclosures", toJson disclosures),
        ("inline", toJson inline)
      ]
    | .result span text metadata disclosures parts =>
      Json.mkObj [
        ("kind", toJson "result"),
        ("span", toJson span),
        ("text", toJson text),
        ("metadata", toJson metadata),
        ("disclosures", toJson disclosures),
        ("parts", toJson parts)
      ]
    | .otherDecl span text line keyword name anchor? disclosures parts =>
      Json.mkObj [
        ("kind", toJson "otherDecl"),
        ("span", toJson span),
        ("text", toJson text),
        ("line", toJson line),
        ("keyword", toJson keyword),
        ("name", toJson name),
        ("anchor", optToJson anchor?),
        ("disclosures", toJson disclosures),
        ("parts", toJson parts)
      ]

instance : FromJson Element where
  fromJson? j := do
    match ← reqKind "Element" j with
    | "whitespace" =>
      let j ← requireClosedObj "Element.whitespace" j #["kind", "span", "text"]
      return .whitespace (← reqField "Element.whitespace" j "span")
        (← reqField "Element.whitespace" j "text")
    | "comment" =>
      let j ← requireClosedObj "Element.comment" j
        #["kind", "span", "text", "commentKind", "isLicenseHeader", "inline"]
      return .comment (← reqField "Element.comment" j "span")
        (← reqField "Element.comment" j "text")
        (← reqField "Element.comment" j "commentKind")
        (← reqField "Element.comment" j "isLicenseHeader")
        (← reqArr "Element.comment" j "inline")
    | "moduleDoc" =>
      let j ← requireClosedObj "Element.moduleDoc" j #["kind", "span", "text", "inline"]
      return .moduleDoc (← reqField "Element.moduleDoc" j "span")
        (← reqField "Element.moduleDoc" j "text")
        (← reqArr "Element.moduleDoc" j "inline")
    | "headerItem" =>
      let j ← requireClosedObj "Element.headerItem" j #["kind", "span", "text", "line"]
      return .headerItem (← reqField "Element.headerItem" j "span")
        (← reqField "Element.headerItem" j "text")
        (← reqField "Element.headerItem" j "line")
    | "setup" =>
      let j ← requireClosedObj "Element.setup" j #["kind", "span", "text", "line", "disclosures"]
      return .setup (← reqField "Element.setup" j "span")
        (← reqField "Element.setup" j "text")
        (← reqField "Element.setup" j "line")
        (← reqArr "Element.setup" j "disclosures")
    | "optOut" =>
      let j ← requireClosedObj "Element.optOut" j #["kind", "span", "text", "note"]
      return .optOut (← reqField "Element.optOut" j "span")
        (← reqField "Element.optOut" j "text")
        (← reqField "Element.optOut" j "note")
    | "commandCode" =>
      let j ← requireClosedObj "Element.commandCode" j #["kind", "span", "text", "line", "disclosures"]
      return .commandCode (← reqField "Element.commandCode" j "span")
        (← reqField "Element.commandCode" j "text")
        (← reqField "Element.commandCode" j "line")
        (← reqArr "Element.commandCode" j "disclosures")
    | "standing" =>
      let j ← requireClosedObj "Element.standing" j
        #["kind", "span", "text", "line", "disclosures", "inline"]
      return .standing (← reqField "Element.standing" j "span")
        (← reqField "Element.standing" j "text")
        (← reqField "Element.standing" j "line")
        (← reqArr "Element.standing" j "disclosures")
        (← reqArr "Element.standing" j "inline")
    | "convention" =>
      let j ← requireClosedObj "Element.convention" j
        #["kind", "span", "text", "line", "disclosures", "inline"]
      return .convention (← reqField "Element.convention" j "span")
        (← reqField "Element.convention" j "text")
        (← reqField "Element.convention" j "line")
        (← reqArr "Element.convention" j "disclosures")
        (← reqArr "Element.convention" j "inline")
    | "discharge" =>
      let j ← requireClosedObj "Element.discharge" j
        #["kind", "span", "text", "line", "premise", "provedByModule", "provedByFullName", "disclosures", "inline"]
      return .discharge (← reqField "Element.discharge" j "span")
        (← reqField "Element.discharge" j "text")
        (← reqField "Element.discharge" j "line")
        (← reqField "Element.discharge" j "premise")
        (← reqField "Element.discharge" j "provedByModule")
        (← reqField "Element.discharge" j "provedByFullName")
        (← reqArr "Element.discharge" j "disclosures")
        (← reqArr "Element.discharge" j "inline")
    | "result" =>
      let j ← requireClosedObj "Element.result" j
        #["kind", "span", "text", "metadata", "disclosures", "parts"]
      return .result (← reqField "Element.result" j "span")
        (← reqField "Element.result" j "text")
        (← reqField "Element.result" j "metadata")
        (← reqArr "Element.result" j "disclosures")
        (← reqArr "Element.result" j "parts")
    | "otherDecl" =>
      let j ← requireClosedObj "Element.otherDecl" j
        #["kind", "span", "text", "line", "keyword", "name", "anchor", "disclosures", "parts"]
      return .otherDecl (← reqField "Element.otherDecl" j "span")
        (← reqField "Element.otherDecl" j "text")
        (← reqField "Element.otherDecl" j "line")
        (← reqField "Element.otherDecl" j "keyword")
        (← reqField "Element.otherDecl" j "name")
        (← optField "Element.otherDecl" j "anchor")
        (← reqArr "Element.otherDecl" j "disclosures")
        (← reqArr "Element.otherDecl" j "parts")
    | other => throw s!"invalid Element.kind '{other}'"

instance : ToJson Document where
  toJson d := Json.mkObj [
    ("schema", toJson d.schema),
    ("module", toJson d.module),
    ("namespace", optToJson d.namespace?),
    ("sourceLabel", toJson d.sourceLabel),
    ("sourceBytes", toJson d.sourceBytes),
    ("sourceSha256", toJson d.sourceSha256),
    ("elements", toJson d.elements)
  ]

instance : FromJson Document where
  fromJson? j := do
    let j ← requireClosedObj "Document" j
      #["schema", "module", "namespace", "sourceLabel", "sourceBytes", "sourceSha256", "elements"]
    return {
      schema := ← reqField "Document" j "schema"
      module := ← reqField "Document" j "module"
      namespace? := ← optField "Document" j "namespace"
      sourceLabel := ← reqField "Document" j "sourceLabel"
      sourceBytes := ← reqField "Document" j "sourceBytes"
      sourceSha256 := ← reqField "Document" j "sourceSha256"
      elements := ← reqArr "Document" j "elements"
    }

def isAsciiWs (b : UInt8) : Bool :=
  b == ' '.toUInt8 || b == '\t'.toUInt8 || b == '\r'.toUInt8 || b == '\n'.toUInt8

def isAllAsciiWs (raw : ByteArray) (lo hi : Nat) : Bool := Id.run do
  for i in [lo:hi] do
    if i < raw.size && !isAsciiWs raw[i]! then return false
  return true

/-! ## Cursor-based partition verification ($O(N + |T|)$ time, $O(\text{depth})$ space) -/

private def isUtf8Boundary (raw : ByteArray) (i : Nat) : Bool :=
  if h : i < raw.size then
    let b := raw[i]
    b < 0x80 || b ≥ 0xC0
  else i == raw.size

private def lineAt (raw : ByteArray) (offset : Nat) : Nat := Id.run do
  let limit := min offset raw.size
  let mut line := 1
  for i in [:limit] do
    if raw[i]! == 0x0A then line := line + 1
  return line

private def failAt {α : Type} (raw : ByteArray) (offset : Nat) (msg : String) : Except String α :=
  .error s!"line {lineAt raw offset} (byte {offset}): {msg}"

private def checkSpan (raw : ByteArray) (ctx : String) (s : ByteSpan) (lo hi : Nat) : Except String Unit := do
  unless lo ≤ s.start && s.start < s.stop && s.stop ≤ hi && hi ≤ raw.size do
    failAt raw s.start s!"{ctx}: span [{s.start}, {s.stop}) out of bounds [{lo}, {hi})"
  unless isUtf8Boundary raw s.start do
    failAt raw s.start s!"{ctx}: span start {s.start} is not a UTF-8 character boundary"
  unless isUtf8Boundary raw s.stop do
    failAt raw s.stop s!"{ctx}: span end {s.stop} is not a UTF-8 character boundary"

/-- A page shows nothing of a whitespace unit, so it covers nothing that was written. -/
private def checkBlank (raw : ByteArray) (ctx : String) (s : ByteSpan) : Except String Unit := do
  unless isAllAsciiWs raw s.start s.stop do
    failAt raw s.start s!"{ctx}: whitespace [{s.start}, {s.stop}) covers written text"

private def checkDisclosures (raw : ByteArray) (elemSpan : ByteSpan) (notes : Array OptOutNote) :
    Except String Unit := do
  for note in notes do
    checkSpan raw "OptOutNote" note.span elemSpan.start elemSpan.stop
    if note.tag.isEmpty || note.name.isEmpty || note.disclosure.isEmpty then
      failAt raw note.span.start "OptOutNote has empty tag, name, or disclosure"

/-- A big operator writes the sign that it names, at that sign's level, a range, one comma and one body, with
blanks and comments only between them. -/
private def verifyBigOperator (raw : ByteArray) (span : ByteSpan) (op? : Option String) (level? : Option Nat)
    (children : Array FormulaNode) : Except String Unit := do
  let writes (text : String) : FormulaNode → Bool
    | .symbol s .. => raw.extract s.start s.stop == text.toUTF8
    | _ => false
  let written : FormulaNode → Bool
    | .whitespace _ | .comment .. => false
    | _ => true
  let shaped := match op?, children.toList with
    | some op, sign :: rest =>
      writes op sign && level?.isSome && level? == bigOperatorPrec? op && children.back?.any written &&
        match (rest.filter written).span (!writes "," ·) with
        | (_ :: _, [_, body]) => !writes "," body
        | _ => false
    | _, _ => false
  unless shaped do
    failAt raw span.start "FormulaNode.bigOperator is not its sign, a range, one comma and a body"

/-- A proposition arrow writes `→` at precedence 25 between an antecedent and a consequent,
with blanks and comments only between them. -/
private def verifyPropArrow (raw : ByteArray) (span : ByteSpan) (op? : Option String) (level? : Option Nat)
    (children : Array FormulaNode) : Except String Unit := do
  let written : FormulaNode → Bool
    | .whitespace _ | .comment .. => false
    | _ => true
  let shaped :=
    op? == some "→" && level? == some 25 &&
    match (children.toList.filter written) with
    | [_, .symbol s .., _] => raw.extract s.start s.stop == "→".toUTF8
    | _ => false
  unless shaped do
    failAt raw span.start "FormulaNode.propArrow is not an antecedent, →, and a consequent"

private partial def verifyFormulaNode (raw : ByteArray) (node : FormulaNode) (expected : ByteSpan) :
    Except String Unit := do
  let s := node.span
  unless s == expected do
    failAt raw s.start s!"FormulaNode span [{s.start}, {s.stop}) does not match expected [{expected.start}, {expected.stop})"
  checkSpan raw "FormulaNode" s expected.start expected.stop
  match node with
  | .node _ kind op? prec? children =>
    let mut cur := s.start
    for child in children do
      let cs := child.span
      if cs.start != cur then
        failAt raw cur s!"FormulaNode.node child starts at {cs.start}, expected {cur}"
      verifyFormulaNode raw child cs
      cur := cs.stop
    if cur != s.stop then
      failAt raw cur s!"FormulaNode.node children ended at {cur}, expected {s.stop}"
    if kind == .bigOperator then verifyBigOperator raw s op? prec? children
    if kind == .propArrow then verifyPropArrow raw s op? prec? children
  | .whitespace _ => checkBlank raw "FormulaNode" s
  | _ => pure ()

private def countBackticks (raw : ByteArray) (start stop : Nat) : Nat := Id.run do
  let mut k := 0
  while start + k < stop && raw[start + k]! == 0x60 do
    k := k + 1
  return k

private partial def verifyInlines (raw : ByteArray) (ctx : String) (inlines : Array Inline)
    (lo hi : Nat) : Except String Unit := do
  let mut cur := lo
  for inl in inlines do
    let s := inl.span
    if s.start != cur then
      failAt raw cur s!"{ctx}: Inline starts at {s.start}, expected {cur}"
    checkSpan raw ctx s lo hi
    match inl with
    | .formula _ role _ tree =>
      if role == .notationSpan then
        let k := countBackticks raw s.start s.stop
        if k == 0 || s.start + 2 * k ≥ s.stop then
          failAt raw s.start s!"{ctx}: notationSpan [{s.start}, {s.stop}) lacks matching backtick fences"
        for i in [:k] do
          if raw[s.stop - k + i]! != 0x60 then
            failAt raw (s.stop - k + i) s!"{ctx}: notationSpan [{s.start}, {s.stop}) closing backtick fence mismatch"
        verifyFormulaNode raw tree ⟨s.start + k, s.stop - k⟩
      else
        verifyFormulaNode raw tree s
    | .citation _ targets =>
      if targets.isEmpty then
        failAt raw s.start s!"{ctx}: Inline.citation has empty targets"
      for target in targets do
        unless target.isValid do
          failAt raw s.start s!"{ctx}: invalid ResolvedTarget (kind={repr target.kind}, name={repr target.name}, module={repr target.module?})"
    | .comment _ _ inner =>
      verifyInlines raw s!"{ctx}.comment" inner s.start s.stop
    | .whitespace _ => checkBlank raw ctx s
    | _ => pure ()
    cur := s.stop
  if cur != hi then
    failAt raw cur s!"{ctx}: Inline partition ended at {cur}, expected {hi}"

private partial def verifyResultParts (raw : ByteArray) (ctx : String) (parts : Array ResultPart)
    (lo hi : Nat) : Except String Unit := do
  let mut cur := lo
  for part in parts do
    let s := part.span
    if s.start != cur then
      failAt raw cur s!"{ctx}: ResultPart starts at {s.start}, expected {cur}"
    checkSpan raw ctx s lo hi
    match part with
    | .docComment _ inl => verifyInlines raw s!"{ctx}.docComment" inl s.start s.stop
    | .heading _ _ inl => verifyInlines raw s!"{ctx}.heading" inl s.start s.stop
    | .headingCitation _ inl => verifyInlines raw s!"{ctx}.headingCitation" inl s.start s.stop
    | .proofHeader _ _ _ inl => verifyInlines raw s!"{ctx}.proofHeader" inl s.start s.stop
    | .comment _ _ inl => verifyInlines raw s!"{ctx}.comment" inl s.start s.stop
    | .statementClause _ _ _ _ _ inl just? =>
      match just? with
      | none => verifyInlines raw s!"{ctx}.statementClause" inl s.start s.stop
      | some j =>
        checkSpan raw s!"{ctx}.statementClause.justification" j.span s.start s.stop
        if j.span.stop != s.stop then
          failAt raw j.span.stop s!"{ctx}.statementClause justification ends at {j.span.stop}, expected {s.stop}"
        verifyInlines raw s!"{ctx}.statementClause" inl s.start j.span.start
    | .proofStep _ _ aligned relation? inl just? children =>
      let mut pcur := s.start
      let inlStop := match just? with
        | some j => j.span.start
        | none =>
          if h : 0 < children.size then children[0].span.start else s.stop
      verifyInlines raw s!"{ctx}.proofStep.inline" inl pcur inlStop
      if let some relation := relation? then
        if aligned then
          failAt raw s.start s!"{ctx}.proofStep is a link of a chain and its first claim at once"
        unless inl.any (·.hasSymbolAt relation) do
          failAt raw relation.start s!"{ctx}.proofStep relation [{relation.start}, {relation.stop}) is no sign of the step's formulas"
      pcur := inlStop
      if let some j := just? then
        if j.span.start != pcur then
          failAt raw pcur s!"{ctx}.proofStep justification starts at {j.span.start}, expected {pcur}"
        checkSpan raw s!"{ctx}.proofStep.justification" j.span s.start s.stop
        pcur := j.span.stop
      if !children.isEmpty then
        verifyResultParts raw s!"{ctx}.proofStep.children" children pcur s.stop
      else if pcur != s.stop then
        failAt raw pcur s!"{ctx}.proofStep ended at {pcur}, expected {s.stop}"
    | .refusedSentence _ _ _ reason message =>
      if reason.isEmpty || message.isEmpty then
        failAt raw s.start s!"{ctx}.refusedSentence must have non-empty reason and message"
    | .whitespace _ => checkBlank raw ctx s
    | _ => pure ()
    cur := s.stop
  if cur != hi then
    failAt raw cur s!"{ctx}: ResultPart partition ended at {cur}, expected {hi}"

/-- A citation is written right after its heading, exactly where the metadata names a cited premise. A
page sets it with the heading, so a clause marked as one would leave the statement. -/
private def verifyHeadingCitation (raw : ByteArray) (span : ByteSpan) (metadata : ResultMeta)
    (parts : Array ResultPart) : Except String Unit := do
  let mut afterHeading := false
  let mut citation? : Option ByteSpan := none
  for part in parts do
    match part with
    | .whitespace .. | .comment .. => continue
    | .headingCitation s _ =>
      unless afterHeading do
        failAt raw s.start "Element.result: a citation does not follow the heading"
      citation? := some s
      afterHeading := false
    | .heading .. => afterHeading := true
    | _ => afterHeading := false
  match citation?, metadata.citedPremise? with
  | some s, none => failAt raw s.start "Element.result: the metadata of a cited result names no cited premise"
  | none, some _ => failAt raw span.start "Element.result: a result with a cited premise has no citation after its heading"
  | _, _ => pure ()

private def verifyOtherParts (raw : ByteArray) (parts : Array OtherPart) (lo hi : Nat) :
    Except String Unit := do
  let mut cur := lo
  for part in parts do
    let s := part.span
    if s.start != cur then
      failAt raw cur s!"OtherPart starts at {s.start}, expected {cur}"
    checkSpan raw "OtherPart" s lo hi
    match part with
    | .docComment _ inl => verifyInlines raw "OtherPart.docComment" inl s.start s.stop
    | .comment _ _ inl => verifyInlines raw "OtherPart.comment" inl s.start s.stop
    | .whitespace _ => checkBlank raw "OtherPart" s
    | _ => pure ()
    cur := s.stop
  if cur != hi then
    failAt raw cur s!"OtherPart partition ended at {cur}, expected {hi}"

/-- Verify all six invariants of `doc` against raw file bytes and precomputed SHA-256 hex digest.
    Runs in $O(N + |T|)$ time with zero substring copies for nested nodes. -/
def Document.verifyPartition (raw : ByteArray) (expectedSha256 : String) (doc : Document) :
    Except String Unit := do
  unless doc.schema == schemaVersion do
    failAt raw 0 s!"unexpected schema '{doc.schema}', expected '{schemaVersion}'"
  if doc.module.isEmpty then
    failAt raw 0 "Document.module must be non-empty"
  unless doc.sourceBytes == raw.size do
    failAt raw 0 s!"Document.sourceBytes ({doc.sourceBytes}) != raw file size ({raw.size})"
  unless doc.sourceSha256 == expectedSha256 do
    failAt raw 0 s!"Document.sourceSha256 ({doc.sourceSha256}) != expected SHA-256 ({expectedSha256})"
  if raw.size == 0 then
    unless doc.elements.isEmpty do
      failAt raw 0 "empty file must have empty elements array"
    return ()
  let mut cur := 0
  for elem in doc.elements do
    let s := elem.span
    if s.start != cur then
      failAt raw cur s!"Element starts at {s.start}, expected {cur}"
    checkSpan raw "Element" s 0 raw.size
    let expectedBytes := raw.extract s.start s.stop
    unless elem.text.toUTF8 == expectedBytes do
      failAt raw s.start s!"Element.text does not match raw bytes at [{s.start}, {s.stop})"
    match elem with
    | .whitespace .. => checkBlank raw "Element" s
    | .headerItem .. => pure ()
    | .comment _ _ _ _ inl => verifyInlines raw "Element.comment" inl s.start s.stop
    | .moduleDoc _ _ inl => verifyInlines raw "Element.moduleDoc" inl s.start s.stop
    | .setup _ _ _ disclosures => checkDisclosures raw s disclosures
    | .optOut _ _ note =>
      unless note.span == s do
        failAt raw s.start s!"Element.optOut note.span [{note.span.start}, {note.span.stop}) != element span [{s.start}, {s.stop})"
      checkDisclosures raw s #[note]
    | .commandCode _ _ _ disclosures => checkDisclosures raw s disclosures
    | .standing _ _ _ disclosures inl =>
      checkDisclosures raw s disclosures
      verifyInlines raw "Element.standing" inl s.start s.stop
    | .convention _ _ _ disclosures inl =>
      checkDisclosures raw s disclosures
      verifyInlines raw "Element.convention" inl s.start s.stop
    | .discharge _ _ _ premise provedByModule provedByFullName disclosures inl =>
      if premise.source.isEmpty || premise.item.isEmpty || provedByModule.isEmpty || provedByFullName.isEmpty then
        failAt raw s.start "Element.discharge requires non-empty premise, provedByModule, and provedByFullName"
      checkDisclosures raw s disclosures
      verifyInlines raw "Element.discharge" inl s.start s.stop
    | .result _ _ metadata disclosures parts =>
      if metadata.fullName.isEmpty || metadata.shortName.isEmpty || metadata.module.isEmpty || metadata.anchor.isEmpty then
        failAt raw s.start "Element.result metadata requires non-empty fullName, shortName, module, and anchor"
      checkDisclosures raw s disclosures
      verifyResultParts raw "Element.result" parts s.start s.stop
      verifyHeadingCitation raw s metadata parts
    | .otherDecl _ _ _ keyword name _ disclosures parts =>
      if keyword.isEmpty || name.isEmpty then
        failAt raw s.start "Element.otherDecl requires non-empty keyword and name"
      checkDisclosures raw s disclosures
      verifyOtherParts raw parts s.start s.stop
    cur := s.stop
  if cur != raw.size then
    failAt raw cur s!"Element partition ended at {cur}, expected {raw.size}"

end ArtaRender
