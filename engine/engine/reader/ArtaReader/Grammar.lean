module
public import ArtaReader.Tokens
public import ArtaReader.Precedence

/-!
# Formula Grammar Table and Lexical Well-Formedness (R6)

Defines the abstract production table shared between the formula ambiguity theorem (`ArtaStep5`),
grammar admission (`Admission.lean`), and the fixed built-in grammar (`Grammar.fixed`).

**Design choices:**
- **Finite unrolling of variadic productions.** Multi-element forms (lists, tuples, function calls,
  multi-variable quantifiers) are stored as `Variadic` schemas `stem ++ segment^j ++ tail` and
  unrolled up to `ComparedTable.bound`, just past the longest row sharing the same head.
- **Sealed comparison view (`Compared`).** The segment-joining comma (`.join`) is distinct from an
  ordinary comma only for condition T; `Compared` and `ComparedTable` seal `joinAsComma` so every
  other admission rule compares rows after collapsing `.join` to `,`.
- **Scanner-matched R6 check (`lexes`).** `lexesFrom` and `mates` simulate the lexer's delimiter
  header flags and closer stack directly against `Tokens.literalKind` and `Tokens.closerOf`,
  guaranteeing that every admitted row is lexable as written.

**Map:**
- `ArtaStep5.Piece`, `Kind`, `Row`: abstract production shapes shared with the grammar theorem.
- `Literal`, `FixedGroup`, `GroupId`, `Written`, `Site`, `Production`, `Variadic`, `Table`:
  concrete grammar table representation and `Table.write`.
- `LexStep`, `lexesFrom`, `mates`, `lexes`: lexical well-formedness check (R6).
- `Compared`, `ComparedVariadic`, `ComparedTable`: normalized comparison view and variadic bounds.
- `Grammar.fixed`: the complete table of built-in mathematical productions.
-/

public section

-- The grammar theorem and the engine use the same pieces, kinds and row shapes.
namespace ArtaStep5

/-- One element of an abstract production: a fixed literal `l`, a binder slot, or an operand
hole. -/
inductive Piece (L : Type) where
  | lit (l : L)
  | bind
  | hole
  deriving DecidableEq, Repr, Inhabited

/-- Structural category of a production governing how it interacts with precedence and commas. -/
inductive Kind where
  | plain | generator | toEnd | segment | list
  deriving DecidableEq, Repr, Inhabited

/-- A list owns its continuation comma, so A5 imposes no group constraint on its followers. -/
def Kind.exemptsA5 (k : Kind) : Bool := decide (k = .list)

structure Row (L G : Type) where
  pieces : List (Piece L)
  group : G
  kind : Kind
  deriving DecidableEq, Repr

end ArtaStep5

namespace ArtaReader.Grammar
open ArtaStep5

deriving instance Hashable for TokenRole
deriving instance Hashable for OperandSpan

/-- A literal includes its lexical role. A tight call and the comma joining two
list segments have different matching rules from their ordinary tokens. -/
inductive Literal where
  | token (text : String) (role : TokenRole)
  | call
  | join
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Built-in grammar precedence groups, refining `Band` with separate groups for postfix
(`post`), square root (`sqrt`), enclosed forms (`closed`), and binder forms (`toEnd`). -/
inductive FixedGroup where
  | post | sqrt | app | power | negative | scalarAction | product | generator | addition
  | relation | negation | conjunction | disjunction | arrow | equivalence | closed | toEnd
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Grammar-level precedence group identifier: either a `FixedGroup` or a book-owned group. -/
inductive GroupId where
  | fixed (group : FixedGroup)
  | book (owner : Lean.Name)
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- Where a book declaration was written: by its owner, at a span of its source, and at its place
among the rows of the table it was written into. Only `Table.write` makes one, with the place the
table's row count then, so in a table built from declarations a written site names exactly one
declaration: its row, the groups it declares and the edges it adds. The owner and the span are
where an author reads it. The place only tells declarations apart: two declarations of one owner at
one span would otherwise share every record, and no condition could say which group declarations
were whose. -/
structure Written where
  private mk ::
  owner : Lean.Name
  span : OperandSpan
  place : Nat
  deriving BEq, Hashable, Repr

inductive Site where
  | fixed (production : String)
  | written (declaration : Written)
  /-- A place in a book's source that is no declaration's row: an import, or, in a table written
  whole, group declarations and edges written without a row. -/
  | location (owner : Lean.Name) (span : OperandSpan)
  deriving BEq, Hashable, Repr, Inhabited

abbrev Part := Piece Literal
abbrev Shape := Row Literal GroupId

structure Production extends Shape where
  site : Site
  deriving BEq, Repr

/-- A member with j repetitions is stem ++ segment^j ++ tail. The first arity
and suffix identify its builder, including the three domains of each binder. -/
structure Variadic where
  name : String
  stem : List Part
  segment : List Part
  tail : List Part
  group : GroupId
  kind : Kind := .plain
  first : Nat := 1
  suffix : String := ""
  deriving BEq, Repr

def Variadic.member (v : Variadic) (j : Nat) : Production :=
  let repeated := (List.replicate j v.segment).flatten
  ⟨⟨v.stem ++ repeated ++ v.tail, v.group, v.kind⟩, .fixed (v.name ++ toString (v.first + j) ++ v.suffix)⟩

/-- Distinguishing first literal of a compared row: either leading (`initial`) or immediately
following a leading operand hole (`afterHole`). -/
inductive Head where
  | initial (lit : Literal)
  | afterHole (lit : Literal)
  deriving DecidableEq, Hashable, Repr

/-- A row's head, from its pieces. Private: every reader of a head reads a compared row
(`Compared.head`, `ComparedVariadic.head`), so none can read the join as a head of its own. -/
private def headOf : List Part → Option Head
  | .lit l :: _ => some (.initial l)
  | .hole :: .lit l :: _ => some (.afterHole l)
  | _ => none

structure Edge where
  high : GroupId
  low : GroupId
  site : Site
  deriving BEq, Repr

/-- A group's declaration: the association it gives the group, and where it was made. -/
structure GroupDeclaration where
  group : GroupId
  association : Association
  site : Site
  deriving BEq, Repr

/-- `Table.write` puts a declaration's row, edges and groups before the table's, so each list holds
the newest declarations first. -/
structure Table where
  rows : List Production
  variadics : List Variadic
  edges : List Edge
  groups : List GroupDeclaration
  deriving Repr

/-- A declaration written into a table: its row, of shape `shape`, the groups it declares and the
edges it adds, before the table's, all at one new written site, whose place is the table's row
count. This is the one place a declaration's records are built (`Admission.assemble`, and so
`Admission.declare`, and every table written whole from declarations), so in a table built from
declarations each written site names one declaration, and two declarations of one owner are two
sites that the conditions read apart. -/
def Table.write (t : Table) (owner : Lean.Name) (span : OperandSpan) (shape : Shape)
    (groups : List (GroupId × Association)) (edges : List (GroupId × GroupId)) : Production × Table :=
  let r : Production := ⟨shape, .written ⟨owner, span, t.rows.length⟩⟩
  (r, {t with rows := r :: t.rows, groups := groups.map (fun (g, a) => ⟨g, a, r.site⟩) ++ t.groups,
               edges := edges.map (fun (h, l) => ⟨h, l, r.site⟩) ++ t.edges})

def Variadic.bound (v : Variadic) (longest : Nat) : Nat :=
  let width := v.segment.length
  max 2 ((longest + 1 - v.stem.length + (width - 1)) / width)

def Variadic.members (v : Variadic) (first bound : Nat) : List Production :=
  (List.range' first (bound + 1 - first)).map v.member

/-! ## R6: how the lexer reads a row's literals -/

/-- The symbol of a generator header, `⊕` in `⊕[`: a book generator's first literal, a prefix
whose text is the symbol and a tight `[`. The lexer reads the two as one token. -/
@[expose] def Literal.header? : Literal → Option String
  | .token s .leading =>
    if s.endsWith "[" && s.length > 1 then
      let symbol := String.ofList s.toList.dropLast
      if Tokens.literalKind symbol == some .symbol || Tokens.literalKind symbol == some .separator then some symbol
      else none
    else none
  | _ => none

/-- What a literal does to the lexer's stack of open delimiters, and whether it leaves an operand end.
An opening pushes the closer the scanner expects for it and whether it opened a header; a closer pops,
and names itself, which must be the closer expected. A bar is a frame of its own text to the scanner,
opened where the bar opens and matched where it closes; it leaves the stack of headers as it is
(`lexesFrom`), and the closers' stack reads it (`mates`). -/
inductive LexStep where
  | keep (operandEnd : Bool)
  | push (close : String) (header : Bool)
  | pop (close : String)
  | bar (text : String) (opens : Bool)

/-- How the lexer reads a literal: the step its text's kind gives it in its role. The kind is the
scanner's own (`Tokens.literalKind`), so R6 reads no token otherwise than the lexer does. `none`: the
role is not one that kind can have. -/
@[expose] def Literal.lexStep : Literal → Option LexStep
  | .call => some (.push ")" false)
  | .join => some (.keep false)
  | l@(.token s r) =>
    match r, Tokens.literalKind s with
    | .word, some .word | .superscript, some .superscript | .trailing, some .symbol => some (.keep true)
    | .opening, some (.opening h) => some (.push (Tokens.closerOf (.opening h) s) h)
    | .closing, some .closing => some (.pop s)
    | .opening, some .bar => some (.bar s true)
    | .closing, some .bar => some (.bar s false)
    | .separator, some .separator | .binary, some .symbol
    | .leading, some .symbol => some (.keep false)
    | _, _ => l.header?.map fun _ => .push (Tokens.closerOf (.opening false) "[") true

/-- A literal that can begin an operand: a word, an opening, a separator, a prefix or a header. -/
@[expose] def Literal.starts : Literal → Bool
  | .token _ r => r == .word || r == .opening || r == .separator || r == .leading
  | .call => false
  | .join => true

/-- The lexer's pass over a row's pieces, from the stack it holds of whether each open delimiter
opened a header, and whether the last piece left an operand end: a hole or a binder is an operand
to it, and a bar leaves one where it closes. -/
@[expose] def lexesFrom : List Bool → Bool → List Part → Bool
  | stack, ends, [] => stack.isEmpty && ends
  | stack, _, .hole :: rest | stack, _, .bind :: rest => lexesFrom stack true rest
  | stack, _, .lit l :: rest =>
    match l.lexStep with
    | some (.keep e) => lexesFrom stack e rest
    | some (.bar _ opens) => lexesFrom stack (!opens) rest
    | some (.push _ h) => lexesFrom (h :: stack) false rest
    | some (.pop _) =>
      match stack with
      | b :: st => lexesFrom st (!b) rest
      | [] => false
    | none => false

/-- The frames below the top of `stack`, where the top expects the closer `c`. -/
@[expose] def closeWith (c : String) : List String → Option (List String)
  | d :: st => if c == d then some st else none
  | [] => none

/-- The lexer's other pass over a row's pieces: the stack of closers its open frames expect, as the
scanner keeps it (`Tokens.matchDelimiter`). An opening, or a bar where it opens, pushes the closer
it expects; a closer, or a bar where it closes, must be the closer on top. The closers still
expected after the pieces, or `none` where a closer is not the one expected.
A stack of header flags alone would accept `[ X )`. -/
@[expose] def mates : List String → List Part → Option (List String)
  | stack, [] => some stack
  | stack, .hole :: rest | stack, .bind :: rest => mates stack rest
  | stack, .lit l :: rest =>
    match l.lexStep with
    | some (.push c _) | some (.bar c true) => mates (c :: stack) rest
    | some (.pop c) | some (.bar c false) =>
      match closeWith c stack with
      | some st => mates st rest
      | none => none
    | some (.keep _) | none => mates stack rest

/-- **R6**: the lexer reads the row as written. Each literal's role is one the scanner's kind for its
text can have, the row begins with a literal that can begin an operand (or with a hole), its
delimiters balance, each closer closes the frame that expects it, and it ends in an operand end. -/
@[expose] def lexes (ps : List Part) : Bool :=
  (match ps with | .lit l :: _ => l.starts | _ => true) && lexesFrom [] false ps && mates [] ps == some []

/-- The rows R6 reads in a table: its rows, and the first two members of each variadic row, which
decide every member. -/
@[expose] def Table.lexRows (t : Table) : List Production :=
  t.rows ++ t.variadics.flatMap fun v => [v.member 0, v.member 1]

/-- A declaration written into a table puts its row before the table's rows, so R6 reads it first.
(`Table.write`'s body stays in this module, so `Admission` reads it through this.) -/
theorem Table.lexRows_write (t : Table) (owner : Lean.Name) (span : OperandSpan) (shape : Shape)
    (groups : List (GroupId × Association)) (edges : List (GroupId × GroupId)) :
    (t.write owner span shape groups edges).2.lexRows = (t.write owner span shape groups edges).1 :: t.lexRows := by
  simp only [Table.write, Table.lexRows, List.cons_append]

def fixedOrder : List FixedGroup :=
  [.post, .sqrt, .app, .power, .negative, .scalarAction, .product, .generator, .addition,
   .relation, .negation, .conjunction, .disjunction, .arrow, .equivalence]

/-- Each fixed group's association. A band's group has the band's, from the one table the parser's
precedence also reads (`Band.association`, `fixedAssoc_ofBand`); the groups of the first band's split, of
the group row and of the forms that reach to the end have their own. -/
def fixedAssoc : FixedGroup → Association
  | .post => .left
  | .sqrt => .right
  | .closed | .toEnd => .neither
  | .app => Band.application.association
  | .power => Band.power.association
  | .negative => Band.negative.association
  | .scalarAction => Band.scalarAction.association
  | .product => Band.product.association
  | .generator => Band.generator.association
  | .addition => Band.addition.association
  | .relation => Band.relation.association
  | .negation => Band.negation.association
  | .conjunction => Band.conjunction.association
  | .disjunction => Band.disjunction.association
  | .arrow => Band.arrow.association
  | .equivalence => Band.equivalence.association

/-- Every fixed group: the bands of `fixedOrder`, and the groups of the group row and of the forms
that reach to the end. -/
def fixedGroups : List FixedGroup := fixedOrder ++ [.closed, .toEnd]

theorem mem_fixedGroups (g : FixedGroup) : g ∈ fixedGroups := by cases g <;> decide

/-- The declarations of the fixed groups, which every table makes before its own: each fixed group
with its own association. -/
def fixedDeclarations : List GroupDeclaration :=
  fixedGroups.map fun g => ⟨.fixed g, fixedAssoc g, .fixed "precedence"⟩

/-- The group declarations in force in a table, in the order they were made: the fixed groups', then
the table's own. G1 and G2 read these. -/
def Table.declarations (t : Table) : List GroupDeclaration := fixedDeclarations ++ t.groups.reverse

/-- A group's association, from its first declaration; G1 refuses any other. A group that no
declaration names, which G2 refuses, associates neither way. -/
def Table.association (t : Table) (g : GroupId) : Association :=
  ((t.declarations.find? (·.group == g)).map (·.association)).getD .neither

def ofBand : Band → FixedGroup
  | .application => .app | .power => .power | .negative => .negative
  | .scalarAction => .scalarAction | .product => .product | .generator => .generator
  | .addition => .addition | .relation => .relation | .negation => .negation
  | .conjunction => .conjunction | .disjunction => .disjunction | .arrow => .arrow
  | .equivalence => .equivalence

/-- Each band arm of `fixedAssoc` reads its own band. -/
theorem fixedAssoc_ofBand (b : Band) : fixedAssoc (ofBand b) = b.association := by cases b <;> rfl

/-- A group a declaration names, in a group declaration or an edge: a band as its fixed group, and a
book group as itself. The group a row joins also reads the row's shape (`groupOf`). -/
def GroupId.ofGroup : Group → GroupId
  | .fixed b => .fixed (ofBand b)
  | .book owner => .book owner

/-- The roles a symbol takes, prefix, infix and postfix, as the scanner reads one in each (`Literal.lexStep`). -/
def _root_.ArtaReader.TokenRole.isSymbol : TokenRole → Bool
  | .leading | .binary | .trailing => true
  | .word | .superscript | .opening | .closing | .separator => false

/-- The group a book row joins: its book group, its band's, or in the first band the group of its shape:
`sqrt` for a row that begins with a literal, `pack P`; `post` for a row with a symbol after its hole that ends
in a literal, `P*`; and `app` for any other: `P squared`, and `X ⟦ Y ⟧` and `X , squared`, since an opening or a
separator is no symbol. So `f x ⟦ y ⟧` reads as `(f x) ⟦ y ⟧`, as `f P squared` reads as `(f P) squared`. -/
def groupOf (pieces : List Part) : Group → GroupId
  | .book owner => .book owner
  | .fixed .application =>
    match pieces with
    | .lit _ :: _ => .fixed .sqrt
    | .hole :: .lit (.token _ role) :: _ =>
      if role.isSymbol && pieces.getLast?.any (fun | .lit _ => true | _ => false)
      then .fixed .post else .fixed .app
    | _ => .fixed .app
  | .fixed b => .fixed (ofBand b)

def tok (s : String) (r : TokenRole) : Part := .lit (.token s r)
def sep (s : String) : Part := tok s .separator
def word (s : String) : Part := tok s .word
def commaLit := Literal.token "," .separator
def comma : Part := .lit commaLit
def Literal.asComma (l : Literal) : Literal := if l == .join then commaLit else l

/-- A piece with the join read as the comma. The lexer reads the comma that joins two segments of a
list as the comma token, so this is the piece the grammar theorem's table holds, and admission
compares rows by these pieces. T, which asks where the join may stand and how a list goes on, is
the one condition that tells the join from the comma. -/
def Part.joinAsComma : Part → Part
  | .lit l => .lit l.asComma
  | p => p

/-- A row as admission and the grammar theorem compare it, with the join read as the comma. Every
condition reads compared rows except T's two tests of the join, which ask where the join may stand and how
a list goes on, and R6, which reads a row as the lexer does. `Production.joinAsComma` is the only
constructor, so no reader of a head, a bound, a fork or a segment family can see the join, and none can
read a row before it is compared. -/
structure Compared extends Production where
  private mk ::
  deriving Repr

/-- A variadic row as admission compares it. `Variadic.joinAsComma` is the only constructor. -/
structure ComparedVariadic extends Variadic where
  private mk ::
  deriving Repr

/-- A table's rows and variadic rows as admission compares them. `Table.joinAsComma` is the only
constructor. -/
structure ComparedTable where
  private mk ::
  rows : List Compared
  variadics : List ComparedVariadic

def Production.joinAsComma (p : Production) : Compared := ⟨{p with pieces := p.pieces.map Part.joinAsComma}⟩

def Variadic.joinAsComma (v : Variadic) : ComparedVariadic :=
  ⟨{v with stem := v.stem.map Part.joinAsComma, segment := v.segment.map Part.joinAsComma,
           tail := v.tail.map Part.joinAsComma}⟩

def Table.joinAsComma (t : Table) : ComparedTable :=
  ⟨t.rows.map Production.joinAsComma, t.variadics.map Variadic.joinAsComma⟩

def Compared.head (r : Compared) : Option Head := headOf r.pieces

/-- The head of the stem, which V asks to be every member's head. -/
def ComparedVariadic.head (v : ComparedVariadic) : Option Head := headOf v.stem

/-- Rows with a different placed head cannot lengthen this family's bound. A variadic row's shortest
member is `stem ++ tail`. -/
def ComparedTable.longest (t : ComparedTable) (v : ComparedVariadic) : Nat :=
  let n := t.rows.foldl (init := 0) fun n r =>
    if r.head == v.head then max n r.pieces.length else n
  t.variadics.foldl (init := n) fun n w =>
    if headOf (w.stem ++ w.tail) == v.head then max n (w.stem.length + w.tail.length) else n

/-- The depth to which a variadic row unrolls: past the longest row with its head, as compared. -/
def ComparedTable.bound (t : ComparedTable) (v : ComparedVariadic) : Nat := v.bound (t.longest v)

def Table.unroll (t : Table) : List Production :=
  t.rows ++ t.variadics.flatMap fun v => v.members 0 (t.joinAsComma.bound v.joinAsComma)

def lp := tok "(" .opening
def rp := tok ")" .closing
def plus := tok "+" .binary
def marker := tok "+ ⋯ +" .binary

private def production (owner : String) (ps : List Part) (g : FixedGroup) (k : Kind := .plain) : Production :=
  ⟨⟨ps, .fixed g, k⟩, .fixed owner⟩

private def fixedInfixes : List (String × FixedGroup) :=
  [("→", .arrow), ("↔", .equivalence), ("∨", .disjunction), ("∧", .conjunction),
   ("=", .relation), ("≠", .relation), ("≤", .relation), ("<", .relation), ("+", .addition),
   ("-", .addition), ("⋅", .product), ("/", .product), ("•", .scalarAction), ("^", .power)]

def groupRow := production "group" [lp, .hole, rp] .closed

/-- Each extra displayed term of a segment precedes the same marker. -/
def segmentRow (extra : Nat) : Production :=
  production ("ellipsis" ++ toString (extra + 1))
    ([.hole] ++ (List.replicate extra [plus, .hole]).flatten ++ [marker, .hole]) .addition .segment

/-- The blocks of `the list`'s members, which `listRow` builds them from and admission's walk through the members
(`Admission.listMembersNear`) reads: the head, a segment's item `X ,`, its finish `… , X`, and the joiner between
two segments. Only the joiner has the joining role. -/
def listHead : List Part := [word "the list"]
def listItem : List Part := [.hole, comma]
def listFinish : List Part := [sep "…", comma, .hole]
def listJoiner : List Part := [.lit .join]

/-- The member of `the list` whose segments have `c + 1` leading terms for each `c` in `first :: rest`, each
segment one or more leading terms and a final term. Its name gives each segment's leading terms, `theList21` for
two and then one; a count past nine is in parentheses, `theList(10)`, so that each member has a site of its
own. -/
def listRow (first : Nat) (rest : List Nat) : Production :=
  let segment (extra : Nat) : List Part := (List.replicate (extra + 1) listItem).flatten ++ listFinish
  let count (extra : Nat) : String := if extra + 1 < 10 then toString (extra + 1) else s!"({extra + 1})"
  production ("theList" ++ String.join ((first :: rest).map count))
    (listHead ++ segment first ++ rest.flatMap (listJoiner ++ segment ·)) .arrow .list

/-- The base of `the list`: the members of one or two leading terms in each of one to three segments, the
fourteen the fixed table writes out. -/
def fixedLists : List Production := Id.run do
  let mut rows := []
  for a in [0, 1] do
    rows := rows ++ [listRow a []]
    for b in [0, 1] do
      rows := rows ++ [listRow a [b]]
      for c in [0, 1] do rows := rows ++ [listRow a [b, c]]
  return rows

/-- Whether `r` is a member of `the list`: the row `listRow` builds for the leading terms of `r`'s segments,
which the joiner divides and which hold one hole more than their leading terms. -/
def Production.isListMember (r : Production) : Bool :=
  if r.kind != .list then false else
  let holes := r.pieces.foldl (init := [0]) fun counts p =>
    match p, counts with
    | .lit .join, cs => 0 :: cs
    | .hole, c :: cs => (c + 1) :: cs
    | _, cs => cs
  match holes.reverse.map (· - 2) with
    | first :: rest => let m := listRow first rest; m.site == r.site && m.toRow == r.toRow
    | [] => false

private def generatorRows (name symbol : String) : List Production :=
  let make (suffix : String) (ps : List Part) := production (name ++ suffix) ps .generator .generator
  [make "" [sep symbol, .bind, comma, .hole]] ++
  [":", "∈"].map (fun mark => make mark [sep symbol, .bind, sep mark, .hole, comma, .hole]) ++
  [make "Bounded" [tok (symbol ++ "_{") .opening, .bind, tok "=" .binary, .hole, sep "}^{",
                    .hole, tok "}" .closing, .hole]]

private def wordQuantifiers : List Production := Id.run do
  let make (name : String) (ps : List Part) := production name ps .toEnd .toEnd
  let mut out := []
  for lead in ["for all", "for every", "for each"] do
    out := out ++ [make lead [word lead, .bind, comma, .hole],
      make (lead ++ " ∈") [word lead, .bind, sep "∈", .hole, comma, .hole],
      make (lead ++ " such that") [word lead, .bind, word "such that", .hole, comma, .hole]]
  for stem in ["there exists", "there exist", "there is", "there are"] do
    for lead in [stem, stem ++ " a unique"] do
      out := out ++ [make lead [word lead, .bind, word "such that", .hole],
        make (lead ++ " ∈") [word lead, .bind, sep "∈", .hole, word "such that", .hole]]
  return out

private def fixedRows : List Production :=
  fixedInfixes.map (fun (s, g) => production ("infix" ++ s) [.hole, tok s .binary, .hole] g) ++
  [production "not" [tok "¬" .leading, .hole] .negation,
   production "negative" [tok "-" .leading, .hole] .negative,
   production "sqrt" [tok "√" .leading, .hole] .sqrt,
   production "square" [.hole, tok "²" .superscript] .post,
   production "inverse" [.hole, tok "⁻¹" .superscript] .post,
   production "norm" [tok "‖" .opening, .hole, tok "‖" .closing] .closed,
   production "anonymous" [tok "⟨" .opening, .hole, tok "⟩" .closing] .closed,
   groupRow, production "ascription" [lp, .hole, sep ":", .hole, rp] .closed,
   production "range" [tok "{" .opening, .hole, comma, sep "…", comma, .hole, tok "}" .closing] .closed,
   production "emptyList" [tok "[" .opening, tok "]" .closing] .closed,
   production "emptyBang" [tok "![" .opening, tok "]" .closing] .closed] ++
  (List.range 3).map segmentRow ++ fixedLists ++
  generatorRows "sum" "∑" ++ generatorRows "product" "∏" ++
  [production "absolute" [tok "|" .opening, .hole, tok "|" .closing] .closed] ++ wordQuantifiers ++
  [production "conditional" [word "if", .hole, word "then", .hole, word "else", .hole] .toEnd .toEnd,
   production "wordImplication" [word "if", .hole, comma, word "then", .hole] .toEnd .toEnd]

private def binderRun (name : String) (head stop : Part) : List Variadic :=
  [("", []), (":", [sep ":", .hole]), ("∈", [sep "∈", .hole])].map fun (suffix, domain) =>
    ⟨name, [head, .bind], [.bind], domain ++ [stop, .hole], .fixed .toEnd, .toEnd, 1, suffix⟩

private def fixedVariadics : List Variadic :=
  let items : List Part := [comma, .hole]
  [⟨"list", [tok "[" .opening, .hole], items, [tok "]" .closing], .fixed .closed, .plain, 1, ""⟩,
   ⟨"bang", [tok "![" .opening, .hole], items, [tok "]" .closing], .fixed .closed, .plain, 1, ""⟩,
   ⟨"call", [.hole, .lit .call, .hole], items, [rp], .fixed .post, .plain, 1, ""⟩,
   ⟨"tuple", [lp, .hole, comma, .hole], items, [rp], .fixed .closed, .plain, 2, ""⟩] ++
  binderRun "forall" (sep "∀") comma ++ binderRun "exists" (sep "∃") comma ++
  binderRun "fun" (word "fun") (sep "↦") ++ binderRun "existsUnique" (sep "∃!") comma

private def forward : List FixedGroup → List Edge
  | [] => []
  | g :: gs => gs.map (fun h => ⟨.fixed g, .fixed h, .fixed "precedence"⟩) ++ forward gs

/-- The fixed table. It declares no groups of its own: `fixedDeclarations` declare the fixed groups
in every table. -/
def fixed : Table := ⟨fixedRows, fixedVariadics, forward fixedOrder, []⟩

end ArtaReader.Grammar
