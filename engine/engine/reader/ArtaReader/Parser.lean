module
public import ArtaReader.Term
public import ArtaReader.Insertion
public import ArtaReader.RangeFormation

/-!
# Scoped Ambiguity-Checking Formula Parser

Parses Arta headings, formulas, and list-binder clauses directly into intrinsically scoped ASTs
(`Formula lib table Γ`) using non-deterministic precedence climbing (`Parse := ExceptT String
(StateT Cursor Branches)`).

**Design choices:**
- **Intrinsic scope and manifest checks during parsing.** Every variable (`.var`), range-family
  subscript (`.select`), host constant (`.global`), and book row (`.book`, `.generator`) carries
  its in-scope proof (`DataRef`, `ListRef`, `GlobalRef`, `Meaning.At`) right in `Formula`, so
  scoping errors fail during parsing rather than in a later pass. Binder checks and name resolution
  read one `BinderIndex` per parse, extended at each binder.
- **Exhaustive ambiguity detection with repair hints.** `completeReadings` collects all distinct
  complete derivations across all lexer token assignments and parser branches. `parseReading`
  accepts only a unique reading (`[r]`); when multiple readings succeed, `selection` inserts
  parentheses around each candidate's operand spans and suggests disambiguated spellings.
- **Parenthesis-stability check (`parse`).** Unless `Insertion.separated` proves the active book
  rows cannot shift boundaries under parenthesization, `parse` calls `checkInsertions` to verify
  that inserting round parentheses around operand spans preserves the exact `Reading.signature`.
- **Compact-product restriction (`checkCompounds`).** Juxtaposed scalar-vector products (`a₁v₁`)
  are admitted only inside bounded-sum bodies, ellipsis sums, and segment lists.

**Map:**
- `HeadingName`, `parseHeadingName`: chapter heading (`Theorem`/`Definition`/...) header parser.
- `Formula`, `Entries`, `Segments`, `Formula.keyIn`: intrinsically scoped formula AST and source
  key projection.
- `Production`, `WrittenNode`, `OperandTree`, `operandTree`: source-span tree reconstruction.
- `parseAt`, `parseRest`, `parseBook`, `parseSegments`, `parseItems`: non-deterministic
  precedence-climbing parser.
- `Reading`, `completeReadings`, `parseReading`, `checkInsertions`, `parse`: uniqueness check,
  parenthesis-stability check, and public entry point.
- `ListEndpoints`, `ListBinder`, `parseListBinder*`: list-binder clause parsers (`Let x₁, …, xₙ`).
- `Formula.depth`, `Formula.rowUses`, `Formula.parenthesized`: tree metrics and pretty-printer.
-/

public section
namespace ArtaReader
open Lean

/-- The name, optional citation number and optional parenthesized title on the first line of a written heading. -/
structure HeadingName where
  id : Ident
  item : Option (Name × Option Name)
  title : Option String := none

private def headingItem? (token : String) : Option (Name × Option Name) := do
  let boundary := token.find (fun c : Char => !c.isDigit && c != '.')
  let number := token.sliceTo boundary
  guard ((number.toString.splitOn ".").all (·.toNat?.isSome))
  let suffix := token.sliceFrom boundary
  if suffix.isEmpty then return (.str .anonymous number.toString, none)
  guard (suffix.startsWith "(" && suffix.endsWith ")")
  let part := ((suffix.drop 1).dropEnd 1).toString
  let first :: rest := part.toList | none
  guard (isIdFirst first && rest.all isIdRest)
  return (.str .anonymous number.toString, some (.str .anonymous part))

/-- SourceScan supplies the comment-free first line. The declaration spelling goes
through the same lexicon check as a reference. A title can contain ordinary prose. -/
def parseHeadingName (line : String) : Read HeadingName := do
  let next := fun (s : String.Slice) => s.takeWhile (!·.isWhitespace)
  let after := fun (s : String.Slice) => (s.dropWhile (!·.isWhitespace)).trimAsciiStart
  let line := line.toSlice.trimAscii
  unless ["Theorem", "Conjecture", "Definition", "Example"].contains (next line).toString do
    throw "expected a chapter heading"
  let first := after line
  if first.isEmpty then throw "missing heading name"
  let item := headingItem? (next first).toString
  let named := if item.isSome then after first else first
  if named.isEmpty then throw "numbered heading is missing its declaration name"
  let spelling := (next named).toString
  let title := after named
  unless title.isEmpty || (title.startsWith "(" && title.endsWith ")") do
    throw "unexpected text after the heading name"
  if spelling.startsWith "." || spelling.endsWith "." || spelling.contains ".." then
    throw s!"empty name component: {spelling}"
  let titleText := if title.isEmpty then none else some ((title.drop 1).dropEnd 1).toString
  return ⟨← Lexicon.check .publicName spelling, item, titleText⟩

inductive Binding where | all | exists_ | lambda
  deriving Hashable, BEq, DecidableEq, Repr

/-- A membership binder introduces an element. Only a typed binder can introduce a family. -/
inductive BindingDomain where
  | typed (family : Bool)
  | membership
  deriving DecidableEq

@[expose] def BindingDomain.isFamily : BindingDomain → Bool
  | .typed family => family
  | .membership => false

inductive BigOp where | sum | product
  deriving Hashable, DecidableEq, Repr

inductive GeneratorDomain where | typed | members
  deriving Hashable, DecidableEq, Repr

def GeneratorDomain.token : GeneratorDomain → String | .typed => ":" | .members => "∈"

def BigOp.token : BigOp → String | .sum => "∑" | .product => "∏"

inductive UnaryOp where | norm | sqrt | negation | constructor | negative | square | inverse
  deriving Hashable, BEq, Repr
inductive InfixOp where
  | iff | or | and | eq | ne | le | lt | add | sub | mul | div | smul | pow
  deriving Hashable, BEq, DecidableEq, Repr

def InfixOp.token : InfixOp → String
  | .iff => "↔" | .or => "∨" | .and => "∧"
  | .eq => "=" | .ne => "≠" | .le => "≤" | .lt => "<"
  | .add => "+" | .sub => "-" | .mul => "⋅" | .div => "/" | .smul => "•" | .pow => "^"

def InfixOp.group : InfixOp → Group
  | .iff => .fixed .equivalence | .or => .fixed .disjunction | .and => .fixed .conjunction
  | .eq | .ne | .le | .lt => .fixed .relation
  | .add | .sub => .fixed .addition | .mul | .div => .fixed .product
  | .smul => .fixed .scalarAction | .pow => .fixed .power

def hostInfix : List InfixOp := [.iff, .or, .and, .eq, .ne, .le, .lt, .add, .sub, .mul, .div, .smul, .pow]

@[expose] def bindNames (Γ : Binders) (family : Bool) : List Ident → Binders
  | [] => Γ
  | n :: ns => bindNames ({name := n, rangeFamily := family} :: Γ) family ns

private theorem bindNames_append (Γ : Binders) (family : Bool) (xs ys : List Ident) :
    bindNames Γ family (xs ++ ys) = bindNames (bindNames Γ family xs) family ys := by
  induction xs generalizing Γ with
  | nil => rfl
  | cons x xs ih => exact ih ({name := x, rangeFamily := family} :: Γ)

/-- Each unannotated name introduces its own binder. The final index is the
telescope of the body, and the end marks the written group's boundary. -/
inductive InferredBinders : Binders → Binders → Type where
  | done : InferredBinders Γ Γ
  | next (name : Ident) (rest : InferredBinders ({name} :: Γ) Δ) : InferredBinders Γ Δ

def InferredBinders.names : InferredBinders Γ Δ → List Ident
  | .done => []
  | .next n rest => n :: rest.names

def InferredBinders.ofNames (Γ : Binders) : (names : List Ident) → InferredBinders Γ (bindNames Γ false names)
  | [] => .done
  | n :: ns => .next n (ofNames ({name := n} :: Γ) ns)

mutual
/-- The parser returns this type directly. A binder's annotation is in Γ and
only its body is in the extended scope. A global carries its manifest membership. -/
inductive Formula (lib : Library) (table : BookTable) : Binders → Type where
  | var (i : DataRef Γ) : Formula lib table Γ
  | finVal (i : DataRef Γ) : Formula lib table Γ
  | global (name : GlobalRef lib) (spelling : Ident) : Formula lib table Γ
  | typeStar (occurrence : Nat) : Formula lib table Γ
  | numeral (n : Nat) : Formula lib table Γ
  | range (lo hi : Formula lib table Γ) : Formula lib table Γ
  | ellipsis (leading : Entries lib table Γ) (first last : Formula lib table Γ) : Formula lib table Γ
  | select (v : ListRef Γ) (arg : Formula lib table Γ) : Formula lib table Γ
  | explicitList (items : Entries lib table Γ) : Formula lib table Γ
  | segmentList (pieces : Segments lib table Γ) : Formula lib table Γ
  | conjunctionList (first : Formula lib table Γ) (rest : Entries lib table Γ) : Formula lib table Γ
  | call (fn first : Formula lib table Γ) (more : Nat) (args : Fin more → Formula lib table Γ) : Formula lib table Γ
  | book (row : Fin table.rows.length) (ordinary : (table.rows.get row).pattern.ordinary)
      (ref : (table.rows.get row).meaning.At Γ) (fields : Fin (table.rows.get row).pattern.arity → Formula lib table Γ) :
      Formula lib table Γ
  | generator (row : Fin table.rows.length) (ref : (table.rows.get row).meaning.At Γ) (symbol : String)
      (form : DomainForm) (shape : (table.rows.get row).pattern = .big symbol form)
      (sources : Fin form.count → Formula lib table Γ) (index : Ident) (body : Formula lib table ({name := index} :: Γ)) :
      Formula lib table Γ
  | pair (first second : Formula lib table Γ) : Formula lib table Γ
  | arrow (domain : Formula lib table Γ) (body : Formula lib table (implicationBinder :: Γ)) : Formula lib table Γ
  | compound (spelling : String) (first second : Formula lib table Γ) : Formula lib table Γ
  | bounded (op : BigOp) (index : Ident) (lo hi : Formula lib table Γ)
      (body : Formula lib table ({name := index} :: Γ)) : Formula lib table Γ
  | app (fn arg : Formula lib table Γ) : Formula lib table Γ
  | binary (op : InfixOp) (lhs rhs : Formula lib table Γ) : Formula lib table Γ
  | unary (op : UnaryOp) (arg : Formula lib table Γ) : Formula lib table Γ
  | ascribe (term type : Formula lib table Γ) : Formula lib table Γ
  | bind (kind : Binding) (first : Ident) (rest : List Ident) (domain : Formula lib table Γ) (source : BindingDomain)
      (body : Formula lib table (bindNames Γ source.isFamily (first :: rest))) : Formula lib table Γ
  | bindInferred (kind : Binding) (first : Ident) (rest : List Ident)
      (body : Formula lib table (bindNames Γ false (first :: rest))) : Formula lib table Γ
  | big (op : BigOp) (index : Ident) (body : Formula lib table ({name := index} :: Γ)) : Formula lib table Γ
  | bigOver (op : BigOp) (index : Ident) (kind : GeneratorDomain) (domain : Formula lib table Γ) (body : Formula lib table ({name := index} :: Γ)) :
      Formula lib table Γ

inductive Entries (lib : Library) (table : BookTable) : Binders → Type where
  | nil : Entries lib table Γ
  | cons (first : Formula lib table Γ) (rest : Entries lib table Γ) : Entries lib table Γ

/-- Each list segment owns its displayed prefix and exactly one endpoint after the dots. -/
inductive Segments (lib : Library) (table : BookTable) : Binders → Type where
  | last (leading : Entries lib table Γ) (first finalTerm : Formula lib table Γ) : Segments lib table Γ
  | cons (leading : Entries lib table Γ) (first finalTerm : Formula lib table Γ)
      (rest : Segments lib table Γ) : Segments lib table Γ
end

private def Endpoint.printInto (e : Endpoint Γ) (out : String) : String := match e with
  | .coordinate i => out ++ (Γ.get i.val).name.toString
  | .numeral n => out ++ toString n
  | .add a b => b.printInto (a.printInto (out ++ "(") ++ " + ") ++ ")"
  | .sub a b => b.printInto (a.printInto (out ++ "(") ++ " - ") ++ ")"
  | .mul a b => b.printInto (a.printInto (out ++ "(") ++ " ⋅ ") ++ ")"

def Endpoint.print (e : Endpoint Γ) : String := e.printInto ""

def Formula.endpoint : Formula lib table Γ → Read (Endpoint Γ)
  | .var i => return .coordinate i
  | .numeral n => return .numeral n
  | .binary .add a b => return .add (← a.endpoint) (← b.endpoint)
  | .binary .sub a b => return .sub (← a.endpoint) (← b.endpoint)
  | .binary .mul a b => return .mul (← a.endpoint) (← b.endpoint)
  | .ascribe a (.global t _) => if t.val == .nat then a.endpoint else throw "expected a natural endpoint"
  | _ => throw "expected coordinate arithmetic at range endpoint"

/-- Validate a range operand at parse time and retain its source, including ascriptions. -/
private def Formula.checkedEndpoint (f : Formula lib table Γ) : Read (Formula lib table Γ) := do
  discard f.endpoint
  return f

private def writtenRef (outer : Binders) (i : Var Δ) : Written (Var outer) :=
  if h : i.rev.val < outer.length then .ref (Fin.rev ⟨i.rev.val,h⟩) else .bound i.val

private def writtenForm (tag : Name) (fields : List (Written ν)) : Written ν :=
  fields.foldl .app (.atom tag)

def Endpoint.keyIn (outer : Binders) : Endpoint Δ → Written (Var outer)
  | .coordinate i => writtenRef outer i.val
  | .numeral n => .numeral n
  | .add a b => writtenForm (.str `infix InfixOp.add.token) [a.keyIn outer,b.keyIn outer]
  | .sub a b => writtenForm (.str `infix InfixOp.sub.token) [a.keyIn outer,b.keyIn outer]
  | .mul a b => writtenForm (.str `infix InfixOp.mul.token) [a.keyIn outer,b.keyIn outer]

private def bindingTag : Binding → Name | .all => `all | .exists_ => `exists_ | .lambda => `lambda
private def prefixTag : UnaryOp → Name
  | .square => `square | .inverse => `inverse
  | .norm => `norm | .sqrt => `sqrt | .negative => `negative | .negation => `negation | .constructor => `constructor

mutual
/-- Compare resolved author terms across the template and its displayed values.
Application and subscript share one constructor. Neither generated names nor
inferred dictionaries occur in this tree. -/
def Formula.keyIn (outer : Binders) : Formula lib table Δ → Written (Var outer)
  | .var i => writtenRef outer i.val
  | .finVal i => writtenForm `finVal [writtenRef outer i.val]
  | .global h _ => writtenForm `global [.atom h.val.kernelName]
  | .typeStar n => writtenForm `typeStar [.numeral n]
  | .numeral n => .numeral n
  | .range a b => writtenForm `range [a.endpoint.toOption.elim (a.keyIn outer) (·.keyIn outer),
      b.endpoint.toOption.elim (b.keyIn outer) (·.keyIn outer)]
  | .ellipsis pre a b => writtenForm `ellipsis [pre.keyIn outer,a.keyIn outer,b.keyIn outer]
  | .select f a => .app (writtenRef outer f.val.val) (a.keyIn outer)
  | .app f a => .app (f.keyIn outer) (a.keyIn outer)
  | .explicitList xs => writtenForm `list [xs.keyIn outer]
  | .segmentList xs => writtenForm `segments [xs.keyIn outer]
  | .conjunctionList a rest => writtenForm `conjunctionList [a.keyIn outer, rest.keyIn outer]
  | .pair a b => writtenForm `pair [a.keyIn outer,b.keyIn outer]
  | .arrow a b => writtenForm `arrow [a.keyIn outer,b.keyIn outer]
  | .compound _ a b => writtenForm `compound [a.keyIn outer,b.keyIn outer]
  | .bounded op _ a b body => writtenForm (.str `bounded op.token) [a.endpoint.toOption.elim (a.keyIn outer) (·.keyIn outer),
      b.endpoint.toOption.elim (b.keyIn outer) (·.keyIn outer),body.keyIn outer]
  | .binary op a b => writtenForm (.str `infix op.token) [a.keyIn outer,b.keyIn outer]
  | .unary op a => writtenForm `unary [.atom (prefixTag op),a.keyIn outer]
  | .call f a n args => ((List.finRange n).map (fun j => (args j).keyIn outer)).foldl .app
      (.app (f.keyIn outer) (a.keyIn outer))
  | .book i _ _ fields => writtenForm (.str `book (table.rows.get i).owner.toString)
      ((List.finRange _).map fun j => (fields j).keyIn outer)
  | .generator i _ _ k _ fields _ b => writtenForm (.str `generatorRow (table.rows.get i).owner.toString)
      (((List.finRange k.count).map fun j => (fields j).keyIn outer) ++ [b.keyIn outer])
  | .ascribe a t => writtenForm `ascribe [a.keyIn outer,t.keyIn outer]
  | .bind k _ ns d source body => writtenForm (bindingTag k)
      [.numeral (ns.length+1), .atom (if source == .membership then `membership else `typed), d.keyIn outer, body.keyIn outer]
  | .bindInferred k _ ns body => writtenForm (bindingTag k) [.numeral (ns.length+1),body.keyIn outer]
  | .big op _ b => writtenForm (.str `generator op.token) [b.keyIn outer]
  | .bigOver op _ kind d b => writtenForm (.str `generator op.token) [.atom (.str .anonymous kind.token),d.keyIn outer,b.keyIn outer]

private def Entries.keyIn (outer : Binders) : Entries lib table Δ → Written (Var outer)
  | .nil => .atom `nil
  | .cons a rest => writtenForm `cons [a.keyIn outer,rest.keyIn outer]

private def Segments.keyIn (outer : Binders) : Segments lib table Δ → Written (Var outer)
  | .last pre a b => writtenForm `last [pre.keyIn outer,a.keyIn outer,b.keyIn outer]
  | .cons pre a b tail => writtenForm `segment [pre.keyIn outer,a.keyIn outer,b.keyIn outer,tail.keyIn outer]
end

def Entries.toList : Entries lib table Γ → List (Formula lib table Γ)
  | .nil => []
  | .cons a rest => a :: rest.toList

/-- Subscript bounds on a list binder already belong to the coordinate grammar. -/
def Endpoint.formula : Endpoint Γ → Formula lib table Γ
  | .coordinate i => .var i
  | .numeral n => .numeral n
  | .add a b => .binary .add a.formula b.formula
  | .sub a b => .binary .sub a.formula b.formula
  | .mul a b => .binary .mul a.formula b.formula

def Formula.isRangeType : Formula lib table Γ → Bool
  | .range .. | .app (.app (.global ⟨.rangeIndex,_⟩ _) _) _ => true
  | .ascribe t _ => t.isRangeType
  | _ => false

private def Formula.rangeDomain : Formula lib table Γ → Bool
  | .ascribe t _ => t.rangeDomain
  | .arrow d _ | .bind .all _ _ d _ _ => d.isRangeType
  | _ => false

private def selected (f a : Formula lib table Γ) : Formula lib table Γ :=
  match f with
  | .var i => if h : (Γ.get i.val).rangeFamily then .select ⟨i, h⟩ a else .app f a
  | _ => .app f a

private def ident (s : String) : Bool :=
  s.toList.head?.any Lexicon.wordChar && s.toNat?.isNone && s != "fun" && s != "Type*"

inductive Production where
  | variable (index : Nat) | finVal (index : Nat) | constant (name : Name) | universe (occurrence : Nat) | numeral (n : Nat)
  | application | call (arity : Nat) | binary (op : InfixOp) | unary (op : UnaryOp)
  | book (owner : Name) | generator (owner index : Name) | tuple | ascription
  | binder (kind : Binding) (explicitDomain : Bool) (names : List Name)
  | range | ellipsis (displayed : Nat) | select | explicitList | segments | conjunctionList | arrow | compound
  | big (op : BigOp) (index : Name) (form : Option GeneratorDomain) | bounded (op : BigOp) (index : Name)
  deriving Hashable, BEq, Repr

private def Formula.production : Formula lib table Γ → Production
  | .var i => .variable i.val.val
  | .finVal i => .finVal i.val.val
  | .global h _ => .constant h.val.kernelName
  | .typeStar n => .universe n
  | .numeral n => .numeral n
  | .app .. => .application
  | .call _ _ n _ => .call (n+1)
  | .binary op .. => .binary op
  | .unary op .. => .unary op
  | .book i .. => .book (table.rows.get i).owner
  | .generator i _ _ _ _ _ n _ => .generator (table.rows.get i).owner n
  | .pair .. => .tuple
  | .ascribe .. => .ascription
  | .bind k n ns .. => .binder k true ((n :: ns).map Ident.name)
  | .bindInferred k n ns _ => .binder k false ((n :: ns).map Ident.name)
  | .range .. => .range
  | .ellipsis pre .. => .ellipsis pre.toList.length
  | .select .. => .select
  | .explicitList .. => .explicitList
  | .segmentList .. => .segments
  | .conjunctionList .. => .conjunctionList
  | .arrow .. => .arrow
  | .compound .. => .compound
  | .bounded op n .. => .bounded op n
  | .big op n _ => .big op n none
  | .bigOver op n kind .. => .big op n (some kind)

structure WrittenNode where
  span : OperandSpan
  production : Option Production
  deriving Hashable, BEq, Repr

/-- The byte interval of each operand in the same child order as the formula. -/
inductive OperandTree where
  | node (span : OperandSpan) (children : List OperandTree)

def OperandTree.span : OperandTree → OperandSpan | .node s _ => s

def OperandTree.shift (offset : Nat) : OperandTree → OperandTree
  | .node bounds children =>
    .node ⟨offset + bounds.startByte, offset + bounds.endByte⟩ (children.map (·.shift offset))

def OperandTree.atPath (tree : OperandTree) : List Nat → Option OperandTree
  | [] => some tree
  | i :: path => match tree with
    | .node _ children => children[i]?.bind (·.atPath path)

structure ParsedFormula (lib : Library) (table : BookTable) (Γ : Binders) where
  formula : Formula lib table Γ
  operands : Option OperandTree

instance : Coe (Formula lib table Γ) (ParsedFormula lib table Γ) := ⟨fun f => ⟨f, none⟩⟩

def ParsedFormula.child (p : ParsedFormula lib table Γ) (i : Nat) (f : Formula lib table Δ) :
    ParsedFormula lib table Δ := ⟨f, p.operands.bind (·.atPath [i])⟩

/-- Each completed production follows its operands in the parser's log. Transparent
parentheses contribute no production. A tuple nests to the right, and the stem of
a selection is a reference in the production, separate from its one operand. -/
private def operandTree (tokens : List Token) (nodes : List WrittenNode) : Read OperandTree := do
  let words := Std.HashMap.ofList (tokens.filterMap fun t =>
    if t.components.isEmpty then none else some (t.startByte, t))
  let mut stack : List OperandTree := []
  for node in nodes do
    let some production := node.production | continue
    let (inside, rest) := stack.span fun t => node.span.startByte ≤ t.span.startByte && t.span.endByte ≤ node.span.endByte
    let fields := inside.reverse
    let children := match production, fields, words[node.span.startByte]? with
      | .tuple, a :: b :: rest, _ => [a, tupleTail b rest]
      | .select, [_, arg], _ => [arg]
      | .select, [], some token => (token.components.drop 1).map leaf
      | .compound, [], some token =>
        match compoundParts token.text, token.components with
        | some (a,b), [l,r] => [factor a l, factor b r]
        | _, _ => []
      | _, _, _ => fields
    stack := .node node.span children :: rest
  let [root] := stack | throw "inconsistent written operand intervals"
  return root
where
  leaf (bounds : Nat × Nat) : OperandTree := .node ⟨bounds.1, bounds.2⟩ []
  factor (text : String) (bounds : Nat × Nat) : OperandTree :=
    let endStem := bounds.1 + (splitSubscript text).1.utf8ByteSize
    .node ⟨bounds.1, bounds.2⟩ [leaf (endStem, bounds.2)]
  tupleTail (first : OperandTree) : List OperandTree → OperandTree
    | [] => first
    | a :: rest =>
      let tail := tupleTail a rest
      .node ⟨first.span.startByte, tail.span.endByte⟩ [first, tail]

/-! ## Non-Deterministic Precedence-Climbing Parser

`Parse` stacks error handling and cursor state over `Branches` (`SearchWork (List α)`), exploring
every admissible token role and production alternative under the request's `Search` fuel budget. -/

private structure Cursor where
  rest : List Token
  wordQuantifierEnds : Std.HashMap Nat Nat
  endByte : Nat := 0
  nodes : List WrittenNode := []

private structure Branches (α : Type) where
  run : SearchWork (List α)

private instance : Monad Branches where
  pure x := ⟨pure [x]⟩
  bind xs f := ⟨do (← xs.run).flatMapM fun x => (f x).run⟩

private instance : MonadLift SearchWork Branches where
  monadLift work := ⟨do return [← work]⟩

/-- A production contributes every successful continuation. A prefix may fail in
its enclosing field even when another production at the same token succeeds. -/
private abbrev Parse := ExceptT String (StateT Cursor Branches)

private def Parse.trials (p : Parse α) (start : Cursor) : SearchWork (List (Read α × Cursor)) :=
  (p.run.run start).run

private def alternatives (ps : List (Parse α)) : Parse α := ExceptT.mk fun start =>
  ⟨ps.flatMapM fun p => do
    Search.step
    Parse.trials p start⟩

private def peekToken : Parse (Option Token) := return (← get).rest.head?

private def peek : Parse String := return (← peekToken).map (·.text) |>.getD ""

private def nextGap : Parse Bool := do
  let some t ← peekToken | throw "missing notation piece"
  return t.gapBefore

private def takeToken : Parse Token := do
  let st ← get
  let h :: t := st.rest | throw "unexpected end of formula"
  set {st with rest := t, endByte := h.endByte}
  return h

private def pop : Parse String := return (← takeToken).text

private def consume (s : String) : Parse Unit := do
  let tok ← takeToken
  unless tok.text == s && (!symmetricBars.contains s || tok.role == .closing) do throw s!"expected '{s}'"

private def startsArg (t : Token) : Bool :=
  t.role == .opening || (t.role == .word && (ident t.text || t.text.toNat?.isSome || t.text == "Type*")) ||
    (t.role == .leading && t.text == "√")

private def ordinaryName (table : BookTable) (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) (text : String) (span : OperandSpan) :
    Read (Formula (Library.atScope scope) table Γ) := do
  let id ← Lexicon.check .publicName text
  if table.vocabulary.contains text then throw s!"phrase word '{text}' cannot stand alone as a name"
  match ← (Library.atScope scope).resolveWith scope idx id span with
  | .localVar i =>
    if h : (Γ.get i).visible && (Γ.get i).role == .data then return .var ⟨i,h⟩
    throw s!"a proof cannot be used as a formula variable: {text}"
  | .global h => return .global h id

private def subscriptIndex (table : BookTable) (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) (suffix : String) (span : OperandSpan) :
    Read (Formula (Library.atScope scope) table Γ) := do
  match parseSubscript suffix.toList with
  | some (.numeral n) => return .numeral n
  | some (.letter latin) => ordinaryName table scope Γ idx (String.singleton latin) span
  | none => throw s!"invalid list subscript '{suffix}'"

private def decoratedName (table : BookTable) (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) (text : String) (span : OperandSpan) :
    Read (Formula (Library.atScope scope) table Γ) := do
  if text.contains '.' then
    if let [stem, "val"] := text.splitOn "." then
      let split := span.startByte + stem.utf8ByteSize
      if let .ok (.var i) := ordinaryName table scope Γ idx stem ⟨span.startByte, split⟩ then
        return .finVal i
    return ← scope.rejectPath text
  let (stem, suffix) := splitSubscript text
  if !suffix.isEmpty then
    let split := span.startByte + stem.utf8ByteSize
    if let .ok (.var i) := ordinaryName table scope Γ idx stem ⟨span.startByte, split⟩ then
      if h : (Γ.get i.val).rangeFamily then
        return .select ⟨i, h⟩ (← subscriptIndex table scope Γ idx suffix ⟨split, span.endByte⟩)
  ordinaryName table scope Γ idx text span

private def atomName (table : BookTable) (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) (token : Token) :
    Read (Formula (Library.atScope scope) table Γ) := do
  let text := token.text
  if let some (l,r) ← compactProduct? text then
    let split := token.startByte + l.utf8ByteSize
    let left ← decoratedName table scope Γ idx l ⟨token.startByte, split⟩
    let right ← decoratedName table scope Γ idx r ⟨split, token.endByte⟩
    match left, right with
    | .select .., .select .. => return .compound text left right
    | _, _ => throw "both operands of a compact product must be range families"
  decoratedName table scope Γ idx text ⟨token.startByte, token.endByte⟩

/-- Resolve a binder before reading its body, and extend the index by it. A hidden, hygienic telescope
entry has no source spelling to capture. -/
private def freshBinder (scope : Scope) (idx : BinderIndex Γ) (s : String) :
    Read ((n : Ident) × BinderIndex ({name := n} :: Γ)) := do
  unless ident s && !s.contains '.' do throw s!"expected a binder name: {s}"
  let n ← Lexicon.check .binder s
  return ⟨n, ← idx.checkAndPush scope {name := n} (scope.site != .quotation)⟩

/-- Resolve the remaining names of a binder group in turn, each in the scope extended by the names
before it. `rev` holds the names resolved so far, newest first; the call ends in itself, so a group of
tens of thousands of names needs no stack. -/
private def freshBinders (scope : Scope) (Γ : Binders) :
    (rev : List Ident) → BinderIndex (bindNames Γ false rev.reverse) → List String →
    Read ((ns : List Ident) × BinderIndex (bindNames Γ false ns))
  | rev, idx, [] => pure ⟨rev.reverse, idx⟩
  | rev, idx, s :: rest => do
    let ⟨n, next⟩ ← freshBinder scope idx s
    have extended : {name := n} :: bindNames Γ false rev.reverse = bindNames Γ false (n :: rev).reverse := by
      rw [List.reverse_cons, bindNames_append]; rfl
    freshBinders scope Γ (n :: rev) (extended ▸ next) rest

/-- Check a list binder's names in turn as range families, each in the scope extended by the names
before it. The manifest's stems are indexed at most once for the whole list. -/
private def listBinders (scope : Scope) (idx : BinderIndex Γ) (names : List Ident) :
    Read (BinderIndex (bindNames Γ true names)) :=
  go (Thunk.mk fun _ => (Library.atScope scope).manifestStems scope) idx names
where
  go (stems : Thunk (SpellingMap (List String))) {Δ : Binders} :
      BinderIndex Δ → (rest : List Ident) → Read (BinderIndex (bindNames Δ true rest))
    | idx, [] => pure idx
    | idx, n :: rest => do
      go stems (← idx.checkAndPush scope {name := n, rangeFamily := true} (stems := stems)) rest

/-- The index for a binder group's body: the group's own index, or after a family domain, the list
check's. -/
private def bodyIndex (scope : Scope) (idx : BinderIndex Γ) (names : List Ident)
    (plain : BinderIndex (bindNames Γ false names)) : (family : Bool) → Read (BinderIndex (bindNames Γ family names))
  | false => pure plain
  | true => listBinders scope idx names

/-- Remove the nodes of the last `count` partial sums of an addition run that
began at `start`. Each addition in the run recorded its sum's node on entry to
the parser's continuation; the run's own operands begin later or are not
additions, because an addition at `start` would have continued the run. -/
private def absorbAdditions (start count : Nat) : List WrittenNode → List WrittenNode
  | [] => []
  | n :: rest =>
    if count > 0 && n.span.startByte == start && n.production == some (.binary .add) then
      absorbAdditions start (count - 1) rest
    else n :: absorbAdditions start count rest

/-- Only additions at this delimiter depth can supply displayed terms. -/
private inductive AddRun (lib : Library) (table : BookTable) (Γ : Binders) where
  | start
  | terms (earlierRev : List (Formula lib table Γ)) (last : Formula lib table Γ)
  | subtraction
  | marker

private def AddRun.next (r : AddRun lib table Γ) (op : InfixOp) (lhs rhs : Formula lib table Γ) :
    Read (AddRun lib table Γ) :=
  match op, r with
  | .add, .start => pure (.terms [lhs] rhs)
  | .add, .terms earlier last => pure (.terms (last :: earlier) rhs)
  | .add, other => pure other
  | .sub, .marker => throw "parentheses required between subtraction and an ellipsis"
  | .sub, _ => pure .subtraction
  | _, _ => pure .start

private def listClause (tokens : List String) : Bool :=
  [["and"], ["so"], ["thus"], ["hence"], ["showing"], ["which"], ["taking"], ["since"],
   ["then"], ["where"], ["for"], ["as", "desired"], ["a", "contradiction"], ["contradicting"],
   ["completing", "the", "proof"], ["proving", "that"]].any (fun words => ("," :: words).isPrefixOf tokens)

private structure Exterior where
  root : Option Group := none
  callHead : Bool := true
  transparent : Bool := false
  loose : Bool := false
  spine : List Group := []
  toEnd : Bool := false

private inductive Limit where | full | rightOf (group : Group) | primary

private def within (order : Precedence) (limit : Limit) (group : Group) : Bool :=
  match limit with
  | .full => true
  | .rightOf parent => order.permits group parent .right
  | .primary => false

-- Unlike Step 5, this parser keeps postfix, √ and application in one band.
-- Allow application-band prefixes in primary positions and use the grammar's
-- right association for equal fixed bands, including negative and negation.
private def prefixWithin (order : Precedence) (limit : Limit) (group : Group) : Bool :=
  let operand := if limit matches .primary then Limit.rightOf (.fixed .application) else limit
  within order operand group || match operand with
    | .rightOf (.fixed b) =>
      group == .fixed b && (b == .application || Grammar.fixedAssoc (Grammar.ofBand b) == .right)
    | _ => false

private def leftEdge (order : Precedence) (lhs : Exterior) (group : Group) (tight : Bool) : Read Unit := do
  unless lhs.root.all (fun g => order.permits g group .left) && !lhs.toEnd && lhs.spine.all (order.tighter · group) do
    throw "parentheses required at the left operand"
  if tight && lhs.loose then throw "parentheses required around a loosely spaced operand"

private def rightSpacing (rhs : Exterior) (tight : Bool) : Read Unit := do
  if tight && rhs.loose then throw "parentheses required around a loosely spaced operand"

private def rowStarts (table : BookTable) (next : Token) (afterField : Bool) :=
  let literal := Grammar.Literal.token next.text next.role
  let head := if afterField then Grammar.Head.afterHole literal else .initial literal
  (List.finRange table.rows.length).filter fun i => (table.rows.get i).head? == some head

private def assemble (i : Fin table.rows.length) (xs : List (Formula lib table Γ)) : Read (Formula lib table Γ) := do
  if h : xs.length == (table.rows.get i).pattern.arity then
    if ordinary : (table.rows.get i).pattern.ordinary then
      return .book i ordinary (← (table.rows.get i).meaning.resolve Γ) (fun j => xs.get (j.cast (eq_of_beq h).symm))
    throw "a generator requires a scoped body"
  throw "incorrect number of expression fields in row"

@[noinline]
private def parsePartLabel : Parse String := do
  consume "("
  let mut text := ""
  let mut prevHyphen := false
  for _ in [:(← get).rest.length] do
    let some tok ← peekToken | throw "unclosed part label"
    if tok.text == ")" then break
    if tok.role == .word || tok.text == "-" then
      discard takeToken
      if text.isEmpty then text := tok.text
      else if tok.text == "-" || prevHyphen then text := text ++ tok.text
      else text := text ++ " " ++ tok.text
      prevHyphen := tok.text == "-"
    else
      throw s!"unexpected token '{tok.text}' in part label"
  if text.isEmpty then throw "empty part label"
  consume ")"
  return text

-- A symmetric bar can open a new argument or close the current field.
private abbrev Stops := List (String × TokenRole)

@[noinline]
private def parseFollowingHold (readItem : Stops → Parse (Formula lib table Γ))
    (stops : Stops) : Parse (Formula lib table Γ) := do
  consume "following"
  consume "hold"
  consume ":"
  let firstLabel ← parsePartLabel
  let first ← readItem ((";", .separator) :: stops)
  let mut seen := [firstLabel]
  let mut itemsRev : List (Formula lib table Γ) := []
  for _ in [:(← get).rest.length] do
    if (← peek) != ";" then break
    consume ";"
    if (← peek) == "and" then consume "and"
    let label ← parsePartLabel
    if seen.contains label then throw s!"duplicate part label '({label})'"
    seen := label :: seen
    itemsRev := (← readItem ((";", .separator) :: stops)) :: itemsRev
  return .conjunctionList first (itemsRev.foldl (fun acc x => Entries.cons x acc) Entries.nil)

private def scanCommaBinders : List Token → Option (List Token × List Token)
  | t :: rest =>
    if t.role == .word && ident t.text then go [t] rest else none
  | [] => none
where
  go (acc : List Token) : List Token → Option (List Token × List Token)
    | comma :: t :: rest =>
      if comma.text == "," && t.role == .word && ident t.text then go (t :: acc) rest
      else if [":", "∈"].contains comma.text then some (acc.reverse, comma :: t :: rest)
      else none
    | [sep] => if [":", "∈"].contains sep.text then some (acc.reverse, [sep]) else none
    | [] => none

@[noinline]
private def parseQuantifier (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) (token : String) (stops : Stops)
    (read : {Δ : Binders} → BinderIndex Δ → Limit → Stops → Parse (Formula (Library.atScope scope) table Δ × Exterior))
    (wordForm : Bool := false) :
    Parse (Formula (Library.atScope scope) table Γ) := do
  let remaining : List Token := (← get).rest
  let (names, rest) : List Token × List Token := match (if wordForm then scanCommaBinders remaining else none) with
    | some pair => pair
    | none => remaining.span (fun t => t.role == .word && ident t.text)
  let first :: tail := names.map (·.text) | throw "expected a binder name"
  let ⟨first, firstIdx⟩ ← liftM (freshBinder scope idx first)
  let ⟨ns, plain⟩ ← liftM (freshBinders scope ({name := first} :: Γ) [] firstIdx tail)
  modify fun st => {st with rest, endByte := names.getLast?.map (·.endByte) |>.getD st.endByte}
  let sep := if token == "fun" then "↦" else ","
  let mut dom : Option (Formula (Library.atScope scope) table Γ ×
      ((source : BindingDomain) × BinderIndex (bindNames Γ source.isFamily (first :: ns)))) := none
  if [":", "∈"].contains (← peek) then
    let membership := (← pop) == "∈"
    let (t, _) ← read (Δ := Γ) idx .full [(sep, .separator)]
    let source := if membership then BindingDomain.membership else .typed t.rangeDomain
    dom := some (t, ⟨source, ← liftM (bodyIndex scope idx (first :: ns) plain source.isFamily)⟩)
  consume sep
  let k : Binding := if token == "fun" then .lambda else if token == "∀" then .all else .exists_
  match dom with
  | some (t, ⟨source, bodyIdx⟩) =>
    let (body, _) ← read (Δ := bindNames Γ source.isFamily (first :: ns)) bodyIdx .full stops
    pure (.bind k first ns t source body)
  | none =>
    let (body, _) ← read (Δ := bindNames Γ false (first :: ns)) plain .full stops
    pure (.bindInferred k first ns body)

@[noinline]
private def parseBigOp (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) (token : String) (stops : Stops)
    (read : {Δ : Binders} → BinderIndex Δ → Limit → Stops → Parse (Formula (Library.atScope scope) table Δ × Exterior)) :
    Parse (Formula (Library.atScope scope) table Γ × Exterior) := do
  unless scope.activeScopes.contains `BigOperators do throw "BigOperators is out of scope"
  let op : BigOp := if token == "∏" || token == "∏_{" then .product else .sum
  let ⟨n, bodyIdx⟩ ← liftM (freshBinder scope idx (← pop))
  let header : Formula _ table ({name := n} :: Γ) → Formula _ table Γ ← do
    if token == "∑_{" || token == "∏_{" then
      consume "="
      let (lo, _) ← read (Δ := Γ) idx .full [("}^{", .separator)]
      consume "}^{"
      let (hi, _) ← read (Δ := Γ) idx .full [("}", .closing)]
      consume "}"
      pure (.bounded op n (← liftM lo.checkedEndpoint) (← liftM hi.checkedEndpoint))
    else
      let kind := match ← peek with
        | ":" => some GeneratorDomain.typed | "∈" => some .members | _ => none
      if let some kind := kind then
        consume kind.token
        let (d, _) ← read (Δ := Γ) idx .full [(",", .separator)]
        consume ","
        pure (.bigOver op n kind d)
      else consume "," *> pure (.big op n)
  let (body, ext) ← read (Δ := {name := n} :: Γ) bodyIdx (.rightOf (.fixed .generator)) stops
  let surface : Exterior := {root := some (.fixed .generator), callHead := false, spine := .fixed .generator :: ext.spine, toEnd := ext.toEnd}
  pure (header body, surface)

mutual
  private def parseAt (table : BookTable) (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) : Nat → Limit → Stops →
      Parse (Formula (Library.atScope scope) table Γ × Exterior)
    | 0, _, _ => liftM Search.exhausted
    | fuel+1, limit, stops => do
      let firstToken ← takeToken
      let token := firstToken.text
      if table.generators.contains token && Tokens.generatorHeader Token.text Token.gapBefore (·.role == .word) (← get).rest then
        unless firstToken.role == (if ["∑", "∏"].contains token then .separator else .leading) do
          throw "generator needs a prefix header"
        consume "["
        let mut gaps := #[← nextGap]
        let ⟨n, bodyIdx⟩ ← liftM (freshBinder scope idx (← pop))
        gaps := gaps.push (← nextGap)
        consume "←"
        gaps := gaps.push (← nextGap)
        let (source, _) ← parseAt table scope Γ idx fuel .full [(":", .separator), ("]", .closing)]
        let mut top := none
        if (← peek) == ":" then
          gaps := gaps.push (← nextGap)
          consume ":"
          gaps := gaps.push (← nextGap)
          top := some (← parseAt table scope Γ idx fuel .full [("]", .closing)]).1
        gaps := gaps.push (← nextGap)
        consume "]"
        gaps := gaps.push (← nextGap)
        let (body, ext) ← parseAt table scope ({name := n} :: Γ) bodyIdx fuel (.rightOf (.fixed .generator)) stops
        let ⟨form, args⟩ : (k : DomainForm) × (Fin k.count → Formula _ table Γ) := match top with
          | none => ⟨.collection, fun _ => source⟩
          | some hi => ⟨.interval, fun i => if i.val == 0 then source else hi⟩
        let some row := (List.finRange table.rows.length).find? (fun i => (table.rows.get i).pattern.sameShape (.big token form))
          | throw s!"no {repr form} generator at {token}"
        unless table.spacings[row].contains gaps.toList do throw "unadmitted generator spacing"
        if h : (table.rows.get row).pattern = .big token form then
          let tree := Formula.generator row (← liftM ((table.rows.get row).meaning.resolve Γ)) token form h args n body
          return ← parseRest table scope Γ idx firstToken.startByte fuel limit stops tree
            {root := some (.fixed .generator), callHead := false, spine := .fixed .generator :: ext.spine, toEnd := ext.toEnd}
        throw "inconsistent generator shape"
      if (← get).wordQuantifierEnds.contains firstToken.startByte then
        throw s!"byte {firstToken.startByte}: word quantifier is unavailable in this reader"
      let leading := rowStarts table firstToken false
      let fixed : Parse _ := do
        let mut surface : Exterior := {}
        let atom : Formula (Library.atScope scope) table Γ ← match token with
          | "the" => do
            if (← peek) == "list" then
              unless within table.order limit (.fixed .arrow) do throw "parentheses required around a list in this operand"
              consume "list"
              surface := {toEnd := true, callHead := false}
              pure (.segmentList (← parseSegments table scope Γ idx fuel stops []))
            else if (← peek) == "following" then
              unless limit matches .full do throw "parentheses required around 'the following hold:' in this operand"
              surface := {toEnd := true, callHead := false}
              parseFollowingHold (fun s => (·.1) <$> parseAt table scope Γ idx fuel .full s) stops
            else liftM (atomName table scope Γ idx firstToken)
          | "[" | "![" => do
            if (← peek) == "]" then consume "]" *> pure (.explicitList .nil)
            else pure (.explicitList (← parseItems table scope Γ idx fuel "]"))
          | "{" => do
            let (lo, _) ← parseAt table scope Γ idx fuel .full [(",", .separator)]
            consume ","
            consume "…"
            consume ","
            let (hi, _) ← parseAt table scope Γ idx fuel .full [("}", .closing)]
            consume "}"
            pure (.range (← liftM lo.checkedEndpoint) (← liftM hi.checkedEndpoint))
          | "(" => do
            let (e, _) ← parseAt table scope Γ idx fuel .full [(",", .separator), (":", .separator), (")", .closing)]
            if (← peek) == "," then
              let mut fields := [e]
              for _ in [:(← get).rest.length] do
                if (← peek) != "," then break
                consume ","
                fields := (← parseAt table scope Γ idx fuel .full [(",", .separator), (")", .closing)]).1 :: fields
              consume ")"
              let last :: preceding := fields | throw "empty tuple"
              pure (preceding.foldl (fun tail head => Formula.pair head tail) last)
            else if (← peek) == ":" then
              consume ":"
              let (t, _) ← parseAt table scope Γ idx fuel .full [(")", .closing)]
              consume ")"
              pure (.ascribe e t)
            else
              consume ")"
              surface := {transparent := true}
              pure e
          | "‖" | "⟨" => do
            let close := if token == "‖" then "‖" else "⟩"
            let (e, _) ← parseAt table scope Γ idx fuel .full [(close, .closing)]
            consume close
            pure (.unary (if token == "‖" then .norm else .constructor) e)
          | "√" | "¬" | "-" => do
            unless firstToken.role == .leading do throw s!"expected prefix {token}"
            let (op, band) : UnaryOp × Band := match token with
              | "√" => (.sqrt, .application)
              | "¬" => (.negation, .negation)
              | _ => (.negative, .negative)
            let g := Group.fixed band
            let (a, ext) ← parseAt table scope Γ idx fuel (if token == "√" then .primary else .rightOf g) stops
            liftM (rightSpacing ext (!firstToken.gapAfter))
            surface := {root := some g, callHead := false, loose := firstToken.gapAfter, spine := ext.spine, toEnd := ext.toEnd}
            pure (.unary op a)
          | "∀" | "∃" | "fun" => do
            surface := {toEnd := true, callHead := false}
            parseQuantifier scope Γ idx token stops (fun idx' lim st => parseAt table scope _ idx' fuel lim st)
          | "for" | "For" => do
            if (← peek) == "all" then
              consume "all"
              surface := {toEnd := true, callHead := false}
              parseQuantifier scope Γ idx "∀" stops (fun idx' lim st => parseAt table scope _ idx' fuel lim st) true
            else liftM (atomName table scope Γ idx firstToken)
          | "∑" | "∏" | "∑_{" | "∏_{" => do
            let (expr, ext) ← parseBigOp scope Γ idx token stops (fun idx' lim st => parseAt table scope _ idx' fuel lim st)
            surface := ext
            pure expr
          | "Type*" => pure (.typeStar ((← get).rest.countP (·.text == "Type*")))
          | s => do
            if let some n := s.toNat? then pure (.numeral n)
            else if ident s then liftM (atomName table scope Γ idx firstToken)
            else throw s!"no leading row for '{s}'"
        parseRest table scope Γ idx firstToken.startByte fuel limit stops atom surface
      if leading.isEmpty then fixed
      else alternatives [do
        let (e, ext) ← parseBook table scope Γ idx fuel leading false stops [] firstToken
        -- Only the completed operand must fit the limit. With direct edges
        -- B > ∧ and ∧ > ∨, the root of † Q ∧ R is ∧ even without B > ∨.
        let (e, ext) ← parseRest table scope Γ idx firstToken.startByte fuel limit stops e ext
        if let some g := ext.root then
          unless prefixWithin table.order limit g do throw "parentheses required around a book prefix in this operand"
        return (e, ext), fixed]

  private def parseSegments (table : BookTable) (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) : Nat → Stops →
      List (Formula (Library.atScope scope) table Γ) → Parse (Segments (Library.atScope scope) table Γ)
    | 0, _, _ => liftM Search.exhausted
    | fuel+1, stops, earlier => do
      let (t, _) ← parseAt table scope Γ idx fuel .full [(",", .separator)]
      consume ","
      if (← peek) != "…" then return ← parseSegments table scope Γ idx fuel stops (t :: earlier)
      consume "…"; consume ","
      let (finalTerm, _) ← parseAt table scope Γ idx fuel .full
        ([(",", .separator), ("is", .word), ("are", .word), ("has", .word)] ++ stops)
      let leading := earlier.foldl (fun xs x => Entries.cons x xs) Entries.nil
      if (← peek) == "," && !listClause ((← get).rest.map (·.text)) then
        consume ","
        return .cons leading t finalTerm (← parseSegments table scope Γ idx fuel stops [])
      return .last leading t finalTerm

  private def parseItems (table : BookTable) (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) : Nat → String →
      Parse (Entries (Library.atScope scope) table Γ)
    | 0, _ => liftM Search.exhausted
    | fuel+1, close => do
      let (first, _) ← parseAt table scope Γ idx fuel .full [(",", .separator), (close, .closing)]
      if (← peek) == close then consume close *> pure (.cons first .nil)
      else do
        consume ","
        return .cons first (← parseItems table scope Γ idx fuel close)

  private def parseRest (table : BookTable) (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) (start : Nat) : Nat → Limit → Stops →
      Formula (Library.atScope scope) table Γ → Exterior → (run : AddRun (Library.atScope scope) table Γ := .start) → Parse (Formula (Library.atScope scope) table Γ × Exterior)
    | 0, _, _, _, _, _ => liftM Search.exhausted
    | fuel+1, limit, stops, lhs, surface, run => do
      modify fun st => {st with nodes := ⟨⟨start, st.endByte⟩,
        if surface.transparent then none else some lhs.production⟩ :: st.nodes}
      let some next ← peekToken | return (lhs, surface)
      let token := next.text
      let tight := !next.gapBefore && !next.gapAfter
      let infixOp := hostInfix.find? (fun o => next.role == .binary && o.token == token)
      let canApply := within table.order limit (.fixed .application) &&
        (startsArg next || !(rowStarts table next false).isEmpty)
      let fixed : Parse _ := do
        if next.role == .superscript then
          let op ← match token with
            | "⁻¹" => pure UnaryOp.inverse
            | "²" => pure UnaryOp.square
            | _ => throw s!"unknown superscript {token}"
          liftM (leftEdge table.order surface (.fixed .application) true)
          discard takeToken
          return ← parseRest table scope Γ idx start fuel limit stops (.unary op lhs) {}
        if token == "(" && !next.gapBefore && surface.callHead then
          consume "("
          let (first, _) ← parseAt table scope Γ idx fuel .full [(",", .separator), (")", .closing)]
          let mut more := #[]
          for _ in [:(← get).rest.length] do
            if (← peek) != "," then break
            consume ","
            more := more.push (← parseAt table scope Γ idx fuel .full [(",", .separator), (")", .closing)]).1
          consume ")"
          let tree := Formula.call lhs first more.size (fun i => more[i])
          return ← parseRest table scope Γ idx start fuel limit stops tree {}
        if token == "+ ⋯ +" && next.role != .binary then
          throw s!"byte {next.startByte}: invalid operator spacing at '{token}'"
        if token == "+ ⋯ +" then
          let g := Group.fixed .addition
          unless within table.order limit g do return (lhs, surface)
          liftM (leftEdge table.order surface g tight)
          let (pre, first) ← match run with
            | .start => pure (Entries.nil, lhs)
            | .terms earlier last =>
              -- The run's partial sums become displayed terms, not written operands.
              modify fun st => {st with nodes := absorbAdditions start earlier.length st.nodes}
              pure (earlier.foldl (fun xs x => Entries.cons x xs) .nil, last)
            | .subtraction | .marker => throw "parentheses required between ellipsis markers or subtraction"
          consume token
          let (rhs, ext) ← parseAt table scope Γ idx fuel (.rightOf g) stops
          liftM (rightSpacing ext tight)
          return ← parseRest table scope Γ idx start fuel limit stops (.ellipsis pre first rhs)
            {root := some g, callHead := false, loose := next.gapBefore, spine := ext.spine, toEnd := ext.toEnd} .marker
        if token == "→" && next.role == .binary then
          let g := Group.fixed .arrow
          unless within table.order limit g do return (lhs, surface)
          liftM (leftEdge table.order surface g tight)
          consume token
          let (rhs, ext) ← parseAt table scope (implicationBinder :: Γ) (idx.push implicationBinder) fuel (.rightOf g) stops
          liftM (rightSpacing ext tight)
          return ← parseRest table scope Γ idx start fuel limit stops (.arrow lhs rhs)
            {root := some g, callHead := false, loose := next.gapBefore, spine := ext.spine, toEnd := ext.toEnd}
        if let some op := infixOp then
          unless within table.order limit op.group do return (lhs, surface)
          liftM (leftEdge table.order surface op.group tight)
          consume token
          let (rhs, ext) ← parseAt table scope Γ idx fuel (.rightOf op.group) stops
          liftM (rightSpacing ext tight)
          parseRest table scope Γ idx start fuel limit stops (.binary op lhs rhs)
            {root := some op.group, callHead := false, loose := next.gapBefore, spine := ext.spine, toEnd := ext.toEnd} (← liftM (run.next op lhs rhs))
        else if canApply then
          unless next.gapBefore do throw s!"byte {next.startByte}: application requires a space"
          liftM (leftEdge table.order surface (.fixed .application) false)
          let (arg, ext) ← parseAt table scope Γ idx fuel .primary stops
          parseRest table scope Γ idx start fuel limit stops (selected lhs arg)
            {root := some (.fixed .application), callHead := false, loose := next.gapBefore, spine := ext.spine, toEnd := ext.toEnd}
        else return (lhs, surface)
      let allowed := (rowStarts table next true).filter fun i => within table.order limit (table.rows.get i).group
      let trailing : Parse _ := do
        discard takeToken
        let (e, ext) ← parseBook table scope Γ idx fuel allowed true stops [lhs] next
        if let some g := ext.root then liftM (leftEdge table.order surface g tight)
        parseRest table scope Γ idx start fuel limit stops e ext
      -- A matching literal can end the field or continue it. When the limit
      -- rules out application, trying it would just duplicate the stop.
      if stops.contains (token, next.role) then
        let inner := infixOp.isSome || canApply
        alternatives <| [pure (lhs, surface)] ++ (if inner then [fixed] else []) ++
          (if allowed.isEmpty then [] else [trailing])
      else if allowed.isEmpty then fixed else alternatives [trailing, fixed]

  private def parseBook (table : BookTable) (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) : Nat → List (Fin table.rows.length) →
      Bool → Stops → List (Formula (Library.atScope scope) table Γ) → Token →
      Parse (Formula (Library.atScope scope) table Γ × Exterior)
    | 0, _, _, _, _, _ => liftM Search.exhausted
    | fuel+1, indices, afterField, stops, initial, literal => do
      alternatives <| indices.map fun i => do
        let row := table.rows.get i
        let .pieces ps := row.pattern | throw "expected a row of expression fields"
        let remaining := ps.drop (if afterField then 2 else 1)
        let mut gaps := if afterField then #[literal.gapBefore] else #[]
        let mut xs := initial
        let mut lastExterior : Exterior := {}
        let mut lastLiteral := literal
        for (piece, pos) in remaining.zipIdx do
          gaps := gaps.push (← nextGap)
          match piece with
          | .literal s r =>
            let some t ← peekToken | throw s!"expected '{s}' in {row.owner}"
            unless t.text == s && t.role == r do throw s!"expected '{s}' in {row.owner}"
            lastLiteral ← takeToken
          | .field _ =>
            -- Only a field at the open end can reach the enclosing stops.
            let (limit, fieldStops) := match remaining[pos+1]? with
              | some (.literal s r) => (Limit.full, [(s, r)])
              | _ => (.rightOf row.group, stops)
            let (e, ext) ← parseAt table scope Γ idx fuel limit fieldStops
            xs := xs ++ [e]
            lastExterior := ext
        unless table.spacings[i].contains gaps.toList do throw s!"unadmitted spacing at {row.owner}"
        let e ← liftM (assemble i xs)
        let openEnd := ps.getLast?.any Piece.isField
        if openEnd && (lastLiteral.role == .leading || lastLiteral.role == .binary) then
          liftM (rightSpacing lastExterior (!lastLiteral.gapAfter))
        let ext : Exterior := if afterField || openEnd then
          {root := some row.group, callHead := ps.getLast?.any (fun | .literal _ .trailing => true | _ => false),
           loose := gaps.any id,
           spine := if openEnd then lastExterior.spine else [], toEnd := openEnd && lastExterior.toEnd}
          else {}
        return (e, ext)
end

/-! ## Uniqueness, Parenthesis Stability, and Entry Points -/

/-- One complete parse of a formula together with its winning token stream and recorded node log. -/
structure Reading (lib : Library) (table : BookTable) (Γ : Binders) where
  formula : Formula lib table Γ
  tokens : List Token
  nodes : List WrittenNode

private def Reading.owners (r : Reading lib table Γ) : List Name :=
  r.nodes.filterMap fun step => match step.production with
    | some (.book owner) | some (.generator owner _) => some owner
    | _ => none

/-- Trials from one lexical assignment share its tokens. The parser numbers assignments locally.
Different assignments may still have equal token lists. The node log is newest first. -/
private structure CompleteTrial (lib : Library) (table : BookTable) (Γ : Binders) where
  formula : Formula lib table Γ
  assignment : Nat
  tokens : List Token
  nodes : List WrittenNode

private def CompleteTrial.reading (t : CompleteTrial lib table Γ) : Reading lib table Γ :=
  ⟨t.formula, t.tokens, t.nodes.reverse⟩

/-- A compound is one token, but both equality and hashing visit all its spans. -/
private def tokenWeight (tokens : List Token) : Nat :=
  tokens.foldl (fun cost t => cost + Insertion.blocks t.text.utf8ByteSize + t.components.length) 0

/-- Name hashes are cached. Equality can still visit each component and its contents. -/
private def nameSize (name : Name) : Nat := go name 0
where
  go : Name → Nat → Nat
    | .anonymous, size => size
    | .str pre s, size => go pre (size + 1 + s.utf8ByteSize)
    | .num pre n, size => go pre (size + 1 + n.log2 / 8)

/-- Extra work beyond the node itself. At 20,653 subscripts a binder cost
7,401 ns per byte against 11,096 ns per atom trial. Count every component
and byte. Decimal digits cost 3,183 ns each, so count each additional byte
of magnitude (about 2.4 digits). A fixed owner's first block fits in the node charge. -/
private def nodePayload (nodes : List WrittenNode) : Nat :=
  nodes.foldl (fun cost node => cost + match node.production with
    | some (.binder _ _ names) => names.foldl (fun n name => n + binderCost name) 0
    | some (.big _ name _) | some (.bounded _ name) => binderCost name
    | some (.generator owner name) => ownerCost owner + binderCost name
    | some (.book owner) | some (.constant owner) => ownerCost owner
    | some (.numeral n) => n.log2 / 8
    | _ => 0) 0
where
  binderCost (name : Name) := max 1 (nameSize name)
  ownerCost (name : Name) := Insertion.blocks (nameSize name) - 1

private def nodeWeight (nodes : List WrittenNode) : Nat :=
  nodes.length + nodePayload nodes

private def CompleteTrial.same (a b : CompleteTrial lib table Γ) : SearchWork Bool := do
  Search.spend (1 + nodeWeight a.nodes)
  if a.assignment != b.assignment then
    Search.spend (tokenWeight a.tokens)
    unless a.tokens == b.tokens do return false
  return a.nodes == b.nodes

/-- A single distinct reading needs only a comparison with its representative. Once two differ,
index by tokens and productions, testing full equality in each bucket. Only survivors reverse their
logs. Trials arrive in assignment order, so one token hash serves that assignment's whole run. -/
private def distinctReadings (trials : List (CompleteTrial lib table Γ)) :
    SearchWork (List (Reading lib table Γ)) := do
  let first :: rest := trials | return []
  findSecond first rest
where
  indexed (xs : List (CompleteTrial lib table Γ)) : SearchWork (List (Reading lib table Γ)) := do
    let mut seen : Std.HashMap UInt64 (List (CompleteTrial lib table Γ)) := {}
    let mut previous : Option (Nat × UInt64) := none
    let mut kept := []
    for t in xs do
      Search.spend (1 + nodeWeight t.nodes)
      let tokenHash ← if let some (_, h) := previous.filter (·.1 == t.assignment) then
          pure h
        else do
          Search.spend (tokenWeight t.tokens)
          pure (hash t.tokens)
      previous := some (t.assignment, tokenHash)
      let fingerprint := mixHash tokenHash (hash t.nodes)
      let bucket := seen[fingerprint]?.getD []
      unless ← bucket.anyM t.same do
        seen := seen.insert fingerprint (t :: bucket)
        kept := t.reading :: kept
    return kept.reverse
  findSecond (first : CompleteTrial lib table Γ) :
      List (CompleteTrial lib table Γ) → SearchWork (List (Reading lib table Γ))
    | [] => return [first.reading]
    | t :: rest => do
      if ← t.same first then findSecond first rest else indexed (first :: t :: rest)

/-- Only complete derivations count. The enclosing admission and insertion
checks use this grammar directly and never invoke either check recursively. -/
private def completeReadings (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) (text : String) (table : BookTable) :
    Search (List (Reading (Library.atScope scope) table Γ)) := do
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
  return distinct

/-- The scoped production and original-token intervals survive transparent
group erasure. Distinct calls, binders and book rows cannot compare equal
merely because their expanded kernel terms agree. -/
private def Reading.signature (r : Reading lib table Γ) (pos : Nat → Read Nat) :
    Read (List (String × TokenRole × OperandSpan) × List WrittenNode) := do
  let tokens ← r.tokens.filterMapM fun t => do
    let first ← pos t.startByte
    let last ← pos t.endByte
    return if first == last then none else some (t.text, t.role, ⟨first, last⟩)
  let nodes ← r.nodes.filterMapM fun node => do
    if node.production.isNone then return none
    return some {node with span := ⟨← pos node.span.startByte, ← pos node.span.endByte⟩}
  return (tokens, nodes)

/-- P(T) retains all the original trivia. Offer a spelling only after the
ordinary grammar has recovered the same productions and original tokens. -/
private def selection (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) (text : String) (table : BookTable)
    (r : Reading (Library.atScope scope) table Γ) : SearchWork (Option String) := do
  Search.spend (1 + tokenWeight r.tokens + nodeWeight r.nodes)
  let intervals := (r.nodes.map (·.span)).eraseDupsHashed
  let .ok s ← (Insertion.chargedInsert text (intervals.map (·, 2))).run | return none
  let .ok [selected] ← (completeReadings scope Γ idx s.text table).run | return none
  return do
    guard ((← (selected.signature s.original).toOption) == (← (r.signature pure).toOption))
    return s.text

/-- Parses `text` and requires exactly one complete reading; on ambiguity, locates the first
differing span and prints candidate disambiguated spellings. -/
private def parseReadingWith (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) (text : String) (table : BookTable) :
    Search (Reading (Library.atScope scope) table Γ) := do
  match ← completeReadings scope Γ idx text table with
  | [r] => return r
  | a :: b :: more =>
    let diff := (a.nodes.zip b.nodes).find? fun (left, right) => left != right
    let atSite := diff.elim "" fun (l, r) =>
      s!" at bytes {min l.span.startByte r.span.startByte}–{max l.span.endByte r.span.endByte}"
    let choices ← liftM <| (a :: b :: more).filterMapM (m := SearchWork) (selection scope Γ idx text table)
    let repairs := String.join (choices.map fun s => "\n  " ++ s)
    throw s!"ambiguous complete readings{atSite}, rows {a.owners} and {b.owners}; parentheses required{repairs}"
  | [] => throw "no complete reading"

/-- `parseReadingWith` against a fresh index of `Γ`. -/
def parseReading (scope : Scope) (Γ : Binders) (text : String) (table : BookTable) :
    Search (Reading (Library.atScope scope) table Γ) :=
  parseReadingWith scope Γ (BinderIndex.ofBinders Γ) text table

/-- Adding a pair to a tight run already containing two transparent pairs
contracts at the same interval. This includes grouping either existing pair. -/
def uncheckedIntervals (nodes : List WrittenNode) : List OperandSpan := Id.run do
  let groups := Std.HashSet.ofList ((nodes.filter (·.production.isNone)).map (·.span))
  let contains := fun (i : OperandSpan) (n : Nat) =>
    n ≤ i.startByte && groups.contains ⟨i.startByte-n, i.endByte+n⟩
  return (nodes.map (·.span)).eraseDupsHashed.filter fun i =>
    !(contains i 1 && contains i 2 ||
      groups.contains i && (contains i 1 || groups.contains ⟨i.startByte+1, i.endByte-1⟩))

private def checkInsertions (intervals : List OperandSpan) (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ)
    (text : String) (table : BookTable) (reading : Reading (Library.atScope scope) table Γ) : Search Unit := do
  let original ← reading.signature pure
  Insertion.every text intervals fun spelling => do
    let rival ← ExceptT.adapt (fun e =>
      s!"parentheses at a written operand change the reading: {spelling.text}: {e}") (parseReadingWith scope Γ idx spelling.text table)
    -- The spelling already paid for the walk. Keep the item floor for dense
    -- spellings, and charge variable payloads in full before comparing.
    let walk := Insertion.blocks (tokenWeight rival.tokens + rival.nodes.length)
    let paid := Insertion.blocks spelling.text.utf8ByteSize
    Search.spend (nodePayload rival.nodes + (walk - paid))
    unless (← rival.signature spelling.original) == original do
      throw s!"parentheses change the production or its written operands: {spelling.text}, {reading.owners} and {rival.owners}"

def checkOperandInsertions (scope : Scope) (Γ : Binders) (text : String) (table : BookTable)
    (reading : Reading (Library.atScope scope) table Γ) : Search Unit :=
  checkInsertions (reading.nodes.map (·.span)).eraseDupsHashed scope Γ (BinderIndex.ofBinders Γ) text table reading

mutual
private def Formula.checkCompounds (allowed : Bool) : Formula lib table Γ → Read Unit
  | .compound _ a b => do
    unless allowed do throw "a compact product needs a bounded body or ellipsis operand"
    a.checkCompounds allowed *> b.checkCompounds allowed
  | .bounded _ _ _ _ b => b.checkCompounds true
  | .ellipsis pre a b => pre.checkCompounds true *> a.checkCompounds true *> b.checkCompounds true
  | .arrow a b => a.checkCompounds allowed *> b.checkCompounds allowed
  | .select _ a | .unary _ a | .big _ _ a | .bindInferred _ _ _ a => a.checkCompounds allowed
  | .app a b | .binary _ a b | .ascribe a b | .pair a b =>
    a.checkCompounds allowed *> b.checkCompounds allowed
  | .bigOver _ _ _ s b | .bind _ _ _ s _ b => s.checkCompounds allowed *> b.checkCompounds allowed
  | .call f a n args => f.checkCompounds allowed *> a.checkCompounds allowed *>
      (List.finRange n).forM (fun j => (args j).checkCompounds allowed)
  | .book i _ _ f => (List.finRange (table.rows.get i).pattern.arity).forM (fun j => (f j).checkCompounds allowed)
  | .generator _ _ _ k _ f _ b =>
      (List.finRange k.count).forM (fun j => (f j).checkCompounds allowed) *> b.checkCompounds allowed
  | .explicitList xs => xs.checkCompounds allowed
  | .segmentList xs => xs.checkCompounds
  | .conjunctionList a rest => a.checkCompounds allowed *> rest.checkCompounds allowed
  | .var _ | .finVal _ | .global .. | .numeral _ | .range .. | .typeStar _ => pure ()

private def Entries.checkCompounds (allowed : Bool) : Entries lib table Γ → Read Unit
  | .nil => pure ()
  | .cons x xs => x.checkCompounds allowed *> xs.checkCompounds allowed

private def Segments.checkCompounds : Segments lib table Γ → Read Unit
  | .last pre a b => pre.checkCompounds true *> a.checkCompounds true *> b.checkCompounds true
  | .cons pre a b rest =>
    pre.checkCompounds true *> a.checkCompounds true *> b.checkCompounds true *> rest.checkCompounds
end

/-- Public formula parser: enforces unique parsing (`parseReading`), checks parenthesis stability
when active rows are not `Insertion.separated`, checks compact-product placement, and builds the
`OperandTree`. -/
def parse (scope : Scope) (Γ : Binders) (text : String) (table : BookTable := .empty) :
    Search (ParsedFormula (Library.atScope scope) table Γ) := do
  let idx := BinderIndex.ofBinders Γ
  let reading ← parseReadingWith scope Γ idx text table
  unless Insertion.separated table reading.tokens do
    checkInsertions (uncheckedIntervals reading.nodes) scope Γ idx text table reading
  reading.formula.checkCompounds false
  return ⟨reading.formula, ← operandTree reading.tokens reading.nodes⟩

def parseFormula (scope : Scope) (Γ : Binders) (text : String) (table : BookTable := .empty) :
    FormulaRead (ParsedFormula (Library.atScope scope) table Γ) :=
  liftM (parse scope Γ text table)

/-! ## List-Binder Clause Parsers and Formula Utilities -/

/-- Parsed endpoints (`x₁, …, xₙ`) of a list-binder introduction, sharing a fresh list `stem`. -/
structure ListEndpoints (Γ : Binders) where
  private mk ::
  stem : Ident
  lo : Endpoint Γ
  hi : Endpoint Γ
  lowerSpan : OperandSpan
  upperSpan : OperandSpan

private def listEndpoints (scope : Scope) (Γ : Binders) (idx : BinderIndex Γ) :
    Parse ((ep : ListEndpoints Γ) × BinderIndex ({name := ep.stem, rangeFamily := true} :: Γ)) := do
  let lowToken ← takeToken
  let (first, lo) := splitSubscript lowToken.text
  consume ","
  consume "…"
  consume ","
  let highToken ← takeToken
  let (last, hi) := splitSubscript highToken.text
  unless ident first && first == last do throw "a list binder needs the same stem on both endpoints"
  let ⟨stem, _⟩ ← liftM (freshBinder scope idx first)
  let family ← liftM (listBinders scope idx [stem])
  let lower := ⟨lowToken.startByte + first.utf8ByteSize, lowToken.endByte⟩
  let upper := ⟨highToken.startByte + last.utf8ByteSize, highToken.endByte⟩
  let endpoints : ListEndpoints Γ := ⟨stem, ← liftM (subscriptIndex .empty scope Γ idx lo lower >>= Formula.endpoint),
    ← liftM (subscriptIndex .empty scope Γ idx hi upper >>= Formula.endpoint), lower, upper⟩
  return ⟨endpoints, family⟩

private def sentenceRead (parser : Parse α) (tokens : List Token)
    (ends : Std.HashMap Nat Nat) (complete : List Token → Bool) : Search (α × List Token) := do
  let trials ← liftM <| parser.trials {rest := tokens, wordQuantifierEnds := ends}
  let valid := trials.filterMap fun (r, c) => if complete c.rest then r.toOption.map (·, c.rest) else none
  match valid with
  | [one] => return one
  | [] => throw ((trials.findSome? (fun (r, _) => match r with | .error e => some e | .ok _ => none)).getD "unexpected continuation of list binder")
  | _ => throw "ambiguous list binder"

private def sentenceTokens (text : String) : Search (List Token × Std.HashMap Nat Nat) := do
  let (ends, readings) ← Tokens.readFormula text [] [] []
  let [tokens] := readings | throw "ambiguous list binder tokens"
  return (tokens, ends)

def parseListBinderEndpoints (scope : Scope) (Γ : Binders) (text : String) : Search (ListEndpoints Γ) := do
  let (tokens, ends) ← sentenceTokens text
  return (← sentenceRead (listEndpoints scope Γ (BinderIndex.ofBinders Γ)) tokens ends List.isEmpty).1.1

/-- Both endpoints and the element carrier are in the incoming scope. Only the
condition of a Suppose can already refer to the newly introduced list. -/
structure ListBinder (lib : Library) (Γ : Binders) where
  private mk ::
  stem : Ident
  lo : Endpoint Γ
  hi : Endpoint Γ
  lowerSpan : OperandSpan
  upperSpan : OperandSpan
  carrier : ParsedFormula lib .empty Γ
  condition? : Option (ParsedFormula lib .empty ({name := stem, rangeFamily := true} :: Γ))

inductive ListBinderLead where | let_ | suppose
  deriving DecidableEq

/-- Consume one list clause from the sentence's token stream. Its owner handles
the next clause in the extended context, or consumes the final period. -/
def parseListBinderClause (scope : Scope) (Γ : Binders) (lead : ListBinderLead) (tokens : List Token) (ends : Std.HashMap Nat Nat := {}) :
    Search (ListBinder (Library.atScope scope) Γ × List Token) := do
  let idx := BinderIndex.ofBinders Γ
  let parser : Parse (ListBinder (Library.atScope scope) Γ) := do
    let ⟨⟨stem,lower,upper,loSpan,hiSpan⟩, family⟩ ← listEndpoints scope Γ idx
    match ← pop with
    | "be" => consume "vectors" *> consume "in"
    | ":" | "∈" => pure ()
    | _ => throw "expected the element carrier of a list binder"
    let fuel := tokens.length * 4 + 4
    let (carrier, _) ← parseAt .empty scope Γ idx fuel .full [("with", .word), ("and", .word), (".", .separator)]
    liftM (carrier.checkCompounds false)
    let carrierTree ← liftM (operandTree tokens (← get).nodes.reverse)
    modify fun st => {st with nodes := []}
    let mut condition := none
    if lead == .suppose && (← peek) == "with" then
      consume "with"
      let (p,_) ← parseAt .empty scope ({name := stem,rangeFamily := true} :: Γ) family fuel .full
        [("and", .word), (".", .separator)]
      liftM (p.checkCompounds false)
      condition := some ⟨p, ← liftM (operandTree tokens (← get).nodes.reverse)⟩
    return ⟨stem, lower, upper, loSpan, hiSpan, ⟨carrier, carrierTree⟩, condition⟩
  sentenceRead parser tokens ends (fun rest => rest.head?.all (fun t => ["and","."].contains t.text))

def parseListBinderStart (scope : Scope) (Γ : Binders) (text : String) :
    Search (ListBinder (Library.atScope scope) Γ × List Token) := do
  let (allTokens, ends) ← sentenceTokens text
  let keyword :: tokens := allTokens | throw "expected a list binder"
  let lead ← match keyword.text with
    | "Let" => pure ListBinderLead.let_
    | "Suppose" => pure ListBinderLead.suppose
    | _ => throw "expected Let or Suppose at a list binder"
  parseListBinderClause scope Γ lead tokens ends

/-- A heading can supply the keyword it already consumed and pass the original clause text. -/
def parseListBinder (scope : Scope) (Γ : Binders) (text : String) (lead? : Option ListBinderLead := none) :
    Search (ListBinder (Library.atScope scope) Γ) := do
  let (binding, rest) ← match lead? with
    | none => parseListBinderStart scope Γ text
    | some lead => do
      let (tokens, ends) ← sentenceTokens text
      parseListBinderClause scope Γ lead tokens ends
  match rest.map (·.text) with
  | [] | ["."] => return binding
  | tok :: _ => throw s!"unconsumed list-binder token '{tok}'"

mutual
def Formula.depth : Formula lib table Γ → Nat
  | .var _ | .finVal _ | .global .. | .typeStar _ | .numeral _ => 1
  | .range a b => 1 + max a.depth b.depth
  | .generator _ _ _ k _ f _ b => 1 + ((List.finRange k.count).map (fun i => (f i).depth)).foldl max b.depth
  | .book i _ _ f => 1 + ((List.finRange (table.rows.get i).pattern.arity).map fun j => (f j).depth).foldl max 0
  | .call f a n args => 1 + ((List.finRange n).map fun j => (args j).depth).foldl max (max f.depth a.depth)
  | .ellipsis pre a b => 1 + max pre.depth (max a.depth b.depth)
  | .arrow a b => 1 + max a.depth b.depth
  | .compound _ a b => 1 + max a.depth b.depth
  | .select _ a => 1 + a.depth
  | .bounded _ _ a b body => 1 + max body.depth (max a.depth b.depth)
  | .explicitList items => 1 + items.depth
  | .segmentList pieces => 1 + pieces.depth
  | .conjunctionList a rest => 1 + max a.depth rest.depth
  | .app a b | .binary _ a b | .pair a b | .ascribe a b => 1 + max a.depth b.depth
  | .unary _ a | .big _ _ a | .bindInferred _ _ _ a => 1 + a.depth
  | .bigOver _ _ _ d b => 1 + max d.depth b.depth
  | .bind _ _ ns d _ b => 2 + 2 * ns.length + max d.depth b.depth

def Entries.depth : Entries lib table Γ → Nat
  | .nil => 0
  | .cons x xs => 1 + max x.depth xs.depth

def Segments.depth : Segments lib table Γ → Nat
  | .last pre a b => 1 + max pre.depth (max a.depth b.depth)
  | .cons pre a b rest => 1 + max rest.depth (max pre.depth (max a.depth b.depth))
end

mutual
/-- The declaration identities in written preorder, including repeated uses of a row. -/
def Formula.rowUses : Formula lib table Γ → List Name
  | .var _ | .finVal _ | .global .. | .typeStar _ | .numeral _ | .range .. => []
  | .generator row _ _ k _ f _ b => (table.rows.get row).owner :: ((List.finRange k.count).flatMap (fun j => (f j).rowUses) ++ b.rowUses)
  | .book i _ _ f => (table.rows.get i).owner :: (List.finRange _).flatMap (fun j => (f j).rowUses)
  | .call f a n args => f.rowUses ++ a.rowUses ++ (List.finRange n).flatMap (fun j => (args j).rowUses)
  | .app a b | .binary _ a b | .pair a b | .ascribe a b => a.rowUses ++ b.rowUses
  | .unary _ a | .big _ _ a | .bounded _ _ _ _ a | .select _ a | .bindInferred _ _ _ a => a.rowUses
  | .bigOver _ _ _ d b | .bind _ _ _ d _ b | .arrow d b | .compound _ d b => d.rowUses ++ b.rowUses

  | .ellipsis pre a b => pre.rowUses ++ a.rowUses ++ b.rowUses
  | .explicitList xs => xs.rowUses
  | .segmentList xs => xs.rowUses
  | .conjunctionList a rest => a.rowUses ++ rest.rowUses

private def Entries.rowUses : Entries lib table Γ → List Name
  | .nil => []
  | .cons a rest => a.rowUses ++ rest.rowUses

private def Segments.rowUses : Segments lib table Γ → List Name
  | .last pre a b => pre.rowUses ++ a.rowUses ++ b.rowUses
  | .cons pre a b tail => pre.rowUses ++ a.rowUses ++ b.rowUses ++ tail.rowUses
end

private def Formula.endpointInto (f : Formula lib table Γ) (out : String) (fallback : String → String) : String :=
  match f.endpoint with
  | .ok endpoint => endpoint.printInto out
  | .error _ => fallback out

private def bindingStart (out : String) (k : Binding) (names : List Ident) : String :=
  let word := match k with | .all => "∀" | .exists_ => "∃" | .lambda => "fun"
  names.foldl (fun text name => text ++ " " ++ name.spelling) (out ++ "(" ++ word)

private def bindingSeparator (k : Binding) := if k == .lambda then " ↦ " else ", "

mutual
/-- Render in written order so a parent never recopies a child's finished text. -/
private def Formula.parenthesizedInto (f : Formula lib table Γ) (out : String) : String := match f with
  | .var i => out ++ (Γ.get i.val).name.getString!
  | .finVal i => out ++ (Γ.get i.val).name.getString! ++ ".val"
  | .global _ spelling => out ++ spelling.spelling
  | .typeStar _ => out ++ "Type*"
  | .numeral n => out ++ toString n
  | .ellipsis pre a b =>
    let out := pre.appendEach (out ++ "(") "" " + "
    b.parenthesizedInto (a.parenthesizedInto out ++ " + ⋯ + ") ++ ")"
  | .arrow a b => b.parenthesizedInto (a.parenthesizedInto (out ++ "(") ++ " → ") ++ ")"
  | .compound spelling _ _ => out ++ "(" ++ spelling ++ ")"
  | .range a b => b.endpointInto (a.endpointInto (out ++ "{") a.parenthesizedInto ++ ", …, ") b.parenthesizedInto ++ "}"
  | .select ref a => a.parenthesizedInto (out ++ "(" ++ (Γ.get ref.val.val).name.toString ++ " ") ++ ")"
  | .explicitList .nil => out ++ "[]"
  | .explicitList (.cons a rest) => rest.appendEach (a.parenthesizedInto (out ++ "[")) ", " "" ++ "]"
  | .segmentList pieces => pieces.parenthesizedInto (out ++ "(the list ") ++ ")"
  | .conjunctionList a rest => rest.appendEach (a.parenthesizedInto (out ++ "(the following hold: ")) "; " "" ++ ")"
  | .pair a b => b.parenthesizedInto (a.parenthesizedInto (out ++ "(") ++ ", ") ++ ")"
  | .bounded op n a b body =>
    let out := a.endpointInto (out ++ "(" ++ op.token ++ "_{" ++ n.spelling ++ "=") a.parenthesizedInto
    body.parenthesizedInto (b.endpointInto (out ++ "}^{") b.parenthesizedInto ++ "} ") ++ ")"
  | .app f a => a.parenthesizedInto (f.parenthesizedInto (out ++ "(") ++ " ") ++ ")"
  | .binary op a b => b.parenthesizedInto (a.parenthesizedInto (out ++ "(") ++ " " ++ op.token ++ " ") ++ ")"
  | .generator _ _ sym k _ fields n body =>
    let out := (List.finRange k.count).foldl (fun text i =>
      (fields i).parenthesizedInto (if i.val == 0 then text else text ++ ":")) (out ++ "(" ++ sym ++ "[" ++ n.spelling ++ " ← ")
    body.parenthesizedInto (out ++ "] ") ++ ")"
  | .book i _ _ fields => (table.rows.get i).pattern.renderInto out (fun j text => (fields j).parenthesizedInto text)
  | .call f a n args =>
    let out := a.parenthesizedInto (f.parenthesizedInto out ++ "(")
    (List.finRange n).foldl (fun text i => (args i).parenthesizedInto (text ++ ", ")) out ++ ")"
  | .unary op a =>
    let (left, right) := match op with
      | .square => ("(", "²)") | .inverse => ("(", "⁻¹)") | .norm => ("‖", "‖") | .constructor => ("⟨", "⟩")
      | .sqrt => ("(√ ", ")") | .negative => ("(-", ")") | .negation => ("(¬ ", ")")
    a.parenthesizedInto (out ++ left) ++ right
  | .ascribe a b => b.parenthesizedInto (a.parenthesizedInto (out ++ "(") ++ " : ") ++ ")"
  | .bind k n ns t source b =>
    let out := bindingStart out k (n :: ns) ++ (if source == .membership then " ∈ " else " : ")
    b.parenthesizedInto (t.parenthesizedInto out ++ bindingSeparator k) ++ ")"
  | .bindInferred k n ns b => b.parenthesizedInto (bindingStart out k (n :: ns) ++ bindingSeparator k) ++ ")"
  | .big op n b => b.parenthesizedInto (out ++ "(" ++ op.token ++ " " ++ n.spelling ++ ", ") ++ ")"
  | .bigOver op n kind d b =>
    let out := d.parenthesizedInto (out ++ "(" ++ op.token ++ " " ++ n.spelling ++ " " ++ kind.token ++ " ")
    b.parenthesizedInto (out ++ ", ") ++ ")"

private def Entries.appendEach (items : Entries lib table Γ) (out before after_ : String) : String := match items with
  | .nil => out
  | .cons a rest => rest.appendEach (a.parenthesizedInto (out ++ before) ++ after_) before after_

private def Segments.parenthesizedInto (segments : Segments lib table Γ) (out : String) : String := match segments with
  | .last pre a b =>
    b.parenthesizedInto (a.parenthesizedInto (pre.appendEach out "" ", ") ++ ", …, ")
  | .cons pre a b rest =>
    let out := b.parenthesizedInto (a.parenthesizedInto (pre.appendEach out "" ", ") ++ ", …, ")
    rest.parenthesizedInto (out ++ ", ")
end

def Formula.parenthesized (f : Formula lib table Γ) : String := f.parenthesizedInto ""

def Entries.parenthesized : Entries lib table Γ → List String
  | .nil => []
  | .cons x xs => x.parenthesized :: xs.parenthesized

def Segments.parenthesized : Segments lib table Γ → List String
  | .last pre a b => pre.parenthesized ++ [a.parenthesized, "…", b.parenthesized]
  | .cons pre a b rest => pre.parenthesized ++ [a.parenthesized, "…", b.parenthesized] ++ rest.parenthesized

end ArtaReader
