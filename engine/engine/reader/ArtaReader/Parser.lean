module
public import ArtaReader.Term
public import ArtaReader.Insertion
public import ArtaReader.RangeFormation

public section
namespace ArtaReader
open Lean

/-- The name and optional citation number on the first line of a written heading. -/
structure HeadingName where
  id : Ident
  item : Option (Name × Option Name)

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
  return ⟨← Lexicon.check .publicName spelling, item⟩

inductive Binding where | all | exists_ | lambda
  deriving BEq, DecidableEq, Repr

/-- A membership binder introduces an element. Only a typed binder can introduce a family. -/
inductive BindingDomain where
  | typed (family : Bool)
  | membership
  deriving DecidableEq

@[expose] def BindingDomain.isFamily : BindingDomain → Bool
  | .typed family => family
  | .membership => false

inductive BigOp where | sum | product
  deriving DecidableEq, Repr

inductive GeneratorDomain where | typed | members
  deriving DecidableEq, Repr

def GeneratorDomain.token : GeneratorDomain → String | .typed => ":" | .members => "∈"

def BigOp.token : BigOp → String | .sum => "∑" | .product => "∏"

inductive UnaryOp where | norm | sqrt | negation | constructor | negative | square | inverse
  deriving BEq, Repr
inductive InfixOp where
  | iff | or | and | eq | ne | le | lt | add | sub | mul | div | smul | pow
  deriving BEq, DecidableEq, Repr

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
  | global (name : GlobalRef lib) (spelling : Ident) : Formula lib table Γ
  | typeStar (occurrence : Nat) : Formula lib table Γ
  | numeral (n : Nat) : Formula lib table Γ
  | range (lo hi : Formula lib table Γ) : Formula lib table Γ
  | ellipsis (leading : Entries lib table Γ) (first last : Formula lib table Γ) : Formula lib table Γ
  | select (v : ListRef Γ) (arg : Formula lib table Γ) : Formula lib table Γ
  | explicitList (items : Entries lib table Γ) : Formula lib table Γ
  | segmentList (pieces : Segments lib table Γ) : Formula lib table Γ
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

def Endpoint.print : Endpoint Γ → String
  | .coordinate i => (Γ.get i.val).name.toString
  | .numeral n => toString n
  | .add a b => s!"({a.print} + {b.print})"
  | .sub a b => s!"({a.print} - {b.print})"
  | .mul a b => s!"({a.print} ⋅ {b.print})"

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
  | variable (index : Nat) | constant (name : Name) | universe (occurrence : Nat) | numeral (n : Nat)
  | application | call (arity : Nat) | binary (op : InfixOp) | unary (op : UnaryOp)
  | book (owner : Name) | generator (owner index : Name) | tuple | ascription
  | binder (kind : Binding) (explicitDomain : Bool) (names : List Name)
  | range | ellipsis (displayed : Nat) | select | explicitList | segments | arrow | compound
  | big (op : BigOp) (index : Name) (form : Option GeneratorDomain) | bounded (op : BigOp) (index : Name)
  deriving BEq, Repr

private def Formula.production : Formula lib table Γ → Production
  | .var i => .variable i.val.val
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
  | .arrow .. => .arrow
  | .compound .. => .compound
  | .bounded op n .. => .bounded op n
  | .big op n _ => .big op n none
  | .bigOver op n kind .. => .big op n (some kind)

structure WrittenNode where
  span : OperandSpan
  production : Option Production
  deriving BEq, Repr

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

private def ordinaryName (table : BookTable) (scope : Scope) (Γ : Binders) (text : String) (span : OperandSpan) :
    Read (Formula (Library.atScope scope) table Γ) := do
  let id ← Lexicon.check .publicName text
  if table.vocabulary.contains text then throw s!"phrase word '{text}' cannot stand alone as a name"
  match ← (Library.atScope scope).resolve scope Γ id span with
  | .localVar i =>
    if h : (Γ.get i).visible && (Γ.get i).role == .data then return .var ⟨i,h⟩
    throw s!"a proof cannot be used as a formula variable: {text}"
  | .global h => return .global h id

private def subscriptIndex (table : BookTable) (scope : Scope) (Γ : Binders) (suffix : String) (span : OperandSpan) :
    Read (Formula (Library.atScope scope) table Γ) := do
  match parseSubscript suffix.toList with
  | some (.numeral n) => return .numeral n
  | some (.letter latin) => ordinaryName table scope Γ (String.singleton latin) span
  | none => throw s!"invalid list subscript '{suffix}'"

private def decoratedName (table : BookTable) (scope : Scope) (Γ : Binders) (text : String) (span : OperandSpan) :
    Read (Formula (Library.atScope scope) table Γ) := do
  if text.contains '.' then return ← scope.rejectPath text
  let (stem, suffix) := splitSubscript text
  if !suffix.isEmpty then
    let split := span.startByte + stem.utf8ByteSize
    if let .ok (.var i) := ordinaryName table scope Γ stem ⟨span.startByte, split⟩ then
      if h : (Γ.get i.val).rangeFamily then
        return .select ⟨i, h⟩ (← subscriptIndex table scope Γ suffix ⟨split, span.endByte⟩)
  ordinaryName table scope Γ text span

private def atomName (table : BookTable) (scope : Scope) (Γ : Binders) (token : Token) :
    Read (Formula (Library.atScope scope) table Γ) := do
  let text := token.text
  if let some (l,r) ← compactProduct? text then
    let split := token.startByte + l.utf8ByteSize
    let left ← decoratedName table scope Γ l ⟨token.startByte, split⟩
    let right ← decoratedName table scope Γ r ⟨split, token.endByte⟩
    match left, right with
    | .select .., .select .. => return .compound text left right
    | _, _ => throw "both operands of a compact product must be range families"
  decoratedName table scope Γ text ⟨token.startByte, token.endByte⟩

/-- Resolve a binder before reading its body. A hidden, hygienic telescope
entry has no source spelling to capture. -/
private def freshBinder (scope : Scope) (Γ : Binders) (s : String) : Read Ident := do
  unless ident s && !s.contains '.' do throw s!"expected a binder name: {s}"
  let n ← Lexicon.check .binder s
  checkBinder scope Γ {name := n} (scope.site != .quotation)
  return n

private def checkListNames (scope : Scope) (Γ : Binders) (names : List Ident) : Read Unit := do
  let _ ← names.foldlM (init := Γ) fun bs (n : Ident) => do
    let b : Binder := {name := n, rangeFamily := true}
    checkBinder scope bs b
    return b :: bs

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

private def leftEdge (order : Precedence) (lhs : Exterior) (group : Group) (tight : Bool) : Read Unit := do
  unless lhs.root.all (fun g => order.permits g group .left) && !lhs.toEnd && lhs.spine.all (order.tighter · group) do
    throw "parentheses required at the left operand"
  if tight && lhs.loose then throw "parentheses required around a loosely spaced operand"

private def rightSpacing (rhs : Exterior) (tight : Bool) : Read Unit := do
  if tight && rhs.loose then throw "parentheses required around a loosely spaced operand"

private def rowStarts (table : BookTable) (next : Token) (afterField : Bool) :=
  (List.finRange table.rows.length).filter fun i =>
    match (table.rows.get i).pattern with
    | .big _ _ => false
    | .pieces ps =>
      let rest := if afterField then ps.drop 1 else ps
      ps.head?.any (·.isField == afterField) && rest.head?.any fun
        | .literal s role => s == next.text && role == next.role
        | .field _ => false

private def assemble (i : Fin table.rows.length) (xs : List (Formula lib table Γ)) : Read (Formula lib table Γ) := do
  if h : xs.length == (table.rows.get i).pattern.arity then
    if ordinary : (table.rows.get i).pattern.ordinary then
      return .book i ordinary (← (table.rows.get i).meaning.resolve Γ) (fun j => xs.get (j.cast (eq_of_beq h).symm))
    throw "a generator requires a scoped body"
  throw "incorrect number of expression fields in row"

mutual
  private def parseAt (table : BookTable) (scope : Scope) (Γ : Binders) : Nat → Limit → List String →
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
        let n ← liftM (freshBinder scope Γ (← pop))
        gaps := gaps.push (← nextGap)
        consume "←"
        gaps := gaps.push (← nextGap)
        let (source, _) ← parseAt table scope Γ fuel .full [":", "]"]
        let mut top := none
        if (← peek) == ":" then
          gaps := gaps.push (← nextGap)
          consume ":"
          gaps := gaps.push (← nextGap)
          top := some (← parseAt table scope Γ fuel .full ["]"]).1
        gaps := gaps.push (← nextGap)
        consume "]"
        gaps := gaps.push (← nextGap)
        let (body, ext) ← parseAt table scope ({name := n} :: Γ) fuel (.rightOf (.fixed .generator)) stops
        let ⟨form, args⟩ : (k : DomainForm) × (Fin k.count → Formula _ table Γ) := match top with
          | none => ⟨.collection, fun _ => source⟩
          | some hi => ⟨.interval, fun i => if i.val == 0 then source else hi⟩
        let some row := (List.finRange table.rows.length).find? (fun i => (table.rows.get i).pattern.sameShape (.big token form))
          | throw s!"no {repr form} generator at {token}"
        unless table.spacings[row].contains gaps.toList do throw "unadmitted generator spacing"
        if h : (table.rows.get row).pattern = .big token form then
          let tree := Formula.generator row (← liftM ((table.rows.get row).meaning.resolve Γ)) token form h args n body
          return ← parseRest table scope Γ firstToken.startByte fuel limit stops tree
            {root := some (.fixed .generator), callHead := false, spine := .fixed .generator :: ext.spine, toEnd := ext.toEnd}
        throw "inconsistent generator shape"
      if (← get).wordQuantifierEnds.contains firstToken.startByte then
        throw s!"byte {firstToken.startByte}: word quantifier is unavailable in this reader"
      let leading := rowStarts table firstToken false
      let fixed : Parse _ := do
        let mut surface : Exterior := {}
        let atom : Formula (Library.atScope scope) table Γ ← match token with
          | "the" => do
            if (← peek) != "list" then liftM (atomName table scope Γ firstToken)
            else
              unless within table.order limit (.fixed .arrow) do throw "parentheses required around a list in this operand"
              consume "list"
              surface := {toEnd := true, callHead := false}
              pure (.segmentList (← parseSegments table scope Γ fuel stops []))
          | "[" | "![" => do
            if (← peek) == "]" then consume "]" *> pure (.explicitList .nil)
            else pure (.explicitList (← parseItems table scope Γ fuel "]"))
          | "{" => do
            let (lo, _) ← parseAt table scope Γ fuel .full [","]
            consume ","
            consume "…"
            consume ","
            let (hi, _) ← parseAt table scope Γ fuel .full ["}"]
            consume "}"
            pure (.range (← liftM lo.checkedEndpoint) (← liftM hi.checkedEndpoint))
          | "(" => do
            let (e, _) ← parseAt table scope Γ fuel .full [",", ":", ")"]
            if (← peek) == "," then
              let mut fields := [e]
              for _ in [:(← get).rest.length] do
                if (← peek) != "," then break
                consume ","
                fields := (← parseAt table scope Γ fuel .full [",", ")"]).1 :: fields
              consume ")"
              let last :: preceding := fields | throw "empty tuple"
              pure (preceding.foldl (fun tail head => Formula.pair head tail) last)
            else if (← peek) == ":" then
              consume ":"
              let (t, _) ← parseAt table scope Γ fuel .full [")"]
              consume ")"
              pure (.ascribe e t)
            else
              consume ")"
              surface := {transparent := true}
              pure e
          | "‖" | "⟨" => do
            let close := if token == "‖" then "‖" else "⟩"
            let (e, _) ← parseAt table scope Γ fuel .full [close]
            consume close
            pure (.unary (if token == "‖" then .norm else .constructor) e)
          | "√" | "¬" | "-" => do
            unless firstToken.role == .leading do throw s!"expected prefix {token}"
            let (op, band) : UnaryOp × Band := match token with
              | "√" => (.sqrt, .application)
              | "¬" => (.negation, .negation)
              | _ => (.negative, .negative)
            let g := Group.fixed band
            let (a, ext) ← parseAt table scope Γ fuel (if token == "√" then .primary else .rightOf g) stops
            liftM (rightSpacing ext (!firstToken.gapAfter))
            surface := {root := some g, callHead := false, loose := firstToken.gapAfter, spine := ext.spine, toEnd := ext.toEnd}
            pure (.unary op a)
          | "∀" | "∃" | "fun" => do
            let (names, rest) := (← get).rest.span (fun t => t.role == .word && ident t.text)
            let first :: tail := names.map (·.text) | throw "expected a binder name"
            let first ← liftM (freshBinder scope Γ first)
            let (_, revNames) ← tail.foldlM (init := (({name := first} :: Γ), [])) fun (bs, ns) s => do
              let n ← liftM (freshBinder scope bs s)
              pure ({name := n} :: bs, n :: ns)
            let ns := revNames.reverse
            modify fun st => {st with rest, endByte := names.getLast?.map (·.endByte) |>.getD st.endByte}
            let sep := if token == "fun" then "↦" else ","
            let mut dom := none
            if [":", "∈"].contains (← peek) then
              let membership := (← pop) == "∈"
              let (t, _) ← parseAt table scope Γ fuel .full [sep]
              let source := if membership then BindingDomain.membership else .typed t.rangeDomain
              if source.isFamily then liftM (checkListNames scope Γ (first :: ns))
              dom := some (t, source)
            consume sep
            let k : Binding := if token == "fun" then .lambda else if token == "∀" then .all else .exists_
            surface := {toEnd := true, callHead := false}
            match dom with
            | some (t, source) =>
              let (body, _) ← parseAt table scope (bindNames Γ source.isFamily (first :: ns)) fuel .full stops
              pure (.bind k first ns t source body)
            | none =>
              let (body, _) ← parseAt table scope (bindNames Γ false (first :: ns)) fuel .full stops
              pure (.bindInferred k first ns body)
          | "∑" | "∏" | "∑_{" | "∏_{" => do
            unless scope.activeScopes.contains `BigOperators do throw "BigOperators is out of scope"
            let op : BigOp := if token == "∏" || token == "∏_{" then .product else .sum
            let n ← liftM (freshBinder scope Γ (← pop))
            let header : Formula _ table ({name := n} :: Γ) → Formula _ table Γ ← do
              if token == "∑_{" || token == "∏_{" then
                consume "="
                let (lo, _) ← parseAt table scope Γ fuel .full ["}^{"]
                consume "}^{"
                let (hi, _) ← parseAt table scope Γ fuel .full ["}"]
                consume "}"
                pure (.bounded op n (← liftM lo.checkedEndpoint) (← liftM hi.checkedEndpoint))
              else
                let kind := match ← peek with
                  | ":" => some GeneratorDomain.typed | "∈" => some .members | _ => none
                if let some kind := kind then
                  consume kind.token
                  let (d, _) ← parseAt table scope Γ fuel .full [","]
                  consume ","
                  pure (.bigOver op n kind d)
                else consume "," *> pure (.big op n)
            let (body, ext) ← parseAt table scope ({name := n} :: Γ) fuel (.rightOf (.fixed .generator)) stops
            surface := {root := some (.fixed .generator), callHead := false, spine := .fixed .generator :: ext.spine, toEnd := ext.toEnd}
            pure (header body)
          | "Type*" => pure (.typeStar ((← get).rest.countP (·.text == "Type*")))
          | s => do
            if let some n := s.toNat? then pure (.numeral n)
            else if ident s then liftM (atomName table scope Γ firstToken)
            else throw s!"no leading row for '{s}'"
        parseRest table scope Γ firstToken.startByte fuel limit stops atom surface
      if leading.isEmpty then fixed
      else alternatives [do
        let (e, ext) ← parseBook table scope Γ fuel leading false stops [] firstToken
        parseRest table scope Γ firstToken.startByte fuel limit stops e ext, fixed]

  private def parseSegments (table : BookTable) (scope : Scope) (Γ : Binders) : Nat → List String →
      List (Formula (Library.atScope scope) table Γ) → Parse (Segments (Library.atScope scope) table Γ)
    | 0, _, _ => liftM Search.exhausted
    | fuel+1, stops, earlier => do
      let (t, _) ← parseAt table scope Γ fuel .full [","]
      consume ","
      if (← peek) != "…" then return ← parseSegments table scope Γ fuel stops (t :: earlier)
      consume "…"; consume ","
      let (finalTerm, _) ← parseAt table scope Γ fuel .full ([",", "is", "are", "has"] ++ stops)
      let leading := earlier.foldl (fun xs x => Entries.cons x xs) Entries.nil
      if (← peek) == "," && !listClause ((← get).rest.map (·.text)) then
        consume ","
        return .cons leading t finalTerm (← parseSegments table scope Γ fuel stops [])
      return .last leading t finalTerm

  private def parseItems (table : BookTable) (scope : Scope) (Γ : Binders) : Nat → String →
      Parse (Entries (Library.atScope scope) table Γ)
    | 0, _ => liftM Search.exhausted
    | fuel+1, close => do
      let (first, _) ← parseAt table scope Γ fuel .full [",", close]
      if (← peek) == close then consume close *> pure (.cons first .nil)
      else do
        consume ","
        return .cons first (← parseItems table scope Γ fuel close)

  private def parseRest (table : BookTable) (scope : Scope) (Γ : Binders) (start : Nat) : Nat → Limit → List String →
      Formula (Library.atScope scope) table Γ → Exterior → (run : AddRun (Library.atScope scope) table Γ := .start) → Parse (Formula (Library.atScope scope) table Γ × Exterior)
    | 0, _, _, _, _, _ => liftM Search.exhausted
    | fuel+1, limit, stops, lhs, surface, run => do
      modify fun st => {st with nodes := ⟨⟨start, st.endByte⟩,
        if surface.transparent then none else some lhs.production⟩ :: st.nodes}
      let some next ← peekToken | return (lhs, surface)
      let token := next.text
      let tight := !next.gapBefore && !next.gapAfter
      let infixOp := hostInfix.find? (fun o => next.role == .binary && o.token == token)
      let startsApplication := startsArg next || !(rowStarts table next false).isEmpty
      let fixed : Parse _ := do
        if next.role == .superscript then
          let op ← match token with
            | "⁻¹" => pure UnaryOp.inverse
            | "²" => pure UnaryOp.square
            | _ => throw s!"unknown superscript {token}"
          liftM (leftEdge table.order surface (.fixed .application) true)
          discard takeToken
          return ← parseRest table scope Γ start fuel limit stops (.unary op lhs) {}
        if token == "(" && !next.gapBefore && surface.callHead then
          consume "("
          let (first, _) ← parseAt table scope Γ fuel .full [",", ")"]
          let mut more := #[]
          for _ in [:(← get).rest.length] do
            if (← peek) != "," then break
            consume ","
            more := more.push (← parseAt table scope Γ fuel .full [",", ")"]).1
          consume ")"
          let tree := Formula.call lhs first more.size (fun i => more[i])
          return ← parseRest table scope Γ start fuel limit stops tree {}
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
          let (rhs, ext) ← parseAt table scope Γ fuel (.rightOf g) stops
          liftM (rightSpacing ext tight)
          return ← parseRest table scope Γ start fuel limit stops (.ellipsis pre first rhs)
            {root := some g, callHead := false, loose := next.gapBefore, spine := ext.spine, toEnd := ext.toEnd} .marker
        if token == "→" && next.role == .binary then
          let g := Group.fixed .arrow
          unless within table.order limit g do return (lhs, surface)
          liftM (leftEdge table.order surface g tight)
          consume token
          let (rhs, ext) ← parseAt table scope (implicationBinder :: Γ) fuel (.rightOf g) stops
          liftM (rightSpacing ext tight)
          return ← parseRest table scope Γ start fuel limit stops (.arrow lhs rhs)
            {root := some g, callHead := false, loose := next.gapBefore, spine := ext.spine, toEnd := ext.toEnd}
        if let some op := infixOp then
          unless within table.order limit op.group do return (lhs, surface)
          liftM (leftEdge table.order surface op.group tight)
          consume token
          let (rhs, ext) ← parseAt table scope Γ fuel (.rightOf op.group) stops
          liftM (rightSpacing ext tight)
          parseRest table scope Γ start fuel limit stops (.binary op lhs rhs)
            {root := some op.group, callHead := false, loose := next.gapBefore, spine := ext.spine, toEnd := ext.toEnd} (← liftM (run.next op lhs rhs))
        else if startsApplication && within table.order limit (.fixed .application) then
          unless next.gapBefore do throw s!"byte {next.startByte}: application requires a space"
          liftM (leftEdge table.order surface (.fixed .application) false)
          let (arg, ext) ← parseAt table scope Γ fuel .primary stops
          parseRest table scope Γ start fuel limit stops (selected lhs arg)
            {root := some (.fixed .application), callHead := false, loose := next.gapBefore, spine := ext.spine, toEnd := ext.toEnd}
        else return (lhs, surface)
      let allowed := (rowStarts table next true).filter fun i => within table.order limit (table.rows.get i).group
      let trailing : Parse _ := do
        discard takeToken
        let (e, ext) ← parseBook table scope Γ fuel allowed true stops [lhs] next
        if let some g := ext.root then liftM (leftEdge table.order surface g tight)
        parseRest table scope Γ start fuel limit stops e ext
      -- A following literal may delimit this row's field, or belong to a
      -- production inside the field. Only the enclosing parse can decide.
      if next.role != .opening && stops.contains token then
        let inner := infixOp.isSome || startsApplication
        alternatives <| [pure (lhs, surface)] ++ (if inner then [fixed] else []) ++
          (if allowed.isEmpty then [] else [trailing])
      else if allowed.isEmpty then fixed else alternatives [trailing, fixed]

  private def parseBook (table : BookTable) (scope : Scope) (Γ : Binders) : Nat → List (Fin table.rows.length) →
      Bool → List String → List (Formula (Library.atScope scope) table Γ) → Token →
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
            let nextLiteral := remaining[pos+1]?.bind fun | .literal s _ => some s | .field _ => none
            let (e, ext) ← parseAt table scope Γ fuel (if nextLiteral.isSome then .full else .rightOf row.group)
              (nextLiteral.toList ++ stops)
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

structure Reading (lib : Library) (table : BookTable) (Γ : Binders) where
  formula : Formula lib table Γ
  tokens : List Token
  nodes : List WrittenNode

private def Reading.owners (r : Reading lib table Γ) : List Name :=
  r.nodes.filterMap fun step => match step.production with
    | some (.book owner) | some (.generator owner _) => some owner
    | _ => none

/-- Only complete derivations count. The enclosing admission and insertion
checks use this grammar directly and never invoke either check recursively. -/
private def completeReadings (scope : Scope) (Γ : Binders) (text : String) (table : BookTable) :
    Search (List (Reading (Library.atScope scope) table Γ)) := do
  let (wordQuantifierEnds, assignments) ← Tokens.readFormula text table.operators table.generators table.compounds
  let trials ← liftM <| assignments.flatMapM (m := SearchWork) fun tokens => do
    Search.step
    let whole : Parse (Reading (Library.atScope scope) table Γ) := do
      let (tree, _) ← parseAt table scope Γ (6 * tokens.length + 6) .full []
      let st ← get
      if let tok :: _ := st.rest then throw s!"byte {tok.startByte}: unconsumed token '{tok.text}'"
      return ⟨tree, tokens, st.nodes.reverse⟩
    Parse.trials whole {rest := tokens, wordQuantifierEnds}
  let readings := trials.filterMap fun (r, _) => r.toOption
  let distinct := readings.eraseDupsBy fun a b => a.tokens == b.tokens && a.nodes == b.nodes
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
private def selection (scope : Scope) (Γ : Binders) (text : String) (table : BookTable)
    (r : Reading (Library.atScope scope) table Γ) : SearchWork (Option String) := do
  let intervals := (r.nodes.map (·.span)).eraseDups
  let .ok s := Insertion.insert text (intervals.map (·, 2)) | return none
  let .ok [selected] ← (completeReadings scope Γ s.text table).run | return none
  return do
    guard ((← (selected.signature s.original).toOption) == (← (r.signature pure).toOption))
    return s.text

def parseReading (scope : Scope) (Γ : Binders) (text : String) (table : BookTable) :
    Search (Reading (Library.atScope scope) table Γ) := do
  match ← completeReadings scope Γ text table with
  | [r] => return r
  | a :: b :: more =>
    let diff := (a.nodes.zip b.nodes).find? fun (left, right) => left != right
    let atSite := diff.elim "" fun (l, r) =>
      s!" at bytes {min l.span.startByte r.span.startByte}–{max l.span.endByte r.span.endByte}"
    let choices ← liftM <| (a :: b :: more).filterMapM (m := SearchWork) (selection scope Γ text table)
    let repairs := String.join (choices.map fun s => "\n  " ++ s)
    throw s!"ambiguous complete readings{atSite}, rows {a.owners} and {b.owners}; parentheses required{repairs}"
  | [] => throw "no complete reading"

/-- Adding a pair to a tight run already containing two transparent pairs
contracts at the same interval. This includes grouping either existing pair. -/
def uncheckedIntervals (nodes : List WrittenNode) : List OperandSpan := Id.run do
  let groups := (nodes.filter (·.production.isNone)).map (·.span)
  let contains := fun (i : OperandSpan) (n : Nat) =>
    n ≤ i.startByte && groups.contains ⟨i.startByte-n, i.endByte+n⟩
  return (nodes.map (·.span)).eraseDups.filter fun i =>
    !(contains i 1 && contains i 2 ||
      groups.contains i && (contains i 1 || groups.contains ⟨i.startByte+1, i.endByte-1⟩))

private def checkInsertions (intervals : List OperandSpan) (scope : Scope) (Γ : Binders) (text : String) (table : BookTable)
    (reading : Reading (Library.atScope scope) table Γ) : Search Unit := do
  let original ← reading.signature pure
  Insertion.every text intervals fun spelling => do
    let rival ← ExceptT.adapt (fun e =>
      s!"parentheses at a written operand change the reading: {spelling.text}: {e}") (parseReading scope Γ spelling.text table)
    unless (← rival.signature spelling.original) == original do
      throw s!"parentheses change the production or its written operands: {spelling.text}, {reading.owners} and {rival.owners}"

def checkOperandInsertions (scope : Scope) (Γ : Binders) (text : String) (table : BookTable)
    (reading : Reading (Library.atScope scope) table Γ) : Search Unit :=
  checkInsertions (reading.nodes.map (·.span)).eraseDups scope Γ text table reading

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
  | .var _ | .global .. | .numeral _ | .range .. | .typeStar _ => pure ()

private def Entries.checkCompounds (allowed : Bool) : Entries lib table Γ → Read Unit
  | .nil => pure ()
  | .cons x xs => x.checkCompounds allowed *> xs.checkCompounds allowed

private def Segments.checkCompounds : Segments lib table Γ → Read Unit
  | .last pre a b => pre.checkCompounds true *> a.checkCompounds true *> b.checkCompounds true
  | .cons pre a b rest =>
    pre.checkCompounds true *> a.checkCompounds true *> b.checkCompounds true *> rest.checkCompounds
end

def parse (scope : Scope) (Γ : Binders) (text : String) (table : BookTable := .empty) :
    Search (ParsedFormula (Library.atScope scope) table Γ) := do
  let reading ← parseReading scope Γ text table
  unless Insertion.separated table reading.tokens do
    checkInsertions (uncheckedIntervals reading.nodes) scope Γ text table reading
  reading.formula.checkCompounds false
  return ⟨reading.formula, ← operandTree reading.tokens reading.nodes⟩

def parseFormula (scope : Scope) (Γ : Binders) (text : String) (table : BookTable := .empty) :
    FormulaRead (ParsedFormula (Library.atScope scope) table Γ) :=
  liftM (parse scope Γ text table)

structure ListEndpoints (Γ : Binders) where
  private mk ::
  stem : Ident
  lo : Endpoint Γ
  hi : Endpoint Γ
  lowerSpan : OperandSpan
  upperSpan : OperandSpan

private def listEndpoints (scope : Scope) (Γ : Binders) : Parse (ListEndpoints Γ) := do
  let lowToken ← takeToken
  let (first, lo) := splitSubscript lowToken.text
  consume ","
  consume "…"
  consume ","
  let highToken ← takeToken
  let (last, hi) := splitSubscript highToken.text
  unless ident first && first == last do throw "a list binder needs the same stem on both endpoints"
  let stem ← liftM (freshBinder scope Γ first)
  liftM (checkListNames scope Γ [stem])
  let lower := ⟨lowToken.startByte + first.utf8ByteSize, lowToken.endByte⟩
  let upper := ⟨highToken.startByte + last.utf8ByteSize, highToken.endByte⟩
  return ⟨stem, ← liftM (subscriptIndex .empty scope Γ lo lower >>= Formula.endpoint),
    ← liftM (subscriptIndex .empty scope Γ hi upper >>= Formula.endpoint), lower, upper⟩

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
  return (← sentenceRead (listEndpoints scope Γ) tokens ends List.isEmpty).1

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
  let parser : Parse (ListBinder (Library.atScope scope) Γ) := do
    let ⟨stem,lower,upper,loSpan,hiSpan⟩ ← listEndpoints scope Γ
    match ← pop with
    | "be" => consume "vectors" *> consume "in"
    | ":" | "∈" => pure ()
    | _ => throw "expected the element carrier of a list binder"
    let fuel := tokens.length * 4 + 4
    let (carrier, _) ← parseAt .empty scope Γ fuel .full ["with","and","."]
    liftM (carrier.checkCompounds false)
    let carrierTree ← liftM (operandTree tokens (← get).nodes.reverse)
    modify fun st => {st with nodes := []}
    let mut condition := none
    if lead == .suppose && (← peek) == "with" then
      consume "with"
      let (p,_) ← parseAt .empty scope ({name := stem,rangeFamily := true} :: Γ) fuel .full ["and","."]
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
  | .var _ | .global .. | .typeStar _ | .numeral _ => 1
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
  | .var _ | .global .. | .typeStar _ | .numeral _ | .range .. => []
  | .generator row _ _ k _ f _ b => (table.rows.get row).owner :: ((List.finRange k.count).flatMap (fun j => (f j).rowUses) ++ b.rowUses)
  | .book i _ _ f => (table.rows.get i).owner :: (List.finRange _).flatMap (fun j => (f j).rowUses)
  | .call f a n args => f.rowUses ++ a.rowUses ++ (List.finRange n).flatMap (fun j => (args j).rowUses)
  | .app a b | .binary _ a b | .pair a b | .ascribe a b => a.rowUses ++ b.rowUses
  | .unary _ a | .big _ _ a | .bounded _ _ _ _ a | .select _ a | .bindInferred _ _ _ a => a.rowUses
  | .bigOver _ _ _ d b | .bind _ _ _ d _ b | .arrow d b | .compound _ d b => d.rowUses ++ b.rowUses

  | .ellipsis pre a b => pre.rowUses ++ a.rowUses ++ b.rowUses
  | .explicitList xs => xs.rowUses
  | .segmentList xs => xs.rowUses

private def Entries.rowUses : Entries lib table Γ → List Name
  | .nil => []
  | .cons a rest => a.rowUses ++ rest.rowUses

private def Segments.rowUses : Segments lib table Γ → List Name
  | .last pre a b => pre.rowUses ++ a.rowUses ++ b.rowUses
  | .cons pre a b tail => pre.rowUses ++ a.rowUses ++ b.rowUses ++ tail.rowUses
end

mutual
def Formula.parenthesized : Formula lib table Γ → String
  | .var i => (Γ.get i.val).name.getString!
  | .global _ spelling => spelling.spelling
  | .typeStar _ => "Type*"
  | .numeral n => toString n
  | .ellipsis pre a b => "(" ++ String.intercalate " + " (pre.parenthesized ++ [a.parenthesized]) ++
      " + ⋯ + " ++ b.parenthesized ++ ")"
  | .arrow a b => s!"({a.parenthesized} → {b.parenthesized})"
  | .compound spelling _ _ => "(" ++ spelling ++ ")"
  | .range a b => "{" ++ (a.endpoint.toOption.map Endpoint.print).getD a.parenthesized ++ ", …, " ++ (b.endpoint.toOption.map Endpoint.print).getD b.parenthesized ++ "}"
  | .select ref a => s!"({(Γ.get ref.val.val).name} {a.parenthesized})"
  | .explicitList items => "[" ++ String.intercalate ", " items.parenthesized ++ "]"
  | .segmentList pieces => "(the list " ++ String.intercalate ", " pieces.parenthesized ++ ")"
  | .pair a b => s!"({a.parenthesized}, {b.parenthesized})"
  | .bounded op n a b body => "(" ++ op.token ++ "_{" ++ n.spelling ++ "=" ++
      (a.endpoint.toOption.map Endpoint.print).getD a.parenthesized ++ "}^{" ++ (b.endpoint.toOption.map Endpoint.print).getD b.parenthesized ++ "} " ++ body.parenthesized ++ ")"
  | .app f a => s!"({f.parenthesized} {a.parenthesized})"
  | .binary op a b => s!"({a.parenthesized} {op.token} {b.parenthesized})"
  | .generator _ _ sym k _ f n b =>
    let header := String.intercalate ":" ((List.finRange k.count).map fun j => (f j).parenthesized)
    s!"({sym}[{n} ← {header}] {b.parenthesized})"
  | .book i _ _ f => (table.rows.get i).pattern.render (fun j => (f j).parenthesized)
  | .call f a n args => f.parenthesized ++ "(" ++ String.intercalate ", "
      (a.parenthesized :: (List.finRange n).map fun j => (args j).parenthesized) ++ ")"
  | .unary .square a => s!"({a.parenthesized}²)"
  | .unary .inverse a => s!"({a.parenthesized}⁻¹)"
  | .unary .norm a => s!"‖{a.parenthesized}‖"
  | .unary .constructor a => s!"⟨{a.parenthesized}⟩"
  | .unary .sqrt a => s!"(√ {a.parenthesized})"
  | .unary .negative a => s!"(-{a.parenthesized})"
  | .unary .negation a => s!"(¬ {a.parenthesized})"
  | .ascribe a b => s!"({a.parenthesized} : {b.parenthesized})"
  | .bind k n ns t source b => binding k (n :: ns) ((if source == .membership then " ∈ " else " : ") ++ t.parenthesized) b.parenthesized
  | .bindInferred k n ns b => binding k (n :: ns) "" b.parenthesized
  | .big op n b => s!"({op.token} {n}, {b.parenthesized})"
  | .bigOver op n kind d b => s!"({op.token} {n} {kind.token} {d.parenthesized}, {b.parenthesized})"
where
  binding (k : Binding) (ns : List Ident) (dom body : String) : String :=
    let left := match k with | .all => "∀" | .exists_ => "∃" | .lambda => "fun"
    let sep := if k == .lambda then " ↦" else ","
    s!"({left} {String.intercalate " " (ns.map ArtaEngine.Core.Ident.spelling)}{dom}{sep} {body})"


def Entries.parenthesized : Entries lib table Γ → List String
  | .nil => []
  | .cons x xs => x.parenthesized :: xs.parenthesized

def Segments.parenthesized : Segments lib table Γ → List String
  | .last pre a b => pre.parenthesized ++ [a.parenthesized, "…", b.parenthesized]
  | .cons pre a b rest => pre.parenthesized ++ [a.parenthesized, "…", b.parenthesized] ++ rest.parenthesized
end

end ArtaReader
