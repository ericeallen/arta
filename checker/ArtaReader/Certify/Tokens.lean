import Lean
import ArtaReader
import ArtaSemantics.Printer

/-!
# The round trip's tokenizer

The source side of the round trip: each ArtaReader proof's
sentences, read from the command's original parse tree, as tokens of the printer's model
(arta-semantics' `Tok`), each formula slot its source text, one token. The tokens are normalized
as `ArtaSemantics.Printer`'s docstring says the ArtaReader side normalizes them, so that they agree
with the print of the core text the checker reads (`Tok.AgreeAll`):
- a reason word is its group, and a lead of the word table (`Arta.claimWords`) the lead the core
  records (`sentenceWord`);
- a form's fixed words are the phrase printed for it, their synonyms one phrase;
- optional words are dropped: the comma after a claim word or a lead, `that`, `we have`, an
  operation's `we get`;
- a list's items are joined by `and` and closed by a comma, whatever the source writes between
  them;
- a claim's binders come first, `if … then`, and a chain's ending after its links; a supposition's
  clause acknowledging the induction hypothesis comes first, with the frames;
- what the source leaves implicit and the printer writes is a hole (`Hole`), which the translator
  fills from the proof: the goal of `The desired result follows`, a case's
  constructor and fields, a binding's property and its set as a type, and the others `Hole` lists.
  The reading itself never depends on the proof: the syntax decides what each sentence does, as `Let` introduces, `Suppose` supposes, and `Choose` chooses.

Each token records the bytes of the source it reads. They must **tile** the proof (`tiling`):
every byte of it outside layout, whitespace and comments, is in exactly one token, or is an
optional word the normalization drops. A word a parser fault absorbed into a node no clause reads,
or dropped, is then reported, as is a node without a position, which the original parse tree
never has: the tokenizer reads the command's original syntax, never the validator's rewritten
nodes.

Names are resolved as decision F has it, trusted like elaboration, as `Numbering.resolveCitations`
resolves them: a number cited, `3.21`, to a display the proof numbered before, or else to the result
a book in scope numbers (`Numbering.resolve?`); a name to the constant `resolveGlobalName` finds in
the command's scope. Either is the context's fact instead where the context has one of that name,
as a hypothesis `«7.76»`, which only the translator knows (`Hole.name`).

This module is not part of the `ArtaReader` library: `ArtaCli.lean` and the reader tests import
it, as they import `ArtaReader.Certify.Extract`, so that no text's build depends on it.
-/

namespace Arta.Certify

open Lean Elab Command
open ArtaSemantics (Tok Phrase Punct Relation)

/-! ## Tokens, holes, and the bytes they read -/

/-- Bytes `[start, stop)` of the source. -/
structure Span where
  start : Nat
  stop : Nat
  deriving BEq, Repr, Inhabited

/-- What the printer writes that the source leaves implicit, which the translator fills from the
proof. Each is one token's place in the print or a run of them, as its constructor says. -/
inductive Hole where
  /-- The goal, the claim of `The desired result follows`: a formula. -/
  | goal
  /-- The supposition of `Suppose not`, the goal's negation: a formula. -/
  | negatedGoal
  /-- The statement of condition `(c)`: what `Suppose (c) holds` supposes, the claim `(c) holds`,
  and condition (b) as the claim of `(a) implies (b)`. A formula. -/
  | condition (label : Char)
  /-- The result the labels state, `(a), (b), and (c) are equivalent`: a formula. -/
  | equivalence (labels : List Char)
  /-- A case's pattern, `text` as the source writes it: as the validator resolves it, its
  constructor and the names of its fields (`Print.pattern`), or, for a disjunction's case, its
  premise after `where`. -/
  | pattern (text : String)
  /-- The names a claim's binding binds that its text alone does not decide, as those of `If p` are
  the names of `p` not yet in scope (`Arta.Binding.read`), as a list closed by its comma: the
  binders' names. -/
  | binderNames
  /-- The type of each of those names, `of the types` and the list closed by its comma
  (`Binders.types`). -/
  | binderTypes
  /-- A binding's property, implied by its bound, `x ∈ S` from `∈ S`: nothing, or `such that` and
  the formula (`Binders.property?`). -/
  | property
  /-- A bound's set as a type (`Binders.asType?`): nothing, or `as the type` and the formula. -/
  | asType
  /-- The source's pointwise existence statement, reconstructed without its proof. -/
  | eachPointwise
  | generalizedType (name : Name)
  | witnessType (index : Nat)
  | generalizedProperty
  /-- The function type inferred from a pointwise definition. -/
  | eachDefinitionType
  /-- The size of `text`, `sizeOf x`, that `We use induction on the size of x` inducts on: a
  formula. -/
  | sizeOf (text : String)
  /-- The underlying type of a uniquely specified object. -/
  | uniqueType (name : Name)
  /-- The object's complete predicate, including a set domain's membership. -/
  | uniquePredicate (name : Name)
  /-- The formula of a missing premise named by its library descriptor. -/
  | namedPremise (words : String)
  /-- A name the source writes, `written`, which the command's scope resolves to the constant
  `global`: `global`, unless the context shadows `written`, a name. -/
  | name (written global : Name)
  /-- A declaration selected from these source-declared overloads. -/
  | operation (declarations : List Name)
  /-- What the core cannot record as the source writes it, `why`: no core text prints it, so the
  round trip refuses the sentence. -/
  | gap (why : String)
  deriving BEq, Repr, Inhabited

/-- A token as the tokenizer reads it, with the bytes it reads (none, if the source leaves it
implicit). -/
inductive Item where
  /-- A token of the printer's model, a formula its source text. -/
  | tok (t : Tok String) (spans : List Span)
  /-- What the translator fills (`Hole`). -/
  | hole (h : Hole) (spans : List Span)
  /-- Optional words the normalization drops: no token. -/
  | dropped (spans : List Span)
  deriving Inhabited

/-- A repeated implicit certificate field keeps the token or hole, without claiming the
source bytes a second time. -/
def Item.implicitCopy : Item → Item
  | .tok t _ => .tok t []
  | .hole h _ => .hole h []
  | .dropped _ => .dropped []

/-- A sentence's tokens: its frames, and the rest, before its end. -/
structure SentenceItems where
  frames : Array Item := #[]
  body : Array Item := #[]
  /-- Whether it is a label alone, as `(a)` on its own line, whose frame is the next sentence's. -/
  frameOnly : Bool := false
  deriving Inhabited

/-- What the tokenizer could not read, where. -/
structure Problem where
  ref : Syntax
  message : String

/-- What role a recorded token plays for syntactic extraction (`TokState.recordSyntax`). -/
inductive RecordedRole where
  | token
  | binderName
  | binderComma
  | typeColon
  | factName
  | citedName
  | phrase
  | dropped
  | formula
  | hole
  deriving BEq, Repr, Inhabited

/-- A token item together with the syntax nodes it read, recorded only when requested
(`TokState.recordSyntax`). -/
structure RecordedItem where
  role : RecordedRole
  item : Item
  parts : Array Syntax
  deriving Inhabited

/-- The tokenizer's state: the displays the proof has numbered so far, which a citation by number
names before a book's result, and what it could not read. -/
structure TokState where
  displays : Array String := #[]
  problems : Array Problem := #[]
  recordSyntax : Bool := false
  skipBlocks : Bool := false
  recorded : Array RecordedItem := #[]

/-- The tokenizer, in a command's scope, where names resolve. -/
abbrev TokM := StateT TokState CoreM

/-- Record a syntax-backed item when `TokState.recordSyntax` is enabled; no-op otherwise. -/
def recordItem (role : RecordedRole) (item : Item) (parts : Array Syntax) : TokM Item := do
  if (← get).recordSyntax then
    modify fun s => { s with recorded := s.recorded.push { role, item, parts } }
  return item

/-! ## Reading the parse tree -/

/-- Record that `ref` could not be read, saying why. -/
def problem (ref : Syntax) (message : String) : TokM Unit :=
  modify fun s => { s with problems := s.problems.push { ref, message } }

/-- Whether `stx` is an absent optional part: a null node with no children. -/
def absent (stx : Syntax) : Bool :=
  stx.isMissing || (stx.getKind == nullKind && stx.getNumArgs == 0)

/-- The bytes `stx` reads, if it has a position. -/
def spanOf? (stx : Syntax) : Option Span := do
  let start ← stx.getPos?
  let stop ← stx.getTailPos?
  return ⟨start.byteIdx, stop.byteIdx⟩

/-- The bytes each of `parts` reads, absent ones none; a part without a position is a problem. -/
def spansOf (parts : Array Syntax) : TokM (List Span) := do
  let mut found := #[]
  for part in parts do
    if absent part then continue
    match spanOf? part with
    | some span => found := found.push span
    | none => problem part "this node has no position in the source"
  return found.toList

/-- The source text `stx` reads. -/
def textOf (stx : Syntax) : TokM String := do
  let source := (← getFileMap).source
  match spanOf? stx with
  | some span => return String.Pos.Raw.extract source ⟨span.start⟩ ⟨span.stop⟩
  | none => problem stx "this node has no position in the source"; return ""

/-- A token reading `parts`, recorded under `role` when `TokState.recordSyntax` is set. -/
def tokOverAs (role : RecordedRole) (t : Tok String) (parts : Array Syntax) : TokM Item := do
  let item := Item.tok t (← spansOf parts)
  recordItem role item parts

/-- A token reading `parts`. -/
def tokOver (t : Tok String) (parts : Array Syntax) : TokM Item :=
  tokOverAs .token t parts

/-- A phrase reading `parts`, the form's fixed words. -/
def phraseOver (p : Phrase) (parts : Array Syntax) : TokM Item :=
  tokOverAs .phrase (.phrase p) parts

/-- A token the source leaves implicit. -/
def inserted (t : Tok String) : Item := .tok t []

/-- Optional words, dropped: nothing if they are absent. -/
def drop (parts : Array Syntax) : TokM (Array Item) := do
  let spans ← spansOf parts
  if spans.isEmpty then return #[]
  return #[← recordItem .dropped (.dropped spans) parts]

/-- A formula slot, one token, its source text. -/
def formula (stx : Syntax) : TokM Item := do
  let item := Item.tok (.formula (← textOf stx)) (← spansOf #[stx])
  recordItem .formula item #[stx]

/-- A hole reading `parts`. -/
def holeOver (h : Hole) (parts : Array Syntax) : TokM Item := do
  let item := Item.hole h (← spansOf parts)
  recordItem .hole item parts

/-- The atom an alternative of atoms puts at `stx`: the atom, or the one inside a `token.…` node. -/
partial def atomText (stx : Syntax) : String :=
  if stx.isAtom then stx.getAtomVal.trimAscii.toString
  else if stx.getNumArgs == 1 then atomText stx[0]
  else ""

/-- The first atom in `stx`, its text. -/
partial def firstAtomText (stx : Syntax) : String :=
  if stx.isAtom then stx.getAtomVal.trimAscii.toString
  else (stx.getArgs.findSome? fun a =>
    let t := firstAtomText a
    if t.isEmpty then none else some t).getD ""

/-- The atoms of `stx`, in order. -/
partial def atomsOf (stx : Syntax) : Array Syntax :=
  if stx.isAtom then #[stx] else stx.getArgs.flatMap atomsOf

/-- The written name of an identifier. -/
def identName (stx : Syntax) : Name := stx.getId.eraseMacroScopes

/-- A name the text writes as it writes it, tagged with its recorded role. -/
def nameTokAs (role : RecordedRole) (stx : Syntax) : TokM Item := do
  unless stx.isIdent do problem stx "a name was expected here"
  tokOverAs role (.name (identName stx)) #[stx]

/-- A name the text writes as it writes it, as a binder's. -/
def nameTok (stx : Syntax) : TokM Item :=
  nameTokAs .binderName stx

/-- The relation a chain's link or a bound writes, if the core has it. -/
def relationOf? : String → Option Relation
  | "=" => some .eq | "≤" => some .le | "<" => some .lt | "≥" => some .ge | ">" => some .gt
  | "≠" => some .ne | "⊆" => some .subset | "⊂" => some .ssubset | "∈" => some .mem
  | "↔" => some .iff | _ => none

/-- The relation a chain's link writes: the core's named one, or any other relation by its symbol
(`Relation.other`), as a chain continues by any relation in scope (`Arta.isRelationIn`). -/
def chainRelationOf (text : String) : Relation :=
  (relationOf? text).getD (.other text)

/-- A chain link's relation token reading `stx` (`chainRelationOf`). -/
def chainRelationTok (stx : Syntax) : TokM Item := do
  tokOver (.relation (chainRelationOf (firstAtomText stx))) #[stx]

/-- A bound's relation token reading `stx`: read as a chain link's is (`chainRelationOf`), since a
claim's range and a binding bound by any relation a chain continues by (`Arta.isRelationIn`),
`d ∣ m` as `d ≤ m`. What the bound states is its property, a slot elaborated from the relation
as written and compared with the proof, not this token. -/
def relationTok (stx : Syntax) : TokM Item := chainRelationTok stx

/-- The letter of a label `(a)`, given its words (`(a)`'s identifier) or the label: the letter of
the item it names, a declared label's by its declared index, as the translator reads it
(`Labels.letterIn`). -/
def labelLetter (body : Syntax) : TokM Char := do
  if body.isIdent then
    let s := (identName body).toString
    unless s.length == 1 || Labels.declared (← getEnv) body do
      problem body s!"a condition or part is labeled by one letter, not `{s}`"
      return s.front
  match Labels.letterIn (← getEnv) body with
  | .ok c => return c
  | .error why => problem body why; return 'a'

/-! ## Lists -/

/-- A list as the source writes it: its items, and the words between each two. -/
structure SourceList where
  items : Array Syntax
  separators : Array (Array Syntax) := #[]

/-- A list's items as `sepBy` reads them, each separator the words between two items. -/
def sepList (stx : Syntax) : SourceList :=
  let args := stx.getArgs
  { items := (List.range ((args.size + 1) / 2)).toArray.map (args[2 * ·]!)
    separators := (List.range (args.size / 2)).toArray.map fun i => #[args[2 * i + 1]!] }

/-- A list's first item and, for each later one, the group of its separator and the item: the
shape `p ((sep) p)*`, `sep` the group's children before its last. -/
def groupedList (first : Syntax) (rest : Array Syntax) : SourceList :=
  { items := #[first] ++ rest.map (·.getArgs.back!)
    separators := rest.map fun g => g.getArgs.pop }

/-- The list `l` printed as the printer prints lists, `X and Y ,`: each item as `item` reads it,
each separator the phrase `and`, and the closing comma reading `close`, or inserted. -/
def andList (l : SourceList) (item : Syntax → TokM (Array Item)) (close : Array Syntax := #[])
    (sepRole : Array Syntax → RecordedRole := fun _ => .phrase) :
    TokM (Array Item) := do
  let mut out := #[]
  for (x, i) in l.items.zipIdx do
    if i > 0 then
      let sep := l.separators[i - 1]?.getD #[]
      out := out.push (← tokOverAs (sepRole sep) (.phrase .and) sep)
    out := out ++ (← item x)
  return out.push (← tokOver (.punct .comma) close)

/-! ## Names and citations -/

/-- The name a number cites, as `Numbering.resolveCitations` resolves it: a display the proof
numbered before, as `(2.29)` is the fact `2.29`; otherwise the fact the context names so, as a
hypothesis `«7.76»`, which only the translator knows, or else the result a book in scope numbers
(`Hole.name`); a number no book numbers, the context's fact. -/
def numberName (stx : Syntax) (number : String) : TokM Item := do
  let written := Name.mkSimple number
  if (← get).displays.contains number then return ← tokOver (.name written) #[stx]
  match ← Numbering.resolve? number with
  | some global => holeOver (.name written global) #[stx]
  | none => tokOver (.name written) #[stx]

/-- A name a reason cites, as the command's scope resolves it (decision F): the constant, unless
the context shadows the name, which is the translator's to know (`Hole.name`); a name that resolves
to no one constant, as a hypothesis or a field of one, `h.mp`, as written. -/
def citedName (stx : Syntax) : TokM Item := do
  let written := identName stx
  match (← resolveGlobalName written).filter (·.2.isEmpty) with
  | [(global, _)] => holeOver (.name written global) #[stx]
  | _ => tokOver (.name written) #[stx]

/-- Something a reason cites, by name or number (`Cited.result`); an earlier part, `(a)`, by its
fact `part_a`; or a fact written as a term, `‹p›`, `ha.2`, `(null_adjoint T)` (`Cited.term`), one
formula. -/
def citedTerm (stx : Syntax) : TokM (Array Item) := do
  if stx.isIdent then return #[← citedName stx]
  -- `the positivity hypothesis`, a hypothesis named as a phrase, as the text names it.
  if let some words := Numbering.hypothesisPhrase? stx then
    return #[← tokOver (.name (Numbering.phraseIdentifier words)) #[stx]]
  if let some number := stx.isLit? scientificLitKind then return #[← numberName stx number]
  if stx.getKind == ``Lean.Parser.Term.paren && stx[1].isIdent then
    let label := (identName stx[1]).toString
    if label.length == 1 && label.front.isLower then
      return #[← tokOver (.name (.mkSimple s!"part_{label}")) #[stx]]
  return #[← formula stx]

/-- `the definition of S` (`Cited.definitionOf`): `the definitions of S ,`, `S` as a cited name
resolves (`citedName`). -/
def definitionOf (words : Array Syntax) (name : Syntax) : TokM (Array Item) := do
  return #[← phraseOver .theDefinitionsOf words] ++
    (← andList { items := #[name] } fun n => do
      unless n.isIdent do problem n "a name was expected here"
      return #[← citedName n])

/-- `the induction hypothesis [for g]` or `the induction hypotheses` (`Cited.inductionHypotheses`):
the hypothesis for a field, or all of them, `the induction hypothesis` citing the only one. -/
def inductionHypotheses (stx : Syntax) : TokM (Array Item) := do
  if stx.getKind == `Arta.inductionHypothesis && !absent stx[3] then
    return #[← phraseOver .theInductionHypothesisFor #[stx[0], stx[1], stx[2], stx[3][0]],
      ← nameTokAs .citedName stx[3][1]]
  return #[← phraseOver .theInductionHypotheses #[stx]]

/-- A label cited (`Arta.labelCited`), as the translator reads it (`Core.labelCitedOf`): an
undeclared letter, the name of an earlier part, `part_a`; any other, one formula, its source text;
a range one formula for each of its items, the first reading the range, joined by `and`, as the
printer writes a list. -/
def labelCited (stx : Syntax) : TokM (Array Item) := do
  let members ← match Numbering.rangeMembers (← getEnv) stx with
    | .ok members => pure members
    | .error why => problem stx why; pure #[stx]
  if let #[one] := members then
    let label := one[0][0]
    if !Labels.declared (← getEnv) label then
      if let [w] := Labels.words label then
        if w.length == 1 && w.front.isLower then
          return #[← tokOver (.name (.mkSimple s!"part_{w}")) #[stx]]
    return #[← formula stx]
  let text ← textOf stx
  let first ← formula stx
  return members.extract 1 members.size |>.foldl (init := #[first]) fun items _ =>
    items ++ #[inserted (.phrase .and), .tok (.formula text) []]

/-- One thing a list of reasons cites: a result, a definition, or the induction hypotheses, in
any of the grammars that cite them. -/
partial def cited (stx : Syntax) : TokM (Array Item) := do
  let kind := stx.getKind
  let env ← getEnv
  if kind == `Arta.labelCited then labelCited stx
  -- An item of another statement, `1.34(b)`: the statement its number resolves to.
  else if kind == `Arta.crossCited then
    match ← Numbering.crossCitedName? stx with
    | some global => return #[← holeOver (.name (.mkSimple (← textOf stx)) global) #[stx]]
    | none => return #[← tokOver (.name (.mkSimple (← textOf stx))) #[stx]]
  -- A label the statement declares, written as its words, `closed under addition`.
  else if (Numbering.citedWords? stx).any fun ws =>
      Labels.declared env (Numbering.labelNode stx ws) then
    return #[← formula stx]
  else if kind == `Arta.inductionHypothesis || kind == `Arta.inductionHypotheses then
    inductionHypotheses stx
  -- A simultaneous induction's hypothesis by its claim's label, `(b) for t`: the hypothesis's
  -- name, as the case names it.
  else if kind == `Arta.claimHypothesis then
    return #[← tokOver (.name (Arta.citedReason stx).getId) #[stx]]
  -- `this` among results, `By this and hb`: the fact named `this`, by its name.
  else if kind == `Arta.citedThis then return #[← tokOver (.name `this) #[stx]]
  else if kind == `Arta.definitionOf then
    definitionOf #[stx[0], stx[1], stx[2]] stx[3]
  -- `the definitions of f and g`: the phrase, then the names as a list.
  else if kind == `Arta.definitionsOf then do
    let (items, separators) := Arta.definedNamesParts stx[3]
    return #[← phraseOver .theDefinitionsOf #[stx[0], stx[1], stx[2]]] ++
      (← andList { items, separators } fun n => return #[← citedName n])
  -- A name, as `namedResult` groups it after its `notFollowedBy`.
  else if kind == groupKind && stx.getNumArgs == 1 then cited stx[0]
  else citedTerm stx

/-- `using X and Y` after an obligation's claim (`citation`): `using X and Y ,`, the comma before
it dropped. -/
def citation (stx : Syntax) : TokM (Array Item) := do
  if absent stx then return #[]
  let c := if stx.getKind == `Arta.citation then stx else stx[0]
  let (items, separators) := Arta.usingListParts c
  return (← drop #[c[0]]) ++ #[← phraseOver .using #[c[1]]] ++ (← andList { items, separators } cited)

/-- `:= j` (`justification`): `:=` and the term, one formula. -/
def justification (stx : Syntax) : TokM (Array Item) := do
  if absent stx then return #[]
  let j := if stx.getKind == `Arta.justification then stx else stx[0]
  return #[← tokOver (.punct .assign) #[j[0]], ← formula j[1]]

/-- An obligation's own reasons and its discharge, as a sentence form writes them after its claim:
`using X`, then `:= j`. -/
def obligation (citationGroup justificationGroup : Syntax) : TokM (Array Item) :=
  return (← citation citationGroup) ++ (← justification justificationGroup)

/-! ## Binders -/

/-- How the core records what a claim's binding binds (`Arta.Binding`). The syntax alone decides, as
the translator and the tokenizer both read it (`bindingShape`). -/
inductive BindingShape where
  /-- One group of names and its bound, `x ∈ S`, `x, y > 0`: the core's bound. -/
  | bound (group : Arta.Binders.Group) (relation side : Syntax)
  /-- `If x ∈ X ∧ q`: the bound of `x`, and the further property `q` after it, which the core
  records apart, since what ArtaReader supposes depends on `X`: `x ∈ S ∧ q` for a set, and `q` alone
  for a type, over which `If k ∈ Fin n ∧ q` ranges `k`. -/
  | boundFurther (x relation side further : Syntax)
  /-- Any other `If p`: the names it binds, which the source leaves implicit, and `p`, their
  property. -/
  | formula (p : Syntax)
  /-- Any other list of names, `x : τ`, `x ∈ S and y > x such that p`, `list` its node of the binder
  grammar: each name at its type, and all that the binding supposes of them as one property, at the
  words `such that p` if the source writes them. -/
  | list (list : Syntax) (condition? : Option Syntax)

/-- The shape in which the core records the binding `b`. -/
def bindingShape (b : Arta.Binding) : BindingShape :=
  let bound? : Option (Arta.Binders.Group × Syntax × Syntax) := do
    let #[g] := b.groups | none
    let .pred pred _ side := g.domain | none
    return (g, ← Arta.Binders.predRelationAtom? pred, side.raw)
  let list := if b.ref.isOfKind ``Arta.forEvery then (Arta.rangeWords b.ref)[2][0] else b.ref
  match b.form, bound?, b.condition? with
  | .formula, some (g, relation, side), some q => .boundFurther g.names[0]! relation side q
  | .formula, some (g, relation, side), none => .bound g relation side
  | .formula, none, _ => .formula b.ref
  -- The names of a bound are those it writes, but for one name of an `If`'s list, which may be in
  -- scope (`Arta.BindingForm.listed`).
  | _, some (g, relation, side), none =>
    if b.alwaysBinds.size == g.names.size then .bound g relation side else .list list none
  | _, _, p? => .list list (p?.map (·.raw))

/-- A bound and the holes for what it implies: its relation and set, then the binding's property
and, for `∈`, its set as a type (`Print.binders`). A binding that states its property, as `Choose x
∈ S such that p` does, has that property, the bound's included, and no hole: its `such that p`
follows. -/
def bound (relation side : Syntax) (stated : Bool := false)
    (typeColonStx? : Option Syntax := none) : TokM (Array Item) := do
  let r ← match typeColonStx? with
    | some colonStx =>
      let item := Item.tok (.relation (chainRelationOf (firstAtomText relation)))
        (← spansOf #[relation])
      recordItem .typeColon item #[colonStx]
    | none => relationTok relation
  if stated then return #[r, ← formula side]
  let asType := if firstAtomText relation == "∈" then #[Item.hole .asType []] else #[]
  return #[r, ← formula side, .hole .property []] ++ asType

/-- Names a binding introduces, as a list (`Print.binders`' first part). -/
def names (l : SourceList) (allCommas : Bool := false) : TokM (Array Item) :=
  andList l (fun n => return #[← nameTok n])
    (sepRole := fun sep =>
      if !sep.isEmpty && (allCommas || sep.all (·.isOfKind ``Arta.Preamble.nameSep)) then
        .binderComma
      else .phrase)

/-- `such that p`, its words and its formula. -/
def suchThat (words : Array Syntax) (p : Syntax) : TokM (Array Item) :=
  return #[← phraseOver .suchThat words, ← formula p]

/-- The binders of a claim's binding (`Print.binders`), in the shape in which the core records it
(`bindingShape`): its names, a hole where the text alone does not decide them, their bound or types,
and what the binding supposes of them. -/
def bindingItems (b : Arta.Binding) : TokM (Array Item) := do
  match bindingShape b with
  | .bound g relation side =>
    let ns ← if b.form == .formula then pure #[← holeOver .binderNames (g.names.map (·.raw))] else
      let listed := if b.ref.isOfKind ``Arta.ranging then groupedList b.ref[0] b.ref[1].getArgs
        else { items := g.names.map (·.raw), separators := g.nameSeparators.map (#[·]) }
      names listed (allCommas := true)
    return ns ++ (← bound relation side)
  | .boundFurther x relation side further =>
    let asType := if firstAtomText relation == "∈" then #[Item.hole .asType []] else #[]
    return #[← holeOver .binderNames #[x], ← relationTok relation, ← formula side,
      ← phraseOver .andFurther #[b.ref[1]], ← formula further, .hole .property []] ++ asType
  | .formula p => return #[.hole .binderNames [], inserted (.phrase .suchThat), ← formula p]
  | .list list condition? =>
    let property ← match condition? with
      | some p => suchThat #[list[1][0][0], list[1][0][1]] p
      | none => pure #[.hole .property []]
    return #[← holeOver .binderNames #[list[0]], .hole .binderTypes []] ++ property

/-! ## Claims -/

/-- How a claim ends (`claimEnding`), as the printer writes it after the chain's links: `, as
desired`; `, a contradiction`, with `by inspection`, or `, which contradicts X`, with the explicit
cited discharge, neither requiring a written justification; `, completing the proof`, of a part or that one
condition implies another; `, proving that (a) implies (b)` as `, completing the proof that`. -/
def ending (stx : Syntax) : TokM (Array Item) := do
  let comma := stx[0]
  let alt := stx[1]
  let words := alt.getArgs
  let implication (impl : Syntax) : TokM (Array Item) := do
    return #[← tokOver (.condition (← labelLetter impl[0][1])) #[impl[0]],
      ← phraseOver .implies #[impl[1]],
      ← tokOver (.condition (← labelLetter impl[2][1])) #[impl[2]]]
  match firstAtomText alt with
  | "as" => return #[← phraseOver .asDesired #[comma, alt]]
  | "a" => return #[← phraseOver .aContradiction #[comma, alt], inserted (.phrase .byInspection)]
  | "which" =>
    let (l, close) := contradictedList words[2]!
    let opponents ← andList l cited close
    return #[← phraseOver .whichContradicts #[comma, words[0]!, words[1]!]] ++
      opponents ++ #[inserted (.phrase .byCitedContradiction)] ++ opponents.map Item.implicitCopy
  | "contradicting" =>
    let (l, close) := contradictedList words[1]!
    let opponents ← andList l cited close
    return #[← phraseOver .whichContradicts #[comma, words[0]!]] ++
      opponents ++ #[inserted (.phrase .byCitedContradiction)] ++ opponents.map Item.implicitCopy
  | "completing" =>
    let head ← phraseOver .completingTheProof #[comma, words[0]!, words[1]!, words[2]!]
    let what := words[3]!
    if absent what then return #[head]
    let what := what[0]
    if firstAtomText what == "that" then
      return #[head, ← phraseOver .that #[what[0]]] ++ (← implication what[1])
    return #[head, ← phraseOver .of #[what[0]],
      ← tokOver (.part (← labelLetter what[1][1])) #[what[1]]]
  | "proving" =>
    return #[← phraseOver .completingTheProof #[comma, words[0]!],
      ← phraseOver .that #[words[1]!]] ++ (← implication words[2]!)
  | other => problem stx s!"no ending reads `{other}`"; return #[]
where
  /-- What a claim contradicts (`contradicted`), its one `citedList`: `X`, `X and Y`, `X, Y, and
  Z`; and the words that close it, none. Items after the list, as Lean writes one, are the
  elaborator's refusal (`Arta.refuseListedAfter`). -/
  contradictedList (stx : Syntax) : SourceList × Array Syntax :=
    let (items, separators) := Arta.citedListParts stx[0]
    ({ items, separators }, #[])

/-- What a claim holds under, its range `q for every v ∈ V` (`forEvery`): `if`, what the range
binds, and `then`, the binders first. -/
def rangeItems (range : Syntax) : TokM (Array Item) := do
  match Arta.bindingOf range with
  | .error (ref, _) => return #[← holeOver (.gap "a range `for every` cannot read") #[ref]]
  | .ok b =>
    let f := Arta.rangeWords range
    return #[← phraseOver .if #[f[0], f[1]]] ++ (← bindingItems b) ++ #[inserted (.phrase .then)]

/-- The binders `∀ xs, s` writes over a chain whose links continue `s` (`Arta.forallChain?`):
`if xs then`, the binders first, `∀` read as `if` and its comma as `then`. -/
def forallBinders (head : Syntax) : TokM (Array Item) := do
  let start ← phraseOver .if #[head[0]]
  let stop ← phraseOver .then #[head[3]]
  if head.getKind == ``Lean.Parser.Term.forall then
    let binders := head[1].getArgs
    unless binders.all (·.isIdent) do
      return #[start, ← holeOver (.gap "a chain under `∀` binds its names plainly, as `∀ n m : ℕ`")
        #[head[1], head[2]], stop]
    let ns ← names { items := binders, separators := binders.pop.map fun _ => #[] }
    let types ← if absent head[2] then pure #[] else
      pure #[← tokOver (.punct .colon) #[head[2][0][0]], ← formula head[2][0][1]]
    return #[start] ++ ns ++ types ++ #[stop]
  -- `∀ n ∈ S, s`: a name and its bound.
  let ns ← names { items := #[head[1][0]] }
  let pred := head[2]
  return #[start] ++ ns ++ (← bound pred[0] pred[1]) ++ #[stop]

/-- A claim's statement that is about labeled conditions (`Labels.conditionClaim?`): `(b) holds`,
the condition's statement; `(a) implies (b)`, within the implication open from (a), the statement
of (b), the implication's end after the chain; or that conditions are equivalent, their
equivalence. Any other label formula, `(a)–(c) hold`, is a formula. The statement, and the ending
it implies. -/
def labelStatement (stx : Syntax) : TokM (Array Item × Array Item) := do
  match Labels.conditionClaim? stx with
  | some (.holds refs) =>
    return (#[← holeOver (.condition (← labelLetter refs[0]![0])) #[stx]], #[])
  | some (.implies first second) =>
    let a ← labelLetter first
    let b ← labelLetter second
    return (#[.hole (.condition b) []],
      #[inserted (.phrase .completingTheProof), inserted (.phrase .that),
        ← tokOver (.condition a) #[first], ← phraseOver .implies #[stx[1]],
        ← tokOver (.condition b) #[second]])
  | some (.equivalent refs) =>
    let labels ← refs.mapM (labelLetter ·[0])
    return (#[← holeOver (.equivalence labels.toList) #[stx]], #[])
  | none => return (#[← formula stx], #[])

/-- A link's postfix known reason, normalized to the core's own-reason phrase. -/
def linkSince (group : Syntax) : TokM (Array Item) := do
  if absent group then return #[]
  let clause := group[0]
  return #[← phraseOver .because #[clause[1]], ← formula clause[2],
    ← tokOver (.punct .comma) #[clause[0]]]

/-- A link of a chain: its relation, statement, own reasons, witness, and discharge, in the
printer's order (`Print.link`), and its ending, which the printer writes after the chain's links.
`relation?` is absent for the chain's first link. -/
def link (relation? : Option Syntax) (statement citationGroup witnessGroup justificationGroup :
    Syntax) (sinceGroup : Syntax := mkNullNode) : TokM (Array Item) := do
  let r ← match relation? with
    | some r => pure #[← chainRelationTok r]
    | none => pure #[]
  let s ← formula statement
  let w ← if absent witnessGroup then pure #[] else do
    let w := witnessGroup[0]
    pure ((← drop #[w[0]]) ++ #[← phraseOver .taking #[w[1]], ← nameTok w[2],
      ← tokOver (.punct .equals) #[w[3]], ← formula w[4]])
  return r ++ #[s] ++ (← citation citationGroup) ++ (← linkSince sinceGroup) ++ w ++
    (← justification justificationGroup)

/-- A chain's tokens: the claim, binders, links, and ending, and its consequences, which are the
sentence's. -/
structure ChainItems where
  claim : Array Item
  consequences : Array Item := #[]

/-- Items written again where the source leaves them implicit, as a consequence holds under its
claim's binders: no spans, and no dropped words. -/
def unspanned (items : Array Item) : Array Item :=
  items.filterMap fun
    | .tok t _ => some (.tok t [])
    | .hole h _ => some (.hole h [])
    | .dropped _ => none

mutual

/-- A claim (`claimChain`), as the printer writes a chain (`Print.chain`): what it holds under, its
links, and its ending; its consequences apart, as the sentence's. A chain of equivalences is read as
the elaborator reads it (`Arta.regroupChainShape`), and a chain under `∀ xs` within the
binders (`Arta.forallChain?`). Its consequences hold under `opening`, the binders of an `If p,
then` around it, `if … then`, or else, where there are none, under its range if `rangeOpens`, as the
translator records them (`Core.Opening`), and each says so, as the printer writes it and the source
leaves implicit. -/
partial def chain (stx : Syntax) (opening : Array Item := #[]) (rangeOpens := true) :
    TokM ChainItems := do
  let stx := Arta.regroupChainShape (← Lean.getEnv) stx
  if let some (head, inner) := Arta.forallChain? (← Lean.getEnv) stx then
    let under ← forallBinders head
    -- Its consequences hold under the binders around it, not under its `∀`'s.
    let c ← chain inner opening rangeOpens
    return { c with claim := under ++ c.claim }
  let head := stx[0]
  let steps := stx[1].getArgs.map fun s =>
    if s.getKind == `Arta.chainStep || s.getKind == `Arta.iffStep then s else s[0]!
  let mut links := #[]
  let mut endings := #[]
  -- The first link: a term, or a claim about labeled conditions.
  if isLabelFormula head[0] then
    let (statement, implied) ← labelStatement head[0]
    links := links ++ statement ++ (← citation head[3]) ++ (← linkSince head[5]) ++ (← justification head[6])
    if !implied.isEmpty then
      -- `(a) implies (b), completing the proof`: the implication's end, then the whole proof's
      -- (`Completed.implicationAndProof`).
      let completion := head[2]
      let implied ← if !absent completion && firstAtomText completion[0][1] == "completing" &&
          absent completion[0][1][3] then do
        let spans ← spansOf #[completion]
        pure (implied.push (.tok (.phrase .completingTheProof) spans))
      else do
        unless absent completion do endings := endings ++ (← ending completion[0])
        pure implied
      endings := endings ++ implied
    else unless absent head[2] do endings := endings ++ (← ending head[2][0])
  else
    links := links ++ (← link none head[0] head[3] head[4] head[6] head[5])
    unless absent head[2] do endings := endings ++ (← ending head[2][0])
  let under ← (Arta.rangesOf stx).flatMapM rangeItems
  for step in steps do
    links := links ++ (← link (some step[0]) step[1] step[4] mkNullNode step[6] step[5])
    unless absent step[3] do endings := endings ++ (← ending step[3][0])
  -- A consequence `, which shows that (a) implies (b)` is one, as ArtaReader reads it, not the claim's
  -- ending: its claim within the implication states (b), the
  -- implication's end after it (`labelStatement`).
  let opening := if opening.isEmpty && rangeOpens then unspanned under else opening
  return { claim := under ++ links ++ endings,
           consequences := ← consequences stx[2].getArgs.toList opening }

/-- Consequences, `which implies that r` (`consequence`), each `so`, then its claim, the comma
before it and its `that` dropped, under `opening`, which the source leaves implicit, unless the
consequence writes it again, as its own range (`Arta.bindingUnder`). As ArtaReader reads it
(`Arta.consequenceChain`), each is a claim whose consequences are those after it. -/
partial def consequences (cs : List Syntax) (opening : Array Item) : TokM (Array Item) := do
  let some c := cs.head? | return #[]
  let lead := (← drop #[c[0]]) ++ #[← phraseOver .so #[c[1]]] ++ (← drop #[c[2]])
  let chainStx := mkNode `Arta.claimChain #[c[3], c[4], mkNullNode cs.tail.toArray]
  let items ← chain chainStx opening
  return lead ++ (if (Arta.rangesOf chainStx).isEmpty then opening else #[]) ++ items.claim ++
    items.consequences

end

/-! ## Sentences -/

/-- What `Thus`, `Hence`, `So`, and the other words of a sentence's start are, before a move:
the consequence word, which asserts the same before every move; any other, a
lead, as the core records it, spelled as the word table spells it. -/
def leadWord (stx : Syntax) : TokM (Array Item) := do
  let word := atomText stx
  if ["Thus", "Hence", "So", "thus", "hence", "so"].contains word then
    return #[← tokOver (.word .consequence) #[stx]]
  return #[← tokOver (.lead word.capitalize) #[stx]]

/-- One lead of two, a sentence's and its move's own, as `Conversely` and `now` in `Conversely, now
suppose q`: the core records one lead a sentence, its words in order, as `Conversely, now suppose
(a) holds` spells its lead. -/
def joinLeads (outer inner : String) : String :=
  outer ++ " " ++ inner.decapitalize

/-- A sentence's start that is a lead before its verb, as `Now` in `Now let`, `Now, suppose`: the
lead, its comma dropped. -/
def leadBefore (lead comma : Syntax) : TokM (Array Item) :=
  return (← leadWord lead) ++ (← drop #[comma])

/-- The claim words of the word table, as the core reads them (`ArtaSemantics.Word`): a total
map, so that a group the table gains is a case here. -/
def coreWord : Arta.Word → ArtaSemantics.Word
  | .note => .note
  | .consequence => .consequence
  | .latest => .latest false
  | .equation => .latest true
  | .clearly => .clearly
  | .recall => .recall
  | .restatement => .restatement
  | .definition => .definition
  | .induction => .induction

/-- A form's clause: its sentence's tokens, given how to read a sentence it contains. -/
abbrev Clause := (Syntax → TokM SentenceItems) → Syntax → TokM SentenceItems

/-- A sentence that is a claim, `reasons` its start: the reasons, the chain, and its consequences,
under its range if `rangeOpens` (`chain`). -/
def claimSentence (reasons : Array Item) (chainStx : Syntax) (rangeOpens := true) :
    TokM SentenceItems := do
  let c ← chain chainStx (rangeOpens := rangeOpens)
  let head := (Arta.regroupChainShape (← Lean.getEnv) chainStx)[0][0]
  let frames ← if head.getKind == `Arta.labelImplies then
    -- The condition and ending tokens already account for every source span.
    pure #[.tok (.phrase .conditionImplication) []]
  else pure #[]
  return { frames, body := reasons ++ c.claim ++ c.consequences }

/-- A reason `By X`, before a move (`byReason`): `By definition` the word, `By assumption` and `By
hypothesis` recall's (the claim is a hypothesis), their comma dropped; or what it cites, `by X ,`,
the comma after it closing the list. -/
def byReason (byWord reason comma : Syntax) : TokM (Array Item) := do
  -- An item that is a word, `definition`, `assumption`, `this` (`Arta.citedWord?`): the word.
  match Arta.citedWord? reason with
  | some word => return #[← tokOver (.word (coreWord word)) #[byWord, reason]] ++ (← drop #[comma])
  | none => return #[← phraseOver .by #[byWord]] ++ (← andList { items := #[reason] } cited #[comma])

/-- A cited list of several items, `by` before it where the source writes `By` (`byWord?`), and
the comma closing it (`close`): the reasons it gives, in order, as the translator reads them
(`Arta.citedRuns`), each word its word, over `By` where it is first, and each run of results
`by X and Y ,`, `by` and the comma implicit where the source writes neither; the words that join
two runs, and a comma after a final word, dropped. -/
def citedRunItems (l : SourceList) (byWord? : Option Syntax) (close : Array Syntax) :
    TokM (Array Item) := do
  let runs := Arta.citedRuns l.items
  let mut out := #[]
  for (run, k) in runs.zipIdx do
    let byWords := if k == 0 then byWord?.toArray else #[]
    let last := k + 1 == runs.size
    let first := match run with | .word i _ => i | .results is => is[0]!
    if k > 0 then out := out ++ (← drop (l.separators[first - 1]?.getD #[]))
    match run with
    | .word i word =>
      out := out.push (← tokOver (.word (coreWord word)) (byWords.push l.items[i]!))
      if last then out := out ++ (← drop close)
    | .results is =>
      let run : SourceList := { items := is.map (l.items[·]!),
                                separators := (is.extract 1 is.size).map (l.separators[· - 1]!) }
      out := out.push (← phraseOver .by byWords)
      out := out ++ (← andList run cited (if last then close else #[]))
  return out

/-- The names of a statement's binding (`Arta.Preamble.binding`), as a list. -/
def bindingNames (binding : Syntax) : SourceList :=
  let l := sepList binding[0]
  { l with items := l.items.map fun n => if n.isIdent then n else n[0] }

/-- Whether a choice's witnesses are one group bound by membership, `x, y ∈ D`. -/
def choiceMembership (witnesses : Syntax) : Bool :=
  let inner := witnesses[0]
  let gs := inner[0].getSepArgs
  inner.getKind == ``Arta.Binders.groups && gs.size == 1 &&
    let g := if gs[0]!.getKind == ``Arta.Binders.group then gs[0]![0] else gs[0]!
    g.getKind == ``Arta.Binders.nameGroup &&
      match g[1][1].getOptional? with
      | some stated => stated.getKind == ``Arta.Preamble.predicateBinding &&
          firstAtomText stated[0] == "∈"
      | none => false

/-- The names and fixed words of either noun-binder spelling, in their original source. -/
def nounBindingSource (g : Syntax) : SourceList × Array Syntax :=
  let (namesNode, words) := if g.getKind == Arta.Binders.nounFirstKind then
      (g[4], #[g[0]] ++ g[3].getArgs.filter (·.isAtom) ++ g[5].getArgs.filter (·.isAtom))
    else (g[0], #[g[1]] ++ g[2][2].getArgs.filter (·.isAtom))
  let listed := sepList namesNode
  ({ listed with items := listed.items.map fun n => if n.isIdent then n else n[0] }, words)

/-- Noun domains normalize their declared constant and parameters, retaining every source word. -/
def nounWitnessNames (g : Syntax) : TokM (Array Item) := do
  let some group := Arta.Binders.nounGroup? g
    | return #[← holeOver (.gap "an unrecognized noun binding") #[g]]
  let .noun constant plural holes := group.domain
    | return #[← holeOver (.gap "a noun binding without its declared domain") #[g]]
  let (listed, words) := nounBindingSource g
  let ns ← names listed
  let parameters ← andList { items := holes.map (·.raw) } fun h => return #[← formula h]
  return ns ++ #[← phraseOver (if plural then .nounPlural else .nounSingular) words,
    .tok (.name constant) []] ++ parameters

/-- The witnesses a choice names (`witnessNames`): `x and y ,` and their bound, the property stated
after them, or typed, `x and y , of the types α and β ,`, the brackets of typed witnesses dropped. -/
def witnessNames (stx : Syntax) : TokM (Array Item) := do
  let inner := stx[0]
  if inner.getKind == ``Arta.Binders.groups then
    let gs := inner[0].getSepArgs
    if gs.size > 1 then
      let separators := Arta.oddArgs inner[0]
      let mut ns : SourceList := { items := #[] }
      let mut types : Array Item := #[]
      let mut optionalWords : Array Item := #[]
      let mut index := 0
      for i in [:gs.size] do
        let raw := if gs[i]!.getKind == ``Arta.Binders.group then gs[i]![0] else gs[i]!
        let (listed, domain) ← if raw.getKind == ``Arta.Binders.nameGroup then do
            optionalWords := optionalWords ++ (← drop #[raw[0]])
            pure (bindingNames raw[1], raw[1][1].getArgs)
          else
            let (listed, words) := nounBindingSource raw
            let some g := Arta.Binders.nounGroup? raw
              | problem raw "unrecognized noun group"; return #[]
            let .noun _ _ holes := g.domain
              | problem raw "noun group has no noun domain"; return #[]
            pure (listed, words ++ holes.map (·.raw))
        if !ns.items.isEmpty then
          ns := { ns with separators := ns.separators.push #[separators[i - 1]!] }
        ns := { items := ns.items ++ listed.items, separators := ns.separators ++ listed.separators }
        for j in [:listed.items.size] do
          types := types ++ #[inserted (if types.isEmpty then .phrase .ofTheTypes else .phrase .and),
            ← holeOver (.witnessType index) (if j == 0 then domain else #[])]
          index := index + 1
      return (← names ns) ++ types ++ #[inserted (.punct .comma)] ++ optionalWords
    let g := if gs[0]!.getKind == ``Arta.Binders.group then gs[0]![0] else gs[0]!
    unless g.getKind == ``Arta.Binders.nameGroup do
      return ← nounWitnessNames g
    let binding := g[1]
    let ns ← names (bindingNames binding)
    let det ← drop #[g[0]]
    match binding[1].getOptional? with
    | none => return det ++ ns
    | some stated =>
      if stated.getKind == ``Arta.Preamble.typeBinding then
        return det ++ ns ++ #[← tokOver (.punct .colon) #[stated[0]], ← formula stated[1]]
      let pred := stated[0]
      return det ++ ns ++ (← bound pred[0] pred[1] (stated := true))
  -- `(x : α) (y z : β)`: each group's names, then each group's type.
  let groups := inner.getArgs
  let idents := groups.flatMap (·[1].getArgs)
  let ns ← names { items := idents, separators := idents.pop.map fun _ => #[] }
  let brackets ← drop (groups.flatMap fun g => #[g[0], g[4]])
  -- Each group's colon: the first reads `of the types`, each later one the `and` before its type.
  let colons := groups.map (·[2])
  let typeList : SourceList :=
    { items := groups.map (·[3]), separators := (colons.extract 1 colons.size).map (#[·]) }
  let types ← andList typeList fun τ => return #[← formula τ]
  return ns ++ #[← phraseOver .ofTheTypes #[colons[0]!]] ++ types ++ brackets

/-- A choice's move: `choose`, the witnesses, `such that p`, and its obligation. -/
def chooseMove (chooseWords : Array Syntax) (witnesses suchWord thatWord p citationGroup
    justificationGroup : Syntax) : TokM (Array Item) :=
  return #[← phraseOver .choose chooseWords] ++ (← witnessNames witnesses) ++
    (← suchThat #[suchWord, thatWord] p) ++
    (if choiceMembership witnesses then #[Item.hole .asType []] else #[]) ++
    (← obligation citationGroup justificationGroup)

/-- The cases a selector names, `In the cases p, q, and r` (`namedCasesSelector`). -/
def namedCasesList (stx : Syntax) : SourceList :=
  let middle := groupedList stx[2] stx[3].getArgs
  { items := middle.items.push stx[6], separators := middle.separators.push #[stx[4], stx[5]] }

/-- The direct tactic items of an indented or bracketed Lean tactic sequence node. -/
def tacticSeqItems? (stx : Syntax) : Option (Array Syntax) :=
  if stx.getKind == ``Lean.Parser.Tactic.tacticSeq1Indented && stx.getNumArgs > 0 then
    some stx[0].getSepArgs
  else if stx.getKind == ``Lean.Parser.Tactic.tacticSeqBracketed && stx.getNumArgs ≥ 2 then
    some stx[1].getSepArgs
  else none

/-- The block of sentences a form opens, as Lean's tactic sequence reads it, a scope's block
read as its sentences (`Arta.scopedItems`). -/
partial def blockSentences (stx : Syntax) : Array Syntax :=
  if (stx.find? (·.isOfKind ``Arta.ProofParts.blocks)).isSome then
    (Arta.ProofParts.sentences stx).flatMap Arta.scopedItems
  else if let some items := tacticSeqItems? stx then
    items.flatMap Arta.scopedItems
  else if stx.getNumArgs == 1 then blockSentences stx[0]
  else #[]

/-- The bytes the items read, the dropped words' too, in the order of the items. -/
def spansOfItems (items : List Item) : List Span :=
  items.flatMap fun
    | .tok _ spans | .hole _ spans | .dropped spans => spans

/-- An item of a later piece of a sentence read as several (`Arta.splitSentence?`): a token
that reads only bytes an earlier piece's tokens read, the verb and its lead every piece repeats,
keeps its token without claiming those bytes again (`Item.implicitCopy`). -/
def repeatedIn (claimed : List Span) (item : Item) : Item :=
  let spans := spansOfItems [item]
  if !spans.isEmpty && spans.all (claimed.contains ·) then item.implicitCopy else item

/-- A sentence's tokens, in a block: as several sentences, one for each piece, where the sentence
is read as several (`Arta.splitSentence?`), the words that join them dropped. The same split the
translator reads (`Core.sentencesOf`): the one trusted syntactic step of the round trip. -/
def pieces (read : Syntax → TokM SentenceItems) (s : Syntax) : TokM (Array SentenceItems) := do
  let some (parts, joins) := Arta.splitSentence? s | return #[← read s]
  let mut out := #[]
  let mut claimed : List Span := []
  for part in parts do
    let items ← read part
    let items := { items with frames := items.frames.map (repeatedIn claimed),
                              body := items.body.map (repeatedIn claimed) }
    claimed := claimed ++ spansOfItems (items.frames ++ items.body).toList
    out := out.push items
  let joined ← drop joins
  return out.modify (out.size - 1) fun last => { last with body := last.body ++ joined }

/-- The sentences of a block, each its frames, the rest, and its end; a label alone frames the
sentence after it. -/
def sentences (read : Syntax → TokM SentenceItems) (ss : Array Syntax) : TokM (Array Item) := do
  let mut out := #[]
  let mut pending := #[]
  for s in ss.flatMap Arta.namedChoiceSentences do
    for items in ← pieces read s do
      if items.frameOnly then pending := pending ++ items.frames
      else
        out := out ++ pending ++ items.frames ++ items.body |>.push (inserted .stop)
        pending := #[]
  return out ++ pending

/-- A block a form opens, bracketed as layout shows it. -/
def block (read : Syntax → TokM SentenceItems) (stx : Syntax) : TokM (Array Item) := do
  if (← get).skipBlocks then return #[inserted .indent, inserted .dedent]
  return #[inserted .indent] ++ (← sentences read (blockSentences stx)) ++ #[inserted .dedent]

/-- A frame on the sentence it takes: the frame first, then the sentence's own. -/
def framed (frame : Array Item) (inner : SentenceItems) : SentenceItems :=
  { inner with frames := frame ++ inner.frames }

/-- How a supposition's verb begins (`supposeVerb`): `Suppose`, `Assume`, or after a lead, `Now
suppose`, `Similarly, suppose`. The lead, and the verb's words. -/
def supposeVerb (stx : Syntax) : TokM (Array Item × Array Syntax) := do
  let v := stx[0]
  if v.getKind == groupKind then
    return (← leadBefore v[0] v[1], #[v[2]])
  return (#[], #[v])

/-- The clause a supposition writes acknowledging the induction hypothesis (`inductionClause`): `,
and the desired result holds for` and what it gives, a frame. -/
def inductionClause (stx : Syntax) : TokM (Array Item) := do
  let c := stx[0]
  let words := #[c[0], c[1], c[3], c[4], c[5], c[6], c[7]]
  let head := #[← phraseOver .andTheDesiredResultHoldsFor words] ++ (← drop #[c[2]])
  let what := c[8]
  if what.getKind == groupKind && what.getNumArgs == 5 then
    return head ++ #[← phraseOver .allSmallerValuesOf #[what[0], what[1], what[2], what[3]],
      ← formula what[4]]
  return head ++ #[← formula what]

/-- `Let` and its lead (`letVerb`): the lead, if any, and the verb. -/
def letVerb (stx : Syntax) : TokM (Array Item × Syntax) := do
  let v := stx[0]
  if v.getKind == groupKind then return (← leadBefore v[0] v[1], v[2])
  return (#[], v)

/-- The relation, `=` or `∈`, that ends a typed binding's rightmost branch, as the elaborator
finds it (`Arta.splitTrailingRelation`): `Fin m → V = u` is `Fin m → (V = u)`. -/
partial def trailingRelationNode? : Syntax → Option Syntax
  | stx@(.node _ kind args) =>
    if (kind == `«term_=_» || kind == `«term_∈_») && args.size == 3 then some stx
    else if args.isEmpty then none else trailingRelationNode? args.back!
  | _ => none

/-- A typed binding's formula split at its trailing relation, as the elaborator splits it
(`Arta.splitTrailingRelation`): the type, the relation's atom, and the value or set after it. -/
def trailingRelation? (typed : Syntax) : Option (Syntax × Syntax × Syntax) := do
  let (τ, _, rest) ← Arta.splitTrailingRelation typed
  return (τ, (← trailingRelationNode? typed)[1], rest)

/-- `Define x : τ = t`, one formula that the sentence splits at its trailing relation, as the
elaborator does: `: τ`, `= t`; `: τ` alone if it has no `=`. -/
def typedDefinition (colon typed : Syntax) : TokM (Array Item) := do
  if let some (τ, relation, t) := trailingRelation? typed then
    if atomText relation == "=" then
      return #[← tokOver (.punct .colon) #[colon], ← formula τ,
        ← tokOver (.punct .equals) #[relation], ← formula t]
  return #[← tokOver (.punct .colon) #[colon], ← formula typed]

/-- A label `(a)` or `(hlen)` beginning a part or naming a fact (`partSentence`, `caseLabel`): a
part's label is one lowercase letter. -/
def partOrFact (parts : Array Syntax) (ident : Syntax) : TokM Item := do
  let s := (identName ident).toString
  if s.length == 1 && s.front.isLower then tokOver (.part s.front) parts
  else tokOver (.factLabel (identName ident)) parts

/-- A label beginning a part, in a sentence or an aim: a label the statement declares by the
letter of its item (`labelLetter`), any other as `partOrFact` reads it. -/
def partLabel (parts : Array Syntax) (ident : Syntax) : TokM Item := do
  if Labels.declared (← getEnv) ident then tokOver (.part (← labelLetter ident)) parts
  else partOrFact parts ident

/-- What `To …,` aims at (`toAim`), with its comma: `to prove that p`, `to prove (b)`, `to prove
uniqueness`, `to prove the other direction`, `to do this`. -/
def aim (toWord aimStx comma : Syntax) : TokM (Array Item) := do
  let a := aimStx[0]
  let commaTok ← tokOver (.punct .comma) #[comma]
  let words (parts : Array Syntax) : Array Syntax := #[toWord] ++ parts
  -- `show`, `prove`, `check`, `verify`, then what.
  if a.getKind == groupKind && a[0].getKind == `Arta.showVerb then
    let what := a[1]
    match firstAtomText what with
    | "that" =>
      let p := what[1]
      if p.getKind == `Arta.conditionHolds then
        return #[← phraseOver .toProve (words #[a[0], what[0]]),
          ← tokOver (.condition (← labelLetter p[0][1])) #[p[0]]] ++ (← drop #[p[1]]) ++ #[commaTok]
      return #[← phraseOver .toProveThat (words #[a[0], what[0]]), ← formula p, commaTok]
    | "(" =>
      return #[← phraseOver .toProve (words #[a[0]]), ← partLabel #[what] (if Labels.declared (← getEnv) what then what else what[1]), commaTok]
    | _ => match Arta.PremiseNames.kindOf? (← getEnv) (Arta.atomsOf what) with
      | some .uniqueness => return #[← phraseOver .toProveUniqueness (words #[a[0], what]), commaTok]
      | some .otherDirection => return #[← phraseOver .toProveTheOtherDirection (words #[a[0], what]), commaTok]
      | some .goal => return #[← phraseOver .toProveThat (words #[a[0], what]),
          ← holeOver (.namedPremise (" ".intercalate (Arta.atomsOf what))) #[], commaTok]
      | none => problem what "this is not a declared premise name"; return #[]
  match firstAtomText a with
  | "complete" =>
    let that := a[3]
    if absent that then return #[← phraseOver .toDoThis (words #[a[0], a[1], a[2]]), commaTok]
    let p := that[1]
    if p.getKind == `Arta.conditionHolds then
      return #[← phraseOver .toProve (words #[a[0], a[1], a[2], that[0]]),
        ← tokOver (.condition (← labelLetter p[0][1])) #[p[0]]] ++ (← drop #[p[1]]) ++ #[commaTok]
    return #[← phraseOver .toProveThat (words #[a[0], a[1], a[2], that[0]]), ← formula p, commaTok]
  | _ => return #[← phraseOver .toDoThis (words #[a]), commaTok]

/-- The structural reading has a written-name placeholder even when a phrase is not
registered, just as an unresolved citation does. Elaboration, native slot filling and source
replay still require an actual operation declaration. The pair makes the list nonempty. -/
def operationSourceNames (env : Environment) (call : Arta.OperationCall) : Name × List Name :=
  match (Arta.operationCandidates env call).toList.map (·.name) with
  | [] => (.mkSimple call.phrase, [])
  | first :: alternatives => (first, alternatives)

/-- The operation an operation sentence names, by its word and shape, as the core's
`Reason.derived` records it: its name, the variables it replaces, by name, its operands, and the
facts it operates on (`none` the latest), each list closed by its comma. The translator names the
operation as this table does. -/
def operationReason (op : Syntax) (leadStx : Syntax) : TokM (Array Item) := do
  let op := Arta.operationForm op
  let args := op.getArgs
  let noVariables := inserted (.punct .comma)
  let fact (ref : Syntax) : TokM (Array Item) := do
    let r := ref[0]
    if r.getKind == `Arta.latestFact then return #[← phraseOver .theEquationAbove #[r]]
    cited r
  let factList (refs : Array (Array Syntax × Syntax)) : TokM (Array Item) := do
    let mut out := #[]
    for ((sep, ref), i) in refs.zipIdx do
      if i > 0 then out := out.push (← phraseOver .and sep)
      out := out ++ (← fact ref)
    return out.push (inserted (.punct .comma))
  let operands (terms : Array Syntax) : TokM (Array Item) :=
    andList { items := terms, separators := terms.pop.map fun _ => #[] } fun t => return #[← formula t]
  let word := args[0]!
  let reason ← if let some call := Arta.operationCall? op then do
      let (first, alternatives) := operationSourceNames (← getEnv) call
      let declarations := first :: alternatives
      let key := Item.hole (.operation declarations) []
      let start := #[← phraseOver .applying #[word], key, noVariables]
      match op.getKind with
      | `Arta.operationUnary => pure (start ++ (← operands #[op[1]]) ++
          #[← phraseOver .to #[op[2], op[3], op[4], op[5]]] ++ (← factList #[(#[], op[6])]))
      | `Arta.operationPair => pure (start ++ (← operands #[]) ++
          #[inserted (.phrase .to), ← phraseOver .theEquationAbove #[op[1]],
            inserted (.phrase .and), inserted (.phrase .theEquationAbove), inserted (.punct .comma)])
      | `Arta.operationDifference => pure (start ++ (← operands #[]) ++
          #[inserted (.phrase .to)] ++ (← factList #[(#[], op[1]), (#[op[2]], op[3])]))
      | `Arta.operationScale => pure (start ++ (← operands #[op[6]]) ++
          #[← phraseOver .to #[op[1], op[2], op[3], op[5], op[7]]] ++ (← factList #[(#[], op[4])]))
      | `Arta.operationTakeNamed =>
        let phrase := op[1].getArgs
        pure (#[← phraseOver .applying #[word],
          ← holeOver (.operation declarations) phrase.pop, noVariables] ++ (← operands #[]) ++
          #[← phraseOver .to #[phrase.back!, op[2], op[3], op[4]]] ++ (← factList #[(#[], op[5])]))
      | `Arta.operationTakeBare => pure (#[← phraseOver .applying #[word],
          ← holeOver (.operation declarations) #[op[1], op[2]], noVariables] ++ (← operands #[]) ++
          #[inserted (.phrase .to), inserted (.phrase .theEquationAbove), inserted (.punct .comma)] ++
          (← drop #[op[3]]))
      | _ => problem op "no operation operand shape"; pure #[]
    else if op.getKind == `Arta.operationTakeValue then do
      let on ← if absent op[4] then pure #[inserted (.phrase .to), inserted (.phrase .theEquationAbove),
          inserted (.punct .comma)]
        else pure (#[← phraseOver .to #[op[4][0]]] ++ (← factList #[(#[], op[4][1])]))
      pure (#[← phraseOver .applying #[word], inserted (.name `instantiate), ← nameTok op[1],
          inserted (.punct .comma)] ++ (← operands #[op[3]]) ++ on ++ (← drop #[op[2]]))
    else do
      let l := sepList op[1]
      let variables ← andList { items := l.items.map (·[0]), separators := l.separators } fun x =>
        return #[← nameTok x]
      let withs ← drop (l.items.map (·[1]))
      pure (#[← phraseOver .applying #[word], inserted (.name `replace)] ++ variables ++
        (← operands (l.items.map (·[2]))) ++ withs ++
        #[← phraseOver .to #[op[2]]] ++ (← factList #[(#[], op[3])]))
  let selection : ArtaSemantics.LatestSelection := match Arta.operationSelectionOf op with
    | .equations => .equations | .equation => .equation | .inequality => .inequality
    | .relation => .relation | .about name => .about name.eraseMacroScopes
  return reason.extract 0 2 ++ #[inserted (.selection selection)] ++
    reason.extract 2 reason.size ++ (← drop #[leadStx])

/-! ## The forms' clauses -/

/-- What an induction generalizes, `, for every y and z` (`inductionGeneralizing`): `, for every`
and the names, as a list. -/
def generalizingItems (stx : Syntax) : TokM (Array Item) := do
  if absent stx then return #[]
  let clause := stx[0]
  let binding := clause[3]
  let groups := Arta.Binders.groupsOf binding
  let prefixTokens := #[← phraseOver .forEvery #[clause[0], clause[1], clause[2]]]
  let further ← match Arta.Binders.suchThat? binding with
    | none => pure #[]
    | some p => pure #[← phraseOver .andFurther #[binding[1][0][0], binding[1][0][1]], ← formula p]
  if groups.size == 1 then
    let witnesses := mkNode `Arta.witnessNames #[binding[0]]
    let domain ← witnessNames witnesses
    let property := match groups[0]!.domain with
      | .pred .. | .noun .. => #[Item.hole .generalizedProperty []]
      | _ => #[]
    let asType := match groups[0]!.domain with
      | .pred _ _ _ => #[Item.hole .asType []]
      | _ => #[]
    return prefixTokens ++ domain ++ further ++ property ++ asType
  -- More than one bare group is the familiar `x and y`. Other groups retain each domain
  -- through an independently elaborated type and one conjunction of their stated predicates.
  let rawGroups := binding[0][0].getSepArgs
  let separators := Arta.oddArgs binding[0][0]
  let mut ns : SourceList := { items := #[] }
  let mut types : Array Item := #[]
  let mut propertySpans : Array Syntax := #[]
  let mut optionalWords : Array Item := #[]
  let typed := groups.any fun g => match g.domain with | .none => false | _ => true
  for i in [:groups.size] do
    let g := groups[i]!
    let raw := rawGroups[i]![0]
    let nameList ← if raw.getKind == ``Arta.Binders.nameGroup then do
        optionalWords := optionalWords ++ (← drop #[raw[0]])
        pure (bindingNames raw[1])
      else pure (nounBindingSource raw).1
    if !ns.items.isEmpty then ns := { ns with separators := ns.separators.push #[separators[i - 1]!] }
    ns := { items := ns.items ++ nameList.items, separators := ns.separators ++ nameList.separators }
    if typed then
      for j in [:g.names.size] do
        let stated? := if raw.getKind == ``Arta.Binders.nameGroup then raw[1][1].getOptional? else none
        let sep ← if let some stated := stated? then
            if j == 0 && stated.getKind == ``Arta.Preamble.typeBinding then
              tokOver (if types.isEmpty then .phrase .ofTheTypes else .phrase .and) #[stated[0]]
            else pure (inserted (if types.isEmpty then .phrase .ofTheTypes else .phrase .and))
          else pure (inserted (if types.isEmpty then .phrase .ofTheTypes else .phrase .and))
        let τ ← match g.domain with
          | .type τ => if j == 0 then formula τ else pure (Item.implicitCopy (← formula τ))
          | _ => pure (Item.hole (.generalizedType g.names[j]!.getId) [])
        types := types ++ #[sep, τ]
      match g.domain with
      | .pred pred _ _ => propertySpans := propertySpans.push pred
      | .noun _ _ holes => propertySpans := propertySpans ++ (nounBindingSource raw).2 ++ holes.map (·.raw)
      | _ => pure ()
  let property ← if propertySpans.isEmpty then pure #[] else
      pure #[← holeOver .generalizedProperty propertySpans]
  return prefixTokens ++ (← names ns) ++ types ++
    (if typed then #[inserted (.punct .comma)] else #[]) ++ further ++ property ++ optionalWords

/-- `Let x, y ∈ S`, `Let x : S`, `Let x > 0`: `let` and the binders. A plain `: S` normalizes to
its synonym `∈ S`, with the colon's original source span. `Let x = t` defines. `Let x : τ = t`
and `Let x : τ ∈ S`, split at the trailing relation, define `x` and bind it in `S`: the syntax
decides, and a hypothesis written so is the elaborator's error. `Let … be such
that p` introduces its names, then supposes `p`. After a written binder, normalize its further
supposition with the core's `∧` marker, before the bound's implicit property and type. These are
separate statements, not one conjunctive hypothesis. A noun phrase, `Let m and n be multiples of
3`, is its names and the phrase, `such that p` after it, then what the phrase says of the names and
the type it gives them, holes the translator fills (`Core.letClause`). A `Let` of several groups is
read as its pieces (`sentences`); read alone, as a quotation reads one, it is a gap. -/
def letSentenceClause : Clause := fun _ stx => do
    let (lead, verb) ← letVerb stx[0]
    let what := stx[1]
    if what.getKind == ``Arta.letDefinition then
      return { body := lead ++ #[← phraseOver .define #[verb], ← nameTok what[0][0],
        ← tokOver (.punct .equals) #[what[1]], ← formula what[2]] }
    let groups := what[0][0].getSepArgs.map fun g =>
      if g.getKind == ``Arta.Binders.group then g[0] else g
    let some g := groups[0]? | return { body := #[← holeOver (.gap "a `Let` of no name") #[what]] }
    if groups.size > 1 then
      return { body := lead ++ #[← phraseOver .let #[verb],
        ← holeOver (.gap "a `Let` of several groups, read apart from its text") #[what]] }
    if (Arta.Binders.nounGroup? g).isSome then
      let further ← if what[1].getNumArgs == 0 then pure #[] else
        let st := what[1][0]
        pure (#[← phraseOver .andFurther (st[0].getArgs ++ #[st[1], st[2]]), ← formula st[3]] ++
          (← obligation what[1][1] what[1][2]))
      return { body := lead ++ #[← phraseOver .let #[verb]] ++ (← nounWitnessNames g) ++ further ++
        #[Item.hole .property [], Item.hole .asType []] }
    if g.getKind != ``Arta.Binders.nameGroup then
      return { body := lead ++ #[← phraseOver .let #[verb],
        ← holeOver (.gap "a `Let` of an unrecognized group") #[what]] }
    let binding := g[1]
    let ns ← names (bindingNames binding)
    let introTokens := lead ++ #[← phraseOver .let #[verb]] ++ (← drop #[g[0]]) ++ ns
    let stated? := binding[1].getOptional?
    if what[1].getNumArgs != 0 then
      let such := what[1]
      let st := such[0]
      let words := st[0].getArgs ++ #[st[1], st[2]]
      let ob ← obligation such[1] such[2]
      let some stated := stated? |
        return { body := introTokens ++ (← suchThat words st[3]) ++ ob }
      let further := #[← phraseOver .andFurther words, ← formula st[3]]
      let (relation, side, typeColon?) := if stated.getKind == ``Arta.Preamble.typeBinding then
          (Lean.mkAtomFrom stated[0] "∈", stated[1], some stated[0])
        else (stated[0][0], stated[0][1], none)
      let boundTokens ← bound relation side (typeColonStx? := typeColon?)
      let binder := boundTokens.extract 0 2 ++ further ++ boundTokens.extract 2 boundTokens.size
      return { body := introTokens ++ binder ++ ob }
    let some stated := stated? | return { body := introTokens }
    if stated.getKind == ``Arta.Preamble.typeBinding then
      -- `: τ`, `: τ ∈ S`, or `: τ = t`.
      let typed := stated[1]
      let some (τ, relation, rest) := trailingRelation? typed |
        return { body := introTokens ++
          (← bound (Lean.mkAtomFrom stated[0] "∈") typed (typeColonStx? := some stated[0])) }
      let typedPart := #[← tokOver (.punct .colon) #[stated[0]], ← formula τ]
      if atomText relation == "=" then
        return { body := lead ++ #[← phraseOver .define #[verb], ← nameTok binding[0][0][0]] ++
          typedPart ++ #[← tokOver (.punct .equals) #[relation], ← formula rest] }
      return { body := introTokens ++ typedPart ++ (← bound relation rest) }
    -- A binder predicate, `∈ S`, `> 0`.
    let pred := stated[0]
    return { body := introTokens ++ (← bound pred[0] pred[1]) }

/-- A naming clause, `, and call this h` or `, and call this the positivity hypothesis`: its
phrase, then the name. -/
def namingItems (c : Syntax) : TokM (Array Item) := do
  let named ← if c[4].getKind == ``Arta.hypothesisPhrase then
      tokOverAs .factName (.name (Numbering.phraseIdentifier (Arta.phraseWordsOf c[4]))) #[c[4]]
    else nameTokAs .factName c[4]
  return #[← phraseOver .andCallThis #[c[0], c[1], c[2], c[3]], named]

/-- An optional naming clause's items. -/
def optNamingItems (group : Syntax) : TokM (Array Item) :=
  if absent group then pure #[] else namingItems group[0]

/-- `Suppose p`, `Now suppose that p`, `Suppose p := j` (a case); `Suppose not`: `suppose for a
contradiction that`, the goal's negation implicit; `Suppose p, and call this h`: `, and call this` and
the name, after the formula; the induction hypothesis's clause first, with the frames. `Suppose`
only supposes. -/
def supposeSentenceClause : Clause := fun _ stx => do
    let (lead, verb) ← supposeVerb stx[0]
    let that ← drop #[stx[1]]
    if (Arta.splitSuppositions stx).isSome then
      return { body := lead ++ #[← phraseOver .suppose verb] ++ that ++
        #[← holeOver (.gap "a `Suppose` of several suppositions, read apart from its text") #[stx[2]]] }
    let p := Arta.supposedFormulaOf stx
    let naming := Arta.supposedNamingOf stx
    let naming ← if absent naming then pure #[] else namingItems naming[0]
    let frames ← if absent stx[3] then pure #[] else inductionClause stx[3]
    let ob ← obligation stx[4] stx[5]
    if p.isIdent && p.getId == `not then
      return { frames, body := lead ++ #[← phraseOver .supposeForAContradictionThat (verb.push p),
        .hole .negatedGoal []] ++ that ++ naming ++ ob }
    return { frames, body := lead ++ #[← phraseOver .suppose verb] ++ that ++ #[← formula p] ++
      naming ++ ob }

/-- `Suppose for a contradiction that p`. -/
def supposeContradictionClause : Clause := fun _ stx => do
    let (lead, verb) ← supposeVerb stx[0]
    let commas ← drop #[stx[0][1], stx[4]]
    return { body := lead ++ #[← phraseOver .supposeForAContradictionThat
      (verb ++ #[stx[1], stx[2], stx[3], stx[5]])] ++ commas ++ #[← formula stx[6]] }

/-- `Without loss of generality, suppose p := j`. -/
def wlogSentenceClause : Clause := fun _ stx => do
    return { body := #[← phraseOver .withoutLossOfGeneralitySuppose #[stx[0]]] ++ (← drop #[stx[1]]) ++
      #[← formula stx[2]] ++ (← obligation stx[3] stx[4]) }

/-- `We use strong induction on n, for every y`. -/
def strongInductionSentenceClause : Clause := fun _ stx => do
    let measure := stx[5]
    let value ← if measure.getKind == ``«term_=_» && measure[0].isIdent then
        pure #[← nameTok measure[0], ← tokOver (.punct .equals) #[measure[1]], ← formula measure[2]]
      else pure #[← formula measure]
    return { body := #[← phraseOver .weUseStrongInductionOn #[stx[0], stx[1], stx[2], stx[3], stx[4]]] ++
      value ++ (← generalizingItems stx[6]) }

/-- `We use induction on x using P, for every y`; the further values a principle takes, `on x,
y and z`, each after the phrase `and` its separator reads. -/
def inductionSentenceClause : Clause := fun _ stx => do
    let principle ← if absent stx[6] then pure #[] else
      pure (#[← phraseOver .using #[stx[6][0]]] ++ (← cited stx[6][1]))
    let mut further := #[]
    for t in stx[5].getArgs do
      let (words, item) := Arta.inductionTargetParts t
      further := further ++ #[← phraseOver .and words, ← formula item]
    return { body := #[← phraseOver .weUseInductionOn #[stx[0], stx[1], stx[2], stx[3]],
      ← formula stx[4]] ++ further ++ principle ++ (← generalizingItems stx[7]) }

/-- `We use [strong] induction on the size of x`: `we use strong induction on <sizeOf x>`; `the
size n of x`, `we use strong induction on n = <sizeOf x>`, as `on n = sizeOf x` reads. -/
def sizeInductionSentenceClause : Clause := fun _ stx => do
    let named ← match Arta.sizeName? stx with
      | some name => pure #[← nameTok name, inserted (.punct .equals)]
      | none => pure #[]
    return { body := #[← phraseOver .weUseStrongInductionOn
        #[stx[0], stx[1], stx[2], stx[3], stx[4], stx[5], stx[6], stx[8]]] ++ named ++
      #[← holeOver (.sizeOf (← textOf stx[9])) #[stx[9]]] ++ (← generalizingItems stx[10]) }

/-- `We consider the cases of x using P`. -/
def casesOf (stx : Syntax) : TokM (Array Item) := do
  let principle ← if absent stx[6] then pure #[] else
    pure (#[← phraseOver .using #[stx[6][0]]] ++ (← cited stx[6][1]))
  return #[← phraseOver .weConsiderTheCasesOf #[stx[0], stx[1], stx[2], stx[3], stx[4]],
    ← formula stx[5]] ++ principle

/-- `We consider the cases p, q, and r := j`, or `the cases p and ¬ p`: the cases as a list. -/
def casesListed (stx : Syntax) : TokM (Array Item) := do
  return #[← phraseOver .weConsiderTheCases #[stx[0], stx[1], stx[2], stx[3]]] ++
    (← andList (groupedList stx[4] stx[5].getArgs) fun c => return #[← formula c]) ++
    (← obligation stx[6] stx[7])

/-- `casesOf` as a sentence. -/
def casesSentenceClause : Clause := fun _ stx => return { body := ← casesOf stx }

/-- `casesListed` as a sentence. -/
def enumeratedCasesClause : Clause := fun _ stx => return { body := ← casesListed stx }

/-- `We consider how h was derived`: `we consider the cases of h`. -/
def inversionSentenceClause : Clause := fun _ stx => do
    return { body := #[← phraseOver .weConsiderTheCasesOf #[stx[0], stx[1], stx[2], stx[4], stx[5]],
      ← formula stx[3]] }

/-- `We prove the following simultaneously, by induction on h:` and its claims: the name `h`, or
`the derivations of` and its judgments, then each claim its label, a part's, and its statement. -/
def simultaneousInductionClause : Clause := fun _ stx => do
    let claims ← stx[11].getArgs.mapM fun c => do
      let label ← match c[1].getId.toString.toList with
        | [l] => tokOver (.part l) #[c[0], c[1], c[2]]
        | _ => holeOver (.gap "a claim's label is a letter") #[c[0], c[1], c[2]]
      return #[label, ← formula c[3]]
    -- What it is on: the variable; `the derivations of` and the judgments, a list; or the values
    -- a principle takes, each further one after `and`, then `using` and the principle.
    let subject := stx[9][0]
    let inducted ← if subject.isIdent then pure #[← nameTok subject]
      else if subject.getKind == ``Arta.principleSubject then do
        let mut out := #[← formula subject[0]]
        for t in subject[1].getArgs do
          let (words, item) := Arta.inductionTargetParts t
          out := out ++ #[← phraseOver .and words, ← formula item]
        pure (out ++ #[← phraseOver .using #[subject[2]]] ++ (← cited subject[3]))
      else do
        let judgments := groupedList subject[3] subject[4].getArgs
        pure (#[← phraseOver .theDerivationsOf #[subject[0], subject[1], subject[2]]] ++
          (← andList judgments fun j => return #[← formula j]))
    return { body := #[← phraseOver .weProveTheFollowingSimultaneouslyByInductionOn
        #[stx[0], stx[1], stx[2], stx[3], stx[4], stx[5], stx[6], stx[7], stx[8]]] ++ inducted ++
      #[← tokOver (.punct .colon) #[stx[10]]] ++ claims.flatten }

/-- `We consider how f x was computed`: its own phrases around the computation. -/
def computationSentenceClause : Clause := fun _ stx => do
    return { body := #[← phraseOver .weConsiderHow #[stx[0], stx[1], stx[2]], ← formula stx[3],
      ← phraseOver .wasComputed #[stx[4], stx[5]]] }

/-- `Unfolding f and g in h and the goal, we consider the cases of e using P`, or `the cases p and
¬ p`. -/
def unfoldingCasesSentenceClause : Clause := fun _ stx => do
    let ns := groupedList stx[1] stx[2].getArgs
    let mut unfolded := #[]
    for (n, i) in ns.items.zipIdx do
      if i > 0 then unfolded := unfolded.push (← phraseOver .and ns.separators[i - 1]!)
      unfolded := unfolded.push (← citedName n[0])
    let places ← if absent stx[3] then pure #[← tokOver (.punct .comma) #[stx[4]]] else do
      let ps := groupedList stx[3][1] stx[3][2].getArgs
      pure (#[← phraseOver .in #[stx[3][0]]] ++ (← andList ps (fun p => do
        let p := p[0]
        if p.getKind == groupKind then return #[← phraseOver .theGoal #[p]]
        if p.isIdent then return #[← citedName p]
        return #[← holeOver (.gap "an unfolding is made in a hypothesis named, or the goal") #[p]])
        #[stx[4]]))
    let analysis := Arta.unfoldedCases stx
    let cases ← if analysis.isOfKind ``Arta.enumeratedCases then casesListed analysis
      else casesOf analysis
    return { body := #[← phraseOver .unfolding #[stx[0]]] ++ unfolded ++ places ++ cases }

/-- Shared binders in a case's `where` clause, normalized to its checked premises.
Each binding's source belongs to its formula; repeated copies of one type have no new span. -/
def caseBindingItems (item : Syntax) : TokM (Array Item) := do
  let binders := item[1][0]
  let groups := binders[0][0].getSepArgs
  let separators := binders[0][0].getArgs
  let mut out := #[]
  let mut count := 0
  for group in groups, i in [:groups.size] do
    let parts := Arta.caseBindingPremises group
    if i > 0 then
      if count == 0 || parts.isEmpty then out := out ++ (← drop #[separators[2*i-1]!])
      else out := out.push (← phraseOver .and #[separators[2*i-1]!])
    if parts.isEmpty then out := out ++ (← drop #[group])
    for ((_, label?), k) in parts.zipIdx do
      if k > 0 then out := out.push (inserted (.phrase .and))
      let token ← formula group
      out := out.push (if k == 0 then token else
        match token with | .tok t _ => .tok t [] | t => t)
      if let some label := label? then
        out := out ++ #[inserted (.phrase .andCallThis), inserted (.name label)]
      count := count + 1
  if let some condition := binders[1].getOptional? then
    if count == 0 then out := out ++ (← drop #[condition[0], condition[1]])
    else out := out.push (← phraseOver .and #[condition[0], condition[1]])
    out := out.push (← formula condition[2])
  return out ++ (← optNamingItems item[2])

/-- `Case p, where q and r`, then its block: the pattern as the validator resolves it. -/
def caseSentenceClause : Clause := fun read stx => do
    -- The case's patterns, a hole, then the clause that names its supposition, as the printer
    -- writes them.
    let patterns := Arta.casePatternsNode stx
    let label ← if absent stx[1] then optNamingItems stx[2][2] else
      pure #[← partOrFact #[stx[1][0]] stx[1][0][1]]
    let premises ← if absent stx[3] then pure #[] else do
      let w := stx[3]
      let ps := groupedList w[2] w[3].getArgs
      pure (#[← phraseOver .where #[w[0], w[1]]] ++ (← andList ps fun p => do
        if p[1].getKind == ``Arta.caseBinding then return ← caseBindingItems p
        if absent p[0] then return #[← formula p[1]] ++ (← optNamingItems p[2])
        return #[← formula p[1], ← partOrFact #[p[0]] p[0][1]]))
    let pattern ← holeOver (.pattern (← textOf patterns)) #[patterns]
    if absent stx[1] then
      return { body := #[← phraseOver .case #[stx[0]], pattern] ++ label ++ premises ++
        (← block read stx[4]) }
    return { body := #[← phraseOver .case #[stx[0]]] ++ label ++ #[pattern] ++ premises ++
      (← block read stx[4]) }

/-- `Proof of the base case`, then its block: `case`, the part name a hole the walk resolves to the
case's constructor and fields, as a `Case`'s pattern is. -/
def caseHeadingClause : Clause := fun read stx => do
    return { body := #[← phraseOver .case #[stx[0], stx[1]],
      ← holeOver (.pattern (← textOf stx[2])) #[stx[2]]] ++ (← block read stx[3]) }

/-- `We use induction on k, proving P for k = a, …, b`, in the order the stated motive prints it. Its
cases are `Case` sentences, read as any case is, the walk resolving each pattern. -/
def statedMotiveClause : Clause := fun _ stx => do
    return { body := #[← phraseOver .statedInductionOn #[stx[0], stx[1], stx[2], stx[3]],
      ← nameTok stx[4], ← phraseOver .proving #[stx[5], stx[6]], ← formula stx[7],
      ← phraseOver .for #[stx[8]], ← nameTok stx[9], ← tokOver (.punct .equals) #[stx[10]],
      ← formula stx[11], ← tokOver (.punct .comma) #[stx[12]],
      ← tokOver (.punct .ellipsis) #[stx[13]], ← tokOver (.punct .comma) #[stx[14]],
      ← formula stx[15]] }

/-- `The desired result follows from X and Y := j`: `by X and Y , this is the desired result := j`. -/
def desiredFollowsClause : Clause := fun _ stx => do
    let reasons ← if absent stx[4] then pure #[] else
      let (items, separators) := Arta.citedListParts stx[4][1][0]
      pure (#[← phraseOver .by #[stx[4][0]]] ++ (← andList { items, separators } cited))
    return { body := reasons ++
      #[← phraseOver .thisIsTheDesiredResult #[stx[0], stx[1], stx[2], stx[3]]] ++
      (← justification stx[5]) }

/-- `In each case, S`, `In each remaining case, S`, `In the cases p and q, S`: the scope, a frame. -/
def eachCaseSentenceClause : Clause := fun read stx => do
    let sel := stx[1][0]
    let comma := stx[2]
    let frame ← if sel.getKind == `Arta.eachCaseSelector then
      let p : Phrase := if absent sel[1] then .inEachCase else .inEachRemainingCase
      pure #[← phraseOver p #[stx[0], sel], ← tokOver (.punct .comma) #[comma]]
    else if sel.getKind == `Arta.namedCaseSelector then
      pure (#[← phraseOver .inTheCases #[stx[0], sel[0], sel[1]]] ++
        (← andList { items := #[sel[2]] } (fun c => return #[← holeOver (.pattern (← textOf c)) #[c]]) #[comma]))
    else
      pure (#[← phraseOver .inTheCases #[stx[0], sel[0], sel[1]]] ++
        (← andList (namedCasesList sel) (fun c => return #[← holeOver (.pattern (← textOf c)) #[c]]) #[comma]))
    let inner := stx[3]
    if inner.getKind == ``Lean.Parser.Tactic.tacticSeqIndentGt ||
        inner.getKind == ``Lean.Parser.Tactic.tacticSeq then
      return { frames := frame, body := (← block read inner) }
    return framed frame (← read inner)

/-- `(2.29) S`: the display's number, a frame; the fact it leaves is cited as `2.29`. -/
def numberedDisplayClause : Clause := fun read stx => do
    let number := (stx[1].isLit? scientificLitKind).getD ""
    let frame := #[← tokOver (.display number) #[stx[0], stx[1], stx[2]]]
    let inner ← read stx[3]
    modify fun s => { s with displays := s.displays.push number }
    return framed frame inner

/-- `Suppose (a) holds, so p`: `suppose (a) holds <the condition>`, the lead apart, and `, so p` its consequence. -/
def supposeConditionClause : Clause := fun _ stx => do
    let l := stx[0][0]
    let (lead, verb) ← if l.getKind == `Arta.supposeVerb then supposeVerb l else do
      -- `First suppose`, `Finally, suppose`, `Conversely, now suppose`: the words before the verb a
      -- lead.
      let ws := l.getArgs
      let leadWords := ws.pop.flatMap atomsOf |>.filter (atomText · != ",")
      let commas := ws.pop.flatMap atomsOf |>.filter (atomText · == ",")
      let spelled := " ".intercalate (leadWords.toList.map atomText) |>.capitalize
      pure (#[← tokOver (.lead spelled) leadWords] ++ (← drop commas), #[ws.back!])
    let c ← labelLetter stx[2][1]
    let move := #[← phraseOver .suppose verb] ++ (← drop #[stx[1]]) ++
      #[← tokOver (.condition c) #[stx[2]], ← phraseOver .holds #[stx[3]], .hole (.condition c) []]
    let so ← if absent stx[4] then pure #[] else do
      let g := stx[4][0]
      let c ← chain stx[4][1] (rangeOpens := false)
      let thatWord := if g.getNumArgs == 3 then #[g[2]] else #[]
      pure (#[← phraseOver .so #[g[0], g[1]]] ++ (← drop thatWord) ++ c.claim ++ c.consequences)
    return { body := lead ++ move ++ so }

/-- `This completes the proof that (a) implies (b)`. -/
def completesImplicationClause : Clause := fun _ stx => do
    let impl := stx[5]
    return { body := #[← phraseOver .thisCompletesTheProof #[stx[0], stx[1], stx[2], stx[3]],
      ← phraseOver .that #[stx[4]], ← tokOver (.condition (← labelLetter impl[0][1])) #[impl[0]],
      ← phraseOver .implies #[impl[1]],
      ← tokOver (.condition (← labelLetter impl[2][1])) #[impl[2]]] }

/-- `We have shown that (a) ⇒ (b) ⇒ (a), completing the proof`: the labels as a list. -/
def implicationsShownClause : Clause := fun _ stx => do
    let ls := groupedList stx[4] stx[5].getArgs
    let labels ← andList ls fun l => return #[← tokOver (.condition (← labelLetter l[1])) #[l]]
    let e ← if absent stx[6] then pure #[] else do
      let comma := stx[6][0]
      let what := stx[6][1]
      if firstAtomText what == "completing" then
        pure #[← phraseOver .completingTheProof #[comma, what]]
      else
        let (statement, _) ← labelStatement what[3]
        pure (#[← phraseOver .whichShowsThat #[comma, what[0], what[1], what[2]]] ++ statement)
    return { body := #[← phraseOver .weHaveShownThat #[stx[0], stx[1], stx[2], stx[3]]] ++ labels ++ e }

/-- `First suppose p`. -/
def firstSupposeClause : Clause := fun _ stx => do
    return { body := #[← phraseOver .firstSuppose #[stx[0], stx[1]], ← formula stx[2]] }

/-- `Conversely, suppose q`. -/
def converselySupposeClause : Clause := fun _ stx => do
    return { body := #[← phraseOver .converselySuppose #[stx[0], stx[1], stx[2]], ← formula stx[3]] }

/-- `Take t, u := j`: the witnesses as a list. -/
def takeSentenceClause : Clause := fun _ stx => do
    return { body := #[← phraseOver .take #[stx[0]]] ++
      (← andList (groupedList stx[1] stx[2].getArgs) fun t => return #[← formula t]) ++
      (← justification stx[3]) }

/-- `Define x = t`, `Define x : τ = t`. -/
def defineSentenceClause : Clause := fun _ stx => do
    let what := stx[2]
    let rest ← if atomText what[0] == "=" then
      pure #[← tokOver (.punct .equals) #[what[0]], ← formula what[1]]
    else typedDefinition what[0] what[1]
    return { body := #[← phraseOver .define #[stx[0]], ← nameTok stx[1]] ++ rest }

/-- `We need to show that p`. -/
def weShowClause : Clause := fun _ stx => do
    return { body := #[← phraseOver .weNeedToShow #[stx[0], stx[1], stx[2], stx[3]]] ++
      (← drop #[stx[4]]) ++ #[← formula stx[5]] }

/-- `It remains to show that p` (also `prove`, `check`, `verify`). -/
def remainsSentenceClause : Clause := fun _ stx => do
    return { body := #[← phraseOver .itRemainsToShow #[stx[0], stx[1], stx[2], stx[3]]] ++
      (← drop #[stx[4]]) ++ #[← formula stx[5]] }

/-- `This completes the proof`. -/
def completesSentenceClause : Clause := fun _ stx => do
    return { body := #[← phraseOver .thisCompletesTheProof #[stx]] }

/-- `We claim that p`, then its block: the claim, discharged by the block, its words dropped, the claim told by its block. -/
def weClaimClause : Clause := fun read stx => do
    return { body := (← drop #[stx[0], stx[1], stx[2]]) ++ #[← formula stx[3]] ++ (← block read stx[5]) }

/-- `It suffices to show that p using X := j`. -/
def sufficesSentenceClause : Clause := fun _ stx => do
    return { body := #[← phraseOver .itSufficesToShow #[stx[0], stx[1], stx[2], stx[3]]] ++
      (← drop #[stx[4]]) ++ #[← formula stx[5]] ++ (← obligation stx[6] stx[7]) }

/-- `Substituting e for x and f for y := j`: the substitutions as a list. -/
def substitutionSentenceClause : Clause := fun _ stx => do
    let middle := groupedList stx[1] stx[2].getArgs
    let l := if absent stx[4] then
        -- A comma closing the list is the list's own.
        middle
      else { items := middle.items.push stx[4][1],
             separators := middle.separators.push #[stx[3], stx[4][0]] }
    let close := if absent stx[4] then #[stx[3]] else #[]
    let pairs ← andList l (fun p => do
      return #[← formula p[0], ← phraseOver .for #[p[1]], ← formula p[2]]) close
    return { body := #[← phraseOver .substituting #[stx[0]]] ++ pairs ++ (← justification stx[5]) }

/-- `Choose x, y such that p := j`, `Choose (x : α) (y : β) such that p`. -/
def chooseSentenceClause : Clause := fun _ stx => do
    let move ← chooseMove #[stx[0]] stx[1] stx[2] stx[3] stx[4] stx[6] stx[7]
    return { body := move ++ (← consequences stx[8].getArgs.toList #[]) }

/-- `There exist x such that p := j`: `choose`. -/
def existSentenceClause : Clause := fun _ stx => do
    let move ← chooseMove #[stx[0][0], stx[0][1]] stx[1] stx[2] stx[3] stx[4] stx[6] stx[7]
    return { body := move ++ (← consequences stx[8].getArgs.toList #[]) }

/-- `(a) S`, `(hlen) S`: a part's label or a fact's, a frame; `(a)` alone frames the sentence after it. -/
def partSentenceClause : Clause := fun read stx => do
    let frame := #[← partLabel #[stx[0], stx[1], stx[2]] stx[1]]
    if absent stx[3] then return { frames := frame, frameOnly := true }
    return framed frame (← read stx[3][0])

/-- `(closed under addition) S`: a declared label of several words, as its item's letter. -/
def wordPartSentenceClause : Clause := fun read stx => do
    return framed #[← tokOver (.part (← labelLetter stx[0])) #[stx[0]]] (← read stx[1])

/-- A proof heading is the top-level goal aim over its declared parts. -/
def proofPartClause : Clause := fun _ stx => do
  let header := stx[0]
  return { frames := #[← phraseOver .toProveThat #[header],
      ← holeOver (.namedPremise (" ".intercalate (Arta.atomsOf header))) #[],
      inserted (.punct .comma)], frameOnly := true }

/-- `To prove that p, S`: the aim, a frame. -/
def toSentenceClause : Clause := fun read stx => do
    return framed (← aim stx[0] stx[1] stx[2]) (← read stx[3])

/-- `Remark: S`: an aside, a frame. -/
def remarkSentenceClause : Clause := fun read stx => do
    return framed #[← phraseOver .remark #[stx[0], stx[1]]] (← read stx[2])

/-- `This contradicts X`: the cited opponents retained in its implicit discharge. -/
def contradictsSentenceClause : Clause := fun _ stx => do
    let (l, close) := ending.contradictedList stx[2]
    let opponents ← andList l cited close
    return { body := #[← phraseOver .thisContradicts #[stx[0], stx[1]]] ++
      opponents ++ #[inserted (.phrase .byCitedContradiction)] ++ opponents.map Item.implicitCopy }

/-- `This is a contradiction`: `this contradicts ,`, nothing cited, `by inspection`. -/
def isContradictionClause : Clause := fun _ stx => do
    return { body := #[← phraseOver .thisContradicts #[stx[0], stx[1], stx[2], stx[3]],
      inserted (.punct .comma), inserted (.phrase .byInspection)] }

/-- `If p, then q`, `If u, w ∈ V, then q`, `If x : τ such that p, then q`: the binders first. The
claim's consequences hold under them too. -/
def ifClause : Clause := fun _ stx => do
    let xs ← match Arta.bindingOf stx[1] with
      | .error (ref, _) => pure #[← holeOver (.gap "a binding `If` cannot read") #[ref]]
      | .ok b => bindingItems b
    let binders := #[← phraseOver .if #[stx[0]]] ++ xs ++ #[← phraseOver .then #[stx[2], stx[3]]]
    let c ← chain stx[4] (unspanned binders)
    return { body := binders ++ c.claim ++ c.consequences }

/-- `Similarly, q`, `Likewise with g for f, q`, `As in (A), q`, `By symmetry, q`, `By the argument for 6.3, q`: the replay, the substitution stated, the claim, its ending. -/
def similarlySentenceClause : Clause := fun _ stx => do
    let l := stx[0][0]
    let blockTok (b : Syntax) : TokM Item := do
      let inner := b[0]
      if inner.getKind == groupKind then
        let n := inner[1]
        let name := if n.isIdent then identName n else .mkSimple ((n.isLit? scientificLitKind).getD "")
        tokOver (.factLabel name) #[inner]
      else tokOver (.name (.mkSimple ((inner.isLit? scientificLitKind).getD ""))) #[inner]
    let replay ← if l.getKind != groupKind then pure #[← phraseOver .similarly #[l]]
      else match atomText l[0] with
        | "As" | "as" => pure #[← phraseOver .asIn #[l[0], l[1]], ← blockTok l[2]]
        | _ =>
          let what := l[1]
          if what.isAtom || atomText what == "symmetry" then
            pure #[← phraseOver .bySymmetry #[l[0], what]]
          else pure #[← phraseOver .byTheArgumentFor #[l[0], what[0], what[1], what[2]],
            ← blockTok what[3]]
    let s := stx[1]
    let stated ← if s.getKind == `Arta.substitutionClause then do
      let images := sepList s[1]
      let replaced := s[3].getArgs
      -- `for f, u,`: each name followed by its comma, the last the list's own.
      let replacedList : SourceList :=
        { items := replaced.map (·[0]), separators := replaced.pop.map fun g => #[g[1]] }
      pure (#[← phraseOver .with #[s[0]]] ++ (← andList images fun t => return #[← formula t]) ++
        #[← phraseOver .for #[s[2]]] ++ (← andList replacedList (fun n => return #[← nameTok n])
          #[replaced.back![1]]))
    else pure #[← tokOver (.punct .comma) #[s]]
    let e ← if absent stx[3] then pure #[] else ending stx[3][0]
    return { body := replay ++ stated ++ #[← formula stx[2]] ++ e ++ (← justification stx[4]) }

/-- `Applying f to both sides of the equation above, we get q`: the operation its reason. -/
def operationSentenceClause : Clause := fun _ stx => do
    claimSentence (← operationReason stx[0] stx[1]) stx[2] (rangeOpens := false)

/-- A unique binder's words normalize to the existing type-and-predicate core reading.
Their meanings are filled independently from the source, including a set domain's membership. -/
def uniqueDefinitionTokens (stx : Syntax) : TokM (Array Item) := do
  let (x, _, _, property) := Arta.propertyDefinitionParts (← getEnv) stx
  return #[← phraseOver .define #[stx[0]], ← nameTok x,
    ← tokOver (.relation .mem) #[stx[2][0], stx[2][1], stx[2][2], stx[2][3], stx[2][4]],
    ← holeOver (.uniqueType x.getId) #[],
    ← phraseOver .suchThat #[stx[2][5], stx[2][6]],
    ← holeOver (.uniquePredicate x.getId) #[property]]

/-- A unique specification with a written justification. -/
def definePropertiesSentenceClause : Clause := fun _ stx => do
    return { body := (← uniqueDefinitionTokens stx) ++ (← obligation stx[4] stx[5]) }

/-- The block proves unique existence before its object enters scope. -/
def definePropertiesBlockClause : Clause := fun read stx => do
    return { body := (← uniqueDefinitionTokens stx) ++ (← block read stx[4]) }

/-- A pointwise choice prints its prefix before the choice and its implicit obligation after it. -/
def eachClause : Clause := fun _ stx => do
  if stx.getKind == ``Arta.eachDefine || stx.getKind == ``Arta.defineApplied then
    let parts := Arta.appliedParts stx
    return { body := #[← phraseOver .define #[parts.word], ← nameTok parts.function,
      inserted (.punct .colon), .hole .eachDefinitionType [],
      ← phraseOver .by (parts.prefix?.toArray ++ parts.parameters ++ #[parts.equals]),
      ← formula parts.value] }
  let (groups, _) := Arta.eachBinders stx[0]
  unless groups.size == 1 do
    return { body := #[← holeOver (.gap "a pointwise choice with several index groups") #[stx]] }
  let group := groups[0]!
  let mut prefixTokens := #[← phraseOver .forEach #[stx[0][0], stx[0][1]]]
  let rawGroup := stx[0][2][0][0].getSepArgs[0]![0]
  prefixTokens := prefixTokens ++ (← names (bindingNames rawGroup[1])) ++ (← drop #[rawGroup[0], stx[0][3]])
  if let .type _ := group.domain then
    let d := rawGroup[1][1][0]
    prefixTokens := prefixTokens ++ #[← tokOver (.punct .colon) #[d[0]], ← formula d[1]]
  let mut choice := #[← phraseOver .choose #[stx[1]], ← nameTok stx[2],
    inserted (.punct .comma)] ++ (← drop #[stx[3]])
  if let some d := stx[4].getOptional? then
    let domain ← if firstAtomText d[0] == ":" then tokOver (.punct .colon) #[d[0]]
      else tokOver (.relation .mem) #[d[0]]
    choice := choice ++ #[domain, ← formula d[1]]
  return { body := prefixTokens ++ choice ++ (← suchThat #[stx[5], stx[6]] stx[7]) ++
    #[inserted (.phrase .pointwiseObligation), .hole .eachPointwise []] ++
    (← obligation stx[8] stx[9]) }

/-- `Define x : τ by x v = e := j`. -/
def defineBySentenceClause : Clause := fun _ stx => do
    return { body := #[← phraseOver .define #[stx[0]], ← nameTok stx[1],
      ← tokOver (.punct .colon) #[stx[2]], ← formula stx[3], ← phraseOver .by #[stx[4]],
      ← formula stx[5]] ++ (← obligation stx[6] stx[7]) }

/-! ## The general sentence, and registered clauses

A library that adds a sentence form, a move or a reason gives its tokens by a clause of its own,
registered by syntax kind, `@[token_clause kind]` (`Clause`) and `@[token_reason kind]`
(`ReasonClause`), so that it edits no shared list. -/

/-- `@[token_clause kind]`: the tokens of a sentence form or a move of the syntax kind `kind`. -/
initialize tokenClauseAttribute : KeyedDeclsAttribute Clause ←
  unsafe KeyedDeclsAttribute.init {
    name := `token_clause
    descr := "the round trip's tokens of a ArtaReader sentence form or move of this syntax kind"
    valueTypeName := ``Clause
    evalKey := fun _ stx => Lean.Elab.syntaxNodeKindOfAttrParam `Arta stx
  }

/-- A reason's tokens. -/
abbrev ReasonClause := Syntax → TokM (Array Item)

/-- `@[token_reason kind]`: the tokens of a reason of the syntax kind `kind`. -/
initialize tokenReasonAttribute : KeyedDeclsAttribute ReasonClause ←
  unsafe KeyedDeclsAttribute.init {
    name := `token_reason
    descr := "the round trip's tokens of a ArtaReader reason of this syntax kind"
    valueTypeName := ``ReasonClause
    evalKey := fun _ stx => Lean.Elab.syntaxNodeKindOfAttrParam `Arta stx
  }

def declaredOperationReason : ReasonClause := fun ref =>
  operationReason ref[0] ref[1]

initialize tokenReasonAttribute.addBuiltin ``Arta.operationReason ``declaredOperationReason declaredOperationReason

/-- A lead or a reason word of the word table (`Arta.declareSentenceWords`): its required words
one token, the lead the core records (its phrase without its optional words) or the word's group,
its optional words and the comma after it dropped. The phrase's syntax has one argument for each
of its words, then the optional comma. -/
def sentenceWord (stx : Syntax) (word : Arta.Word) (phrase : String) : TokM (Array Item) := do
  let words := Arta.phraseWords phrase
  let args := stx.getArgs
  let required := (words.zipIdx.filter (!·.1.optional)).map (args[·.2]!)
  let optional := (words.zipIdx.filter (·.1.optional)).map (args[·.2]!)
  let t : Tok String := if word == .note then .lead (Arta.phraseSpelling phrase)
    else .word (coreWord word)
  return #[← tokOver t required.toArray] ++ (← drop (optional.toArray.push args[words.length]!))

/-- The tokens of one reason of a general sentence: a reason word's; `By X,` as `by X ,`, or `By
definition` the word; `Because p,` as `because p ,`; a subject, `by X ,` with its verb dropped;
any other kind by its registered clause (`@[token_reason]`). -/
def reasonItems (reason : Syntax) : TokM (Array Item) := do
  let kind := reason.getKind
  if let some (word, phrase) := Arta.sentenceWordOf? kind then
    return ← sentenceWord reason word phrase
  if kind == ``Arta.byCited then
    let (items, separators) := Arta.citedListParts reason[1]
    let filler ← drop #[reason[3]]
    if let #[item] := items then
      return (← byReason reason[0] item reason[2]) ++ filler
    return (← citedRunItems { items, separators } reason[0] #[reason[2]]) ++ filler
  if kind == ``Arta.becauseReason then
    return #[← phraseOver .because #[reason[0]], ← formula reason[1],
      ← tokOver (.punct .comma) #[reason[2]]] ++ (← drop #[reason[3]])
  if kind == ``Arta.subjectReason then
    -- The subject's list, as `By`'s (G6): `This implies that` the word over the subject and
    -- its verb, as the word table once wrote it; any other, `by X ,` with its verb dropped.
    let (items, separators) := Arta.citedListParts reason[0]
    if items.size == 1 then
      if let some word := Arta.citedWord? items[0]! then
        return #[← tokOver (.word (coreWord word)) #[items[0]!, reason[2]]] ++
          (← drop #[reason[1], reason[3], reason[4]])
    return (← citedRunItems { items, separators } none #[]) ++
      (← drop #[reason[1], reason[2], reason[3], reason[4]])
  match tokenReasonAttribute.getValues (← getEnv) kind with
  | clause :: _ => clause reason
  | [] =>
    problem reason s!"no clause of the tokenizer reads the reason {kind}"
    return #[]

/-- The general sentence (`Arta.generalSentence`): its lead's and its reasons' tokens, then its
move's: the claim (`claimSentence`, its range not opening its consequences after `Because p`), or
the sentence form read as a move. -/
def generalClause : Clause := fun read stx => do
  let parts := Arta.generalParts stx
  let lead ← match parts.lead? with
    | some lead => match Arta.sentenceWordOf? lead.getKind with
      | some (word, phrase) => sentenceWord lead word phrase
      | none => problem lead "this lead is not a phrase of the word table"; pure #[]
    | none => pure #[]
  let move := parts.move
  if move.getKind == ``Arta.sufficesSentence && absent move[7] && absent move[6] then
    if let some reason := Arta.singleByReason? parts.reasons then
      let by_ := parts.reasons[0]!
      let sufficeWords := #[move[0], move[1], move[2], move[3]]
      match Arta.keywordOf reason with
      | some "definition" =>
        return { body := lead ++ #[← phraseOver .weNeedToShow
          (#[by_[0], by_[1], by_[2]] ++ sufficeWords)] ++
          (← drop #[by_[3], move[4]]) ++ #[← formula move[5]] }
      | some "extensionality" =>
        return { body := lead ++ #[← phraseOver .byExtensionality #[by_[0], by_[1], by_[2]],
          ← phraseOver .itSufficesToShow sufficeWords] ++ (← drop #[by_[3], move[4]]) ++
          #[← formula move[5], Item.tok .implied []] }
      | _ => pure ()
  let reasons ← parts.reasons.foldlM (init := #[]) fun items r => return items ++ (← reasonItems r)
  if move.getKind == ``Arta.claimMove then
    let known := parts.reasons.any (·.getKind == ``Arta.becauseReason)
    return ← claimSentence (lead ++ reasons) move[0] (rangeOpens := !known)
  let inner ← read move
  -- The move's own lead, as `now` in `Thus, now suppose p`, is printed first, with the sentence's:
  -- the core records one lead, before the reasons.
  let isLead : Item → Bool
    | .tok (.lead _) _ | .dropped _ => true
    | _ => false
  let innerLead := inner.body.takeWhile isLead
  let innerRest := inner.body.extract innerLead.size inner.body.size
  -- A lead of both, `Conversely, now suppose q`, is one lead of both words (`joinLeads`).
  let leadOf? : Item → Option (String × List Span)
    | .tok (.lead w) spans => some (w, spans)
    | _ => none
  let leads := match lead.findSome? leadOf?, innerLead.findSome? leadOf? with
    | some (a, spansA), some (b, spansB) =>
      #[Item.tok (.lead (joinLeads a b)) (spansA ++ spansB)] ++
        (lead ++ innerLead).filter (leadOf? · |>.isNone)
    | _, _ => lead ++ innerLead
  return { inner with body := leads ++ reasons ++ innerRest }

/-- The clauses of the sentence forms, by syntax kind, beside the claim words' (`clauses`). Each
reads its form's sentence into the printer's tokens; the token mapping, form by form, is in the
clause. -/
def formClauses : List (Name × Clause) := [
  (``Arta.suppositionProduction, fun read stx => read stx[0]),
  (``Arta.reductionProduction, fun read stx => read stx[0]),
  (``Arta.inductionProduction, fun read stx => read stx[0]),
  (``Arta.caseSplitProduction, fun read stx => read stx[0]),
  (``Arta.endingProduction, fun read stx => read stx[0]),
  (``Arta.generalSentence, generalClause),
  (``Arta.letSentence, letSentenceClause),
  (``Arta.supposeSentence, supposeSentenceClause),
  (``Arta.supposeContradiction, supposeContradictionClause),
  (``Arta.wlogSentence, wlogSentenceClause),
  (``Arta.strongInductionSentence, strongInductionSentenceClause),
  (``Arta.inductionSentence, inductionSentenceClause),
  (``Arta.sizeInductionSentence, sizeInductionSentenceClause),
  (``Arta.casesSentence, casesSentenceClause),
  (``Arta.enumeratedCases, enumeratedCasesClause),
  (``Arta.inversionSentence, inversionSentenceClause),
  (``Arta.computationSentence, computationSentenceClause),
  (``Arta.simultaneousInduction, simultaneousInductionClause),
  (``Arta.unfoldingCasesSentence, unfoldingCasesSentenceClause),
  (``Arta.caseSentence, caseSentenceClause),
  (``Arta.caseHeading, caseHeadingClause),
  (``Arta.statedMotive, statedMotiveClause),
  (``Arta.desiredFollows, desiredFollowsClause),
  (``Arta.eachCaseSentence, eachCaseSentenceClause),
  (``Arta.numberedDisplay, numberedDisplayClause),
  (``Arta.supposeCondition, supposeConditionClause),
  (``Arta.completesImplication, completesImplicationClause),
  (``Arta.implicationsShown, implicationsShownClause),
  (``Arta.firstSuppose, firstSupposeClause),
  (``Arta.converselySuppose, converselySupposeClause),
  (``Arta.takeSentence, takeSentenceClause),
  (``Arta.defineSentence, fun read stx => read (Arta.definitionMode stx)),
  (``Arta.defineTermSentence, defineSentenceClause),
  (``Arta.weShow, weShowClause),
  (``Arta.remainsSentence, remainsSentenceClause),
  (``Arta.completesSentence, completesSentenceClause),
  (``Arta.weClaim, weClaimClause),
  (``Arta.sufficesSentence, sufficesSentenceClause),
  (``Arta.substitutionSentence, substitutionSentenceClause),
  (``Arta.chooseSentence, chooseSentenceClause),
  (``Arta.choiceMove, chooseSentenceClause),
  (``Arta.existSentence, existSentenceClause),
  (``Arta.partSentence, partSentenceClause),
  (``Arta.wordPartSentence, wordPartSentenceClause),
  (`Arta.proofPartAim, proofPartClause),
  (``Arta.toSentence, toSentenceClause),
  (``Arta.remarkSentence, remarkSentenceClause),
  (``Arta.contradictsSentence, contradictsSentenceClause),
  (``Arta.isContradiction, isContradictionClause),
  (``Arta.ifSentence, ifClause),
  (``Arta.ifBinding, ifClause),
  (``Arta.similarlySentence, similarlySentenceClause),
  (``Arta.operationSentence, operationSentenceClause),
  (``Arta.definePropertiesSentence, definePropertiesSentenceClause),
  (``Arta.definePropertiesBlock, definePropertiesBlockClause),
  (``Arta.defineBySentence, defineBySentenceClause),
  (``Arta.defineByMove, defineBySentenceClause),
  (``Arta.eachDefine, eachClause),
  (``Arta.defineApplied, eachClause),
  (``Arta.eachChoose, eachClause)
]

/-- The forms `arta vocabulary` documents from their docstrings: every ArtaReader syntax of a
sentence or a command, except the generated claim words, which the claim-word table documents, the
validator's command and the junk-value check's, which are tools, a book's declaration of its prerequisites, which is not a
sentence, the certified check's own commands, and the oracle's own tactics. -/
def documentedKind (kind : Name) : Bool :=
  (`Arta).isPrefixOf kind &&
    !(`Arta.Lead).isPrefixOf kind && !(`Arta.ReasonWord).isPrefixOf kind &&
    !(`Arta.Validate).isPrefixOf kind && !(`Arta.Certify).isPrefixOf kind &&
    !(`Arta.Prerequisites).isPrefixOf kind &&
    ![`Arta.commandDeclare_claim_words, `Arta.commandJunk_checked_,
      `Arta.command_Junk_checked_,
      `Arta.Inspection.tacticInstantiate_at_variables, `Arta.Inspection.tacticChanges_,
      `Arta.processSentence, `Arta.stepSentence].contains kind

/-- The commands `arta vocabulary` documents, which are no sentence of a proof: the tokenizer
has nothing to read in them, and says so, so that a form is never documented without a decision
here. -/
def commandForms : List Name :=
  [``Arta.Transcription.transcriptionsComplete, ``Arta.Transcription.transcriptionsReport,
    ``Arta.realizeCases, ``Arta.Theorems.numberedTheorem, ``Arta.Theorems.resultHeading,
    ``Arta.Theorems.definitionHeading, ``Arta.Standing.throughout,
    ``Arta.Theories.adaptorLine, ``Arta.registerJunkConvention,
    ``Arta.Identification.declareIdentification, ``Arta.Identification.adoptIdentification,
    ``Arta.Application.declareApplication, ``Arta.Application.adoptApplication,
    ``Arta.Counterparts.artaCounterparts]

/-- The forms ArtaReader no longer has, kept as syntax only so that each is refused with what to
write: no proof that elaborates contains
one, so the tokenizer has nothing to read in them, and `arta vocabulary` does not list them. -/
def retiredForms : List Name :=
  [``Arta.processSentence, ``Arta.stepSentence]

/-- Every clause: the claim words', generated from the word table, and the other forms'. -/
def clauses : List (Name × Clause) := formClauses

/-- Whether the tokenizer has a decision for the form `kind`: a clause, that it is a command, or
that it is retired. -/
def hasClause (kind : Name) : Bool :=
  clauses.any (·.1 == kind) || commandForms.contains kind || retiredForms.contains kind

/-- The forms `arta vocabulary` lists, in its order, from the environment: those of the
`arta_sentence` and `command` categories that `documentedKind` keeps and that have a docstring. -/
def vocabularyKinds (env : Environment) : IO (Array Name) := do
  let categories := (Parser.parserExtension.getState env).categories
  let kinds := [`arta_sentence, `arta_supposition, `arta_reduction,
    `arta_induction, `arta_case_split, `arta_ending, `command].flatMap fun category =>
    (categories.find? category).map (·.kinds.toList.map (·.1)) |>.getD []
  kinds.toArray.filterM fun kind => do
    return documentedKind kind && (← findDocString? env kind).isSome

/-- A sentence's tokens, by its form's clause; `read` reads a sentence it contains. A tie between
forms, a sentence collected as unread, and a Lean tactic are no sentence the tokenizer reads. -/
def sentenceWith (read : Syntax → TokM SentenceItems) (stx : Syntax) : TokM SentenceItems := do
  -- `S, and call this h`: `S`, its fact named, as `(h) S` frames it; the
  -- clause's bytes the frame's token.
  if let some (clause, stripped) := Arta.namedSentence? stx then
    let name := Arta.namingName clause
    return framed #[← tokOver (.factLabel name) #[clause]] (← read stripped)
  let kind := stx.getKind
  match clauses.find? (·.1 == kind) with
  | some (_, clause) => clause read stx
  | none =>
    if let clause :: _ := tokenClauseAttribute.getValues (← getEnv) kind then
      return ← clause read stx
    let why := if kind == choiceKind then "two forms read this sentence alike"
      else if kind == ``Arta.unreadSentence then "this sentence does not parse"
      else s!"no clause of the tokenizer reads the form {kind}"
    problem stx why
    return {}

/-- A sentence's tokens, by its form's clause. A tie between forms, a sentence collected as unread,
and a Lean tactic are no sentence the tokenizer reads. -/
partial def sentence (stx : Syntax) : TokM SentenceItems :=
  sentenceWith sentence stx

/-! ## Tiling -/

/-- The bytes of `s` from `start` that are layout: whitespace, and comments, `--` to the end of
its line and `/- … -/`, nested. The first byte that is not, if it comes before `stop`. -/
def layoutEnd (s : String) (start stop : Nat) : Nat := Id.run do
  let bytes := s.toUTF8
  let at_ (i : Nat) : UInt8 := bytes[i]!
  let mut i := start
  let mut depth := 0
  -- Bounded by the bytes, each step consuming at least one.
  for _ in [0:stop - start + 1] do
    if i ≥ stop then break
    let b := at_ i
    if depth > 0 then
      if b == '-'.toUInt8 && i + 1 < stop && at_ (i + 1) == '/'.toUInt8 then
        depth := depth - 1; i := i + 2
      else if b == '/'.toUInt8 && i + 1 < stop && at_ (i + 1) == '-'.toUInt8 then
        depth := depth + 1; i := i + 2
      else i := i + 1
    else if b == ' '.toUInt8 || b == '\n'.toUInt8 || b == '\t'.toUInt8 || b == '\r'.toUInt8 then
      i := i + 1
    else if b == '-'.toUInt8 && i + 1 < stop && at_ (i + 1) == '-'.toUInt8 then
      while i < stop && at_ i != '\n'.toUInt8 do i := i + 1
    else if b == '/'.toUInt8 && i + 1 < stop && at_ (i + 1) == '-'.toUInt8 then
      depth := 1; i := i + 2
    else break
  return i

/-- Where tiling fails: a byte outside layout in no token, or in two. -/
structure Untiled where
  position : Nat
  message : String

/-- Whether the items tile `[start, stop)` of `source`: every byte outside layout in exactly one
item's spans. The places they do not. -/
def untiled (source : String) (start stop : Nat) (spans : List Span) : Array Untiled := Id.run do
  let sorted := (spans.filter fun s => s.start < s.stop).mergeSort (·.start ≤ ·.start)
  let mut out := #[]
  let mut covered := start
  let excerpt (from_ : Nat) : String :=
    let stopAt := min stop (from_ + 40)
    let text := String.Pos.Raw.extract source ⟨from_⟩ ⟨stopAt⟩
    (text.splitOn "\n").head!.trimAsciiEnd.toString
  for span in sorted do
    if span.start < covered then
      out := out.push ⟨span.start, s!"`{excerpt span.start}` is read by two tokens"⟩
    else
      let next := layoutEnd source covered span.start
      if next < span.start then
        out := out.push { position := next, message := s!"`{excerpt next}` is in no token" }
    covered := max covered span.stop
    if span.start < start || span.stop > stop then
      out := out.push { position := span.start, message := "a token reads outside the proof" }
  let next := layoutEnd source covered stop
  if next < stop then
    out := out.push { position := next, message := s!"`{excerpt next}` is in no token" }
  return out

/-- The atoms and identifiers of `stx` without a position of the original source: what a macro or
the validator built, which tiling refuses. -/
partial def positionless (stx : Syntax) : Array Syntax :=
  match stx with
  | .atom info _ | .ident info .. => if info matches .original .. then #[] else #[stx]
  | .node _ _ args => args.flatMap positionless
  | .missing => #[stx]

/-! ## A command's proofs -/

/-- One ArtaReader proof's tokens, and whether they tile it. -/
structure ProofTokens where
  /-- The declaration the proof is of. -/
  name : Name
  /-- Its tokens, in the printer's order. -/
  items : Array Item
  /-- Where it begins and ends. -/
  start : Nat
  stop : Nat
  /-- What the tokenizer could not read, and where the tokens do not tile the proof, by line. -/
  failures : Array (Nat × String)

/-- The tactic-sequence body of a `Lean.Parser.Term.byTactic` node. -/
def byBlockSeq (stx : Syntax) : Syntax :=
  if stx.getKind == ``Lean.Parser.Term.byTactic && stx.getNumArgs ≥ 2 then stx[1] else stx

/-- The `by` blocks of `stx`, outermost; a justification inside a proof is part of it. -/
partial def byBlocks (stx : Syntax) : Array Syntax :=
  if stx.getKind == ``Lean.Parser.Term.byTactic then #[stx]
  else stx.getArgs.flatMap byBlocks

/-- Whether the sentence `stx` is ArtaReader's: a form of `arta_sentence`, a tie between forms, or
one collected as unread. -/
def isArtaSentence (env : Environment) (stx : Syntax) : Bool :=
  let kind := stx.getKind
  kind == `Arta.proofPartAim || kind == choiceKind || kind == ``Arta.unreadSentence ||
    (Arta.sentenceFormKinds env).contains kind

/-- The name of the declaration `cmd` makes, if it names one. -/
partial def declName? (cmd : Syntax) : Option Name :=
  if cmd.getKind == ``Lean.Parser.Command.declId then some (identName cmd[0])
  else cmd.getArgs.findSome? declName?

/-- The tokens of each ArtaReader proof of the command `cmd`, a `by` block whose sentences include a
ArtaReader sentence, with whether they tile it, read in the command's scope. -/
def tokenizeCommand (cmd : Syntax) : CoreM (Array ProofTokens) := do
  let env ← getEnv
  let fileMap ← getFileMap
  let source := fileMap.source
  let line (pos : Nat) : Nat := (fileMap.toPosition ⟨pos⟩).line
  let blocks := (byBlocks cmd).filter fun b => (blockSentences (byBlockSeq b)).any (isArtaSentence env)
  let base := (declName? cmd).getD (.mkSimple s!"line {line ((cmd.getPos?.getD 0).byteIdx)}")
  blocks.zipIdx.mapM fun (b, i) => do
    let ss := blockSentences (byBlockSeq b)
    let (items, state) ← (sentences sentence ss).run {}
    let start := ((ss[0]?.bind (·.getPos?)).getD 0).byteIdx
    let stop := ((ss.back?.bind (·.getTailPos?)).getD 0).byteIdx
    let problems := state.problems.map fun p =>
      (line ((p.ref.getPos?.getD ⟨start⟩).byteIdx), p.message)
    let synthetic := (ss.flatMap positionless).map fun _ =>
      (line start, "a node of the proof has no position in the source")
    let tiling := (untiled source start stop (spansOfItems items.toList)).map fun u =>
      (line u.position, u.message)
    let name := if blocks.size == 1 then base else base.appendIndexAfter (i + 1)
    let failures := (problems ++ synthetic ++ tiling).qsort (·.1 < ·.1)
    return { name, items, start, stop, failures }

/-! ## Rendering -/

/-- A formula's source text on one line. -/
def oneLineText (s : String) : String :=
  " ".intercalate ((s.split Char.isWhitespace).toList.map (·.toString) |>.filter (!·.isEmpty))

/-- How a hole reads: in angle brackets. -/
def Hole.spelling : Hole → String
  | .goal => "⟨goal⟩"
  | .negatedGoal => "⟨negated goal⟩"
  | .condition c => s!"⟨condition ({c})⟩"
  | .equivalence cs => s!"⟨equivalence of {", ".intercalate (cs.map fun c => s!"({c})")}⟩"
  | .pattern text => s!"⟨pattern `{oneLineText text}`⟩"
  | .binderNames => "⟨names ,⟩"
  | .binderTypes => "⟨types⟩"
  | .property => "⟨property⟩"
  | .asType => "⟨as type⟩"
  | .eachPointwise => "⟨pointwise existence⟩"
  | .generalizedType n => s!"⟨generalized type {n}⟩"
  | .witnessType i => s!"⟨witness type {i}⟩"
  | .generalizedProperty => "⟨generalized property⟩"
  | .eachDefinitionType => "⟨pointwise function type⟩"
  | .sizeOf text => s!"⟨sizeOf `{oneLineText text}`⟩"
  | .uniqueType n => s!"⟨type of {n}⟩"
  | .uniquePredicate n => s!"⟨predicate of {n}⟩"
  | .namedPremise words => s!"⟨premise {words}⟩"
  | .name written global => s!"⟨{written} | {global}⟩"
  | .operation names => s!"⟨operation: {names}⟩"
  | .gap why => s!"⟨gap: {why}⟩"

/-- How an item reads: a token as the printer's spelling has it, each formula in backquotes. -/
def Item.spelling : Item → Option String
  | .tok t _ => some (t.spelling fun f => s!"`{oneLineText f}`")
  | .hole h _ => some h.spelling
  | .dropped _ => none

/-- The tokens, one line for each sentence, its end `.`, a block's start `{` and end `}` on lines
of their own, indented by depth. -/
def render (items : Array Item) : List String := Id.run do
  let mut lines := #[]
  let mut current := #[]
  let mut depth := 2
  let indent (d : Nat) : String := "".pushn ' ' d
  for item in items do
    match item with
    | .tok .stop _ =>
      -- A sentence that ends with its block ends on the block's last line.
      if current.isEmpty && (lines.back?.any (·.endsWith "}")) then
        lines := lines.modify (lines.size - 1) (· ++ " .")
      else lines := lines.push (indent depth ++ " ".intercalate (current.push ".").toList)
      current := #[]
    | .tok .indent _ =>
      lines := lines.push (indent depth ++ " ".intercalate (current.push "{").toList)
      current := #[]; depth := depth + 2
    | .tok .dedent _ =>
      unless current.isEmpty do lines := lines.push (indent depth ++ " ".intercalate current.toList)
      current := #[]; depth := depth - 2
      lines := lines.push (indent depth ++ "}")
    | other => if let some s := other.spelling then current := current.push s
  unless current.isEmpty do lines := lines.push (indent depth ++ " ".intercalate current.toList)
  return lines.toList

/-- A proof's report: whether it tiles, its tokens, and where it does not tile. -/
def ProofTokens.report (p : ProofTokens) : List String :=
  let tokens := p.items.toList.filter fun i => !(i matches .dropped _)
  let verdict := if p.failures.isEmpty then s!"{p.name}: {tokens.length} tokens, tiles"
    else s!"{p.name}: does not tile"
  verdict :: (p.failures.toList.map fun (l, why) => s!"  line {l}: {why}") ++ render p.items

/-- `#tokens cmd`: elaborate the command, then report each of its ArtaReader proofs' tokens and whether
they tile it, as `arta tokens` does. -/
syntax (name := tokensCommand) "#tokens " command : command

@[command_elab tokensCommand] def elabTokens : CommandElab := fun stx => do
  elabCommand stx[1]
  let proofs ← liftCoreM (tokenizeCommand stx[1])
  logInfo (String.intercalate "\n" (proofs.toList.flatMap ProofTokens.report))

end Arta.Certify
