import ArtaReader.Budget
import ArtaReader.Sentence
import ArtaReader.Prerequisites

/-!
# A justification is opaque

A justification, after `:=`, is Lean. A reader may hide it, the erased text that `arta erase`
prints drops everything after `:=`, and the core text that the certificate covers reads a
justification as one formula. So a sentence of ArtaReader written inside one, as the branches of a
`by_cases` or the step of an `induction` in a `:= by` block, would be prose that none of them
contains: the kernel term applies ArtaReader's rules there, under a leaf of the text's skeleton,
and no reader of the text sees them. Such a sentence is refused, by the
elaborator before each sentence runs (`refuseSentenceInJustification`, attached to every form in
`ArtaReader/Completion.lean`) and by the validator from the parse tree (`ArtaReader/Validate.lean`),
both by `sentencesInJustifications`. The text writes the split or the induction as a sentence of
its own, `We consider the cases p and ¬ p` or `We use induction on n`, each justification Lean
that proves its own sentence's obligation.
-/

namespace Arta

open Lean Elab Tactic

/-- Classify syntax against an immutable snapshot of the sentence grammar.
Callers traversing a tree prepare this set once and reuse it at every node. -/
partial def isSentenceSyntaxWithKinds (kinds : NameSet) (stx : Syntax) : Bool :=
  stx.isOfKind ``unreadSentence ||
    (stx.isOfKind choiceKind && stx.getNumArgs > 0 &&
      stx.getArgs.all (isSentenceSyntaxWithKinds kinds)) ||
    kinds.contains stx.getKind

/-- Whether `stx` is a sentence of ArtaReader: of a form of `arta_sentence`, one that did not
parse, read while failures are collected (`unreadSentence`), or a tie between forms, every
reading a sentence. A tie in a term, as Lean makes of overloaded notation, is no sentence. -/
def isSentenceSyntax (env : Environment) (stx : Syntax) : Bool :=
  isSentenceSyntaxWithKinds (NameSet.ofList (sentenceFormKinds env)) stx

/-- The justifications in `stx`, its `:= j` parts, outermost: one inside another's term is part
of the other. A sentence's own blocks are searched, as a claim's or a case's, since their
sentences' justifications are justifications of the text. -/
partial def outermostJustifications (stx : Syntax) : Array Syntax :=
  if stx.isOfKind `Arta.justification then #[stx]
  else stx.getArgs.flatMap outermostJustifications

/-- The justifications of the sentence `stx` itself, not those of the sentences of its blocks,
which are read where those sentences are elaborated, each in its own context. A block is a tactic
sequence or a proof's parts; a sentence that is a part of `stx`'s own syntax, as the existential of
`By X, there exists x such that p`, is no block, and its justification is `stx`'s. -/
partial def ownJustifications (stx : Syntax) : Array Syntax :=
  if stx.isOfKind `Arta.justification then #[stx]
  else if #[``Lean.Parser.Tactic.tacticSeq, ``Lean.Parser.Tactic.tacticSeq1Indented,
      ``Lean.Parser.Tactic.tacticSeqBracketed, `Arta.ProofParts.blocks].contains stx.getKind then #[]
  else stx.getArgs.flatMap ownJustifications

/-- The sentences of ArtaReader inside the justifications of `stx`: for each outermost justification
holding one, the first. -/
def sentencesInJustifications (env : Environment) (stx : Syntax) : Array Syntax :=
  -- The registry is immutable for this scan. Materializing it at each visited
  -- node made ordinary Lean justifications pay for the entire ArtaReader grammar.
  let kinds := NameSet.ofList (sentenceFormKinds env)
  (outermostJustifications stx).filterMap (·.find? (isSentenceSyntaxWithKinds kinds))

/-! ## ArtaReader 2: citations and a closing procedure, with structure in the text -/

register_option arta.justification.structural : String := {
  defValue := "error"
  descr := "structural reasoning inside a justification: error (the default), or off during migration"
}

namespace Justification

/-- The syntactic role of a registered form. A boundary row is permitted only as an assembly of
stated facts (`isAssembly`). -/
inductive Class where
  | citation | closer | structural | boundary
  deriving BEq, Inhabited, Repr

/-- One row of the public classification table, keyed by parser kind, not source text. -/
structure Entry where
  kind : Name
  role : Class
  note : String := ""
  deriving Inhabited, Repr

/-- A row a library registered, with the module that registered it. -/
structure Registered where
  entry : Entry
  module : Name
  deriving Inhabited, Repr

/-- Defaults live here, including the two boundary cases decided on  (both permitted). Names of Mathlib
parsers are data: the classifier does not import Mathlib or execute a tactic. -/
def defaults : Array Entry := #[
  ⟨`Lean.Parser.Tactic.rwSeq, .citation, ""⟩,
  ⟨`Lean.Parser.Tactic.simp, .citation, "bare simp is a closer"⟩,
  ⟨`Lean.Parser.Tactic.exact, .citation, ""⟩,
  ⟨`Lean.Parser.Tactic.unfold, .citation, "unfolding a definition is citing it"⟩,
  ⟨`Lean.Parser.Tactic.assumption, .closer, "closes with a fact the text stated"⟩,
  ⟨`Lean.Parser.Tactic.simpAll, .closer, "automation; its lemma set is the book's (2i)"⟩,
  ⟨`Mathlib.Tactic.RingNF.ring, .closer, ""⟩,
  ⟨`Mathlib.Tactic.linarith, .closer, ""⟩,
  ⟨`Mathlib.Tactic.nlinarith, .closer, ""⟩,
  ⟨`Lean.Parser.Tactic.omega, .closer, ""⟩,
  ⟨`Mathlib.Tactic.Positivity.positivity, .closer, ""⟩,
  ⟨`Mathlib.Tactic.normNum, .closer, ""⟩,
  ⟨`Lean.Parser.Tactic.decide, .closer, ""⟩,
  ⟨`Mathlib.Tactic.GCongr.gcongr, .closer, ""⟩,
  ⟨`Mathlib.Tactic.FieldSimp.fieldSimp, .closer, ""⟩,
  ⟨`inspectionTactic, .closer, ""⟩,
  ⟨`inspectionOfTactic, .closer, ""⟩,
  ⟨`Lean.Parser.Tactic.cases, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.rcases, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.obtain, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.induction, .structural, ""⟩,
  ⟨`«tacticBy_cases_:_», .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.split, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.match, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.tacticHave__, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.tacticSuffices_, .structural, ""⟩,
  ⟨`Lean.calcTactic, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.intro, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.introMatch, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.constructor, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.refine, .structural, ""⟩,
  ⟨`Mathlib.Tactic.useSyntax, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.«tacticExists_,,», .structural, ""⟩,
  ⟨`Lean.Parser.Term.match, .structural, ""⟩,
  ⟨`Lean.Parser.Term.matchAlts, .structural, ""⟩,
  ⟨`termIfThenElse, .structural, ""⟩,
  ⟨`termDepIfThenElse, .structural, ""⟩,
  ⟨`termIfLet, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.tacIfThenElse, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.tacDepIfThenElse, .structural, ""⟩,
  ⟨`Lean.Parser.Term.have, .structural, ""⟩,
  ⟨`Lean.Parser.Term.suffices, .structural, ""⟩,
  ⟨`Lean.calc, .structural, ""⟩,
  ⟨`Lean.Parser.Term.let, .structural, "intermediate definitions belong in the text"⟩,
  ⟨`Lean.Parser.Term.haveI, .structural, "an intermediate fact, as `have`"⟩,
  ⟨`Lean.Parser.Term.letI, .structural, "an intermediate definition, as `let`"⟩,
  ⟨`Lean.Parser.Term.nomatch, .structural, "a case split whose cases are impossible"⟩,
  ⟨`Lean.Parser.Term.nofun, .structural, "a case split whose cases are impossible"⟩,
  ⟨`Lean.Parser.Tactic.tacticHaveI_, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.tacticLetI_, .structural, ""⟩,
  ⟨`Mathlib.Linter.HaveILetI.tacticHaveI__, .structural, ""⟩,
  ⟨`Mathlib.Linter.HaveILetI.tacticLetI__, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.tacticLet__, .structural, ""⟩,
  ⟨`Lean.Parser.Tactic.tacticNofun, .structural, ""⟩,
  ⟨`Lean.Parser.Term.anonymousCtor, .boundary, "boundary, permitted for already-stated facts; each part an assembly (`isAssembly`)"⟩,
  ⟨`Lean.Parser.Term.fun, .boundary, "boundary, permitted to pass a lemma's arguments; named binders, an assembly as body"⟩
]

/-- Library registrations persist through imports and obey Lean's local/scoped attributes. -/
initialize extension : SimpleScopedEnvExtension Registered (Array Registered) ←
  registerSimpleScopedEnvExtension {
    addEntry := Array.push
    initial := #[]
  }

/-- An attribute on a tactic's parser declaration registers its syntactic role. -/
private def registerClass (name : Name) (role : Class) : IO Unit := do
  discard <| registerBuiltinAttribute {
    name
    descr := "register a parser kind in ArtaReader's justification classification table"
    add := fun decl _ scope => do
      Prerequisites.refuseInBook s!"a tactic as `{name}`"
      let entries := (extension.getState (← getEnv)).map (·.entry) ++ defaults
      if let some previous := entries.find? (·.kind == decl) then
        unless previous.role == role do
          throwError "this parser already has a different justification classification"
      extension.add { entry := { kind := decl, role }, module := (← getEnv).mainModule } scope
  }

initialize registerClass `justification_closer .closer
initialize registerClass `justification_structural .structural

/-- The table used by both elaboration and validation; library rows extend the defaults. Inside a
book only the rows ArtaReader and the Almanac's chunks register count, never a book's, so
that a book cannot make its own tactic a closer. -/
def table (env : Environment) : Array Entry :=
  let registered := extension.getState env
  let registered := if Prerequisites.inBookIn env then
      registered.filter (Prerequisites.isTrustedSource env ·.module)
    else registered
  registered.map (·.entry) ++ defaults

initialize Prerequisites.registerProvenanceCheck `ArtaReader.Opaque fun env _ => Id.run do
  let mut errors : Array Prerequisites.ProvenanceError := #[]
  for (m, idx) in env.header.moduleNames.zipIdx do
    for entry in extension.ext.getModuleEntries env (show ModuleIdx from idx) do
      let reg := match entry with
        | .global r => r
        | .scoped _ r => r
      if reg.module != m then
        errors := errors.push {
          module := m
          origin := .forgedModuleIdentity reg.module none
          message := s!"module `{Prerequisites.moduleText m}` registers justification tactic \
            `{reg.entry.kind}` claiming owning module `{Prerequisites.moduleText reg.module}` \
            (renamed or symlinked `.olean`)"
        }
  return errors

/-- A direct term, or a sequence of citations followed by at most one closing procedure.
Nested `by` terms are checked separately, including those passed as citation arguments. -/
inductive Shape where
  | direct
  | tactics (citations : Array Syntax) (closer : Option Syntax)
  deriving Inhabited

private partial def firstWord (stx : Syntax) : String :=
  if stx.isAtom then stx.getAtomVal.trimAscii.toString
  else if stx.isIdent then stx.getId.toString
  else (stx.getArgs.findSome? fun arg =>
    let word := firstWord arg
    if word.isEmpty then none else some word).getD stx.getKind.toString

/-- Why a structural tactic or term must be made visible in the text. -/
def structuralMessage (stx : Syntax) : String :=
  s!"this justification does structural reasoning (`{firstWord stx}`); write the split, induction or intermediate fact as a sentence of the text"

private def reject {α : Type} (stx : Syntax) : Except (Syntax × String) α :=
  .error (stx, structuralMessage stx)

private def classOf? (entries : Array Entry) (stx : Syntax) : Option Class :=
  (entries.find? (·.kind == stx.getKind)).map fun row =>
    if row.role == .citation && row.kind == `Lean.Parser.Tactic.simp &&
        stx[4].isNone then .closer
    else row.role

/-- Remove only the parser's sequence containers. Tactic combinators are not citations. -/
private partial def steps (stx : Syntax) : Array Syntax :=
  if stx.isAtom then #[]
  else if #[nullKind, `Lean.Parser.Tactic.tacticSeq,
      `Lean.Parser.Tactic.tacticSeq1Indented, `Lean.Parser.Tactic.tacticSeqBracketed,
      `Lean.Parser.Tactic.paren, `Lean.Parser.Tactic.nestedTactic].contains stx.getKind then stx.getArgs.flatMap steps
  else #[stx]

/-! ### The boundary rows: what an anonymous constructor or a `fun` may hold

permitted both rows on  for what they do without reasoning: `⟨h1, h2⟩` assembles
facts already stated, and a `fun` passes its arguments to a lemma. Their contents stay under
the rule. Where a row stands decides what its parts may be:
- **Splitting the sentence's own claim.** The justification itself, a part of it in this position,
  or the body of a `fun` in it, splits the stated claim (`Then p ∧ q := ⟨hp, by simp⟩`,
  `Then ∀ x, p x := fun x => h x`). Each part proves a fact the sentence states, so it may be an
  assembly (below) or a `by` block of citations and one closer, itself checked by the rule.
- **Assembling a premise.** Anywhere else, such as the argument of a citation in
  `(foo _).mpr ⟨…⟩`, the row builds a fact the text never stated, so every part must be an
  assembly, and a `by` block there is refused. A constructor in a citation's argument may
  assemble stated facts and values, but may not hold a direct citation, even through further
  constructors. The argument-passing `fun` row is unchanged.

An *assembly* is a step the text has already shown:
- a stated fact or value: a name, `_`, a literal, a constant such as `ℝ`, `‹p›`, or a
  projection of one (`h.1`, `h.mp`), with `@`, in parentheses, or with its type ascribed;
- a value computed by arithmetic (`+ - ⋅ / • ^`, negation) from such values and names applied
  to them: arithmetic makes values, never proofs; and a value a function gives, `v k`, `span B`
  or `v ∘ e`, which its type shows is data, never a proof (`data`, resolved by
  `Justification.resolve`, below);
- a lemma, or projections of one cited lemma (`(foo x).mpr`, `(h k).choose_spec.2`), applied to
  stated parts, such projections, values (tuples and lists of values among them) or nested
  assemblies: constructors, and `fun`s passing their arguments to a lemma
  (`iInf_congr fun t => foo t`); `(f a) b` is the application `f a b`;
- a nested anonymous constructor of assemblies, or a named constructor of a proposition applied to
  them, `Or.inl h`, which assembles as `⟨…⟩` does;
- a `fun` whose binders are names, never patterns, and whose body is an assembly.

A chain of `.trans` or `congrArg` steps, a citation inside a citation's argument, or a `·`
section is a step of the proof, which the text must write as a sentence and cite by name. So
`.trans` and its variants never project a cited fact: `(foo x).trans h` is a link of a chain, not
a component of `foo x` (`isChainField`), while `h1.trans h2`, transitivity applied to two stated
facts, is a citation. -/

/-- A fact cited by its statement, `‹p›`. -/
private def isQuotedFact (stx : Syntax) : Bool :=
  stx.getKind == `«term‹_›» ||
    (stx.getNumArgs == 3 && stx[0].isAtom && stx[0].getAtomVal == "‹")

/-- A name, `_`, a literal, a leading-dot name, a constant written as notation with no parts
(`ℝ`, `∅`), or `‹p›`: what a part refers to without computing. -/
private def isName (stx : Syntax) : Bool :=
  stx.isIdent || stx.isOfKind ``Lean.Parser.Term.hole ||
    stx.isOfKind ``Lean.Parser.Term.syntheticHole ||
    stx.isOfKind ``Lean.Parser.Term.dotIdent ||
    #[numLitKind, scientificLitKind, strLitKind, charLitKind].contains stx.getKind ||
    (stx.getNumArgs > 0 && !stx.isOfKind nullKind && stx.getArgs.all (·.isAtom)) ||
    isQuotedFact stx

/-- The term parts of `stx`, through the parser's separated lists, skipping its atoms. -/
private partial def termParts (stx : Syntax) : Array Syntax :=
  stx.getArgs.flatMap fun a => if a.isAtom then #[] else if a.isOfKind nullKind then termParts a
    else #[a]

/-- Notations that combine proofs, never values. -/
private def proofCombinators : Array Name :=
  #[`«term_▸_», `«term_<|_», `«term_|>_», `«term_$__», `«term_∘_», `«term_|>.__»,
    `Function.«term_∘'_», `«term_<|>_», `«term_>>=_», `«term_<$>_», `«term_<*>_»]

/-- A notation of the text's own, `ℳ(T, v)` or `E(μ, T)`: not Lean's term syntax, nor a proof
combinator. Applied to stated parts it names a value. -/
private def isTextNotation (stx : Syntax) : Bool :=
  !stx.isAtom && !stx.isIdent && !stx.isMissing && !stx.isOfKind nullKind && !(`Lean).isPrefixOf stx.getKind &&
    !proofCombinators.contains stx.getKind && (termParts stx).size > 0

/-- What `show T from e` or `show T by tac` shows: `e`, or the `by` block, which it ascribes `T`
as `(e : T)` does. -/
def shown (stx : Syntax) : Syntax :=
  if stx[2].isOfKind ``Lean.Parser.Term.fromTerm then stx[2][1] else stx[2]

/-- A stated fact or value: a name, a projection of one, with `@`, in parentheses, or ascribed
(`(h : p)`, `show p from h`), or the text's notation applied to stated parts. -/
private partial def isStated (stx : Syntax) : Bool :=
  isName stx || (isTextNotation stx && (termParts stx).all isStated) ||
    (stx.isOfKind ``Lean.Parser.Term.show && isStated (shown stx)) ||
    (stx.isOfKind ``Lean.Parser.Term.proj && isStated stx[0]) ||
    (stx.isOfKind ``Lean.Parser.Term.explicit && isStated stx[1]) ||
    (stx.isOfKind ``Lean.Parser.Term.paren && isStated stx[1]) ||
    (stx.isOfKind ``Lean.Parser.Term.typeAscription && isStated stx[1])

/-- The arithmetic notations, whose results are values and never proofs: ArtaReader's
multiplication `⋅` among them, and Lean's `*`, which ArtaReader text refuses (`ArtaReader/Spelling.lean`)
but a file not yet respelled still writes. -/
private def arithmetic : Array Name :=
  #[`«term_+_», `«term_-_», ``Arta.«term_⋅_», `«term_*_», `«term_/_», `«term_•_», `«term_^_»,
    `«term-_»]

/-- An operand of arithmetic: a value, so names may be applied to values freely. A tuple or a
list of values is a value. -/
private partial def isOperand (stx : Syntax) : Bool :=
  isStated stx ||
    (stx.isOfKind ``Lean.Parser.Term.tuple && (termParts stx[1]).all isOperand) ||
    ((stx.isOfKind `«term[_]» || stx.isOfKind `«term#[_,]») && (termParts stx).all isOperand) ||
    (arithmetic.contains stx.getKind && stx.getArgs.all fun a => a.isAtom || isOperand a) ||
    (stx.isOfKind ``Lean.Parser.Term.app && isStated stx[0] && stx[1].getArgs.all fun arg =>
      isOperand arg || (arg.isOfKind ``Lean.Parser.Term.namedArgument && isOperand arg[3])) ||
    (stx.isOfKind ``Lean.Parser.Term.paren && isOperand stx[1]) ||
    (stx.isOfKind ``Lean.Parser.Term.typeAscription && isOperand stx[1])

/-- A value: computed by arithmetic, or given by a function whose values are data, as `v k` for a
list of vectors `v` or `span B` (`data`, which knows the application's type), possibly in
parentheses or ascribed. A proof is never a value, and what a data value is given is held to the
rule as a constructor's parts are (`assembly`): `Subtype.mk k h` holds a stated fact `h`, never a
nested step. -/
private partial def isValue (data : Syntax → Bool) (assembly : Syntax → Bool) (stx : Syntax) :
    Bool :=
  (arithmetic.contains stx.getKind && isOperand stx) ||
    (wrappers.contains stx.getKind &&
      (termParts (if stx.isOfKind ``Lean.Parser.Term.tuple then stx[1] else stx)).all dataArgument) ||
    (stx.isOfKind ``Lean.Parser.Term.app && data stx && stx[1].getArgs.all dataArgument) ||
    (stx.isOfKind ``Lean.Parser.Term.structInst && data stx && (fieldValues stx).all dataArgument) ||
    (isTextNotation stx && (termParts stx).all dataArgument) ||
    (!stx.isOfKind ``Lean.Parser.Term.app && !stx.isOfKind ``Lean.Parser.Term.structInst &&
      !wrappers.contains stx.getKind && !transparent.contains stx.getKind && data stx) ||
    (stx.isOfKind ``Lean.Parser.Term.paren && isValue data assembly stx[1]) ||
    (stx.isOfKind ``Lean.Parser.Term.typeAscription && isValue data assembly stx[1]) ||
    (stx.isOfKind ``Lean.Parser.Term.show && isValue data assembly (shown stx))
where
  /-- The values a structure instance gives its fields, `{ x := a, h := p }`. -/
  fieldValues (stx : Syntax) : Array Syntax :=
    (stx.find? (·.isOfKind ``Lean.Parser.Term.structInstFields)).map (fun fields =>
      fields.getArgs.flatMap fun group => group.getArgs.filterMap fun field =>
        (field.find? (·.isOfKind ``Lean.Parser.Term.structInstFieldDef)).map (·.getArgs.back!)) |>.getD #[]
  /-- Tuples and lists, values when their parts are. -/
  wrappers : Array Name := #[``Lean.Parser.Term.tuple, `«term[_]», `«term#[_,]»]
  /-- What a value's type is read through, never taken as data whole: `(e : T)` may give data
  while `e` holds a step, as `PLift.up (le_of_lt (foo h)) : PLift p` would. -/
  transparent : Array Name := #[``Lean.Parser.Term.paren, ``Lean.Parser.Term.typeAscription,
    ``Lean.Parser.Term.show]
  /-- What a data value is given: a stated fact, a value or an assembly, named or not, or a `fun`
  whose body is a value, as the type family of `Fin.snoc (α := fun _ ↦ V) u x`. -/
  dataArgument (arg : Syntax) : Bool :=
    isStated arg || arg.isOfKind ``Lean.Parser.Term.ellipsis || assembly arg ||
      isValue data assembly arg ||
      (arg.isOfKind ``Lean.Parser.Term.namedArgument && dataArgument arg[3]) ||
      (arg.isOfKind ``Lean.Parser.Term.paren && dataArgument arg[1]) ||
      (arg.isOfKind ``Lean.Parser.Term.fun && arg[1].isOfKind ``Lean.Parser.Term.basicFun &&
        (isOperand arg[1][3] || isValue data assembly arg[1][3]))

/-- The constructors of propositions, written by name, that assemble stated facts as `⟨…⟩` does:
`Or.inl h` is the constructor `⟨h⟩` cannot name. -/
private def propConstructors : List Name :=
  [`Or.inl, `Or.inr, `And.intro, `Exists.intro, `Iff.intro, `inl, `inr, `intro]

/-- Whether `head` names a constructor of a proposition (`propConstructors`), `Or.inl` or `.inl`. -/
private def isPropConstructor (head : Syntax) : Bool :=
  (head.isIdent && propConstructors.contains head.getId.eraseMacroScopes &&
      !(head.getId.eraseMacroScopes matches .str .anonymous _)) ||
    (head.isOfKind ``Lean.Parser.Term.dotIdent && propConstructors.contains head[1].getId)

/-- A citation's arguments: stated facts or values, named or not, the rest left implicit, or a
nested assembly: a constructor, `⟨h1, h2⟩` or `Or.inl h`, or a `fun` passing its arguments to a
lemma. -/
private partial def isStatedArgument (data : Syntax → Bool) (assembly : Syntax → Bool)
    (stx : Syntax) : Bool :=
  isStated stx || isValue data assembly stx || stx.isOfKind ``Lean.Parser.Term.ellipsis ||
    (stx.isOfKind ``Lean.Parser.Term.namedArgument && isStatedArgument data assembly stx[3]) ||
    ((stx.isOfKind ``Lean.Parser.Term.anonymousCtor || stx.isOfKind ``Lean.Parser.Term.fun) &&
      assembly stx) ||
    (stx.isOfKind ``Lean.Parser.Term.paren && (stx[1].isOfKind ``Lean.Parser.Term.anonymousCtor ||
      stx[1].isOfKind ``Lean.Parser.Term.fun ||
      (stx[1].isOfKind ``Lean.Parser.Term.app && isPropConstructor stx[1][0])) && assembly stx[1])

/-- A lemma applied to stated parts, `foo x h`; no argument is itself a citation. -/
private def isFlatCitation (data : Syntax → Bool) (assembly : Syntax → Bool) (stx : Syntax) :
    Bool :=
  isStated stx || (stx.isOfKind ``Lean.Parser.Term.app && isStated stx[0] &&
    stx[1].getArgs.all (isStatedArgument data assembly))

/-- Whether `field` composes a fact with another, as `.trans`, `.trans_le`, `le_trans` or
`Eq.trans` do: the link of a chain (above). A name that only begins with `trans`, `translate_x`,
is none. -/
def isChainField (field : Name) : Bool :=
  match field.eraseMacroScopes with
  | .str _ s => s == "trans" || s.startsWith "trans_" || s.startsWith "trans'" || s.endsWith "_trans"
  | _ => false

/-- Projections of one flat citation, `(foo x).mpr` or `(h k).choose_spec.2`: components of a
single cited fact, never a link of a chain (`isChainField`). -/
private partial def isProjectedCitation (data : Syntax → Bool) (assembly : Syntax → Bool)
    (stx : Syntax) : Bool :=
  stx.isOfKind ``Lean.Parser.Term.proj && !isChainField stx[2].getId &&
    ((stx[0].isOfKind ``Lean.Parser.Term.paren && isFlatCitation data assembly stx[0][1]) ||
      isProjectedCitation data assembly stx[0])

/-- A citation's head: a stated name, or a projection of one flat citation. -/
private def isCitationHead (data : Syntax → Bool) (assembly : Syntax → Bool) (stx : Syntax) :
    Bool :=
  isStated stx || isProjectedCitation data assembly stx

/-- A `fun` binder that only names an argument: never a pattern, which destructures. -/
private def isNamingBinder (stx : Syntax) : Bool :=
  stx.isIdent || stx.isOfKind ``Lean.Parser.Term.hole ||
    #[``Lean.Parser.Term.implicitBinder, ``Lean.Parser.Term.strictImplicitBinder,
      ``Lean.Parser.Term.instBinder].contains stx.getKind ||
    (stx.isOfKind ``Lean.Parser.Term.typeAscription &&
      (stx[1].isIdent || stx[1].isOfKind ``Lean.Parser.Term.hole ||
        (stx[1].isOfKind ``Lean.Parser.Term.app && (stx[1][0].isIdent || stx[1][0].isOfKind ``Lean.Parser.Term.hole) &&
          stx[1][1].getArgs.all fun a => a.isIdent || a.isOfKind ``Lean.Parser.Term.hole)))

/-- The term an application's head stands for, past parentheses, ascriptions, `show` and `@`:
`Or.elim` of `(Or.elim : _)`, `f a` of `(f a)`. -/
partial def headCore (head : Syntax) : Syntax :=
  if head.isOfKind ``Lean.Parser.Term.paren || head.isOfKind ``Lean.Parser.Term.typeAscription ||
      head.isOfKind ``Lean.Parser.Term.explicit then headCore head[1]
  else if head.isOfKind ``Lean.Parser.Term.show then headCore (shown head)
  else head

/-- An application whose head is an application, `(f a) b` or `(f a : T) b`, read as the one
application `f a b` it is, however deeply nested. -/
partial def flattenApp (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Lean.Parser.Term.app && (headCore stx[0]).isOfKind ``Lean.Parser.Term.app then
    let inner := headCore stx[0]
    flattenApp (stx.setArg 0 inner[0] |>.setArg 1 (mkNullNode (inner[1].getArgs ++ stx[1].getArgs)))
  else stx

/-- Whether `stx` assembles or applies stated facts without a step of its own (above). -/
partial def isAssembly (data : Syntax → Bool) (stx : Syntax) : Bool :=
  let stx := flattenApp stx
  if stx.isOfKind ``Lean.Parser.Term.paren then isAssembly data stx[1]
  else if stx.isOfKind ``Lean.Parser.Term.anonymousCtor then
    stx[1].getSepArgs.all (isAssembly data)
  else if stx.isOfKind ``Lean.Parser.Term.fun then
    stx[1].isOfKind ``Lean.Parser.Term.basicFun &&
      stx[1][0].getArgs.all isNamingBinder && isAssembly data stx[1][3]
  else if stx.isOfKind ``Lean.Parser.Term.app && isPropConstructor stx[0] then
    stx[1].getArgs.all fun arg => isStatedArgument data (isAssembly data) arg || isAssembly data arg
  else
    isValue data (isAssembly data) stx || isCitationHead data (isAssembly data) stx ||
      (stx.isOfKind ``Lean.Parser.Term.app && isCitationHead data (isAssembly data) stx[0] &&
        stx[1].getArgs.all (isStatedArgument data (isAssembly data)))

/-- A part of a row that splits the stated claim: an assembly, a `by` block (`byKinds`), which is a
nested justification, checked by the rule where it stands, or a further row in the same position,
which is checked when it is reached. -/
private partial def isSplittingPart (data : Syntax → Bool) (stx : Syntax) : Bool :=
  isAssembly data stx || byKinds.contains stx.getKind ||
    stx.isOfKind ``Lean.Parser.Term.anonymousCtor || stx.isOfKind ``Lean.Parser.Term.fun ||
    (stx.isOfKind ``Lean.Parser.Term.paren && isSplittingPart data stx[1])

/-- The start of a part's source, on one line, to name it in a message. -/
private def excerpt (part : Syntax) : String :=
  let words := ((part.unsetTrailing.reprint.getD "").splitToList Char.isWhitespace).filter (!·.isEmpty)
  let text := " ".intercalate words
  if text.length ≤ 40 then text else (text.take 40).toString ++ "…"

/-- Why a boundary row's part must be written in the text. -/
def boundaryMessage (part : Syntax) : String :=
  s!"this justification's anonymous constructor or `fun` holds a step of its own (`{excerpt part}`); it may only assemble stated facts or pass arguments to a lemma, so state this step as a sentence and cite it by name"

/-- The first part of a boundary row that its position does not allow, if any. -/
private def boundaryViolation? (data : Syntax → Bool) (splitting : Bool) (stx : Syntax) :
    Option Syntax :=
  let allowed := if splitting then isSplittingPart data else isAssembly data
  if stx.isOfKind ``Lean.Parser.Term.anonymousCtor then
    stx[1].getSepArgs.find? (!allowed ·)
  else if stx.isOfKind ``Lean.Parser.Term.fun then
    if !stx[1].isOfKind ``Lean.Parser.Term.basicFun then some stx
    else (stx[1][0].getArgs.find? (!isNamingBinder ·)).orElse fun _ =>
      if allowed stx[1][3] then none else some stx[1][3]
  else none

/-- Which children of `stx` keep the position of splitting the stated claim: a part of a
parenthesis, of an anonymous constructor (through its separated list), or a `fun`'s body. -/
private def keepsSplitting (stx : Syntax) (i : Nat) : Bool :=
  stx.isOfKind ``Lean.Parser.Term.paren ||
    (stx.isOfKind ``Lean.Parser.Term.typeAscription && i == 1) ||
    (stx.isOfKind ``Lean.Parser.Term.show && i == 2) || stx.isOfKind ``Lean.Parser.Term.fromTerm ||
    stx.isOfKind ``Lean.Parser.Term.anonymousCtor || stx.isOfKind nullKind ||
    (stx.isOfKind ``Lean.Parser.Term.fun && i == 1) ||
    (stx.isOfKind ``Lean.Parser.Term.basicFun && i == 3)

/-! ### The term side is an allowlist

Before the audit  only a boundary row's parts were tested, and any other term
counted as direct, so that `h.elim (fun ha ↦ …) (fun hb ↦ …)`, `Nat.rec … n` and
`(h1.trans h2).trans h3` each passed as one justification (audit I3). the rule D1(a)
makes the term side an allowlist, as the tactic side already is:
- **A justification's term** is a citation, a boundary row whose parts are checked where they
  stand (above), or a `by` block of citations and one closer.
- **The terms a tactic is given**, the term of `exact` and those of `rw`, `simp` or a closer's
  hints, are citations or `by` blocks.
- **A citation** is an assembly (above), or a result applied to such parts and to `by` blocks
  that close its side conditions, as `rw [div_lt_one (by positivity)]`, each checked by the rule.

Any other term is refused, whatever its kind: a citation inside a citation's argument, `h ▸ t`,
a `·` section, `show`, a function applied to a `fun`. Two refusals name what the term does:
- **A split.** An eliminator applied to anything but stated parts and values (`isBranch`): a
  recursor, `casesOn` or matcher, a result whose conclusion is its own motive and whose argument
  proves the motive, or `False`, under a further hypothesis (`Or.elim`, `Exists.elim`,
  `Classical.byCases`, `Classical.byContradiction`, `dite`), or a result whose argument receives
  the parts of another argument's hypothesis (`Exists.imp`, `Or.imp`). Which heads are
  eliminators the classifier is told (`Eliminators`): by name alone (`isEliminatorName`), or
  through the environment and the local context (`Arta.structuralJustificationsM`).
- **A chain.** A `.trans` step whose links are not both stated (`isChainField`).
-/

/-- Which heads of applications are eliminators (above). -/
abbrev Eliminators := Syntax → Bool

/-- The last part of the name an application's head is written with: `elim` of `h.elim`,
`Or.elim`, `@Or.elim` or `(foo x).elim`. -/
partial def headWord? (head : Syntax) : Option String :=
  if head.isIdent then
    match head.getId.eraseMacroScopes with
    | .str _ s => some s
    | _ => none
  else if head.isOfKind ``Lean.Parser.Term.explicit || head.isOfKind ``Lean.Parser.Term.paren then
    headWord? head[1]
  else if head.isOfKind ``Lean.Parser.Term.proj && head[2].isIdent then
    match head[2].getId.eraseMacroScopes with
    | .str _ s => some s
    | _ => none
  else none

/-- The names that say a result is an eliminator, for a head the environment cannot resolve: the
recursors' and `casesOn`'s, `elim`, the proofs by cases or contradiction, the maps of a
hypothesis's parts, and any induction principle. -/
def eliminatorWords : List String :=
  ["elim", "elim'", "rec", "recOn", "casesOn", "brecOn", "binductionOn", "byContradiction",
   "by_contradiction", "byCases", "by_cases", "strongRec", "strongRecOn", "imp", "imp_left",
   "imp_right"]

/-- Whether `head` is an eliminator by its name alone (`eliminatorWords`). -/
def isEliminatorName (head : Syntax) : Bool :=
  (headWord? head).any fun word =>
    eliminatorWords.contains word || (word.splitOn "nduction").length > 1

/-- What the classifier consults besides the syntax: the table, which heads are eliminators, and
which syntax kinds are terms. -/
structure Policy where
  entries : Array Entry
  eliminator : Eliminators := isEliminatorName
  /-- Which applications are data values, by their types: by default, none is known to be. -/
  data : Syntax → Bool := fun _ => false
  isTermKind : SyntaxNodeKind → Bool := fun kind => (`Lean.Parser.Term).isPrefixOf kind

/-- The term kinds of `env`'s term category. -/
def termKindsIn (env : Environment) : SyntaxNodeKind → Bool :=
  match (Parser.parserExtension.getState env).categories.find? `term with
  | some category => fun kind => category.kinds.contains kind
  | none => fun kind => (`Lean.Parser.Term).isPrefixOf kind

/-- A `by` block, possibly in parentheses or ascribed: checked by the rule where it stands. -/
private partial def isByBlock (stx : Syntax) : Bool :=
  byKinds.contains stx.getKind ||
    ((stx.isOfKind ``Lean.Parser.Term.paren || stx.isOfKind ``Lean.Parser.Term.typeAscription) &&
      isByBlock stx[1]) ||
    (stx.isOfKind ``Lean.Parser.Term.show && isByBlock (shown stx))

/-- A citation (above): an assembly, or a result applied to stated parts, assemblies and `by`
blocks closing its side conditions, possibly in parentheses or ascribed, or a component of one,
as `(div_lt_one (by positivity)).mpr h`, never a link of a chain (`isChainField`). -/
private partial def isCitation (data : Syntax → Bool) (stx : Syntax) : Bool :=
  let stx := flattenApp stx
  isAssembly data stx ||
    ((stx.isOfKind ``Lean.Parser.Term.paren || stx.isOfKind ``Lean.Parser.Term.typeAscription) &&
      isCitation data stx[1]) ||
    (stx.isOfKind ``Lean.Parser.Term.show && isCitation data (shown stx)) ||
    isPart stx ||
    (stx.isOfKind ``Lean.Parser.Term.app &&
      (isCitationHead data (isAssembly data) stx[0] || isComponent stx[0]) &&
      stx[1].getArgs.all fun arg => isStatedArgument data (isAssembly data) arg || isByBlock arg ||
        (arg.isOfKind ``Lean.Parser.Term.namedArgument && isByBlock arg[3]))
where
  /-- A part of a citation, not applied further: `(c).2` or `((foo x).mpr h).1`, a component of the
  one fact `c` cites. -/
  isPart (stx : Syntax) : Bool :=
    stx.isOfKind ``Lean.Parser.Term.proj && !isChainField stx[2].getId && isCitation data stx[0]
  /-- A part of a citation applied to arguments, `(c).mpr h`, of a citation `c` whose own head is
  stated: `((foo x).add y).add z` combines facts as `.trans` does, and is no part of one. -/
  isComponent (stx : Syntax) : Bool :=
    stx.isOfKind ``Lean.Parser.Term.proj && !isChainField stx[2].getId &&
      (isStated stx[0] || isComponent (headCore stx[0]) ||
        isValue data (isAssembly data) (headCore stx[0]) ||
        (let r := flattenApp (headCore stx[0])
         r.isOfKind ``Lean.Parser.Term.app && isStated r[0] &&
           r[1].getArgs.all fun arg => isStatedArgument data (isAssembly data) arg || isByBlock arg ||
             (arg.isOfKind ``Lean.Parser.Term.namedArgument && isByBlock arg[3])))

/-- What a justification's term may be (above): a `by` block, a boundary row, or a citation. -/
private partial def isClaimTerm (data : Syntax → Bool) (stx : Syntax) : Bool :=
  isByBlock stx || stx.isOfKind ``Lean.Parser.Term.anonymousCtor ||
    stx.isOfKind ``Lean.Parser.Term.fun ||
    ((stx.isOfKind ``Lean.Parser.Term.paren || stx.isOfKind ``Lean.Parser.Term.typeAscription) &&
      isClaimTerm data stx[1]) ||
    (stx.isOfKind ``Lean.Parser.Term.show && isClaimTerm data (shown stx)) ||
    isCitation data stx

/-- What a term a tactic is given may be (above): a citation or a `by` block. -/
private def isGivenTerm (data : Syntax → Bool) (stx : Syntax) : Bool :=
  isByBlock stx || isCitation data stx

/-- What a term a side condition's tactic is given may be: a stated fact or value, or a `by`
block. A `by` block given to a result, or to a tactic as a hint, closes an unstated fact from
stated ones: were it to cite a result applied to parts, `foo (by exact bar x)` would be the
citation inside a citation that `foo (bar x)` is. -/
private def isStatedGivenTerm (data : Syntax → Bool) (stx : Syntax) : Bool :=
  isByBlock stx || isStated stx || isValue data (isAssembly data) stx

/-- The syntax kinds of a tactic's configuration, which holds no proof. -/
private def configKinds : Array Name :=
  #[`Lean.Parser.Tactic.optConfig, `Lean.Parser.Tactic.config]

/-- The terms the tactic `stx` is given: the outermost terms of its syntax, past its
configuration, as `h`, `foo x` and `h'` in `rw [h, foo x] at h'`. `gcongr`'s pattern is a shape,
not a fact, and is not among them. -/
private partial def givenTerms (isTermKind : SyntaxNodeKind → Bool) (stx : Syntax) : Array Syntax :=
  if stx.isAtom || stx.isMissing || configKinds.contains stx.getKind ||
      stx.isOfKind `Mathlib.Tactic.GCongr.gcongr then #[]
  else if stx.isIdent || isTermKind stx.getKind then #[stx]
  else stx.getArgs.flatMap (givenTerms isTermKind)

/-- An argument that makes an eliminator a split, a case or a step: a `fun`, a `by` block or a `·`
section, possibly named, in parentheses or ascribed. -/
private partial def isBranch (arg : Syntax) : Bool :=
  arg.isOfKind ``Lean.Parser.Term.fun || isByBlock arg ||
    (arg.isOfKind ``Lean.Parser.Term.namedArgument && isBranch arg[3]) ||
    ((arg.isOfKind ``Lean.Parser.Term.paren || arg.isOfKind ``Lean.Parser.Term.typeAscription) &&
      (isBranch arg[1] || (arg[1].find? (·.isOfKind ``Lean.Parser.Term.cdot)).isSome))

/-- Whether the application `stx` is a chain (above): a `.trans` step of a citation, or one given
a citation, as `(h1.trans h2).trans h3` or `h1.trans (foo x)`. -/
private def isChain (data : Syntax → Bool) (stx : Syntax) : Bool :=
  stx.isOfKind ``Lean.Parser.Term.app &&
    let head := stx[0]
    let isLink (arg : Syntax) : Bool :=
      let part := if arg.isOfKind ``Lean.Parser.Term.namedArgument then arg[3] else arg
      isStated part || isValue data (isAssembly data) part || part.isOfKind ``Lean.Parser.Term.ellipsis
    ((head.isOfKind ``Lean.Parser.Term.proj && isChainField head[2].getId && !isStated head[0]) ||
      ((headWord? head).any (isChainField ∘ Name.mkSimple) && !stx[1].getArgs.all isLink))

/-- The fields of an anonymous or named proposition constructor, through term wrappers. -/
private def constructorParts? (stx : Syntax) : Option (Array Syntax) :=
  let stx := flattenApp (headCore stx)
  if stx.isOfKind ``Lean.Parser.Term.anonymousCtor then some stx[1].getSepArgs
  else if stx.isOfKind ``Lean.Parser.Term.app && isPropConstructor (headCore stx[0]) then
    some stx[1].getArgs
  else none

/-- A citation used as a constructor's field, including a field of a further constructor.
An argument-passing `fun` has its own boundary row; it is not a direct citation. -/
private partial def constructorCitation? (data : Syntax → Bool) (stx : Syntax) : Option Syntax := do
  let parts ← constructorParts? stx
  parts.findSome? fun part =>
    let part := if part.isOfKind ``Lean.Parser.Term.namedArgument then part[3] else part
    let part := headCore part
    if (constructorParts? part).isSome then constructorCitation? data part
    else if !isStated part && !part.isOfKind ``Lean.Parser.Term.fun &&
        !isValue data (isAssembly data) part && isCitation data part then some part
    else none

/-- Whether `stx` contains any anonymous or named proposition constructor (`constructorParts?`)
outside quoted formulas (`isName`), matching `nestedConstructorCitation?`'s traversal. -/
partial def hasConstructor (stx : Syntax) : Bool :=
  let stx := flattenApp (headCore stx)
  if isName stx then false
  else if (constructorParts? stx).isSome then true
  else stx.getArgs.any hasConstructor

/-- The first constructor holding a direct citation inside another citation's argument.
Data applications do not introduce a citation, and constructors merely retain their position.
The body of an argument-passing `fun` starts its own boundary row. -/
private partial def nestedConstructorCitation? (data : Syntax → Bool) (stx : Syntax)
    (argument : Bool := false) : Option Syntax := Id.run do
  let stx := flattenApp (headCore stx)
  if isName stx then return none
  if argument && (constructorCitation? data stx).isSome then return some stx
  if stx.isOfKind ``Lean.Parser.Term.fun && stx[1].isOfKind ``Lean.Parser.Term.basicFun then
    return nestedConstructorCitation? data stx[1][3]
  if stx.isOfKind ``Lean.Parser.Term.namedArgument then
    return nestedConstructorCitation? data stx[3] argument
  if stx.isOfKind ``Lean.Parser.Term.app then
    if let some found := nestedConstructorCitation? data stx[0] argument then return some found
    let argument := argument || ((constructorParts? stx).isNone &&
      !isValue data (isAssembly data) stx)
    return stx[1].getArgs.findSome? fun part => nestedConstructorCitation? data part argument
  return stx.getArgs.findSome? fun part => nestedConstructorCitation? data part argument

/-- Why a term outside the allowlist must be written in the text. -/
def termMessage (term : Syntax) : String :=
  s!"this justification's term is not a citation (`{excerpt term}`): a justification may apply a result to stated facts and values, assemble stated facts with `⟨…⟩`, pass a result's arguments with `fun`, or be `by` with citations and one closing procedure; state the inner step as a sentence of the text and cite it by name"

/-- Why an eliminator applied to a case or a step must be written in the text. -/
def splitMessage (head : Syntax) : String :=
  s!"this justification splits cases or uses induction (`{excerpt head}` applied to a case or a step); write the split as a sentence of the text, `We consider the cases …` or `We use induction on …`, each case's steps with their own justifications"

/-- Why a side condition's `by` block may not cite a result applied to parts. -/
def sideConditionMessage (term : Syntax) : String :=
  s!"this `by` block closes a side condition, so it may use only stated facts and values, but it cites `{excerpt term}`; state that fact as a sentence of the text and name it here"

/-- Why a chain of `.trans` steps must be written in the text. -/
def chainMessage (term : Syntax) : String :=
  s!"this justification chains steps with `.trans` (`{excerpt term}`); write the calculation as a chain in the text, each link with its own justification"

/-- A constructor does not make a citation inside a citation's argument a stated fact. -/
def nestedConstructorMessage : String :=
  "this justification passes a constructor holding a citation as another citation's argument; \
  state the conjunction as a claim, citing each part, then cite it by name"

/-- The classifier, knowing whether `stx` splits the sentence's stated claim (above). -/
private partial def shapeAt (policy : Policy) (splitting : Bool) (stx : Syntax) :
    Except (Syntax × String) Shape := do
  let entries := policy.entries
  if stx.isOfKind `Arta.justification then
    return ← shapeAt policy true stx[1]
  if classOf? entries stx == some .structural then reject stx
  else if #[`Lean.Parser.Term.byTactic, `Lean.Parser.Term.byTactic',
      `Lean.Parser.Tactic.tacticSeq, `Lean.Parser.Tactic.tacticSeq1Indented,
      `Lean.Parser.Tactic.tacticSeqBracketed].contains stx.getKind then
    let sequence := if stx.isOfKind `Lean.Parser.Term.byTactic ||
        stx.isOfKind `Lean.Parser.Term.byTactic' then stx[1] else stx
    let mut citations := #[]
    let mut closer := none
    for tactic in steps sequence do
      if classOf? entries tactic == some .structural then reject tactic
      -- A nested `have` cannot hide in `exact` or a closer's hints.
      for arg in tactic.getArgs do
        let _ ← shapeAt policy false arg
      match classOf? entries tactic with
      | some .structural => reject tactic
      | some .citation =>
        if closer.isSome then
          .error (tactic, "a justification's closing procedure must be its last tactic")
        citations := citations.push tactic
      | some .closer =>
        if closer.isSome then
          .error (tactic, "a justification may end in at most one closing procedure")
        closer := some tactic
      | _ => .error (tactic,
          s!"this justification uses an unregistered tactic (`{firstWord tactic}`); cite a result or use a registered closing procedure")
      -- What the tactic is given is cited (D1(a)); in a side condition, it is stated.
      let given := givenTerms policy.isTermKind tactic
      if splitting then
        if let some term := given.find? (!isGivenTerm policy.data ·) then
          .error (term, termMessage term)
      else if let some term := given.find? (!isStatedGivenTerm policy.data ·) then
        .error (term, sideConditionMessage term)
    return .tactics citations closer
  else if isQuotedFact stx then
    -- A fact cited by its statement, `‹p›`, is one stated fact: its statement is a formula, not a
    -- step, whatever it holds (`if`, `fun`, `Function.update`).
    return .direct
  else
    -- The outermost split or chain is named before what its parts hold.
    let app := flattenApp stx
    if app.isOfKind ``Lean.Parser.Term.app && policy.eliminator (headCore app[0]) &&
        app[1].getArgs.any isBranch then
      .error (stx, splitMessage (headCore app[0]))
    if isChain policy.data stx then .error (stx, chainMessage stx)
    for (arg, i) in stx.getArgs.zipIdx do
      let _ ← shapeAt policy (splitting && keepsSplitting stx i) arg
    -- After its parts, so that structure inside one is named as structure.
    if classOf? entries stx == some .boundary then
      if let some part := boundaryViolation? policy.data splitting stx then
        .error (part, boundaryMessage part)
    return .direct

/-- Classify with an explicit policy, so B9 and libraries can inspect the same syntax policy.
This is syntactic: it neither elaborates nor expands arbitrary user macros. The term given is a
whole justification, which splits its sentence's stated claim, and is on the allowlist (above). -/
def shapeBy (policy : Policy) (stx : Syntax) (constructors : Bool := true) :
    Except (Syntax × String) Shape := do
  let shape ← shapeAt policy true stx
  let term := if stx.isOfKind `Arta.justification then stx[1] else stx
  if constructors then
    if let some constructor := nestedConstructorCitation? policy.data term then
      .error (constructor, nestedConstructorMessage)
  unless isClaimTerm policy.data term do .error (term, termMessage term)
  return shape

/-- Classify with an explicit table, eliminators known by name alone. -/
def shapeWith (entries : Array Entry) (stx : Syntax) : Except (Syntax × String) Shape :=
  shapeBy { entries } stx

/-- The default, pure classifier. `shapeIn` also includes a library's registrations. -/
def shape (stx : Syntax) : Except (Syntax × String) Shape :=
  shapeWith defaults stx

/-- Classify in `env`: its registrations, its term kinds, the eliminators `eliminator` names (by
default, by name alone), and the applications `data` knows to be data values (by default, none). -/
def shapeIn (env : Environment) (stx : Syntax) (eliminator : Eliminators := isEliminatorName)
    (data : Syntax → Bool := fun _ => false) (constructors : Bool := true) :
    Except (Syntax × String) Shape :=
  shapeBy { entries := table env, eliminator, data, isTermKind := termKindsIn env } stx constructors

/-! ### Resolving eliminators and values

The classifier is syntactic, and is told which heads are eliminators and which applications are
data values. Here both are resolved through the environment and, where a sentence is elaborated,
its local context: a library's eliminator is a split whatever it is named (D1(a): an allowlist
stays closed against a writer who may be a model), and `v k` for a list of vectors `v` is a value
that a result may be applied to, where `le_of_lt h` is a citation inside a citation. -/

open Meta in
/-- The universe a motive's type ends in, `motive : … → Sort u`, if it ends in a sort. -/
private def motiveLevel? (type : Expr) : MetaM (Option Level) :=
  forallTelescopeReducing type fun _ body => do
    match ← whnf body with
    | .sort u => return some u
    | _ => return none

open Meta in
/-- Whether what has the type `type`, a constant or a local, is an eliminator by its type (above).
A hypothesis whose type is a parameter that may be a proposition, as `Function.comp`'s `β`, counts
as a hypothesis. -/
partial def isEliminatorType (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun xs result => do
    let isParam (e : Expr) : Bool := e.isFVar && xs.contains e
    let motive := result.getAppFn
    let propMotive ← if isParam motive then
        pure ((← motiveLevel? (← inferType motive)).any (!·.isNeverZero))
      else pure false
    -- Each explicit argument of a function type: the parameters its hypotheses are propositions
    -- of, and whether it proves the motive or `False`.
    let mut branches : Array (Array Expr × Bool) := #[]
    let mut held : Array Expr := #[]
    for x in xs do
      unless (← x.fvarId!.getDecl).binderInfo.isExplicit do continue
      let type ← inferType x
      let unfolded ← whnf type
      unless unfolded.isForall do
        held := held.push type
        continue
      branches := branches.push (← forallTelescope unfolded fun ys conclusion => do
        let mut hypotheses := #[]
        let mut hypothetical := false
        for y in ys do
          let t ← inferType y
          let proposition ← isProp t
          let maybeProposition ← if isParam t then
              pure ((← motiveLevel? (← inferType t)).any (!·.isNeverZero))
            else pure false
          if proposition || maybeProposition || t.getAppFn == motive then hypothetical := true
          if proposition && isParam t.getAppFn then hypotheses := hypotheses.push t.getAppFn
        let head := conclusion.getAppFn
        return (hypotheses,
          propMotive && hypothetical && (head == motive || conclusion.isConstOf ``False)))
    if branches.any (·.2) then return true
    return branches.any fun (hypotheses, _) =>
      hypotheses.any fun p => held.any (·.containsFVar p.fvarId!)

open Meta in
/-- Whether the constant `c` is an eliminator (above): a recursor, an auxiliary recursor such as
`casesOn`, a matcher, or `@[elab_as_elim]`; or, by its type, a result whose conclusion is its own
motive, one that may be a proposition, with an argument that proves the motive, or `False`, under
a further hypothesis (`Or.elim`, `Exists.elim`, `Classical.byContradiction`, `absurd`, `dite`); or
a result with an argument whose hypothesis is a proposition of its own parameters that another
argument holds, so that the argument receives that argument's parts (`Exists.imp`, `Or.imp`,
`Filter.Eventually.mono`). `Finset.sum`, whose motive is a type, is none, nor `Iff.intro`, whose
arguments receive nothing another argument holds. -/
def isEliminatorConst (c : Name) : MetaM Bool := do
  let env ← getEnv
  if isRecCore env c || isAuxRecursor env c || isCasesOnRecursor env c ||
      Elab.Term.elabAsElim.hasTag env c || (← isMatcher c) then
    return true
  let some info := env.find? c | return false
  isEliminatorType info.type

open Meta in
/-- Whether `app`, whose head is the constant `c`, gives `c` more arguments than its type takes
before a conclusion that is one of its parameters, of any universe, as `id Or.elim h f g` gives
`id`: a combinator
passing a result through, which may hide any step. A head reached by field notation, `h.f`,
counts its receiver among the arguments. -/
def isOverApplied (c : Name) (head app : Syntax) : MetaM Bool := do
  let some info := (← getEnv).find? c | return false
  let given := (app[1].getArgs.filter fun arg => !arg.isOfKind ``Lean.Parser.Term.namedArgument &&
      !arg.isOfKind ``Lean.Parser.Term.ellipsis).size +
    (if head.isIdent && head.getId.eraseMacroScopes == c then 0 else 1)
  forallTelescopeReducing info.type fun xs result => do
    let motive := result.getAppFn
    unless motive.isFVar && xs.contains motive do return false
    -- A combinator is polymorphic in a universe, `id {α : Sort u}`; `Iff.mp`'s `b : Prop` is a
    -- proposition its result applies further, as `h.mp x hx` does.
    let polymorphic ← match ← motiveLevel? (← inferType motive) with
      | some u => pure (u.hasParam && !u.isNeverZero)
      | none => pure false
    unless polymorphic do return false
    let explicit ← xs.filterM fun x => return (← x.fvarId!.getDecl).binderInfo.isExplicit
    return given > explicit.size

/-- The type of the constant `c`, if the environment holds it: an equation lemma that Lean
realizes only when it is used is not yet there, and resolves to nothing. -/
private def constType? (c : Name) : CoreM (Option Expr) :=
  return ((← getEnv).find? c).map (·.type)

open Meta in
/-- The constant generalized field notation finds for `fields` on a term of type `type`: each
field in the namespace of the head of the type's conclusion, or of a structure it extends, one
after another. -/
partial def fieldConst? (type : Expr) (fields : List Name) : MetaM (Option Name) := do
  let field :: rest := fields | return none
  let heads ← forallTelescope (← instantiateMVars type) fun _ body => do
    let body := body.consumeMData
    return #[body.getAppFn.constName?, (← whnfR body).getAppFn.constName?].filterMap id
  let env ← getEnv
  let namespaces ← heads.flatMapM fun head => do
    if isStructure env head then return #[head] ++ (← getAllParentStructures head) else return #[head]
  let some c := namespaces.map (· ++ field) |>.find? env.contains | return none
  if rest.isEmpty then return some c
  let some type ← constType? c | return none
  fieldConst? type rest

/-- Run `x` and keep nothing it did: its state, messages and info trees, which the certifier and
the language server read (`withoutModifyingState` keeps info trees). -/
private def withoutTrace {α : Type} (x : TermElabM α) : TermElabM α := do
  let saved ← saveState
  try x finally saved.restore (restoreInfo := true)

/-- The constant the head of an application names, if the environment and the local context say:
a global result; a field of a local hypothesis's type or of a result's conclusion, as `Or.elim`
for `h.elim` with `h : a ∨ b`; or a field of a projected term's type, `(foo x).elim`. -/
partial def resolveHead? (head : Syntax) : TermElabM (Option Name) := do
  if head.isOfKind ``Lean.Parser.Term.explicit || head.isOfKind ``Lean.Parser.Term.paren then
    return ← resolveHead? head[1]
  if head.isIdent then
    if let root :: fields := head.getId.eraseMacroScopes.components then
      if let some decl := (← getLCtx).findFromUserName? root then
        return ← fieldConst? decl.type fields
    for (c, fields) in ← (try resolveGlobalName head.getId catch _ => pure []) do
      if fields.isEmpty then return some c
      let some type ← constType? c | continue
      if let some found ← fieldConst? type (fields.map Name.mkSimple) then
        return some found
    return none
  if head.isOfKind ``Lean.Parser.Term.proj && head[2].isIdent then
    let receiver? ← withoutTrace <| Unanswered.trial? do
      let e ← Term.elabTerm head[0] none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars (← Meta.inferType e)
    if let some type := receiver? then
      return ← fieldConst? type [head[2].getId.eraseMacroScopes]
  return none

open Meta in
/-- Whether `type` is a type of data: its sort is `Type u`, never `Prop`, nor a `Sort u` that may
be `Prop`. -/
private def isDataType (type : Expr) : MetaM Bool := do
  match ← whnf (← inferType type) with
  | .sort u => return u.isNeverZero
  | _ => return false

/-- The type of what the head of an application names, if the environment and the local context
say: a local, a global, or a field of either's type. -/
partial def headType? (head : Syntax) : TermElabM (Option Expr) := do
  if head.isOfKind ``Lean.Parser.Term.explicit || head.isOfKind ``Lean.Parser.Term.paren then
    return ← headType? head[1]
  unless head.isIdent do return none
  if let root :: fields := head.getId.eraseMacroScopes.components then
    if let some decl := (← getLCtx).findFromUserName? root then
      if fields.isEmpty then return some decl.type
      let some c ← fieldConst? decl.type fields | return none
      return ← constType? c
  for (c, fields) in ← (try resolveGlobalName head.getId catch _ => pure []) do
    let some type ← constType? c | continue
    if fields.isEmpty then return some type
    if let some found ← fieldConst? type (fields.map Name.mkSimple) then
      return ← constType? found
  return none

/-- The explicitly written type of `show T from e` or `(e : T)`, if one is written. -/
private def ascribedType? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``Lean.Parser.Term.show then some stx[1]
  else if stx.isOfKind ``Lean.Parser.Term.typeAscription then
    if stx[3].isOfKind nullKind then stx[3][0]? else some stx[3]
  else none

open Meta in
/-- Whether the application `app`, or another term given as an argument, gives data, which makes
it a value (`isValue`): an application's head's type concludes in a type of data (`isDataType`),
or in a proposition, which makes it a proof; a `show T from e` or `(e : T)` is settled from its
ascribed type `T` without elaborating `e`. A head whose type may conclude in either, a family
of `Sort u` as `Fin.insertNth`'s, any other term, `v ∘ e` or `{x | p x}`, and an application
whose head no name resolves are settled by elaborating it, unless it holds a `by` block or a
quoted fact `‹…›`, which would run before the proof's facts exist. `none` if nothing settles it. -/
def givesData? (app : Syntax) : TermElabM (Option Bool) := do
  if app.isIdent || app.isAtom then return none
  if app.isOfKind ``Lean.Parser.Term.app then
    match ← headType? app[0] with
    | some type =>
      let decided ← forallTelescopeReducing type fun _ conclusion => do
        if ← isProp conclusion then return some false
        if ← isDataType conclusion then return some true
        return none
      if decided.isSome then return decided
    -- A head no name resolves, `(f + g) x` or `(foo x).mpr`: the application is elaborated.
    | none => pure ()
  if (app.find? fun part => byKinds.contains part.getKind).isSome then
    return none
  if let some typeStx := ascribedType? app then
    if (typeStx.find? fun part => isQuotedFact part).isNone then
      let decided ← withoutTrace do
        try
          let type ← Term.withoutErrToSorry <| Term.elabType typeStx
          Term.synthesizeSyntheticMVarsNoPostponing
          let type ← instantiateMVars type
          if ← isProp type then return some false
          if ← isDataType type then return some true
          return none
        catch _ => return none
      if decided.isSome then return decided
  if (app.find? fun part => isQuotedFact part).isSome then
    return none
  withoutTrace do
    try
      let e ← Term.withoutErrToSorry <| Term.elabTerm app none
      Term.synthesizeSyntheticMVarsNoPostponing
      let type ← instantiateMVars (← inferType e)
      if ← isProp type then return some false
      if ← isDataType type then return some true
      return none
    catch _ => return none

/-- A term past its parentheses and argument name, and the terms an ascription or `show` stands
for: `(e : T)` is a candidate value, and so is `e`, which the value test reads. -/
private partial def stripped (part : Syntax) : Array Syntax :=
  if part.isOfKind ``Lean.Parser.Term.paren then stripped part[1]
  else if part.isOfKind ``Lean.Parser.Term.namedArgument then stripped part[3]
  else if part.isOfKind ``Lean.Parser.Term.typeAscription then #[part] ++ stripped part[1]
  else if part.isOfKind ``Lean.Parser.Term.show then #[part] ++ stripped (shown part)
  else #[part]

/-- The eliminators and the data values among `stx`'s applications (above): which heads given a
branch (`isBranch`) are eliminators by name or resolve to one (`resolveHead?`,
`isEliminatorConst`), and which applications give data (`givesData?`). With `permissive`, an
application nothing settles counts as data: the validator, which reads a proof in its statement's
context, without the locals its sentences add, may not refuse what the elaborator, which sees
every local, accepted. -/
def resolve (stx : Syntax) (permissive : Bool := false) :
    TermElabM (Eliminators × (Syntax → Bool)) := do
  let mut eliminators : Std.HashSet Nat := {}
  let mut data : Std.HashSet (Nat × Nat) := {}
  let mut known : Std.HashMap Name Bool := {}
  -- The terms that may be values: each application, and what an application or a constructor
  -- is given, past parentheses and argument names.
  let mut candidates : Array Syntax := #[]
  for node in stx.topDown do
    if node.isOfKind ``Lean.Parser.Term.app then
      candidates := candidates.push node ++ node[1].getArgs.flatMap stripped
    else if node.isOfKind ``Lean.Parser.Term.anonymousCtor then
      candidates := candidates ++ node[1].getSepArgs.flatMap stripped
  let mut visited : Std.HashSet (Nat × Nat) := {}
  for app in candidates do
    -- A `by` block, a quoted fact `‹…›`, a `fun` and a constructor are checked as what they are,
    -- never as values.
    if app.isIdent || app.isAtom || app.isMissing || byKinds.contains app.getKind ||
        isQuotedFact app ||
        app.isOfKind ``Lean.Parser.Term.fun || app.isOfKind ``Lean.Parser.Term.anonymousCtor then
      continue
    let (some start, some stop) := (app.getPos?, app.getTailPos?) | continue
    if visited.contains (start.byteIdx, stop.byteIdx) then continue
    visited := visited.insert (start.byteIdx, stop.byteIdx)
    let flat := flattenApp app
    if flat.isOfKind ``Lean.Parser.Term.app && flat[1].getArgs.any isBranch then
      let head := headCore flat[0]
      if let some pos := head.getPos? then
        let eliminator ← try
            match ← resolveHead? head with
            | some c => do
              let byConst ← match known[c]? with
                | some cached => pure cached
                | none => isEliminatorConst c
              known := known.insert c byConst
              pure (byConst || (← isOverApplied c head flat))
            | none => do
              -- A local, as a fact stated as `∀ P, (p → P) → (q → P) → P`: judged by its type.
              match ← headType? head with
              | some type => isEliminatorType type
              | none => pure false
          catch error => Unanswered.rethrow error; pure false
        if eliminator then eliminators := eliminators.insert pos.byteIdx
    match ← try givesData? app catch _ => pure none with
    | some true =>
      data := data.insert (start.byteIdx, stop.byteIdx)
      -- What an ascription or `show` gives data has the same type: a structure instance, whose
      -- type only the ascription gives. Its own parts are still read (`isValue`).
      let inner? := if app.isOfKind ``Lean.Parser.Term.typeAscription then some app[1]
        else if app.isOfKind ``Lean.Parser.Term.show then some (shown app) else none
      if let some inner := inner? then
        if let (some a, some b) := (inner.getPos?, inner.getTailPos?) then
          data := data.insert (a.byteIdx, b.byteIdx)
    | none => if permissive then data := data.insert (start.byteIdx, stop.byteIdx)
    | some false => pure ()
  let span (part : Syntax) : Option (Nat × Nat) := do
    return ((← part.getPos?).byteIdx, (← part.getTailPos?).byteIdx)
  return (fun head => isEliminatorName head || head.getPos?.any (eliminators.contains ·.byteIdx),
    fun app => (span app).any data.contains)

end Justification

/-- Check the new constructor bound against the actual elaboration's types. A field such as
`.some n` may need the obligation's expected type, including inside `by exact` or an intermediate
claim. Record that elaboration once, preserving its information trees for the reader's check;
no speculative proof or tactic is run. The check is outside `elaborate`'s error-recovery handler. -/
partial def withCheckedConstructorArguments (justification : Syntax) (elaborate : TacticM Expr) :
    TacticM Expr := do
  unless ← checkIsOn arta.justification.structural do return ← elaborate
  unless Justification.hasConstructor justification do
    return ← elaborate
  withEnableInfoTree true do
    let firstTree := (← getInfoState).trees.size
    let proof ← elaborate
    let infos ← getInfoState
    let mut canonicalData : Std.HashSet (Nat × Nat) := {}
    let mut canonicalProp : Std.HashSet (Nat × Nat) := {}
    let mut synthData : Std.HashSet (Nat × Nat) := {}
    for i in [firstTree:infos.trees.size] do
      for (ctx?, ti) in termInfos none (infos.trees[i]!.substitute infos.assignment) do
        let inferFlags : MetaM (Option (Bool × Bool)) := do
          let mctx ← match ctx? with
            | some ci => pure ci.mctx
            | none => getMCtx
          Meta.withMCtx mctx <| Meta.withLCtx ti.lctx {} do
            try
              let ty ← instantiateMVars (← Meta.inferType ti.expr)
              return some (← Meta.isProp ty, ← Justification.isDataType ty)
            catch _ => return none
        match ti.stx.getPos? (canonicalOnly := true), ti.stx.getTailPos? (canonicalOnly := true) with
        | some start, some stop =>
          let span := (start.byteIdx, stop.byteIdx)
          if let some (isPropTy, isDataTy) ← inferFlags then
            if isPropTy then canonicalProp := canonicalProp.insert span
            else if isDataTy then canonicalData := canonicalData.insert span
        | _, _ =>
          let (some start, some stop) := (ti.stx.getPos?, ti.stx.getTailPos?) | continue
          if let some (_, isDataTy) ← inferFlags then
            if isDataTy then synthData := synthData.insert (start.byteIdx, stop.byteIdx)
    let isData (stx : Syntax) : Bool :=
      match stx.getPos?, stx.getTailPos? with
      | some start, some stop =>
        let span := (start.byteIdx, stop.byteIdx)
        !canonicalProp.contains span && (canonicalData.contains span || synthData.contains span)
      | _, _ => false
    if let some constructor := Justification.nestedConstructorCitation? isData justification then
      throwErrorAt constructor Justification.nestedConstructorMessage
    return proof
where
  termInfos (ctx? : Option ContextInfo) : InfoTree → Array (Option ContextInfo × TermInfo)
    | .context partialCtx tree => termInfos (partialCtx.mergeIntoOuter? ctx?) tree
    | .node info children =>
      let here := match info with
        | .ofTermInfo ti => #[(ctx?, ti)]
        | _ => #[]
      here ++ children.toArray.flatMap (termInfos ctx?)
    | .hole _ => #[]

/-- All outermost justifications are checked, including those of sentences in nested blocks,
eliminators known by name alone. -/
def structuralJustifications (env : Environment) (stx : Syntax) : Array (Syntax × String) :=
  (outermostJustifications stx).filterMap fun justification =>
    match Justification.shapeIn env justification with
    | .ok _ => none
    | .error problem => some problem

/-- `structuralJustifications`, its eliminators and data values resolved in the environment and
the local context (`Justification.resolve`, permissive for the validator): what the elaborator
and the validator check. -/
def structuralJustificationsM (stx : Syntax) (permissive : Bool := false) (own : Bool := false)
    (constructors : Bool := true) :
    TermElabM (Array (Syntax × String)) := do
  let env ← getEnv
  let justifications := if own then ownJustifications stx else outermostJustifications stx
  justifications.filterMapM fun justification => do
    let (eliminator, data) ← Justification.resolve justification permissive
    return match Justification.shapeIn env justification eliminator data constructors with
      | .ok _ => none
      | .error problem => some problem

/-- Why a sentence inside a justification is refused, and what to write instead. -/
def sentenceInJustificationMessage : String :=
  "this sentence is inside a justification, which is Lean: a reader may hide it, \
  `arta erase` drops it, and the certificate does not read it, so the text would not \
  contain this sentence. Write the case split or induction it belongs to as a sentence of the \
  text, as `We consider the cases p and ¬ p` or `We use induction on n`, and keep each \
  justification to Lean proving its own sentence's obligation"

/-- Before each sentence: one whose justification holds a sentence of ArtaReader is refused at that
sentence, its error final (`no_fallback`). Otherwise the sentence's own elaborators run. -/
@[no_fallback] def refuseSentenceInJustification : Tactic := fun stx => do
  if let some inner := (sentencesInJustifications (← getEnv) stx)[0]? then
    throwErrorAt inner sentenceInJustificationMessage
  if ← checkIsOn arta.justification.structural then
    -- The sentence's own justifications, in its local context, so that `h.elim` resolves
    -- through `h`'s type and `v k` is a value; each sentence of its blocks is read in its own.
    -- Constructor fields needing an expected type are checked at discharge, from the actual
    -- elaboration's information trees; this goal may differ from an intermediate claim.
    let found ← (do
        let goal ← getMainGoal
        goal.withContext (structuralJustificationsM stx (own := true) (constructors := false))) <|>
      (structuralJustificationsM stx (own := true) (constructors := false) : TacticM _)
    if let some (inner, message) := found[0]? then
      throwErrorAt inner m!"{message}"
  throwUnsupportedSyntax

end Arta
