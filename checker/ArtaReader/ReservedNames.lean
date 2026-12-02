import ArtaReader.Completion

/-!
# The names a text may not choose

`this`, `ih`, and `ih` followed by the name of a variable in scope are the names ArtaReader gives
the implicit facts inside justifications (`ArtaReader/Hygiene.lean`), so the text may not choose
them, wherever it chooses a name. A naming clause, `, and call this h`, and a label, `(h) S`, are
checked where they name the fact (`namedHypothesis`, `nameFact`), and a statement's variables
where it is read (`Preamble.sentenceItems`). The names a sentence binds, its variables, a case's
fields and labels, and what `Define` defines, are checked here, before each sentence
(`refuseReservedNames`), from its parse tree: each identifier in a slot that chooses a name.
-/

namespace Arta

open Lean Elab Tactic Command

/-- The syntax kinds whose own identifiers are names the text chooses: a binder's name, `Let`'s
variables, what `Define` defines, a witness's name, a range's variables, and a label. -/
def choosingKinds : List SyntaxNodeKind :=
  [`Arta.Preamble.bindingName, ``defineTermSentence,
    ``defineByMove, ``defineBySentence, ``typedWitness, ``eachDefine, ``defineApplied, ``eachChoose,
    ``eachArgument, ``witness, ``ranging, ``caseLabel, ``casePremise, ``partSentence]

/-- The identifiers among the arguments of `stx`, through the null nodes that hold a list's
items, but not inside any other node. -/
partial def ownIdents (stx : Syntax) : Array Syntax :=
  stx.getArgs.flatMap fun x =>
    if x.isIdent then #[x] else if x.isOfKind nullKind then ownIdents x else #[]

/-- Every identifier in `stx`. -/
def identsIn (stx : Syntax) : Array Syntax := Id.run do
  let mut found := #[]
  for x in stx.topDown do
    if x.isIdent then found := found.push x
  return found

/-- The constructors a case's pattern `p` names, which the pattern does not choose: the head of
an application, `.c` and `@c`, and the pattern itself where it is one identifier, as `Case zero`.
`Case note aliasTerm H p rest` chooses `aliasTerm`, `H`, `p` and `rest`, not `note`. -/
partial def patternConstructors (p : Syntax) (root := true) : Array Syntax :=
  if p.isIdent then (if root then #[p] else #[])
  else if p.isOfKind ``Lean.Parser.Term.dotIdent || p.isOfKind ``Lean.Parser.Term.explicit then
    identsIn p
  else if p.isOfKind ``Lean.Parser.Term.app then
    let head := if p[0].isIdent then #[p[0]] else patternConstructors p[0] (root := false)
    head ++ p[1].getArgs.flatMap (patternConstructors · (root := false))
  else p.getArgs.flatMap (patternConstructors · (root := false))

/-- The names the sentence `stx` chooses (`choosingKinds`), and a case's pattern's identifiers,
outside its justifications and the sentences of its blocks, which are checked as sentences of
their own; each with whether the text chooses it as a name, which a pattern's constructors
(`patternConstructors`) are not. -/
private partial def chosenNamesWith (isSentence : Syntax → Bool)
    (stx : Syntax) (root : Bool) : Array (Syntax × Bool) :=
  if stx.isOfKind `Arta.justification then #[]
  else if !root && isSentence stx then #[]
  else
    let own := if choosingKinds.contains stx.getKind then ownIdents stx
      else if stx.isOfKind ``sizeInductionSentence then (sizeName? stx).toArray
      else if stx.isOfKind ``strongInductionSentence then
        let subject := stx[5]
        if subject.isOfKind `«term_=_» && subject[0].isIdent then #[subject[0]] else #[]
      -- `a basis v of V`: only its names are chosen, among the words of its noun phrase.
      else if stx.isOfKind Binders.nounFirstKind then stx[4].getSepArgs
      else #[]
    let pattern := if stx.isOfKind ``caseSentence then
        let constructors := patternConstructors (casePattern stx)
        (identsIn (casePattern stx)).map fun x =>
          (x, !constructors.any fun c => c.getPos? == x.getPos? && c.getId == x.getId)
      else #[]
    own.map (·, true) ++ pattern ++ stx.getArgs.flatMap (chosenNamesWith isSentence · false)

/-- The names chosen in one syntax tree, with the sentence registry read once
for the entire walk. The environment and its grammar stay fixed during it. -/
def chosenNames (env : Environment) (stx : Syntax) (root := true) : Array (Syntax × Bool) :=
  let kinds := NameSet.ofList (sentenceFormKinds env)
  chosenNamesWith (isSentenceSyntaxWithKinds kinds) stx root

/-- Before each sentence: a name it chooses that is reserved (`Hygiene.reservedMessage?`) is
refused there, its error final (`no_fallback`). Otherwise the sentence's own elaborators run. A
case's constructor is checked only against ArtaReader's own names, `this` and `ih…`. -/
@[no_fallback] def refuseReservedNames : Tactic := fun stx => do
  unless ← Hygiene.enabled do throwUnsupportedSyntax
  if (← getUnsolvedGoals).isEmpty then throwUnsupportedSyntax
  withMainContext do
    for (x, chosen) in chosenNames (← getEnv) stx do
      Hygiene.checkChosenName x x.getId (asWord := chosen)
  throwUnsupportedSyntax

-- Check, before each sentence of every form declared so far, the names it chooses
-- (`refuseReservedNames`). Not a sentence, so not documented as one in the vocabulary.
run_cmd do
  for kind in (sentenceFormKinds (← getEnv)).filter (!productionKinds.contains ·) do
    elabCommand (← `(attribute [tactic $(mkIdent kind)] Arta.refuseReservedNames))

end Arta
