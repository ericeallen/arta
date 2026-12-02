import ArtaReader.Pattern

/-!
# The table of phrases

The phrases declared (`Arta.Phrases.declare`), kept as Lean keeps scoped declarations: global,
scoped to a namespace, or local. The reader of phrases (`ArtaReader/Phrases.lean`) consults it; it is
a module of its own because Lean cannot run a parser in the module that declares the extensions
the parser reads.
-/

namespace Arta.Phrases

open Lean

/-- A declared phrase. -/
structure Phrase where
  /-- The constant the phrase means. -/
  constant : Name
  /-- Whether the phrase means the negation of the constant applied to its holes. -/
  negated : Bool := false
  /-- The subject hole's name, for messages. -/
  subject : Name
  /-- The words and holes after the subject, in order. -/
  parts : Array Pattern.PhrasePart
  deriving Inhabited, BEq, Repr

/-- The phrase's first word, which a reader of it meets right after the subject. -/
def Phrase.firstWord (phrase : Phrase) : String :=
  match (phrase.parts[0]? : Option Pattern.PhrasePart) with
  | some (.word w) => w
  | _ => ""

/-- The phrase as the text writes it, with its hole names. -/
def Phrase.text (phrase : Phrase) : String :=
  " ".intercalate <| phrase.subject.toString :: phrase.parts.toList.map fun
    | .word w => w
    | .hole name => name.toString

/-- The phrases in force, each under its first word. -/
abbrev PhraseTable := Std.HashMap String (Array Phrase)

/-- `table` with `phrase` added. -/
def PhraseTable.insert (table : PhraseTable) (phrase : Phrase) : PhraseTable :=
  Std.HashMap.insert table phrase.firstWord ((table.getD phrase.firstWord #[]).push phrase)

/-- The declared phrases, global, scoped to a namespace, or local, as Lean's scoped extensions
keep them. -/
initialize phraseExtension : ScopedEnvExtension Phrase Phrase PhraseTable ←
  registerScopedEnvExtension {
    mkInitial := pure {}
    ofOLeanEntry := fun _ phrase => pure phrase
    toOLeanEntry := id
    addEntry := PhraseTable.insert }

/-- Every phrase's first word, whatever its scope, so that the reader gives up at once where no
phrase can begin. -/
initialize firstWordExtension : SimplePersistentEnvExtension String (Std.HashSet String) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Std.HashSet.insert
    addImportedFn := fun entries => entries.foldl (·.insertMany ·) {} }

/-- What tells two phrases apart: the constant, polarity, and the words and holes. -/
def Phrase.key (phrase : Phrase) : Name × Bool × Array Pattern.PhrasePart :=
  (phrase.constant, phrase.negated, phrase.parts)

/-- The phrases in force with the first word `word`, in `env` read in a context with the open
declarations `openDecls`: those Lean's scoped extension has active, those of each namespace open
(which `open N in` opens for the parser alone), less those an `open N hiding c` hides. -/
def inForce (env : Environment) (openDecls : List OpenDecl) (word : String) : Array Phrase :=
  Id.run do
  let stack := phraseExtension.ext.getState env
  let scopedTo (ns : Name) : Array Phrase :=
    ((stack.scopedEntries.map.find? ns).map (·.toArray)).getD #[] |>.filter (·.firstWord == word)
  let mut found := (phraseExtension.getState env).getD word #[]
  let mut hidden : Std.HashSet (Name × Bool × Array Pattern.PhrasePart) := {}
  let mut seen : Std.HashSet (Name × Bool × Array Pattern.PhrasePart) := found.foldl (·.insert ·.key) {}
  for decl in openDecls do
    let .simple ns hiddenNames := decl | continue
    for phrase in scopedTo ns do
      if hiddenNames.any (fun name => ns ++ name == phrase.constant ||
          (getAliases env (ns ++ name) false).contains phrase.constant) then
        hidden := hidden.insert phrase.key
      else if !seen.contains phrase.key then
        found := found.push phrase
        seen := seen.insert phrase.key
  return if hidden.isEmpty then found else found.filter (!hidden.contains ·.key)

/-- The base of a declared noncopular third-person singular verb, by ArtaReader's spelling rule.
An author needing another negative spelling writes an explicit `¬ (…)`. -/
def baseVerb (verb : String) : String :=
  if verb == "has" then "have"
  else if verb == "does" then "do"
  else if ["sses", "shes", "ches", "xes", "zes", "oes"].any (fun suffix => verb.endsWith suffix) then
    (verb.dropEnd 2).toString
  else if verb.endsWith "ies" && verb.length >= 5 then
    (verb.dropEnd 3).toString ++ "y"
  else (verb.dropEnd 1).toString

/-- The negative verb words, preserving copulas and deriving singular/base forms. -/
def negativeVerbWords (verb : String) : Array String :=
  if verb == "is" || verb == "are" then #[verb, "not"]
  else if verb.endsWith "s" then #["does", "not", baseVerb verb]
  else #["do", "not", verb]

/-- The declared reading and its automatic negative. A noncopular first word ending
in `s` declares a singular verb; any other first word declares a base/plural verb.
The declaration table retains only the original, so noun/complement binders stay positive.
A literal `not` remains a word, subject to the same longest-read rule. -/
def Phrase.readings (phrase : Phrase) : Array Phrase :=
  if phrase.negated then #[phrase] else
  let negative := (negativeVerbWords phrase.firstWord).map Pattern.PhrasePart.word
  #[phrase, { phrase with
    negated := true
    parts := negative ++ phrase.parts.extract 1 phrase.parts.size }]

/-- Register every possible first word, including generated auxiliaries. This is
only a fast parser index; visibility is always decided by `inForce`. -/
def addFirstWords (env : Environment) (phrase : Phrase) : Environment :=
  phrase.readings.foldl (fun env reading => firstWordExtension.addEntry env reading.firstWord) env

/-- The literal and generated readings beginning with `word`, under the same scope
and hiding as their declarations. Every positive phrase retains its automatic negative. -/
def readingsInForce (env : Environment) (openDecls : List OpenDecl) (word : String) : Array Phrase :=
  Id.run do
  let declared := (firstWordExtension.getState env).toArray.flatMap (inForce env openDecls)
  let mut found : Array Phrase := #[]
  let mut seen : Std.HashSet (Name × Bool × Array Pattern.PhrasePart) := {}
  for phrase in declared do
    for reading in phrase.readings do
      if reading.firstWord == word && !seen.contains reading.key then
        found := found.push reading
        seen := seen.insert reading.key
  return found

/-- The phrases `x is P` in force that `Let x be P` may say of its subject: every phrase whose
first word is `is` and which has words or holes after it, as `K is ℝ or ℂ`, `α is linearly
ordered` and `V is a vector space over F`. `be` takes the words and holes after `is`. -/
def complementPhrases (env : Environment) (openDecls : List OpenDecl) : Array Phrase :=
  (inForce env openDecls "is").filter fun phrase => !phrase.negated && phrase.parts.size > 1

end Arta.Phrases
