import ArtaCore.Input.HeadingLayouts
import ArtaReader.NounBinders

/-! Match original words and holes against the phrase and noun declarations of a
fixed interface. The matcher can run in the declaring chapter's own frontend. -/
namespace ArtaCore.Input
open Lean Meta Elab Term

/-- The same positive noun derivation as Structures.nounReadings, using only
the frozen declarations, including inactive imported scoped entries. The
ordinary source parser remains responsible for scope and ambiguity. -/
private def nounReadings (phrases : Array Arta.Phrases.Phrase)
    (nouns : Array Arta.Definitions.Noun) : Array Arta.Structures.NounReading := Id.run do
  let mut readings : Array Arta.Structures.NounReading := #[]
  for phrase in phrases do
    if !phrase.negated && phrase.firstWord == "is" then
      if let some (.word article) := (phrase.parts[1]? : Option Arta.Pattern.PhrasePart) then
        if article == "a" || article == "an" then
          readings := readings.push ⟨phrase.constant, phrase.parts.extract 1 phrase.parts.size, false⟩
  for noun in nouns do
    readings := readings.push ⟨noun.constant, #[.word noun.article] ++ noun.parts, false⟩
    readings := readings.push ⟨noun.constant, noun.pluralParts, true⟩
  return readings.foldl (init := #[]) fun found reading =>
    if found.contains reading then found else found.push reading

private def beReadings (readings : Array Arta.Structures.NounReading)
    (phrases : Array Arta.Phrases.Phrase) : Array Arta.Structures.NounReading :=
  readings ++ phrases.filterMap fun phrase =>
    if !phrase.negated && phrase.firstWord == "is" && phrase.parts.size > 1 then
      some ⟨phrase.constant, phrase.parts.extract 1 phrase.parts.size, false⟩
    else none

private def binderReadings (readings : Array Arta.Structures.NounReading) : Array Arta.NounBinders.Reading :=
  readings.filterMap fun reading =>
    if reading.plural then do
      let noun ← Arta.Definitions.nounIndex? reading.parts
      return { constant := reading.constant, parts := reading.parts, noun, plural := true }
    else do
      let .word article := (← reading.parts[0]?) | none
      let parts := reading.parts.extract 1 reading.parts.size
      let noun ← Arta.Definitions.nounIndex? parts
      return { constant := reading.constant, parts, noun, plural := false, article }

/-- Trusted phrase declarations and the noun spellings derived from them. The
checker supplies this fixed grammar independently of the book being checked. -/
structure ReadingDeclarations where
  private mk ::
  phrases : Array Arta.Phrases.Phrase
  nouns : Array Arta.Definitions.Noun
  nounForms : Array Arta.Structures.NounReading
  afterBe : Array Arta.Structures.NounReading
  binders : Array Arta.NounBinders.Reading

def ReadingDeclarations.ofImported (phrases : Array Arta.Phrases.Phrase)
    (nouns : Array Arta.Definitions.Noun) : ReadingDeclarations :=
  let readings := nounReadings phrases nouns
  ⟨phrases, nouns, readings, beReadings readings phrases, binderReadings readings⟩

/-- The layouts contain the concrete words and holes accepted by the fixed
release grammar. No registry or executable parser crosses to the chapter. -/
def ReadingDeclarations.layouts (d : ReadingDeclarations) : HeadingLayouts := {
  phrases := d.phrases.flatMap fun p => p.readings.map fun r => ⟨r.constant, r.negated, r.subject, r.parts⟩
  afterBe := d.afterBe.map fun r => ⟨r.constant, r.plural, r.parts⟩
  binders := d.binders.map fun r => ⟨⟨r.constant, r.plural, r.parts⟩, r.article, r.before, r.after⟩ }

def ReadingDeclarations.checkNoun (d : ReadingDeclarations) := d.layouts.checkNoun

def ReadingDeclarations.check (d : ReadingDeclarations) := d.layouts.check

section
open scoped HeadingWire

local instance : ToJson Arta.Phrases.Phrase where
  toJson p := toJson (p.constant, p.negated, p.subject, p.parts)

local instance : FromJson Arta.Phrases.Phrase where
  fromJson? j := do
    let (constant, negated, subject, parts) ← fromJson? j
    return {constant, negated, subject, parts}

local instance : ToJson Arta.Definitions.Noun where
  toJson n := toJson (n.constant, n.subject, n.article, n.parts, n.noun, n.plural)

local instance : FromJson Arta.Definitions.Noun where
  fromJson? j := do
    let (constant, subject, article, parts, noun, plural) ← fromJson? j
    return {constant, subject, article, parts, noun, plural}

/-- Supply only the release grammar's declarations. The chapter derives its
accepted noun readings by the same constructor that the caller uses. -/
def ReadingDeclarations.toJson (grammar : ReadingDeclarations) : Json :=
  Lean.toJson (grammar.phrases, grammar.nouns)

def ReadingDeclarations.fromJson? (json : Json) : Except String ReadingDeclarations := do
  let (phrases, nouns) ← Lean.fromJson? json
  return .ofImported phrases nouns

end

end ArtaCore.Input
