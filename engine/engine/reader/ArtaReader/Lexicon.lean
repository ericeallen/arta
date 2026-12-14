module
public import ArtaReader.Unicode
public import ArtaReader.Scoped

/-!
# Canonical Identifier Lexicon and Subscripts

Defines the closed identifier spelling rules for Arta formulas and books. Every identifier has a
single canonical Unicode spelling so visually identical names (homoglyphs, alternate combining
sequences, or ASCII approximations) cannot silently refer to distinct declarations.

**Design choices:**
- **Canonical Unicode enforcement with repair hints.** `letterSpelling` normalizes confusable
  Greek/Cyrillic letters, Letterlike vs Mathematical Alphanumeric duplicates, combining accents
  (to NFC), prime characters (up to three), and trailing digits (to Unicode subscripts), rejecting
  any non-canonical spelling with the canonical form. `shortcut` catches ASCII names such as
  `alpha`, `RR`, or `x_bar` and suggests the Unicode spelling.
- **Role-specific validation (`Role`).** Single-letter decorated names work for binders, public
  names, and proof labels (`h` + decorated letter), while multi-letter words work for public names
  and phrase words (excluding reserved prose keywords).
- **Subscripts and compact products.** `splitSubscript`, `parseSubscript`, and `compoundParts`
  recognize list indexing (`x₁`, `vᵢ`) and juxtaposed scalar-vector products (`a₁v₁`) inside
  sums and ellipses.

**Map:**
- `Lexicon.Role`, `Lexicon.reservedWords`, `Lexicon.wordChar`, `Lexicon.check`, `Lexicon.owner`,
  `Lexicon.compound`: canonical identifier validation.
- `Subscript`, `parseSubscript`, `splitSubscript`, `compoundParts`, `compactProduct?`: subscript
  and compact-product splitting.
- `Lexicon.fixedSpellings`, `Lexicon.runParts`, `Lexicon.runWords`: reserved host spellings and
  multi-word phrase tokenization.
-/

public section
namespace ArtaReader.Lexicon
open Lean

/-- Grammatical role governing which identifier shapes `Lexicon.check` admits. -/
inductive Role where | binder | publicName | phraseWord | proofLabel
  deriving DecidableEq

def reservedWords : List String :=
  ("theorem lemma proposition corollary example exercise conjecture definition proof throughout remark case " ++
   "then also furthermore moreover but yet however indeed course conversely now finally first similarly likewise " ++
   "hence thus so therefore consequently clearly recall know note particular since because see deduce conclude " ++
   "let suppose assume define choose take consider use induction strong size cases unfolding substituting adding " ++
   "subtracting applying multiplying dividing replacing taking both sides gives yields produces shows shown proving " ++
   "showing completing completes follows suffices show need remains prove check verify contradiction contradicts " ++
   "desired result holds hold following equivalent simultaneously without loss generality think derived computed " ++
   "remaining is are be to of the such that for every all each some there exists exist unique and or not if iff " ++
   "else with by using call it this which where from in on at as under we have claim fun").splitOn " "

def reserved (s : String) := reservedWords.contains s.toLower

private def greekNames :=
  ("alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi omicron pi rho sigma tau " ++
   "upsilon phi chi psi omega").splitOn " "

private def accents := "̄̂̇̈⃗"
private def subscripts := "₀₁₂₃₄₅₆₇₈₉ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ"
private def subAscii := "0123456789aehijklmnoprstuvx"
private def primeCount (c : Char) : Nat :=
  if "′'’ʹ".contains c then 1 else if "″\"”ʺ".contains c then 2 else if c == '‴' then 3
  else if c == '⁗' then 4 else 0

private def confusables := "ΑΒΕΖΗΙΚΜΝΟΡΤΧοµϕϑϵϱϖςАВЕКМНОРСТХаеорсху".toList.zip
  "ABEZHIKMNOPTXoμφθερπσABEKMHOPCTXaeopcxy".toList

private def base (c : Char) := Unicode.plain.contains c || Unicode.faces.contains c

-- The lexer gathers the entire word, including rejected decorations, before deciding its role.
def wordChar (c : Char) : Bool :=
  base c || (confusables.lookup c).isSome || c.isDigit || c == '_' || primeCount c != 0 || subscripts.contains c ||
  (0x300 ≤ c.toNat && c.toNat ≤ 0x36f) || (0x370 ≤ c.toNat && c.toNat ≤ 0x52f) ||
  (0x1d400 ≤ c.toNat && c.toNat ≤ 0x1d7ff) || (0xc0 ≤ c.toNat && c.toNat ≤ 0x2ff) ||
  (0x2100 ≤ c.toNat && c.toNat ≤ 0x214f) || accents.contains c || (Unicode.compositions.lookup c).isSome

private def nfcAccents (spelling : String) : String :=
  let (stem, marks) := (spelling.toList.take 1, spelling.toList.drop 1)
  -- All five admitted accents have combining class 230. After the first
  -- uncomposable accent, all subsequent compositions at this starter are blocked.
  let comp := Unicode.compositions.filter (fun (_, d) => spelling.startsWith d)
  match comp.mergeSort (fun x y => x.2.length >= y.2.length) with
  | (c, d) :: _ => String.singleton c ++ String.ofList (marks.drop (d.length - 1))
  | [] => String.ofList (stem ++ marks)

private def substituteChar (src dst : String) (c : Char) : Option Char :=
  (src.toList.zip dst.toList).lookup c

private def subscriptText (s : String) : Option String :=
  String.ofList <$> s.toList.mapM (substituteChar subAscii subscripts)

private def doubled (s : String) : Option Char := do
  let [a, b] := s.toList | none
  guard (a == b)
  substituteChar "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ" Unicode.doubleStruck a

private def shortcut (s : String) : Option String := do
  let [p, d] := s.splitOn "_" | do
    if let some c := doubled s then return String.singleton c
    let i := greekNames.idxOf s.toLower
    return String.singleton (← "αβγδεζηθικλμνξoπρστυφχψω".toList[i]?)
  let stem ← (doubled p).map String.singleton <|> (if p.length == 1 then some p else none)
  if let some mark := [("bar","̄"),("hat","̂"),("vec","⃗"),("dot","̇"),("prime","′")].lookup d then
    return nfcAccents (stem ++ mark)
  return stem ++ (← subscriptText d)

private def letterSpelling (s : String) : Read (Option String) := do
  let c :: rest := s.toList | return none
  let root := Unicode.compositions.lookup c <|> Unicode.alternativeFaces.lookup c <|>
    (confusables.lookup c).map String.singleton <|> (if base c then some (String.singleton c) else none)
  let some root := root | return none
  unless rest.all (fun ch => accents.contains ch || primeCount ch != 0 || subscripts.contains ch || ch.isDigit) do
    return none
  let count := (rest.map primeCount).sum
  if count > 3 then throw s!"{s}: at most three primes are available; choose a different name"
  let primed := ["", "′", "″", "‴"][count]?.getD ""
  let indices := rest.filterMap fun ch =>
    if subscripts.contains ch then some ch else substituteChar "0123456789" "₀₁₂₃₄₅₆₇₈₉" ch
  let canonical := nfcAccents (root ++ String.ofList (rest.filter fun ch => accents.contains ch)) ++ primed ++ String.ofList indices
  if canonical != s then
    let alternative := if !rest.isEmpty && rest.all Char.isDigit then s!" or {c} {String.ofList rest} for application" else ""
    throw s!"{s}: write {canonical}{alternative}"
  return some canonical

private def legalPart (s : String) : Bool :=
  s.length >= 2 && s.toList.all Char.isAlpha && s.toList.any Char.isLower &&
    !greekNames.contains s.toLower && (doubled s).isNone

private def legalPublic (s : String) : Bool :=
  let parts := s.splitOn "_"
  parts.all legalPart && !(parts.dropLast.any fun p => ["script","fraktur","sansserif","monospace"].contains p) &&
    !(parts.tail.any fun p => ["bar","hat","dot","vec","star","splat","prime","super","sub"].contains p)

/-- Spelling validation precedes both declaration and lookup. A correction is diagnostic data. -/
def check (role : Role) (s : String) : Read Ident := do
  if role == .phraseWord && (reserved s || s == "a") then return ArtaEngine.Core.Ident.checked s
  if reserved s then throw s!"reserved word '{s}'"
  if (← letterSpelling s).isSome then
    if role == .phraseWord then throw s!"'{s}' is not a phrase word"
    return ArtaEngine.Core.Ident.checked s
  if role == .proofLabel && s.startsWith "h" then
    let suffix := (s.drop 1).toString
    if !suffix.startsWith "h" && (← letterSpelling suffix).isSome then return ArtaEngine.Core.Ident.checked s
  if let some suggested := shortcut s then throw s!"{s}: write {suggested}"
  if role != .binder && legalPublic s && (role != .phraseWord || !s.contains '_') then return ArtaEngine.Core.Ident.checked s
  throw s!"illegal {if role == .binder then "binder" else "name"} spelling '{s}'"

/-- Validates every component of a qualified declaration owner name (rejecting anonymous,
numeric, or `Arta`-prefixed names). -/
def owner (n : Name) : Read Unit := do
  if n.isAnonymous || (`Arta).isPrefixOf n then throw s!"reserved declaration owner {n}"
  for component in n.components do
    let .str _ s := component | throw "numeric component in a declaration owner"
    discard <| check .publicName s

/-- Validates the hyphen-separated words of a compound phrase (forbidding reserved words inside). -/
def compound (words : List String) : Read Unit := do
  for s in words do
    if reserved s then throw s!"reserved component '{s}' in a hyphenated phrase"
    discard <| check .phraseWord s

end ArtaReader.Lexicon

namespace ArtaReader

def subscriptLetters := "ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ".toList.zip "aehijklmnoprstuvx".toList

private def subscriptDigit (c : Char) : Bool := '₀' ≤ c && c ≤ '₉'

def isListSubscript (c : Char) : Bool := subscriptDigit c || subscriptLetters.any (·.1 == c)

inductive Subscript where
  | numeral (value : Nat)
  | letter (latin : Char)

/-- An index is a decimal number or exactly one of the supported letters. -/
def parseSubscript (chars : List Char) : Option Subscript := do
  if !chars.isEmpty && chars.all subscriptDigit then
    return .numeral (chars.foldl (fun n c => 10*n + (c.toNat - '₀'.toNat)) 0)
  let [c] := chars | none
  let (_, latin) ← subscriptLetters.find? (·.1 == c)
  return .letter latin

def isInvalidSubscript (c : Char) : Bool :=
  '₀' ≤ c && c ≤ 'ₜ' && !isListSubscript c

/-- Split before the first subscript character, keeping the entire suffix for diagnostics. -/
def splitSubscript (s : String) : String × String :=
  let (base, tail) := s.toList.span (!isListSubscript ·)
  (String.ofList base, String.ofList tail)

/-- Splits a juxtaposed two-subscript word (such as `a₁v₁`) into its two subscripted factors, or
returns `none` if it does not have two stems each followed by a valid subscript. -/
def compoundParts (s : String) : Option (String × String) := do
  let (stem, suffix) := splitSubscript s
  let (first, rest) := suffix.toList.span isListSubscript
  let rhs := String.ofList rest
  let (second, last) := splitSubscript rhs
  guard (!stem.isEmpty && !second.isEmpty && (parseSubscript first).isSome && (parseSubscript last.toList).isSome)
  return (stem ++ String.ofList first, rhs)

/-- The one test for a compact product, which the formula screen, the parser and the binder check share.
A word is a product when it has no dot (a dotted word is a host path), `compoundParts` splits it, and the
lexicon admits each part as a public name: `none` when it is not split, the lexicon's reason when a part is
refused. No public name is a product: `compoundParts` needs a second stem between two indices, which the
canonical spelling of a decorated letter never has. -/
def compactProduct? (word : String) : Read (Option (String × String)) := do
  if word.contains '.' then return none
  let some (a, b) := compoundParts word | return none
  discard <| Lexicon.check .publicName a
  discard <| Lexicon.check .publicName b
  return some (a, b)

/-- The public spellings reserved for particular host declarations. -/
def Lexicon.fixedSpellings : List (String × Lean.Name) :=
  [("ℕ", `Nat), ("ℤ", `Int), ("ℝ", `Real), ("ℂ", `Complex), ("star", `Star.star)]

/-- A declared run's spelling cut at its spaces and at a compound's hyphens. -/
def Lexicon.runParts (s : String) : List String :=
  s.splitToList fun c => c == ' ' || c == '-'

/-- The words of a declared run: its parts, less the empty ones. Admission's L, its R3 and the lexer's
runs all read a run through this one function, so the words that L proves have one segmentation are the
words the lexer joins. A spelling with an empty part is no run (`Tokens.literalKind`). -/
def Lexicon.runWords (s : String) : List String :=
  (Lexicon.runParts s).filter (!·.isEmpty)

end ArtaReader
