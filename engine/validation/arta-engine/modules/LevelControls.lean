import ArtaEngine.Modules.Levels

open Lean ArtaEngine.Modules

/-- A shared level with exactly the requested positive number of occurrences. -/
private def levelOfSize : Nat → Level
  | 0 | 1 => .zero
  | 2 => .succ .zero
  | n + 3 =>
    let child := levelOfSize ((n + 2) / 2)
    let pair := Level.imax child child
    if n % 2 == 0 then pair else .succ pair
decreasing_by omega

private def checks : Except String Unit := do
  let a : ScopedLevel 2 := .var 0
  let b : ScopedLevel 2 := .var 1
  let rigid : ScopedLevel 1 := .var 0
  let conclusion := (ScopedLevel.max a b, ScopedLevel.max .zero rigid)
  let prerequisite := (ScopedLevel.succ b, ScopedLevel.succ rigid)
  let some σ := matchProviderLevels #[conclusion, prerequisite] | throw "lost the unique substitution"
  unless a.instantiate σ == .zero && b.instantiate σ == rigid do throw "substitution changed rigid levels"
  if (matchProviderLevels #[conclusion, (a,rigid)]).isSome then throw "inconsistent repeated variable accepted"
  if (matchProviderLevels #[(a,rigid)]).isSome then throw "unconstrained variable was guessed"
  if (matchProviderLevels #[(ScopedLevel.imax a b, conclusion.2)]).isSome then throw "mixed level constructors"
  let one : ScopedLevel 1 := .var 0
  unless (matchProviderLevels #[(one,ScopedLevel.zero (params := 1))]) !=
      (matchProviderLevels #[(one,rigid)]) do throw "two uses shared one substitution"
  let (left, here) ← (ScopedLevel.read #[`v] (.param `v) 7).mapError AdmissionError.message
  unless here == rigid && left == 6 do throw "bad parameter lookup or remaining budget"
  let input := Level.imax (.succ (.param `v)) (.max .zero (.param `v))
  let (rest, result) ← (ScopedLevel.read #[`v] input left).mapError AdmissionError.message
  unless rest == 0 && result == .imax (.succ rigid) (.max .zero rigid) do throw "bad constructor or child order"
  for invalid in [Level.param `w, .mvar ⟨`m⟩] do
    unless ScopedLevel.read #[`v] invalid matches .error (.refused _) do throw "invalid universe escaped refusal"
  unless ScopedLevel.read #[] (levelOfSize 10000001) matches .error (.unavailable _) do
    throw "expected no verdict at 10,000,001 level occurrences"
  unless ScopedLevel.read #[] (levelOfSize 10000000) matches .ok (0, _) do
    throw "lost the last allowed level occurrence"

def main : IO Unit := do
  IO.ofExcept checks
  IO.println "Separate provider specializations, rigid and missing levels, and repeated constraints passed."
