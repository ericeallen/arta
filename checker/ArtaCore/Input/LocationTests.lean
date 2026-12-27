import ArtaCore.Input.Locations

open ArtaCore.Input

/-- A sentence begins with a capital letter, and a later link of a chain with its relation. The other
lines of a listing begin with neither, but for a few names in its justifications. -/
private def beginsSentence (line : String) : Bool :=
  line.trimAsciiStart.front?.any fun first => first.isUpper || first == '=' || first == '≥'

/-- The origins on which no sentence of the listing's proof begins. -/
private def misplaced (name : String) (origins : Array Nat) : IO (List Nat) := do
  let listing ← IO.FS.lines s!"manuscripts/{name}/original.lean"
  let some start := listing.findIdx? (·.startsWith "Proof")
    | throw <| IO.userError s!"{name}: its listing has no proof"
  return origins.toList.eraseDups.filter fun line =>
    line ≤ start || !(listing[line - 1]?.any beginsSentence)

#eval show IO Unit from do
  let mut tables := #[
      ("norm_basic", normBasicOrigins), ("orthogonality_zero", orthogonalityZeroOrigins),
      ("parallelogram", parallelogramOrigins), ("orthonormal_linIndep", orthonormalLinIndepOrigins),
      ("orthonormal_length_dim", orthonormalLengthDimOrigins)]
  for (name, nodes, entries) in #[
      ("zero_smul", 9, 4), ("scalar_neg_smul", 4, 4),
      ("linear_map_zero", 5, 5), ("ordered_degrees_independent", 61, 57),
      ("pythagoras", 8, 4), ("bessel_6_26", 16, 12)] do
    let locations ← match sourceLocations name with
      | .ok locations => pure locations
      | .error error => throw <| IO.userError error
    unless locations.size == nodes do throw <| IO.userError s!"{name}: wrong node count"
    unless (locations.map (·.1)).toList.eraseDups.length == nodes do
      throw <| IO.userError s!"{name}: duplicate node path"
    unless (locations.map (·.2)).toList.eraseDups.length == entries do
      throw <| IO.userError s!"{name}: wrong source-entry count"
    IO.println s!"source map {name}: {nodes} nodes, {entries} source entries"
    tables := tables.push (name, locations.map (·.2))
  let mut wrong := #[]
  for (name, origins) in tables do
    let lines ← misplaced name origins
    unless lines.isEmpty do wrong := wrong.push (name, lines)
  unless wrong.isEmpty do
    throw <| IO.userError s!"origins on which no sentence of the listing begins: {wrong}"
