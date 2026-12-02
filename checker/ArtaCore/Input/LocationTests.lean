import ArtaCore.Input.Locations

open ArtaCore.Input
#eval show IO Unit from do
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
