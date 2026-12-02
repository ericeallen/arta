import ArtaCore.Input.Texts
import ArtaCore.Input.Bessel

/-! External source locations for direct-AST timing measurements.
Each checked Proof node maps to the first original line of its source entry.
Generated chain, congruence, choice, symmetry and contradiction nodes retain
that originating line. Case headers introduce arms; they are not extra entries.

The traversal follows Checker child indices, not expression-tree positions.
An AST change that changes node counts fails attachOrigins rather than truncating
or silently dropping a timing record. The driver also compares the checked path
set with this map. The report independently compares distinct source lines with
the 86-entry audit inventory.
-/
namespace ArtaCore.Input

abbrev SourceLocation := Array Nat × Nat

mutual
partial def proofPaths (proof : Proof) (path : Array Nat) : Array (Array Nat) :=
  #[path] ++ match proof with
  | .have _ _ _ _ justification rest =>
    blockPaths justification (path.push 0) ++ proofPaths rest (path.push 1)
  | .show _ _ justification => blockPaths justification (path.push 0)
  | .suffices _ _ justification rest =>
    blockPaths justification (path.push 0) ++ proofPaths rest (path.push 1)
  | .choose _ _ _ _ _ justification rest =>
    blockPaths justification (path.push 0) ++ proofPaths rest (path.push 1)
  | .let _ _ rest | .suppose _ _ rest | .take _ rest |
      .letDef _ _ rest => proofPaths rest (path.push 0)
  | .split parts =>
    (parts.zipIdx).foldl (fun paths entry =>
      paths ++ proofPaths entry.1.2 (path.push entry.2)) #[]
  | .cases _ _ _ side arms | .casesFor _ _ _ _ side arms =>
    (arms.zipIdx).foldl (fun paths entry =>
      paths ++ proofPaths entry.1.2.2 (path.push (entry.2 + 1)))
      (side.map (fun (_, justification) => blockPaths justification (path.push 0)) |>.getD #[])
private partial def blockPaths (justification : Justification)
    (path : Array Nat) : Array (Array Nat) :=
  match justification with
  | .block proof => proofPaths proof path
  | _ => #[]
end

private def attachOrigins (proof : Proof) (origins : Array Nat) :
    Except String (Array SourceLocation) := do
  let paths := proofPaths proof #[]
  unless paths.size == origins.size do
    throw s!"source-location count mismatch: {paths.size} Proof nodes, {origins.size} origins"
  return paths.zip origins

/-- Original entry105, chain106, operation110, symmetric ending113: 9 nodes. -/
private def zeroSmulOrigins : Array Nat :=
  #[105, 106, 106, 106, 106, 110, 110, 113, 113]

private def scalarNegSmulOrigins : Array Nat := #[141, 143, 145, 147]
private def linearMapZeroOrigins : Array Nat := #[553, 554, 556, 558, 560]

/-- 61 nodes map to 57 entries. The choice contributes two nodes at711;
the contradiction at780 contributes a claim and a Show; at778 it uses a projection witness.
Each supposition for a contradiction (759, 784) contributes the inserted Suffices and its Suppose. -/
private def orderedDegreesIndependentOrigins : Array Nat := #[
  685, 688, 689, 692, 693, 695,
  697, 698, 699, 700,
  702, 703, 704,
  708,
  711, 711,
  715, 716, 717, 718,
  719, 720, 722, 725,
  727, 728, 729,
  732, 734, 737,
  739, 741, 742, 743, 744,
  747, 748, 749, 750,
  752, 755,
  758, 759, 759, 760, 762, 764, 766, 767,
  769, 771, 773, 775,
  778,
  780, 780,
  783, 784, 784, 785, 787]

/-- The chain at558 contributes its aggregate, three link claims and its Show. -/
private def pythagorasOrigins : Array Nat := #[554, 556, 558, 558, 558, 558, 558, 564]

/-- One record per checked Proof node. Unknown pilots and changed AST counts fail. -/
def sourceLocations (name : String) : Except String (Array SourceLocation) :=
  match name with
  | "bessel_6_26" => attachOrigins bessel besselOrigins
  | "zero_smul" => attachOrigins zeroSmul zeroSmulOrigins
  | "scalar_neg_smul" => attachOrigins scalarNegSmul scalarNegSmulOrigins
  | "linear_map_zero" => attachOrigins linearMapZero linearMapZeroOrigins
  | "ordered_degrees_independent" =>
    attachOrigins orderedDegreesIndependent orderedDegreesIndependentOrigins
  | "pythagoras" => attachOrigins pythagoras pythagorasOrigins
  | _ => .error s!"no source locations for pilot {name}"

end ArtaCore.Input
