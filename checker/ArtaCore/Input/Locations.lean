import ArtaCore.Input.Texts
import ArtaCore.Input.Bessel

/-! External source locations for direct-AST timing measurements.
Each checked Proof node maps to the first line of its source entry in the listing,
`manuscripts/NAME/original.lean`, wherever the listing stands in its chapter.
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

/-- Entry at line 4, chain at 5, operation at 9, symmetric ending at 12: 9 nodes. -/
private def zeroSmulOrigins : Array Nat :=
  #[4, 5, 5, 5, 5, 9, 9, 12, 12]

private def scalarNegSmulOrigins : Array Nat := #[5, 7, 9, 11]
private def linearMapZeroOrigins : Array Nat := #[5, 6, 8, 10, 12]

/-- 61 nodes map to 57 entries. The choice at line 32 contributes two nodes;
the contradiction at 101 contributes a claim and a Show; at 99 it uses a projection witness.
Each supposition for a contradiction (80, 105) contributes the inserted Suffices and its Suppose. -/
private def orderedDegreesIndependentOrigins : Array Nat := #[
  6, 9, 10, 13, 14, 16,
  18, 19, 20, 21,
  23, 24, 25,
  29,
  32, 32,
  36, 37, 38, 39,
  40, 41, 43, 46,
  48, 49, 50,
  53, 55, 58,
  60, 62, 63, 64, 65,
  68, 69, 70, 71,
  73, 76,
  79, 80, 80, 81, 83, 85, 87, 88,
  90, 92, 94, 96,
  99,
  101, 101,
  104, 105, 105, 106, 108]

/-- The chain at line 10 contributes its aggregate, three link claims and its Show. -/
private def pythagorasOrigins : Array Nat := #[6, 8, 10, 10, 10, 10, 10, 16]

/-! The published proofs whose nodes come from the parser instead. -/
def normBasicOrigins : Array Nat :=
  #[6, 7, 9, 11, 13, 15, 19, 20, 20, 20, 20, 20, 20, 28, 31, 33, 35]
def orthogonalityZeroOrigins : Array Nat := #[5, 6, 7, 10, 11]
def parallelogramOrigins : Array Nat := #[5, 5, 5, 5, 5, 14]
def orthonormalLinIndepOrigins : Array Nat := #[6, 7, 8, 11, 12, 13, 15, 17, 18, 20]
def orthonormalLengthDimOrigins : Array Nat := #[8, 10, 13]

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
