module
public import ArtaReader.World

public section

namespace ArtaReader
open Lean

/-- Weak-head reduction with beta, structure projections and only the named
instance definitions. A depth limit can lose a certificate, never manufacture one. -/
private def instanceWhnf (c : Context Γ) : Nat → Term Γ → Read (Term Γ)
  | 0, _ => throw "instance-path reduction did not finish"
  | fuel+1, e => do
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const n us =>
      if let some sig := c.sigs[n]? then
        if let some body := sig.pathBody then
          return ← instanceWhnf c fuel ((body.atLevels (sig.levels.zip us)).betaArgs args.toList)
      return e
    | .proj n idx base =>
      let b ← instanceWhnf c fuel base
      if let .const ctor _ := b.getAppFn then
        if let some info := c.sigs[ctor]?.bind (·.constructorInfo) then
          let fields := b.getAppArgs
          if info.inductiveName == n && idx < info.fields && fields.size == info.params + info.fields then
            let some value := fields[info.params + idx]? | throw "missing constructor field"
            return ← instanceWhnf c fuel (value.betaArgs args.toList)
      return (Term.proj n idx b).apps args
    | .lam .. => if args.isEmpty then return e else instanceWhnf c fuel (f.betaArgs args.toList)
    | _ => return e

/-- Mathlib also reaches the additive star along the nonunital ring hierarchy.
Construct this candidate from the very same RCLike witness supplied by the occurrence. -/
private def additiveStar (c : Context Γ) (t r : Term Γ) : Read (Term Γ) := do
  let u ← c.universe t
  let semiring ← c.path r [`RCLike.toDenselyNormedField, `DenselyNormedField.toNormedField,
    `NormedField.toField, `Field.toCommRing, `CommRing.toNonUnitalCommRing,
    `NonUnitalCommRing.toNonUnitalNonAssocCommRing, `NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing,
    `NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring]
  let addMonoid ← c.path semiring [`NonUnitalNonAssocSemiring.toAddCommMonoid, `AddCommMonoid.toAddMonoid]
  let addStar ← c.call `StarRing.toStarAddMonoid [u] #[t,semiring,← c.project `RCLike.toStarRing r]
  let involutive ← c.call `StarAddMonoid.toInvolutiveStar [u] #[t,addMonoid,addStar]
  c.project `InvolutiveStar.toStar involutive

structure InstancePath (Γ : Binders) where
  primary : Term Γ
  alternative : Term Γ
  type : Term Γ
  normal : Term Γ

/-- The additive homomorphism in re and im carries an AddZero dictionary. Mathlib
4.36 takes its addition directly from the monoid. The release took the semigroup
parent. Rebuild both complete dictionaries and require the same reduced addition. -/
private def addZeroPath (c : Context Γ) (dict : Term Γ) : Read (Option (InstancePath Γ)) := do
  unless dict.isAppOfArity `AddZero.mk 3 do return none
  let #[carrier, zero, add] := dict.getAppArgs | return none
  unless add.isAppOfArity `AddMonoid.toAdd 2 do return none
  let #[t, m] := add.getAppArgs | return none
  unless t == carrier do throw "AddZero and its addition have different carriers"
  let alt ← c.path m [`AddMonoid.toAddSemigroup, `AddSemigroup.toAdd]
  let u ← c.universe t
  let classType ← c.call `Add [u] #[t]
  unless (← c.typeOf add) == classType && (← c.typeOf alt) == classType do
    throw "addition paths have different types"
  let common ← instanceWhnf c 128 add
  unless (← instanceWhnf c 128 alt) == common do throw "addition paths have no common projection"
  let rebuild := fun x => dict.getAppFn.apps #[t,zero,x]
  let other := rebuild alt
  let ty ← c.typeOf dict
  unless ty == (← c.typeOf other) && ty == (← c.call `AddZero [u] #[t]) do throw "invalid AddZero witness"
  return some ⟨dict, other, ty, rebuild common⟩

/-- Certificates use the fields of the homomorphism type the reader applied. -/
private def homPaths (c : Context Γ) (result t : Term Γ) : Read (Array (InstancePath Γ)) := do
  let u ← c.universe t
  let mut paths := #[]
  for head in [`RCLike.re, `RCLike.im] do
    unless (Term.const head [u]).occurs result do continue
    let hom ← c.call head [u] #[t, ← c.rc t]
    unless hom.occurs result do continue
    let h ← c.typeOf hom
    unless h.isAppOfArity `AddMonoidHom 4 do throw "expected additive homomorphism"
    for d in h.getAppArgs.extract 2 4 do
      if let some witness ← addZeroPath c d then
        unless paths.any (fun p => p.primary == d) do paths := paths.push witness
  return paths

/-- Emit witnesses for the dictionary slots of the star and additive homomorphisms
that occur in this reading. Each witness keeps both full paths and their common reduct. -/
def instancePaths (c : Context Γ) (result : Term Γ) : Read (Array (InstancePath Γ)) := do
  let mut evidence := #[]
  let usesStar := Term.occurs (.const `Star.star [.zero]) result
  for i in List.finRange Γ.length do
    if !(c.lookup i).type.isConstOf scalarChoice then continue
    let t ← c.carrier (.var i)
    evidence := evidence ++ (← homPaths c result t)
    unless usesStar do continue
    let primary ← c.operation `Star t
    if !(primary.occurs result) then continue
    let other ← additiveStar c t (← c.rc t)
    let type ← c.typeOf primary
    unless sameInterface type.toWireExpr (← c.typeOf other).toWireExpr && type.isAppOfArity `Star 1 &&
        sameInterface (← type.lastArg).toWireExpr t.toWireExpr do
      throw "instance-path certificate has mismatched types"
    let p ← instanceWhnf c 128 primary
    let q ← instanceWhnf c 128 other
    unless p == q do throw "instance paths did not reduce to one projection"
    evidence := evidence.push ⟨primary, other, type, p⟩
  return evidence

def InstancePath.encode (p : InstancePath Γ) : WireEncode Json := do
  return Json.mkObj [("primary", ← p.primary.wire), ("alternative", ← p.alternative.wire),
    ("type", ← p.type.wire), ("normal", ← p.normal.wire)]

end ArtaReader
