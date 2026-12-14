module
public import ArtaEngine.Core.Compare
public import ArtaEngine.Core.Source
import all ArtaEngine.Core.Arena
import all ArtaEngine.Core.Types

/-! The interface of an export: every header computed once from the arena's typed records. -/

public section
namespace ArtaEngine.Core
open Lean (Name)

private def formerWrappers : List Name := [`outParam, `semiOutParam]

private inductive FormerHead (ref : Type) where
  | sort
  | pi (domain body : ref)
  | app (fn arg : ref)
  | constant (name : Work Name)
  | other

/-- Follow the result of a function type and the host's parameter wrappers. -/
private def isFormer {ref : Type} (head : ref → Work (FormerHead ref)) (r : ref) : Work Bool :=
  Work.forWorklist [r] false fun current _ _ => do
    match ← head current with
    | .sort => return ([], true)
    | .pi _ body => return ([body], false)
    | .app f arg =>
      match ← head f with
      | .constant name => return (if formerWrappers.contains (← name) then [arg] else [], false)
      | .app g type =>
        let .constant name ← head g | return ([], false)
        return (if (← name) == `optParam then [type] else [], false)
      | _ => return ([], false)
    | _ => return ([], false)

/-- Record each parameter's former flag in order. A sort-valued result marks every parameter. -/
private def formerFlags {ref : Type} (head : ref → Work (FormerHead ref))
    (type : ref) : Work (Array Bool) :=
  Work.forWorklist [type] #[] fun current _ flags => do
    match ← head current with
    | .pi domain body => return ([body], flags.push (← isFormer head domain))
    | .sort => return ([], flags.map fun _ => true)
    | _ => return ([], flags)

private def Arena.formers (a : Arena .declarations) (type : Nat) : Work (Array Bool) :=
  formerFlags (fun i => do
    match (← Work.parse (get a.terms i)).cell with
    | .sort _ => return .sort
    | .bind .pi _ _ d b => return .pi d b
    | .app f x => return .app f x
    | .const n _ => return .constant (a.nameAt n)
    | _ => return .other) type

/-- How a term over the checked prefix shows a former's shape. -/
private def Tm.formerHead {I : Frozen} {u : Nat} :
    (t : Scope) × Tm I u t → Work (FormerHead ((t : Scope) × Tm I u t))
  | ⟨scope, term⟩ => do
    match ← term.view with
    | .sort _ => return .sort
    | .bind .pi id _ d b => return .pi ⟨scope,d⟩ ⟨id :: scope,b⟩
    | .app f x => return .app ⟨scope,f⟩ ⟨scope,x⟩
    | .const g _ => return .constant (pure g.header.name)
    | _ => return .other

/-- The same flags for a declaration proposed over the checked prefix. -/
def Tm.formers {I : Frozen} {u : Nat} {s : Scope} (type : Tm I u s) : Work (Array Bool) :=
  formerFlags Tm.formerHead ⟨s,type⟩

/-- How a constant's calling convention receives an argument. -/
inductive Position where
  /-- An argument written in its own right. -/
  | explicit
  /-- An implicit, strict-implicit or instance argument, which elaboration infers. -/
  | inferred
  /-- An argument whose parameter forms a type or a proposition, as `Tm.formers` reads each
  parameter: a goal or motive. -/
  | former
  deriving BEq

private def emptyRenaming {t : Scope} : Renaming [] t := fun i => by cases i

/-- β, ζ and projection, then δ at the head through a signature value, until the head is no
signature value. -/
private def Tm.headUnfolded {I : Frozen} {u : Nat} {s : Scope} (defs : Reduction I u [])
    (type : Tm I u s) : Work (Tm I u s) :=
  Work.forWorklist [type] type fun current _ _ => do
    let current ← current.whnf
    let (head, args) ← current.spine
    let .const g us ← head.view | return ([], current)
    let some value ← defs.definition g us | return ([], current)
    return ([← args.foldlM (fun f a => Tm.build (.app f a)) (← value.thin emptyRenaming)], current)

/-- The positions of a constant's calling convention, read from its declared type alone: that
type's own binders, then the binders that δ through the signature's values exposes, with the
parameters left abstract. A binder that only an argument's value could expose is not part of the
convention, so its position, like every position past the array, is explicit. The binder hints stay
in Core. -/
def Tm.convention {I : Frozen} {u : Nat} (declared : Tm I u []) (defs : Reduction I u []) :
    Work (Array Position) :=
  Work.forWorklist [(⟨[], declared⟩ : (t : Scope) × Tm I u t)] #[] fun ⟨s, type⟩ _ positions => do
    match ← (← type.headUnfolded defs).installLayer with
    | .bind .pi id hint domain rest =>
      let position := if ← isFormer Tm.formerHead ⟨s, domain⟩ then .former
        else if hint.visibility == .explicit then .explicit else .inferred
      return ([⟨id :: s, rest⟩], positions.push position)
    | _ => return ([], positions)

/-- The exact boundaries of the declaration records, in wire order. The arena already checked
the members and indexed their typed records in types/constructors/recursors order. -/
def Arena.units (a : Arena .declarations) : Work (Array (Array Name)) := do
  let mut units := #[]
  let mut offset := 0
  for row in a.rows do
    Work.spend
    let .decl d := row | continue
    let mut count := 1
    if d.kind == .inductiveUnit then
      count := 0
      for part in ["types", "ctors", "recs"] do
        let members ← Work.parse (field d.fields part >>= Lean.Json.getArr?)
        if part == "types" && members.isEmpty then refuse "empty inductive unit"
        count := count + members.size
    Work.spend count
    units := units.push (a.order.extract offset (offset + count))
    offset := offset + count
  unless offset == a.order.size do refuse "inconsistent declaration unit boundaries"
  return units

/-- Derive a header from the same record the kernel installs, whether for a host's signature
or for a worker view's entry. -/
private def headerOf (a : Arena .declarations) (origin : Name → Origin)
    (transparent : Name → Bool) (admitted : Name → Work Bool) (n : Name) : Work Header := do
  Work.spend
  let some d := a.decls[n]? | refuse s!"inconsistent arena at {n}"
  let base : Header := {name := n, arity := d.params.size, origin := origin n, formers := ← a.formers d.type}
  let header ← match d.view.kind with
    | .postulate _ => pure {base with kind := .postulate (← admitted n)}
    | .definition _ safety _ =>
      let open_ := transparent n
      if open_ && safety != .safe then refuse s!"a transparent definition is not safe: {n}"
      pure {base with kind := .definition, transparent := open_}
    | .theorem _ => pure {base with kind := .theorem}
    | .opaque _ _ => pure {base with kind := .opaque}
    | .quotient _ => pure {base with kind := .quotient}
    | .inductive _ indices _ all ctors _ _ _ =>
      let fields ← match all.size, ctors.toList, indices with
        | 1, [c], 0 => do
          let .constructor _ _ _ f _ := (← a.recordView c).kind | refuse s!"constructor record missing for {n}"
          pure (some f)
        | _, _, _ => pure none
      pure {base with kind := .inductive, fields}
    | .constructor induct _ params fields _ =>
      pure {base with kind := .constructor, constructor := some ⟨induct, params, fields⟩}
    | .recursor _ params indices motives minors _ _ rules =>
      pure {base with kind := .recursor, recursor := some ⟨params, indices, motives, minors, rules⟩}
  if transparent n && header.kind != .definition then refuse s!"a transparent name is not a definition: {n}"
  return header

/-- Read an export only from the bytes the build pinned for it. An `Artifact` holds a file's
bytes exactly, so the pin admits one byte string and no other saved form of it. The digests are
compared before a row is parsed. The installation's files are the engine's own input, so a
difference is no verdict. -/
private def readPinned (label : String) (artifact : Artifact) (pin : Pin) (treeLimit : Nat) :
    Work (Arena .declarations) := Work.ofEngine do
  Work.spend
  unless artifact.matches pin do refuse s!"{label} SHA-256 differs from the build's pin"
  Work.spend artifact.bytes.size
  let some text := String.fromUTF8? artifact.bytes | refuse s!"{label} is not UTF-8"
  Arena.read .declarations treeLimit text

/-- The pinned foundation: the declarations that the toolchain kernel resolves by name, and the
three admitted axioms. Its records are compared on the arena and never become terms. -/
structure Foundation where
  private mk ::
  private records : Arena .declarations

def Foundation.read (artifact : Artifact) (pin : Pin) : Work Foundation := do
  return ⟨← readPinned "foundation" artifact pin 0⟩

/-- Whether the pinned foundation declares this name. -/
def Foundation.declares (foundation : Foundation) (name : Name) : Bool :=
  foundation.records.decls.contains name

/-- The names the pinned foundation declares, in its export's order. -/
def Foundation.declarations (foundation : Foundation) : Array Name := foundation.records.declarations

/-- Whether an export's record of a name is the pinned foundation's own: the foundation declares
the name, the export holds a record of it, and the two records agree in every field. This is
the one test of admission. An admitted axiom is a postulate that passes it, in the interface of
an export and in the comparison of a solution alike. -/
def Foundation.admits (foundation : Foundation) (a : Arena .declarations) (name : Name) : Work Bool :=
  if foundation.declares name && a.decls.contains name then foundation.records.sameRecord a name .exact
  else pure false

/-- A host export admitted on its provenance: the engine's exporter wrote it from the pinned
toolchain and library, and the build pinned its bytes. -/
structure HostExport where
  private mk ::
  records : Arena .declarations

def HostExport.read (artifact : Artifact) (pin : Pin) (treeLimit : Nat) : Work HostExport := do
  return ⟨← readPinned "host export" artifact pin treeLimit⟩

/-- The interface of an export. Only postulates whose records match the pinned foundation
are admitted. The shaper supplies origins and the names of transparent safe definitions.
A book position names one declaration unit, so two units cannot share one. -/
def Frozen.ofArena (a : Arena .declarations) (foundation : Foundation) (origin : Name → Origin)
    (transparent : Name → Bool) : Work Frozen := do
  discard <| Work.forArray (← a.units) ({} : Std.HashMap (Nat × Nat × Nat) Name) fun unit owners => do
    let some first := unit[0]? | refuse "empty declaration unit"
    let mut owners := owners
    for n in unit do
      Work.spend
      if let .book b c d := origin n then
        match owners[(b, c, d)]? with
        | some owner => unless owner == first do refuse s!"book position {b}.{c}.{d} names both {owner} and {first}"
        | none => owners := owners.insert (b, c, d) first
    return .yield owners
  let start : Frozen := ⟨{}, none⟩
  let entries ← Work.forArray a.declarations start.entries fun n entries => do
    return .yield (entries.insert n (← headerOf a origin transparent (foundation.admits a) n))
  return ⟨entries, none⟩

/-- The headers of one worker entry, from the records the adapter is about to install. Its
bodyless book symbols carry their source ordinals and do not acquire foundation-axiom status.
This extends no interface: `Inclusion.adjoinUnit` does, under its caller's reservation. -/
def Frozen.viewEntryHeaders (a : Arena .declarations) (book chapter decl : Nat) : Work (Array Header) :=
  Work.forArray a.declarations #[] fun n found => do
    return .yield (found.push (← headerOf a (fun _ => .book book chapter decl) (fun _ => false) (fun _ => pure false) n))

/-- Adjoin one unit's headers to an interface, each under its caller's reservation of the name.
This is the one statement of how a unit's headers join an interface. A kernel's extension
reserves against its foundation as well. A tool that replays recorded units reserves in the
interface alone. -/
def Inclusion.adjoinUnit {I J : Frozen} (earlier : Inclusion I J) (headers : Array Header)
    (reserve : (K : Frozen) → (name : Name) → Work (PLift (K.Fresh name))) :
    Work {K : Frozen // Inclusion I K} := do
  -- Reserve the size of the preceding prefix before extending its persistent ordered map.
  Work.spend J.entries.size
  let mut scope : {K : Frozen // Inclusion I K} := ⟨J, earlier⟩
  for header in headers do
    let fresh ← reserve scope.val header.name
    scope := scope.property.adjoin header fresh.down
  return scope

/-- A scope for writing a renamed inductive unit. Its own members need names before the
kernel can check the unit. Only their arities and projection bounds are needed to build terms. -/
def Frozen.familyScope {I : Frozen} (base : Frozen) (members : Array (Global I × Name)) : Work Frozen := do
  Work.spend base.entries.size
  let (entries, _) ← Work.forArray members (base.entries, ({} : Std.HashSet Name)) fun (g, name) (entries, sources) => do
    Work.spend
    unless g.header.kind matches .inductive | .constructor | .recursor do
      refuse s!"expected an inductive member at {g.header.name}"
    if sources.contains g.header.name then refuse s!"repeated family member {g.header.name}"
    if entries.contains name then refuse s!"family member shadows {name}"
    return .yield (entries.insert name {name, arity := g.header.arity, fields := g.header.fields},
      sources.insert g.header.name)
  return ⟨entries, base.slot⟩

/-- The kernel checks every safe definition body, including definitions that the reader cannot
unfold. Only the adapter may use this copy of the interface to obtain those bodies. -/
def Frozen.forInstallation (I : Frozen) : Work Frozen := do
  Work.spend I.entries.size
  let entries := I.entries.foldl (init := I.entries) fun table n h =>
    if h.kind == .definition then table.insert n {h with transparent := true} else table
  return ⟨entries, I.slot⟩

private def namePartsAcc : Name → List Lean.Json → List Lean.Json
  | .anonymous, acc => acc
  | .str p s, acc => namePartsAcc p (.str s :: acc)
  | .num p i, acc => namePartsAcc p (Lean.toJson i :: acc)

private def encodeName (n : Name) : String :=
  (Lean.Json.arr (namePartsAcc n []).toArray).compress

private def encodeNames (ns : Array Name) : String :=
  "[" ++ String.intercalate "," (ns.toList.map encodeName) ++ "]"

private def paramPosition (params : Array Name) (n : Name) : Work Nat := do
  let found ← Work.forRange params.size none fun i _ => do
    Work.spend
    if params[i] == n then return .done (some i.val)
    return .yield none
  let some i := found | refuse "unbound universe parameter"
  return i

private def hashLevels (a : Arena .declarations) (params : Array Name) (roots : List Nat)
    (memo : Std.HashMap Nat String) : Work (Std.HashMap Nat String) :=
  Work.forWorklist (roots.map (·, false)) memo fun (i, expanded) rest memo => do
    if memo.contains i then return (rest, memo)
    let cell := (← Work.parse (get a.levels i)).cell
    let need (k : Nat) : Work String :=
      match memo[k]? with
      | some h => pure h
      | none => Work.engineFault "missing memoized level hash"
    if !expanded then
      match cell with
      | .zero =>
        let d ← Digest.compute "u:0".toUTF8
        return (rest, memo.insert i d.hex)
      | .param nIdx =>
        let pos ← paramPosition params (← a.nameAt nIdx)
        let d ← Digest.compute s!"u:p:{pos}".toUTF8
        return (rest, memo.insert i d.hex)
      | .succ x => return ((x, false) :: (i, true) :: rest, memo)
      | .max x y | .imax x y => return ((x, false) :: (y, false) :: (i, true) :: rest, memo)
    else
      let payload ← match cell with
        | .zero => pure "u:0"
        | .param nIdx => pure s!"u:p:{← paramPosition params (← a.nameAt nIdx)}"
        | .succ x => pure s!"u:s:{← need x}"
        | .max x y => pure s!"u:m:{← need x}:{← need y}"
        | .imax x y => pure s!"u:i:{← need x}:{← need y}"
      let d ← Digest.compute payload.toUTF8
      return (rest, memo.insert i d.hex)

private def hashTerms (a : Arena .declarations) (params : Array Name) (roots : List Nat) :
    Work (Std.HashMap Nat String) := do
  let (_, tMemo) ← Work.forWorklist (roots.map (·, false))
      (({} : Std.HashMap Nat String), ({} : Std.HashMap Nat String))
      fun (i, expanded) rest (lMemo, tMemo) => do
    if tMemo.contains i then return (rest, (lMemo, tMemo))
    let cell := (← Work.parse (get a.terms i)).cell
    let needL (lm : Std.HashMap Nat String) (k : Nat) : Work String :=
      match lm[k]? with
      | some h => pure h
      | none => Work.engineFault "missing memoized level hash"
    let needT (k : Nat) : Work String :=
      match tMemo[k]? with
      | some h => pure h
      | none => Work.engineFault "missing memoized term hash"
    if !expanded then
      match cell with
      | .var idx =>
        let d ← Digest.compute s!"e:v:{idx}".toUTF8
        return (rest, (lMemo, tMemo.insert i d.hex))
      | .lit (.nat v) =>
        let d ← Digest.compute s!"e:n:{v}".toUTF8
        return (rest, (lMemo, tMemo.insert i d.hex))
      | .lit (.str s) =>
        let d ← Digest.compute s!"e:t:{(Lean.Json.str s).compress}".toUTF8
        return (rest, (lMemo, tMemo.insert i d.hex))
      | .sort l =>
        let lMemo ← hashLevels a params [l] lMemo
        let d ← Digest.compute s!"e:s:{← needL lMemo l}".toUTF8
        return (rest, (lMemo, tMemo.insert i d.hex))
      | .const n us =>
        let lMemo ← hashLevels a params us.toList lMemo
        let mut hs : Array String := #[]
        for u in us do
          Work.spend
          hs := hs.push (← needL lMemo u)
        let d ← Digest.compute s!"e:c:{encodeName (← a.nameAt n)}:{String.intercalate "," hs.toList}".toUTF8
        return (rest, (lMemo, tMemo.insert i d.hex))
      | .app f x => return ((f, false) :: (x, false) :: (i, true) :: rest, (lMemo, tMemo))
      | .proj _ _ b => return ((b, false) :: (i, true) :: rest, (lMemo, tMemo))
      | .bind _ _ _ d b => return ((d, false) :: (b, false) :: (i, true) :: rest, (lMemo, tMemo))
      | .letE _ _ t v b => return ((t, false) :: (v, false) :: (b, false) :: (i, true) :: rest, (lMemo, tMemo))
    else
      let payload ← match cell with
        | .app f x => pure s!"e:a:{← needT f}:{← needT x}"
        | .proj n idx b => pure s!"e:p:{encodeName (← a.nameAt n)}:{idx}:{← needT b}"
        | .bind k _ _ d b => pure s!"e:{if k == .lam then "l" else "f"}:{← needT d}:{← needT b}"
        | .letE _ nondep t v b => pure s!"e:e:{nondep}:{← needT t}:{← needT v}:{← needT b}"
        | _ => Work.engineFault "unexpected expanded leaf term cell"
      let d ← Digest.compute payload.toUTF8
      return (rest, (lMemo, tMemo.insert i d.hex))
  return tMemo

private def encodeHints : Hints → String
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular _ => "regular:0"

private def encodeSafety : Safety → String
  | .safe => "safe"
  | .unsafeCode => "unsafe"
  | .partial => "partial"

private def encodeQuot : QuotKind → String
  | .type => "type"
  | .ctor => "ctor"
  | .lift => "lift"
  | .ind => "ind"

private def encodeRecordKind : RecordKind → String
  | .postulate bad => s!"ax:{bad}"
  | .definition hints safety all => s!"def:{encodeHints hints}:{encodeSafety safety}:{encodeNames all}"
  | .theorem all => s!"thm:{encodeNames all}"
  | .opaque bad all => s!"op:{bad}:{encodeNames all}"
  | .quotient qk => s!"quot:{encodeQuot qk}"
  | .inductive p i n all ctors r rx bad =>
    s!"ind:{p}:{i}:{n}:{encodeNames all}:{encodeNames ctors}:{r}:{rx}:{bad}"
  | .constructor ind idx p f bad => s!"ctor:{encodeName ind}:{idx}:{p}:{f}:{bad}"
  | .recursor all p i mo mi k bad rules =>
    let rs := String.intercalate "," (rules.toList.map fun (c, f) => s!"{encodeName c}/{f}")
    s!"rec:{encodeNames all}:{p}:{i}:{mo}:{mi}:{k}:{bad}:[{rs}]"

/-- Canonical Merkle SHA-256 of one declaration record in an export, independent of arena cell
indices, universe parameter names, binder hints, and regular unfolding heights. -/
def Arena.declHash (a : Arena .declarations) (name : Name) : Work Digest := do
  Work.spend
  let some d := a.decls[name]? | refuse s!"unknown declaration {name}"
  let roots := d.type :: d.value.toList ++ d.rules.toList
  let tMemo ← hashTerms a d.params roots
  let need (k : Nat) : Work String :=
    match tMemo[k]? with
    | some h => pure h
    | none => Work.engineFault "missing memoized declaration root hash"
  let typeHash ← need d.type
  let valHash ← match d.value with
    | none => pure "none"
    | some v => pure s!"some:{← need v}"
  let mut ruleHashes : Array String := #[]
  for r in d.rules do
    Work.spend
    ruleHashes := ruleHashes.push (← need r)
  let payload :=
    s!"decl:1:{encodeName name}:{d.params.size}:{encodeRecordKind d.view.kind}:{typeHash}:{valHash}:[{String.intercalate "," ruleHashes.toList}]"
  Digest.compute payload.toUTF8

end ArtaEngine.Core
