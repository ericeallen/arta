module
public import ArtaEngine.Core.Interface

public section
open Lean (Name Json)
open ArtaEngine.Core
namespace ArtaEngine.Kernel.Comparator

abbrev Export := Arena .declarations

/-- Structural names keep a string component containing a period distinct from two components. -/
private def readName (j : Json) : Work Name := do
  let parts ← Work.parse j.getArr?
  if parts.isEmpty then refuse "empty heading name"
  let mut name := SizedName.anonymous
  for part in parts do
    match part with
    | .str s => name ← name.append (.inl s)
    | _ => name ← name.append (.inr (← Work.parse part.getNat?))
  return name.name

inductive Sentence where
  | rule (name : Name)
  | leaf (name : Name)

private def Sentence.name : Sentence → Name
  | .rule n | .leaf n => n

private def readSentence : Json → Work Sentence
  | j@(.arr _) => return .leaf (← readName j)
  | .obj fields => do
    match fields.toList with
    | [("rule", n)] => return .rule (← readName n)
    | [("leaf", n)] => return .leaf (← readName n)
    | _ => refuse "expected a sentence role and its name"
  | _ => refuse "expected a sentence"

structure Assembly where
  heading : Name
  sentences : Array Sentence

private def Assembly.names (a : Assembly) := a.sentences.map (·.name)

inductive TheoremHeading where
  | bare (name : Name)
  | assembled (assembly : Assembly)

structure Slot where
  witness : Name
  auxPrefix : Name
  constants : Option (Std.HashSet Name)

structure Headings where
  private mk ::
  theorems : Array TheoremHeading := #[]
  definitions : Array Name := #[]
  slots : Array Slot := #[]
  reserved : Array Name := #[]
  hostDigest : Option String := none

private def Headings.bareTheorems (h : Headings) := h.theorems.filterMap fun
  | .bare n => some n
  | .assembled _ => none
private def Headings.assemblies (h : Headings) := h.theorems.filterMap fun
  | .bare _ => none
  | .assembled a => some a
def Headings.theoremNames (h : Headings) (includeSentences := false) := h.theorems.flatMap fun
  | .bare n => #[n]
  | .assembled a => if includeSentences then #[a.heading] ++ a.names else #[a.heading]
private def Headings.leaves (h : Headings) :=
  h.bareTheorems ++ h.assemblies.flatMap fun a => a.sentences.filterMap fun
    | .leaf n => some n
    | .rule _ => none

def readHeadings (j : Json) : Work Headings := do
  let rows ← Work.parse j.getArr?
  if rows.isEmpty then refuse "the reader supplied no headings"
  let mut heads : Headings := {}
  let mut seen : Std.HashSet Name := {}
  let mut slotNames : Std.HashSet Name := {}
  let mut slotPrefixes : Std.HashSet Name := {}
  for row in rows do
    let fields := (← Work.parse row.getObj?).toList
    let mut names := #[]
    match fields with
    | [("sentences", .arr witnesses), ("theorem", raw)] =>
      let heading ← readName raw
      let mut sentences := #[]
      for witness in witnesses do sentences := sentences.push (← readSentence witness)
      if sentences.isEmpty then refuse s!"empty sentence inventory for {heading}"
      let assembly : Assembly := { heading, sentences }
      heads := { heads with theorems := heads.theorems.push (.assembled assembly) }
      names := #[heading] ++ assembly.names
    | [("auxPrefix", p), ("slot", w)] | [("auxPrefix", p), ("constants", _), ("slot", w)] =>
      let witness ← readName w
      let auxPrefix ← readName p
      let .num (.str chapter "_aux") _ := auxPrefix | refuse s!"invalid auxiliary prefix {auxPrefix}"
      if chapter.isAnonymous || slotPrefixes.contains auxPrefix || slotNames.contains witness then
        refuse s!"invalid or duplicate slot {witness}"
      slotPrefixes := slotPrefixes.insert auxPrefix
      slotNames := slotNames.insert witness
      let constants ← (row.getObjVal? "constants").toOption.mapM fun xs => do
        let mut names : Std.HashSet Name := {}
        for x in ← Work.parse xs.getArr? do names := names.insert (← readName x)
        return names
      heads := {heads with slots := heads.slots.push {witness, auxPrefix, constants}}
    | [("reserve", raw)] => heads := {heads with reserved := heads.reserved.push (← readName raw)}
    | [("hostSha256", .str digest)] =>
      unless digest.length == 64 && digest.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) &&
          heads.hostDigest.isNone do refuse "invalid or duplicate host SHA-256"
      heads := {heads with hostDigest := some digest}
    | [(kind, raw)] =>
      let name ← readName raw
      names := #[name]
      match kind with
      | "theorem" => heads := { heads with theorems := heads.theorems.push (.bare name) }
      | "definition" => heads := { heads with definitions := heads.definitions.push name }
      | _ => refuse s!"unknown heading kind {kind}"
    | _ => refuse "expected one theorem or definition name per heading"
    for name in names do
      if seen.contains name then refuse s!"duplicate reader heading or sentence {name}"
      seen := seen.insert name
  if heads.theorems.isEmpty && heads.definitions.isEmpty then refuse "the reader supplied no headings"
  let leaves := Std.HashSet.ofArray heads.leaves
  for slot in heads.slots do
    unless leaves.contains slot.witness do refuse s!"slot is not a designated witness: {slot.witness}"
  return heads


private def forbidden := #[`sorryAx, `Lean.trustCompiler, `Lean.reduceBool, `Lean.reduceNat,
  `Lean.ofReduceBool, `Lean.ofReduceNat]

/-- Check orphan expression cells as well as the cells reached from a declaration. -/
def readExport (text : String) : Work Export := do
  let arena ← Arena.read .declarations 0 text
  for n in ← arena.cellReferences do
    Work.spend
    if forbidden.contains n then refuse s!"forbidden expression reference {n}"
  return arena

private def admissible : RecordKind → Bool
  | .postulate bad | .opaque bad _ | .inductive _ _ _ _ _ _ _ bad | .constructor _ _ _ _ bad
    | .recursor _ _ _ _ _ _ bad _ => !bad
  | .definition _ safety _ => safety == .safe
  | .theorem _ | .quotient _ => true

/-- Every record is admissible, and a postulate is a designated hole or an axiom the pinned
foundation admits: its own record, by the one test of admission, never a name. -/
private def checkDeclarations (foundation : Foundation) (a : Export) (holes : Std.HashSet Name := {}) :
    Work Unit := do
  for n in a.declarations do
    let kind := (← a.recordView n).kind
    if forbidden.contains n then refuse s!"forbidden declaration {n}"
    unless admissible kind do refuse s!"inadmissible declaration {n}"
    if kind matches .postulate _ then
      unless holes.contains n || (← foundation.admits a n) do refuse s!"unpermitted axiom {n}"

/-- A comparison can report a difference after the scan. Resource limits propagate through Work. -/
private abbrev Check := ExceptT String Work

-- A mismatch ends the scan successfully on the Work side, with its balance intact.
-- A refusal or a resource limit from the body still propagates through Work itself.
private instance {α : Type} : ForIn Check (Array α) α where
  forIn xs initial visit := ExceptT.mk <| Work.forArray xs (.ok initial) fun x state => do
    let .ok s := state | return .done state
    match ← (visit x s).run with
    | .error why => return .done (.error why)
    | .ok (.done final) => return .done (.ok final)
    | .ok (.yield next) => return .yield (.ok next)

private def checkWorklist {α β : Type} (roots : List α) (initial : β)
    (visit : α → List α → β → Check (List α × β)) : Check β := ExceptT.mk <|
  Work.forWorklist roots (.ok initial) fun x rest state => do
    let .ok s := state | return ([], state)
    match ← (visit x rest s).run with
    | .error why => return ([], .error why)
    | .ok (pending, next) => return (pending, .ok next)

private def requireCheck {α : Type} (c : Check α) : Work α := do
  match ← c.run with
  | .ok v => return v
  | .error why => refuse why

private def kind? (a : Export) (n : Name) : Work (Option RecordKind) := do
  return (← a.findRecord? n).map (·.kind)

/-- An admitted axiom of an export: a postulate that is the pinned foundation's own record. -/
private def isAxiom (foundation : Foundation) (a : Export) (n : Name) : Work Bool := do
  if ← foundation.admits a n then return (← kind? a n) matches some (.postulate _) else return false

private def compareRecords (reference solution : Export) (targets : Array Name)
    (openProofs : Std.HashSet Name := {}) (openMode := RecordMode.openProof)
    (diagnostic := "statement or interface record differs") : Check Unit := do
  let roots := Std.HashSet.ofArray targets
  let same (n : Name) : Check Unit := do
    let mode := if openProofs.contains n then openMode else .exact
    unless ← reference.sameRecord solution n mode do throw s!"{diagnostic}: {n}"
  -- A missing target is reported before any difference. Each side of a record is then looked
  -- up once: a target's solution here, and a reference declaration's own record not at all.
  for n in targets do
    unless (← solution.findRecord? n).isSome do throw s!"missing solution record {n}"
  for n in targets do
    unless (← reference.findRecord? n).isSome do throw s!"missing reference record {n}"
    same n
  for n in reference.declarations do
    Work.spend
    unless roots.contains n do
      unless (← solution.findRecord? n).isSome do throw s!"missing solution record {n}"
      same n

private def holesIn (arena : Export) (names : Array Name) : Work (Std.HashSet Name) := do
  let mut holes := {}
  for n in names do
    if (← kind? arena n) matches some (.postulate _) then holes := holes.insert n
  return holes

/-- An export contains the pinned foundation: each of its declarations, with the foundation's
own record. -/
private def containsFoundation (foundation : Foundation) (a : Export) (lacks differs : Name → String) :
    Work Unit := do
  for n in foundation.declarations do
    unless (← a.findRecord? n).isSome do refuse (lacks n)
    unless ← foundation.admits a n do refuse (differs n)

/-- The installation's foundation has every root the build names, and the reader's challenge
contains it. -/
def checkFoundation (roots : List Name) (foundation : Foundation) (reference : Export) : Work Unit := do
  for n in roots.toArray do
    Work.spend
    unless foundation.declares n do refuse s!"installed foundation lacks {n}"
  containsFoundation foundation reference (fun n => s!"reader challenge lacks {n}")
    (fun n => s!"reader foundation differs from installation: {n}")

/-- Bind the formation and the single appended job to the linker's own records. -/
def checkProbeRecords (foundation : Foundation) (before extended inventory : Export) : Work Unit := do
  let #[f, t] := inventory.declarations | refuse "expected one formation and one probe theorem"
  unless (← kind? inventory f) matches some (.definition ..) do refuse "inventory lacks a formation definition"
  unless (← kind? inventory t) matches some (.theorem _) do refuse "inventory lacks a probe theorem"
  unless inventory.declarationCount == 2 && before.declarations.back? == some f &&
      (← before.findRecord? t).isNone && extended.declarations.back? == some t &&
      extended.declarationCount == before.declarationCount + 1 do
    refuse "probe extension must add exactly one fresh theorem after its formation"
  unless ← inventory.sameRecord before f .exact do refuse "formation differs from its inventory"
  unless ← inventory.sameRecord extended t .exact do refuse "probe theorem differs from its inventory"
  checkDeclarations foundation extended

/-- The reader's inventories, once the challenge is known to contain the foundation: an axiom of
the challenge is then the foundation's own. -/
private def checkReference (foundation : Foundation) (heads : Headings) (reference : Export)
    (inventory : Option Export) : Work Unit := do
  let headings := heads.theoremNames
  let challengeHoles := headings ++ heads.leaves
  checkDeclarations foundation reference (Std.HashSet.ofArray challengeHoles)
  for n in headings do
    unless (← kind? reference n) matches some (.theorem _) | some (.postulate _) do
      refuse s!"reader challenge lacks theorem {n}"
    if ← isAxiom foundation reference n then refuse s!"reader designated a foundation axiom as a theorem: {n}"
  for n in heads.definitions do
    unless (← kind? reference n) matches some (.definition ..) do refuse s!"reader challenge lacks definition {n}"
  let expected := inventory.getD reference
  for a in heads.assemblies do
    unless (← kind? expected a.heading) matches some (.theorem _) do
      refuse s!"inventory lacks assembled value for {a.heading}"
    for sentence in a.sentences do
      let n := sentence.name
      if ← isAxiom foundation reference n then refuse s!"foundation axiom used as a sentence: {n}"
      match ← kind? expected n with
      | some (.theorem _) => pure ()
      | some (.postulate _) =>
        if sentence matches .rule _ then refuse s!"inventory lacks assembled rule {n}"
      | _ => refuse s!"inventory lacks sentence theorem {n}"
  if let some inv := inventory then
    checkDeclarations foundation inv (Std.HashSet.ofArray heads.leaves)
    requireCheck (compareRecords reference inv (headings ++ heads.definitions)
      (← holesIn reference challengeHoles) .openProofHole)

private def checkAssembly (proof : Export) (a : Assembly) : Check Unit := do
  let members := Std.HashSet.ofArray a.names
  let seen ← checkWorklist [a.heading] ({} : Std.HashSet Name) fun name rest seen => do
    if seen.contains name then return (rest, seen)
    unless (← kind? proof name) matches some (.theorem _) do throw s!"solution lacks theorem {name}"
    let next := (← proof.references name .value).foldl (init := rest) fun pending c =>
      if members.contains c then c :: pending else pending
    return (next, seen.insert name)
  for n in a.names do
    unless seen.contains n do throw s!"proof of {a.heading} omits lifted sentence {n}"

private def blockRoot (a : Export) : RecordKind → Work (Option Name)
  | .inductive _ _ _ all .. | .recursor all .. => return all[0]?
  | .constructor owner .. => do
    let some (.inductive _ _ _ all ..) ← kind? a owner | return none
    return all[0]?
  | _ => return none

private def group (d : RecordView) : Array Name :=
  match d.kind with
  | .theorem all | .definition _ _ all | .opaque _ all => all
  | _ => #[d.name]

/-- Rule constructor names are record fields. The rule bodies and the type are arena terms. -/
private def recordRefs (a : Export) (d : RecordView) : Work (Array Name) := do
  let refs ← a.references d.name
  if let .recursor _ _ _ _ _ _ _ rules := d.kind then
    Work.spend rules.size
    return refs ++ rules.map (·.1)
  return refs

/-- The root component of a name, and whether any of its components is generated, one unit per
component. -/
private def rootAndGenerated : Name → Work (Name × Bool)
  | .anonymous => return (.anonymous, false)
  | n@(.str .anonymous s) => do Work.spend; return (n, GeneratedName.isGeneratedComponent s)
  | n@(.num .anonymous _) => do Work.spend; return (n, false)
  | .str p s => do
    Work.spend
    let (root, generated) ← rootAndGenerated p
    return (root, generated || GeneratedName.isGeneratedComponent s)
  | .num p _ => do Work.spend; rootAndGenerated p

/-- The slot whose auxiliary prefix lies strictly above `n`, one unit per component. -/
private def allocatingSlot (slots : Std.HashMap Name Slot) : Name → Work (Option Slot)
  | .anonymous => return none
  | .str p _ | .num p _ => do
    Work.spend
    match slots[p]? with
    | some slot => return some slot
    | none => allocatingSlot slots p

inductive Submission where
  | proofExport | helper
  deriving BEq

/-- The reader's inventories are checked together before any submitted records are judged. -/
structure Reference where
  private mk ::
  heads : Headings
  foundation : Foundation
  challenge : Export
  inventory : Option Export
  host : Option Export

def prepare (heads : Headings) (roots : List Name) (foundation : Foundation) (challenge : Export)
    (inventory host : Option Export) : Work Reference := Work.ofEngine do
  checkFoundation roots foundation challenge
  checkReference foundation heads challenge inventory
  if let some h := host then
    checkDeclarations foundation h
    for e in #[challenge] ++ inventory.toArray do
      for n in e.declarations do
        if (← h.findRecord? n).isSome then
          unless ← h.sameRecord e n .exact do refuse s!"reference differs from pinned host: {n}"
  return ⟨heads, foundation, challenge, inventory, host⟩

/-- Whether the host declares a name, having compared the submission's record of it with the
host's own. Without a host export the pinned foundation is the host. -/
private def Reference.hostRecord (ref : Reference) (proof : Export) (n : Name) : Check Bool := do
  let same? : Option Bool ← match ref.host with
    | some host => do
      if (← host.findRecord? n).isSome then pure (some (← host.sameRecord proof n .exact)) else pure none
    | none => do
      Work.spend
      if ref.foundation.declares n then pure (some (← ref.foundation.admits proof n)) else pure none
  if same? == some false then throw s!"host record differs: {n}"
  return same?.isSome

private def checkExtras (mode : Submission) (ref : Reference) (expected proof : Export) : Check Unit := do
  let heads := ref.heads
  let reserved := #[`Arta, `ArtaCore, `ArtaEngine] ++ heads.reserved
  -- Every name the book allocates shares its root with a heading, a sentence or a slot.
  let mut bookRoots : Std.HashSet Name := {}
  for n in heads.theoremNames (includeSentences := true) ++ heads.definitions ++ heads.slots.map (·.auxPrefix) do
    bookRoots := bookRoots.insert (← rootAndGenerated n).1
  -- A slot allocates the names strictly below its auxiliary prefix, and its witness of `False`.
  let mut slotAt : Std.HashMap Name Slot := {}
  let mut falseAt : Std.HashMap Name Slot := {}
  for slot in heads.slots do
    slotAt := slotAt.insert slot.auxPrefix slot
    falseAt := falseAt.insert (GeneratedName.falseWitness slot.witness).spelling slot
  let mut helpers : Std.HashMap Name Name := {}
  let mut library : Std.HashSet Name := {}
  let mut blocks : Std.HashMap Name (Array Name) := {}
  for n in proof.declarations do
    let d ← proof.recordView n
    if let some root ← blockRoot proof d.kind then
      blocks := blocks.alter root fun xs => some ((xs.getD #[]).push n)
    let inHost ← ref.hostRecord proof n
    -- A slot's own record, a helper or its witness of `False`, is known by the slot's allocation,
    -- and a trusted record by its reference, never by the spelling of a name. Only a name the
    -- submission introduces is judged by its spelling.
    let allocated ← match falseAt[n]? with
      | some slot => pure (some slot)
      | none => allocatingSlot slotAt n
    if let some slot := allocated then
      if (← ref.challenge.findRecord? n).isSome || inHost then throw s!"helper name collision: {n}"
      let .theorem all := d.kind | throw s!"helper auxiliary is not a theorem: {n}"
      unless all == #[n] do throw s!"helper auxiliary has a different owner: {n}"
      helpers := helpers.insert n slot.witness
    else if (← expected.findRecord? n).isNone && !inHost then
      Work.spend reserved.size
      let (root, generated) ← rootAndGenerated n
      if reserved.any (·.isPrefixOf n) || (generated && bookRoots.contains root) then
        throw s!"reserved solution name {n}"
      if mode == .helper then throw s!"unallocated declaration in helper output: {n}"
      library := library.insert n
  let witnesses := Std.HashSet.ofArray (heads.slots.map (·.witness))
  -- Each declaration's references are read at most once, and the privacy rule and every slot's
  -- walk share them. A slot's auxiliaries are private: only its witness and its other auxiliaries
  -- refer to one.
  let mut refs : Std.HashMap Name (Array Name) := {}
  if !helpers.isEmpty then
    for n in proof.declarations do
      let deps ← recordRefs proof (← proof.recordView n)
      let owner := if witnesses.contains n then some n else helpers[n]?
      for dep in deps do
        if let some depOwner := helpers[dep]? then
          unless owner == some depOwner do throw s!"{n} uses {depOwner}'s auxiliary {dep}"
      refs := refs.insert n deps
  -- The heading and the other sentences of a witness's own assembly are not the slot's to use.
  let mut assemblyParts : Std.HashMap Name (Std.HashSet Name) := {}
  for a in heads.assemblies do
    Work.spend (1 + a.sentences.size)
    let parts := Std.HashSet.ofArray (a.names.push a.heading)
    for n in a.names do
      if witnesses.contains n then assemblyParts := assemblyParts.insert n parts
  let mut used : Std.HashSet Name := {}
  for slot in heads.slots do
    let leaf := slot.witness
    unless (← kind? proof leaf) matches some (.theorem _) do throw s!"missing witness {leaf}"
    let parts := assemblyParts.getD leaf {}
    -- The walk enters the slot's own auxiliaries, and the library declarations its bound admits,
    -- so that the bound covers their proofs. Without a bound, a library declaration is shared code
    -- outside the slot, and the walk doesn't enter it, so no slot re-walks a shared library. By the
    -- privacy check, every auxiliary the walk reaches is this slot's.
    let roots := (← proof.references leaf .value).toList
    let start := (({} : Std.HashSet Name), used, refs)
    let (_, reached, known) ← checkWorklist roots start fun n rest (seen, reached, known) => do
      if seen.contains n then return (rest, seen, reached, known)
      let seen := seen.insert n
      if n != leaf && parts.contains n then throw s!"{leaf} uses {n} of its own assembly"
      let mut reached := reached
      if helpers.contains n then
        reached := reached.insert n
      else
        let some allowed := slot.constants | return (rest, seen, reached, known)
        unless allowed.contains n do throw s!"{leaf} uses a constant outside its bound: {n}"
        unless library.contains n do return (rest, seen, reached, known)
      let d ← proof.recordView n
      let (deps, known) ← match known[n]? with
        | some deps => pure (deps, known)
        | none => do let deps ← recordRefs proof d; pure (deps, known.insert n deps)
      let mut pending := deps.foldl (init := rest) (fun xs dep => dep :: xs)
      if let some root ← blockRoot proof d.kind then
        let members := blocks.getD root #[]
        Work.spend members.size
        for member in members do pending := member :: pending
      else
        let siblings := group d
        Work.spend siblings.size
        unless siblings.contains n do throw s!"library declaration omits its own name: {n}"
        for sibling in siblings do
          if sibling == n then continue
          let some peer ← proof.findRecord? sibling | throw s!"incomplete library group at {n}: {sibling}"
          Work.spend siblings.size
          unless library.contains sibling && group peer == siblings do throw s!"inconsistent library group at {n}: {sibling}"
          pending := sibling :: pending
      return (pending, seen, reached, known)
    used := reached
    refs := known
  for (n, owner) in helpers.toArray do
    unless used.contains n do throw s!"unused helper auxiliary {n} of {owner}"

private def compareProof (ref : Reference) (proof : Export) (mode : Submission) : Check Unit := do
  let heads := ref.heads
  let expected := ref.inventory.getD ref.challenge
  let targets := heads.theoremNames (includeSentences := true) ++ heads.definitions
  let holes ← holesIn expected heads.leaves
  let openProofs := if ref.inventory.isNone then holes.union (Std.HashSet.ofArray heads.bareTheorems) else holes
  compareRecords expected proof targets openProofs .openProof
    (if ref.inventory.isSome then "proof inventory differs" else "statement or interface record differs")
  checkExtras mode ref expected proof
  for assembly in heads.assemblies do checkAssembly proof assembly

structure Report where
  count : Nat
  comparison : Except String Unit

def run (ref : Reference) (proof : Export) (mode : Submission) : Work Report := do
  checkDeclarations ref.foundation proof
  containsFoundation ref.foundation proof (fun n => s!"missing solution record {n}")
    (fun n => s!"solution foundation differs: {n}")
  return ⟨proof.declarationCount, ← (compareProof ref proof mode).run⟩

end ArtaEngine.Kernel.Comparator
