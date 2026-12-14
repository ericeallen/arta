module
public import ArtaEngine.Core.Term

public section
/-! # Bidirectional helper symbol table and term transport

Map between real book declarations (possibly specialized with a prefix of module dictionaries) and
opaque worker symbols, transporting `Core.Tm` terms in both directions across the worker boundary.

**Fast path vs dictionary-spine collapsing.** `Names I` tracks whether any binding carries
dictionary arguments (`hasDictionaries`). When none do, `Names.present` rewrites global names in
place with `term.rebase` and `Names.roots` maps reference arrays directly. When dictionaries are
present, `Names.present` uses `term.rebaseSpines` (`applied?`) to collapse each matching
`source d₁ … dₖ` application spine into a single worker constant `symbol`, keeping the dictionary
terms out of the worker view.

**Checked readback.** `Names.inverse` and `Names.restore` invert every worker symbol back into
either its `realizer` (for transported equations) or `source` re-applied to its instantiated
`dictionaries`, checking universe arity and projection field counts (`renamedOwner`).

**Parts.** `Binding` and `Names` store forward and backward maps; `Names.bind` checks symbol and
specialization uniqueness; `Names.present`, `directRoots`, and `roots` project terms and root sets
forward; `Names.inverse`, `source?`, `restore`, `multiple`, and `credit` map symbols and credits
back.
-/
namespace ArtaEngine.HelperProjection
open Core
open Lean (Name NameMap)

/-- The dictionary prefix is at the owner's formal universes. The realizer, when
present, restores a symbol whose header needed equation transport. -/
structure Binding (I : Frozen) where
  source : Name
  symbol : Name
  arity : Nat
  dictionaries : Array (Tm I arity [])
  realizer : Option (Tm I arity []) := none

/-- Bidirectional table between book declarations (with optional dictionary prefixes) and opaque
worker symbols, rejecting duplicate worker symbols or duplicate specializations on `bind`. -/
structure Names (I : Frozen) where
  private mk ::
  private forward : NameMap (List (Binding I)) := {}
  private backward : NameMap (Binding I) := {}
  private hasDictionaries : Bool := false

/-- Empty symbol table with no bindings or dictionary specializations. -/
def Names.empty (I : Frozen) : Names I := {}

/-- Kernel-level equality check across two arrays of argument terms. -/
private def sameArguments {I : Frozen} {u : Nat} {s t : Scope}
    (xs : Array (Tm I u s)) (ys : Array (Tm I u t)) : Work Bool := do
  if xs.size != ys.size then return false
  for h : i in [:xs.size] do
    let some y := ys[i]? | return false
    unless ← xs[i].sameKernel y do return false
  return true

/-- Register one `Binding`, failing if `b.symbol` is already bound or an identical specialization
(same source, universe arity, and kernel-equal dictionary arguments) already exists. -/
def Names.bind {I : Frozen} (m : Names I) (b : Binding I) : Work (Names I) := do
  let earlier := (m.forward.find? b.source).getD []
  if m.backward.contains b.symbol then Work.engineFault s!"repeated helper symbol {b.symbol}"
  for a in earlier do
    Work.spend
    if eq : a.arity = b.arity then
      if ← sameArguments (eq ▸ a.dictionaries) b.dictionaries then
        Work.engineFault s!"duplicate specialization of {b.source}"
  return ⟨m.forward.insert b.source (b :: earlier), m.backward.insert b.symbol b,
    m.hasDictionaries || !b.dictionaries.isEmpty⟩

/-- Resolve a renamed structure owner in `J` and verify its field count matches `g` so projection
indices stay valid across the rebase. -/
private def renamedOwner {I J : Frozen} (name : Name) (g : Global I) :
    Work {h : Global J // h.header.fields.getD 0 = g.header.fields.getD 0} := do
  let h ← J.resolve name
  if eq : h.header.fields.getD 0 = g.header.fields.getD 0 then return ⟨h, eq⟩
  else Work.engineFault s!"structure fields differ at {name}"

/-- Match a spine `g.{us} a₁ … aₖ` against registered dictionary specializations of `g`, returning
the worker constant `binding.symbol.{us}` on an exact match. -/
private def Names.applied? {I J : Frozen} {u : Nat} {s : Scope} (m : Names I)
    (term : Tm I u s) : Work (Option (Tm J u [])) := do
  let (head, args) ← term.spine
  let .const g us ← head.view | return none
  let some bindings := m.forward.find? g.header.name | return none
  Work.spend args.length
  let args := args.toArray
  for binding in bindings do
    Work.spend
    if h : binding.arity = g.header.arity then
      if binding.dictionaries.size == args.size then
        let actual ← binding.dictionaries.mapM (·.instantiateLevels (us.cast h.symm))
        if ← sameArguments actual args then return some (← Tm.global binding.symbol us.toArray)
  return none

/-- Match over the original real arguments, including the prefix of a partial
application. Dictionary terms consumed here need no names in the worker. -/
def Names.present {I J : Frozen} {u : Nat} (m : Names I) (term : Tm I u []) : Work (Tm J u []) :=
  if m.hasDictionaries then term.rebaseSpines mapping (fun i => pure i) m.applied?
  else term.rebase mapping (fun i => pure i)
where
  mapping : Rebase I J u [] := {
    const g us := do
      let some bs := m.forward.find? g.header.name | return ← Tm.global g.header.name us.toArray
      for b in bs do
        Work.spend
        if b.dictionaries.isEmpty then return ← Tm.global b.symbol us.toArray
      Work.engineFault s!"missing prescribed dictionary spine for {g.header.name}"
    owner g := do
      match m.forward.find? g.header.name with
      | none => renamedOwner g.header.name g
      | some [b] =>
        unless b.dictionaries.isEmpty do Work.engineFault s!"specialized projection owner {g.header.name}"
        renamedOwner b.symbol g
      | _ => Work.engineFault s!"ambiguous projection owner {g.header.name}"
  }

/-- Without module dictionaries, renaming a set of references requires only
the head names. The shaper can read those directly from its declaration arena. -/
def Names.hasSpecializations {I : Frozen} (m : Names I) : Bool := m.hasDictionaries

/-- Rename an array of unspecialized global names directly through `m.forward`. -/
def Names.directRoots {I : Frozen} (m : Names I) (raw : Array Name) : Work (Array Name) := do
  return ← raw.mapM fun source => do
    Work.spend
    match m.forward.find? source with
    | some [b] => return b.symbol
    | none => return source
    | _ => Work.engineFault s!"invalid nonspecialized binding for {source}"

/-- With no dictionary specializations each real name has exactly one image.
Selection can read the original references without reconstructing a term.
A specialized application must first pick its binding at its actual arguments. -/
def Names.roots {I : Frozen} (J : Frozen) {u : Nat} (m : Names I) (term : Tm I u []) :
    Work (Array Name) := do
  if m.hasDictionaries then
    let renamed ← m.present (J := J) term
    return (← renamed.references).globals
  m.directRoots (← term.references).globals

/-- The checked inverse at one global. Auxiliary installation supplies its own
interpretation of ordinal names while using this inverse for every book name. -/
def Names.inverse {I V : Frozen} {u : Nat} (m : Names I) : Rebase V I u [] := {
    const g us := do
      let some b := m.backward.find? g.header.name | return ← Tm.global g.header.name us.toArray
      if h : b.arity = g.header.arity then
        let levels := us.cast h.symm
        if let some realizer := b.realizer then return ← realizer.instantiateLevels levels
        let head ← Tm.global b.source us.toArray
        b.dictionaries.foldlM (init := head) fun f arg => do
          Tm.build (.app f (← arg.instantiateLevels levels))
      else Work.engineFault s!"wrong universe arity for {b.symbol}"
    owner g := renamedOwner ((m.backward.find? g.header.name).map (·.source) |>.getD g.header.name) g }

/-- The source identity of a selected symbol, including a specialized instance. -/
def Names.source? {I : Frozen} (m : Names I) (symbol : Name) : Option Name :=
  (m.backward.find? symbol).map (·.source)

/-- Restore every worker symbol at its occurrence's universes. -/
def Names.restore {I V : Frozen} {u : Nat} (m : Names I) (term : Tm V u []) : Work (Tm I u []) :=
  term.rebase m.inverse (fun i => pure i)

/-- A uniquely named result needs no inspection of the operand to identify its
worker name. A dictionary-specialized result needs the actual operand. -/
def Names.multiple {I : Frozen} (m : Names I) (source : Global I) : Bool :=
  match m.forward.find? source.header.name with
  | some (_ :: _ :: _) => true
  | _ => false

/-- A written result is required under the specializations occurring in its presented premises. -/
def Names.credit {I V : Frozen} (m : Names I) (source : Global I) (mentioned : Lean.NameSet) :
    Work (Array (Global V)) := do
  let some bindings := m.forward.find? source.header.name | return #[← V.resolve source.header.name]
  if let [b] := bindings then return #[← V.resolve b.symbol]
  let mut found := #[]
  for b in bindings do
    Work.spend
    if mentioned.contains b.symbol then found := found.push (← V.resolve b.symbol)
  if found.isEmpty then Work.engineFault s!"missing projected citation {source.header.name}"
  return found

end ArtaEngine.HelperProjection
