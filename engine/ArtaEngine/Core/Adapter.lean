module
import Lean.Environment
import ArtaEngine.Core.KernelQuery
import ArtaEngine.HelperEquation
import all ArtaEngine.Core.Term
public import ArtaEngine.Core.Extension
import all ArtaEngine.Core.Extension
public import ArtaEngine.Core.Interface
public import ArtaEngine.Core.Codec
import ArtaEngine.Core.Compare

/-! The one place where trusted code asks the toolchain's kernel to add a declaration.

Every insertion goes through `addDecl`, which gives the kernel a fixed heartbeat limit and a fixed
recursion limit. Reaching either is no verdict. The pinned kernel treats zero as no limit for both:
a 2^20-step recursor application then runs until the kernel's own stack guard, about 5.5 seconds
and 2.1 GB, where at these limits it stops in about 20 ms on the same term.

One table, `failure`, says what a kernel exception means. It depends on who proposed the
declaration. A typing error refuses a submitted candidate. In a live helper's candidate it is the
helper's defect, not the author's, so it is no verdict, as in Arta's own records, where every
error is no verdict. A resource error is no verdict for everyone.

The adapter is the one trusted module that imports the kernel's environment, declarations and
expressions, and it imports them privately: its exported API names only Core types. An
environment and a declaration cross it as `Kernel` and `Proposal`, which only the adapter builds
and opens. -/
public section
namespace ArtaEngine.Core

private structure InstalledMember where
  prefixInterface : Frozen
  u : Nat
  type : Tm prefixInterface u []
  value : Option (Tm prefixInterface u [])
  site : (purpose : ExtensionPurpose) × MemberSite purpose

/-- An environment that the toolchain's kernel has checked. Only the adapter builds one or reads
the environment inside it. -/
structure Kernel where
  private mk ::
  private env : Lean.Environment
  private signature : Frozen
  private base : Arena .declarations
  private foundation : Foundation
  private members : Lean.NameMap InstalledMember := {}

/-- A base environment and its signature precede every generated member. -/
private def Kernel.ofBase (env : Lean.Environment) (signature : Frozen) (base : Arena .declarations)
    (foundation : Foundation) : Kernel :=
  {env, signature, base, foundation}

/-- The installed signature. A modular client can read it without importing the
native environment stored beside it. -/
def Kernel.interface (k : Kernel) : Frozen := k.signature

/-- A declaration proposed to the kernel. Only the adapter builds one or reads the declaration
inside it. -/
structure Proposal where
  private mk ::
  private decl : Lean.Declaration

/-- The worker's checked host and the bodyless book entries installed so far. A view
extension cannot be used as the real kernel in a formation or candidate check. -/
structure ViewPrefix where
  private mk ::
  private kernel : Kernel
  private cache : Codec.ViewEntries kernel.interface
  private host : Frozen
  private recursors : Lean.NameMap (Arena .declarations) := {}

def ViewPrefix.interface (p : ViewPrefix) : Frozen := p.kernel.interface

def ViewPrefix.start (host : Kernel) : ViewPrefix := ⟨host, .empty host.interface, host.interface, {}⟩

/-- The chapter's checked, serialized units. Each request can select its own subset. -/
def ViewPrefix.entries (p : ViewPrefix) : Codec.ViewEntries p.interface := p.cache

namespace Adapter
open Lean

/-- Who proposed a declaration that the kernel checks. -/
inductive Proposer where
  /-- A candidate in a live helper's reply. -/
  | live
  /-- A candidate in a submitted solution. -/
  | submitted
  /-- Arta's own record: an installation, a probe or an equation it built. -/
  | engine
  deriving BEq, Repr

/-- The kernel's fixed native limits, also used by the insertion margin controls. -/
def maxHeartbeats : Nat := Kernel.heartbeatLimit

def maxRecDepth : Nat := Kernel.recursionLimit

/-- A typing diagnostic can include expressions returned by the kernel. A query pays for
each one through its renderer before turning it into text. -/
private def classify {m : Type → Type} [Monad m] (render : Expr → m String) :
    Lean.Kernel.Exception → m (Except Limit Refusal)
  | .unknownConstant _ n => return .ok ⟨s!"unknown constant {n}"⟩
  | .alreadyDeclared _ n => return .ok ⟨s!"{n} already declared"⟩
  | .declTypeMismatch _ _ t => return .ok ⟨s!"declaration type mismatch: {← render t}"⟩
  | .declHasMVars _ n _ => return .ok ⟨s!"{n} has metavariables"⟩
  | .declHasFVars _ n _ => return .ok ⟨s!"{n} has free variables"⟩
  | .funExpected _ _ e => return .ok ⟨s!"function expected: {← render e}"⟩
  | .typeExpected _ _ e => return .ok ⟨s!"type expected: {← render e}"⟩
  | .letTypeMismatch _ _ n _ _ => return .ok ⟨s!"let type mismatch at {n}"⟩
  | .exprTypeMismatch _ _ e t => return .ok ⟨s!"type mismatch: {← render e} : {← render t}"⟩
  | .appTypeMismatch _ _ e f a =>
    return .ok ⟨s!"application type mismatch: {← render e}; function type {← render f}; argument type {← render a}"⟩
  | .invalidProj _ _ e => return .ok ⟨s!"invalid projection {← render e}"⟩
  | .thmTypeIsNotProp _ n t => return .ok ⟨s!"theorem {n} type is not a proposition: {← render t}"⟩
  | .other message => return .error (.engine message)
  | .deepRecursion | .excessiveMemory | .deterministicTimeout | .interrupted => return .error .exhausted

/-- Why an insertion gave no verdict, in words. -/
def limitCause : Limit → String
  | .exhausted => "the kernel reached its work limit"
  | .source m | .process m | .engine m => m

/-- The native controls also report which of the kernel's resource limits stopped a probe. -/
private def kernelCause : Lean.Kernel.Exception → String
  | .deepRecursion => "deep recursion"
  | .excessiveMemory => "excessive memory"
  | .deterministicTimeout => "deterministic timeout"
  | .interrupted => "interrupted"
  | ex => match classify (m := Id) toString ex with
    | .ok why => why.message
    | .error why => limitCause why

/-- The table: what a kernel exception means for a declaration that `proposer` proposed. Only a
submitted candidate can be refused. -/
private def failure {α : Type} (proposer : Proposer) (cause : Except Limit Refusal) : Result α :=
  match cause with
  | .error why => .unavailable why
  | .ok why =>
    match proposer with
    | .submitted => .refused why
    | .live | .engine => (Result.refused why).ofEngine

/-- Add a proposal to a checked environment under the fixed limits, keeping the kernel's exception
for `failure` or `classify`. -/
private def addDecl (k : Kernel) (p : Proposal) : Except Lean.Kernel.Exception Kernel :=
  (Kernel.query k.env p.decl).map fun env => {k with env}

/-- Insert a declaration that `proposer` proposed. -/
def insert (proposer : Proposer) (k : Kernel) (p : Proposal) : Result Kernel :=
  match addDecl k p with
  | .ok k => .ok k
  | .error ex => failure proposer (classify (m := Id) toString ex)

/-- Does the kernel accept a probe that Arta built? A typing error answers no. Any other kernel
error is no verdict, so reaching a limit never reads as a negative answer. -/
def accepts (k : Kernel) (probe : Proposal) : Except Limit Bool :=
  match addDecl k probe with
  | .ok _ => .ok true
  | .error ex => (classify (m := Id) toString ex).map fun _ => false

/-- The same combined depth limit applies to native terms and their universes as to arena
roots. In particular, the kernel's 24-bit universe depth cannot overflow. -/
private def nativeLevel {u : Nat} (ps : Vector Name u) (room : Nat) (l : ArtaEngine.Core.Level u) :
    Work Lean.Level := do
  let room + 1 := room | Work.exhausted
  Work.spend
  match l with
  | .zero => return .zero
  | .param i => return .param ps[i]
  | .succ a => return .succ (← nativeLevel ps room a)
  | .max a b => return .max (← nativeLevel ps room a) (← nativeLevel ps room b)
  | .imax a b => return .imax (← nativeLevel ps room a) (← nativeLevel ps room b)

private def matchesLevel {u : Nat} (ps : Vector Name u) :
    ArtaEngine.Core.Level u → Lean.Level → Work Bool
  | .zero, .zero => do Work.spend; return true
  | .param i, .param n => do Work.spend; return ps[i] == n
  | .succ l, .succ v => do Work.spend; matchesLevel ps l v
  | .max l r, .max v w | .imax l r, .imax v w => do
    Work.spend
    if ← matchesLevel ps l v then matchesLevel ps r w else return false
  | _, _ => do Work.spend; return false

private def binderInfo : Visibility → BinderInfo
  | .explicit => .default
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

/-- The exact height includes universes. A rebased constant may introduce a term
deeper than the wire cell it replaces. -/
private structure NativeTerm where
  expr : Expr
  height : Nat

private def makeNative (expr : Expr) (childHeight := 0) : Work NativeTerm := do
  if childHeight ≥ Codec.depthLimit then Work.exhausted else return ⟨expr, childHeight + 1⟩

private def nativeLayer {I : Frozen} {u : Nat} {s : Scope} (ps : Vector Name u) (room : Nat) :
    Layer I u Hint (fun _ => NativeTerm) s → Work NativeTerm
  | .var pos => do
    let i ← pos.offset
    if i + 1 ≥ 2^20 then Work.exhausted else makeNative (.bvar i)
  | .const g us => do
    let ls ← us.toArray.mapM (nativeLevel ps room)
    makeNative (.const g.header.name ls.toList) (ls.foldl (init := 0) fun h l => max h (l.depth + 1))
  | .sort l => do
    let v ← nativeLevel ps room l
    makeNative (.sort v) (v.depth + 1)
  | .lit (.nat n) => makeNative (.lit (.natVal n))
  | .lit (.str t) => makeNative (.lit (.strVal t))
  | .app f x => makeNative (.app f.expr x.expr) (max f.height x.height)
  | .proj g i b => makeNative (.proj g.header.name i.val b.expr) b.height
  | .bind k _ h d b =>
    let bi := binderInfo h.visibility
    makeNative (match k with
      | .lam => .lam h.name d.expr b.expr bi
      | .pi => .forallE h.name d.expr b.expr bi) (max d.height b.height)
  | .letE _ h flag t v b =>
    makeNative (.letE h.name t.expr v.expr b.expr flag) (max t.height (max v.height b.height))

private def nativeTree {I : Frozen} {u : Nat} {s : Scope} (ps : Vector Name u) (t : Tm I u s) :
    Work NativeTerm := go Codec.depthLimit t
where
  go {w : Scope} (room : Nat) (e : Tm I u w) : Work NativeTerm := do
    let room + 1 := room | Work.exhausted
    let layer ← e.installLayer
    nativeLayer ps room (← layer.mapM id (go room))

private def nativeTerm {I : Frozen} {u : Nat} {s : Scope} (ps : Vector Name u) (t : Tm I u s) :
    Work Expr := return (← nativeTree ps t).expr

private def originalTerm (a : Arena .declarations) (I : Frozen) (d : RecordView) (part : DeclPart) :
    Work Expr := do
  let ⟨u, t⟩ ← a.declaration I d.name part
  if h : d.levelParams.size = u then nativeTerm ⟨d.levelParams, h⟩ t
  else refuse s!"universe arity changed for {d.name}"

/-- A generated member's type or rule must have the export's kernel-record structure. Binder names and visibility are wire hints. The
fold on the source term bounds the comparison even when the kernel returned a larger term. -/
private def matchesNative {I : Frozen} {u : Nat} {s : Scope} (ps : Vector Name u) (t : Tm I u s)
    (actual : Expr) : Work Bool := do
  let check ← t.fold (C := fun _ => Expr → Work Bool) fun layer => do
    return fun e => do
      Work.spend
      match layer, e with
      | .var p, .bvar i => return (← p.offset) == i
      | .const g us, .const n ls =>
        unless g.header.name == n && us.size == ls.length do return false
        for (l,r) in us.toArray.toList.zip ls do
          unless ← matchesLevel ps l r do return false
        return true
      | .sort l, .sort m => matchesLevel ps l m
      | .lit (.nat n), .lit (.natVal v) => return n == v
      | .lit (.str n), .lit (.strVal v) => return n == v
      | .app f x, .app g y => if ← f g then x y else return false
      | .proj g i b, .proj n j c => if g.header.name == n && i.val == j then b c else return false
      | .bind .lam _ _ d b, .lam _ a c _ | .bind .pi _ _ d b, .forallE _ a c _ =>
        if ← d a then b c else return false
      | .letE _ _ flag d v b, .letE _ a w c flag' =>
        if flag == flag' && (← d a) && (← v w) then b c else return false
      | _, _ => return false
  check actual

private def checkedInsert (k : Kernel) (d : Lean.Declaration) : Work Kernel := do
  Work.spend
  match insert .engine k ⟨d⟩ with
  | .ok k => return k
  | .unavailable (.engine m) => Work.unavailable (.engine s!"installing {d.getTopLevelNames}: {m}")
  | .unavailable l => Work.unavailable l
  | .refused r => Work.unavailable (.engine r.message)

private def regular (h : Hints) : ReducibilityHints :=
  match h with
  | .opaque => .opaque
  | .abbrev => .abbrev
  | .regular n => .regular n.toUInt32

private def memberFields (a : Arena .declarations) (I : Frozen) (d : RecordView)
    (ci : ConstantInfo) : Work Bool := do
  let ps := d.levelParams
  match d.kind, ci with
    | .inductive p i nested all cs rec_ refl un, .inductInfo v =>
      pure (v.numParams == p && v.numIndices == i && v.numNested == nested && v.all == all.toList &&
        v.ctors == cs.toList && v.isRec == rec_ && v.isReflexive == refl && v.isUnsafe == un)
    | .constructor ind idx p f un, .ctorInfo v =>
      pure (v.induct == ind && v.cidx == idx && v.numParams == p && v.numFields == f && v.isUnsafe == un)
    | .recursor all p i m minors isK un rules, .recInfo v => do
      unless v.all == all.toList && v.numParams == p && v.numIndices == i && v.numMotives == m &&
          v.numMinors == minors && v.k == isK && v.isUnsafe == un && v.rules.length == rules.size do refuse s!"generated recursor metadata differs for {d.name}"
      let g ← I.resolve d.name
      if arity : ps.size = g.header.arity then
        let levels : Vector (ArtaEngine.Core.Level ps.size) ps.size := .ofFn .param
        for ((ctor, fields), rule, j) in rules.toList.zip (v.rules.zipIdx) do
          Work.spend
          unless ctor == rule.ctor && fields == rule.nfields do refuse s!"generated rule head differs for {d.name}, rule {j}"
          let defs : Reduction I ps.size [] := .ofArena a I
          let some rhs ← defs.installRule g (levels.cast arity) j | return false
          unless ← matchesNative ⟨ps,rfl⟩ rhs rule.rhs do
            refuse s!"generated rhs differs for {d.name} rule {j}"
        return true
      return false
    | .quotient q, .quotInfo v =>
      pure (v.kind == (match q with | .type => .type | .ctor => .ctor | .ind => .ind | .lift => .lift))
    | _, _ => pure false
private def checkMember (a : Arena .declarations) (I : Frozen) (k : Kernel) (d : RecordView) : Work Unit := do
  Work.spend
  let some ci := k.env.toKernelEnv.find? d.name | refuse s!"missing kernel member {d.name}"
  let ⟨u, t⟩ ← a.declaration I d.name .type
  let ps := d.levelParams
  unless ci.levelParams == ps.toList do refuse s!"generated universe parameters differ for {d.name}"
  if h : ps.size = u then
    unless ← matchesNative ⟨ps,h⟩ t ci.type do refuse s!"generated type differs for {d.name}"
  else refuse "generated arity differs"
  let same ← memberFields a I d ci
  unless same do refuse s!"generated record differs for {d.name}"

private def installUnit (a : Arena .declarations) (I : Frozen) (k : Kernel) (unit : Array Name) : Work Kernel := do
  Work.spend
  let some name := unit[0]? | refuse "empty declaration unit"
  for member in unit do
    Work.spend
    if GeneratedName.isEquation member then
      Work.engineFault s!"real equation {member} requires its checked definition"
  let d ← a.recordView name
  let constant : Work ConstantVal := do return ⟨name, d.levelParams.toList, ← originalTerm a I d .type⟩
  match d.kind with
  | .theorem _ | .opaque false _ | .postulate false =>
    checkedInsert k (.axiomDecl { (← constant) with isUnsafe := false })
  | .definition hints .safe all =>
    let val ← originalTerm a I d .transparentValue
    checkedInsert k (.defnDecl { (← constant) with value := val, hints := regular hints, safety := .safe, all := all.toList })
  | .inductive params _ nested all .. =>
    let mut types := #[]
    let mut names := #[]
    for n in all do
      let ind ← a.recordView n
      let .inductive _ _ _ _ ctors _ _ false := ind.kind | refuse s!"expected safe inductive {n}"
      let cs ← ctors.mapM fun c => do
        return { name := c, type := ← originalTerm a I (← a.recordView c) .type : Lean.Constructor }
      names := names ++ ctors
      types := types.push {name := n, type := ← originalTerm a I ind .type, ctors := cs.toList : Lean.InductiveType}
    Work.spend (nested + all.size + names.size + unit.size)
    let recursors := all.map (· ++ `rec) ++ (Array.range nested).map (fun i => (name ++ `rec).appendIndexAfter (i+1))
    let expected := all ++ names ++ recursors
    unless unit.size == expected.size && Std.HashSet.ofArray unit == Std.HashSet.ofArray expected do
      refuse s!"incomplete inductive unit {name}"
    let decl := Lean.Declaration.inductDecl d.levelParams.toList params types.toList false
    let registered := decl.getNames.map Lean.privateToUserName
    unless (Std.HashSet.ofList registered).size == registered.length do refuse s!"duplicate local name in unit {name}"
    let env ← checkedInsert k decl
    for n in unit do checkMember a I env (← a.recordView n)
    return env
  | .quotient q =>
    let env ← if q == .type then checkedInsert k .quotDecl else pure k
    checkMember a I env d
    return env
  | .postulate true | .opaque true _ | .definition _ _ _ => refuse s!"unsafe or partial declaration {name}"
  | .constructor .. | .recursor .. => refuse s!"orphan inductive member {name}"

end Adapter

/-- Select an already installed slot by its book roots. Scoped candidate terms
can mention only names whose cached records the worker actually receives. -/
def ViewPrefix.select (p : ViewPrefix) (seeds : Array Lean.Name) : Work ViewPrefix := do
  let ⟨signature, cache⟩ ← p.entries.selectSlot p.host seeds
  return ⟨{p.kernel with signature}, cache, p.host, p.recursors⟩

/-- Install a pinned host export in a fresh kernel environment. The returned interface comes
from the same records.

Checked, as each record enters the environment: that every axiom, theorem and opaque constant
states a well-formed type; the type and value of every definition; and every inductive unit,
whose constructors, recursors and computation rules must equal the ones the kernel generates.

Trusted: the proof of a theorem and the value of an opaque constant, and with them that a
theorem states a proposition. Neither body enters this environment, where each such constant is
its statement alone. The warrant is the export's provenance. `HostExport.read` admits only the
bytes that the build pinned: it reads an `Artifact`, which holds a file's bytes exactly, so no
other saved form of the export has the pinned digest. The engine's exporter wrote those bytes
from the pinned toolchain and library, whose compiler checked every one of those bodies. Core
does not check them again.

Trusted on the same warrant: the declarations that the toolchain kernel finds by name, such as
the types of literals, `Nat` arithmetic and quotients. They are the host's own: `Kernel.extend`,
the one way a declaration enters afterwards, refuses any name the pinned foundation declares.

Only the IO startup constructs an empty environment. All input-dependent work runs on the
caller's balance. -/
def Kernel.install (foundation : Foundation) (host : HostExport) (origin : Lean.Name → Origin)
    (transparent : Lean.Name → Bool) : IO (Work Kernel) := do
  try
    let empty ← Lean.mkEmptyEnvironment (trustLevel := 0)
    return Work.ofEngine do
      let a := host.records
      let I ← Frozen.ofArena a foundation origin transparent
      let full ← I.forInstallation
      let k ← (← a.units).foldlM (Adapter.installUnit a full) (Kernel.ofBase empty I a foundation)
      -- The kernel inserts quotient companions together and generates the recursors of a unit.
      -- Every generated name must also occur in the export.
      Work.spend a.declarations.size
      unless k.env.constants.toList.length == a.declarations.size do refuse "incomplete generated declarations"
      return k
  catch e => return Work.unavailable (.engine e.toString)

namespace Adapter
open Lean

private def probe {I : Frozen} {u : Nat} {s : Scope} (ctx : Ctx I u s) (ps : Vector Name u)
    (name : Name) (type value : Tm I u s) : Work Proposal := do
  let t ← nativeTerm ps (← ctx.close .type type)
  let v ← nativeTerm ps (← ctx.close .value value)
  return ⟨.defnDecl {name, levelParams := ps.toList, type := t, value := v, hints := .opaque, safety := .safe}⟩

/-- The natural sort at the fixed all-ones universe assignment. -/
private def atOnes {u : Nat} : ArtaEngine.Core.Level u → Work Nat
  | .zero => do Work.spend; return 0
  | .param _ => do Work.spend; return 1
  | .succ a => do Work.spend; return (← atOnes a) + 1
  | .max a b => do Work.spend; return max (← atOnes a) (← atOnes b)
  | .imax a b => do Work.spend; let n ← atOnes b; if n == 0 then return 0 else return max (← atOnes a) n

/-- Apply the same sort family under the specialized telescope. A let contributes its value to
closure and contributes no argument to the family. Positions count every binder, lets included. -/
private partial def applyFamily {I : Frozen} {s : Scope} (template : Tm I 0 s) (head : Expr)
    (depth : Nat) (params : List Nat) : Work Expr := do
  match ← template.installLayer with
  | .bind .lam _ h d b =>
    return .lam h.name (← nativeTerm #v[] d) (← applyFamily b head (depth+1) (depth :: params)) (binderInfo h.visibility)
  | .letE _ h flag t v b =>
    return .letE h.name (← nativeTerm #v[] t) (← nativeTerm #v[] v) (← applyFamily b head (depth+1) params) flag
  | .sort _ =>
    Work.spend params.length
    params.reverse.foldlM (fun f p => do
      Work.spend
      let i := depth - p - 1
      if i + 1 ≥ 2^20 then Work.exhausted else return .app f (.bvar i)) head
  | _ => refuse "invalid closed probe telescope"

private def freshProbe (k : Kernel) (stem : Name) : Work Name := do
  -- Each unsuccessful lookup names a different existing declaration.
  let mut n := 0
  repeat
    Work.spend
    let name := Name.num stem n
    unless (k.env.toKernelEnv.find? name).isSome do return name
    n := n + 1
  Work.exhausted

end Adapter

/-- The provisional kernel and the verified inventory use this one proposal recipe. A symbolic
data sort has two records. The second applies the first at the closed all-ones assignment. -/
def Kernel.formationProposals {u : Nat} {s : Scope} (k : Kernel) (ctx : Ctx k.interface u s)
    (domain : Tm k.interface u s) (cls : Class u) (value : Option (Tm k.interface u s)) :
    Work (Array Proposal) := Work.ofEngine do
  Work.spend u
  let ps : Vector Lean.Name u := .ofFn (fun i => .num `u i.val)
  let mut probes := #[]
  match cls with
  | .proposition =>
    probes := probes.push (← Adapter.probe ctx ps (← Adapter.freshProbe k `_isprop) (← Tm.build (.sort .zero)) domain)
  | .data l =>
    let target ← Tm.build (.sort l)
    match l with
    | .succ _ =>
      probes := probes.push (← Adapter.probe ctx ps (← Adapter.freshProbe k `_isdata) target domain)
    | _ =>
      let n ← Adapter.atOnes l
      if n == 0 then refuse "proposed data sort is zero at the all-ones assignment"
      let name ← Adapter.freshProbe k `_sort
      probes := probes.push (← Adapter.probe ctx ps name target domain)
      let ones : Vector (Level 0) u := .replicate u (.succ .zero)
      let template ← (← ctx.close .value (← Tm.build (.sort .zero))).instantiateLevels ones
      let body ← Adapter.applyFamily template (.const name (List.replicate u (.succ .zero))) 0 []
      -- Write an explicit successor numeral at the specialized leaf. The fixed assignment
      -- computes it even for max and imax, which need not reduce syntactically to a numeral.
      Work.spend n
      let numeral : Level u := Nat.rec .zero (fun _ l => Level.succ l) n
      let closedNumeral ← (← ctx.close .type (← Tm.build (.sort numeral))).instantiateLevels ones
      let actualType ← Adapter.nativeTerm #v[] closedNumeral
      let dataName ← Adapter.freshProbe k `_isdata
      probes := probes.push ⟨.defnDecl {
        name := dataName, levelParams := [], type := actualType, value := body, hints := .opaque, safety := .safe}⟩
  if let some v := value then
    probes := probes.push (← Adapter.probe ctx ps (← Adapter.freshProbe k `_definition) domain v)
  return probes

/-- Only the checked kernel of this interface can confirm formation. Each proposal sees the
successful insertions before it. The provisional records stay out of book lookup. -/
def Kernel.formation {u : Nat} {s : Scope} (k : Kernel) (ctx : Ctx k.interface u s) : Formation ctx :=
  ⟨fun d cls value => Work.ofEngine do
    let probes ← k.formationProposals ctx d cls value
    let mut env := k
    for p in probes do env ← Adapter.checkedInsert env p.decl⟩

namespace Adapter
open Lean

private def visibility : BinderInfo → Visibility
  | .default => .explicit
  | .implicit => .implicit
  | .strictImplicit => .strictImplicit
  | .instImplicit => .instImplicit

private def scopedLevel {u : Nat} (params : Std.HashMap Name (Fin u)) (room : Nat) (l : Lean.Level) :
    Work (ArtaEngine.Core.Level u) := do
  let room + 1 := room | Work.exhausted
  Work.spend
  match l with
  | .zero => return .zero
  | .param n =>
    let some i := params[n]? | Work.engineFault s!"undeclared universe parameter {n} in a presentation"
    return .param i
  | .succ a => return .succ (← scopedLevel params room a)
  | .max a b => return .max (← scopedLevel params room a) (← scopedLevel params room b)
  | .imax a b => return .imax (← scopedLevel params room a) (← scopedLevel params room b)
  | .mvar _ => Work.engineFault "universe metavariable in a presentation"

/-- Read a kernel term at the exact interface, universe frame and local scope that own it.
Binder hints survive the crossing. A new internal binder is identified by its expansion path. -/
private def scopedTermIn {u : Nat} (I : Frozen) (ps : Vector Name u) (owner : Name) (s : Scope) (term : Expr) :
    Work (Tm I u s) := do
  let params ← Work.forRange u ({} : Std.HashMap Name (Fin u)) fun i names => do
    Work.spend
    if names.contains ps[i] then Work.engineFault "duplicate universe parameter in a presentation"
    return .yield (names.insert ps[i] i)
  read params Codec.depthLimit s [] term
where
  read (params : Std.HashMap Name (Fin u)) (room : Nat) (scope : Scope) (path : List Nat) (e : Expr) :
      Work (Tm I u scope) := do
    let room + 1 := room | Work.exhausted
    Work.spend
    let sub := fun edge => read params room scope (edge :: path)
    let id := BinderId.made owner `viewForm path
    match e with
    | .bvar i =>
      let ⟨_, pos⟩ ← At.lookup scope i
      Tm.build (.var pos)
    | .const n ls =>
      let levels ← Work.forWorklist ls #[] fun l rest acc =>
        return (rest, acc.push (← scopedLevel params room l))
      Tm.global n levels
    | .sort l => Tm.build (.sort (← scopedLevel params room l))
    | .lit (.natVal n) => Tm.build (.lit (.nat n))
    | .lit (.strVal s) => Tm.build (.lit (.str s))
    | .app f a => Tm.build (.app (← sub 0 f) (← sub 1 a))
    | .proj n field base =>
      let g ← I.resolve n
      if h : field < g.header.fields.getD 0 then Tm.build (.proj g ⟨field, h⟩ (← sub 0 base))
      else Work.engineFault s!"projection outside {n} in a presentation"
    | .lam n d b bi | .forallE n d b bi =>
      Tm.build (.bind (if e.isLambda then .lam else .pi) id ⟨n, visibility bi⟩ (← sub 0 d)
        (← read params room (id :: scope) (1 :: path) b))
    | .letE n t v b flag =>
      Tm.build (.letE id {name := n} flag (← sub 0 t) (← sub 1 v)
        (← read params room (id :: scope) (2 :: path) b))
    | .fvar _ | .mvar _ | .mdata .. => Work.engineFault "open or annotated kernel term in a presentation"

private def scopedTerm {u : Nat} (I : Frozen) (ps : Vector Name u) (owner : Name) (term : Expr) :=
  scopedTermIn I ps owner [] term

private def levelWeight (room : Nat) (l : Lean.Level) : Work Nat := do
  let room + 1 := room | Work.exhausted
  Work.spend
  match l with
  | .succ a => return 1 + (← levelWeight room a)
  | .max a b | .imax a b => return 1 + (← levelWeight room a) + (← levelWeight room b)
  | .zero | .param _ => return 1
  | .mvar _ => Work.engineFault "universe metavariable in a kernel query"

private def levelsWeight (room : Nat) (ls : List Lean.Level) : Work Nat :=
  Work.forWorklist ls 0 fun l rest w => return (rest, w + (← levelWeight room l))

/-- Price occurrences, including universe trees. The explicit worklist bounds its own stack
even for a large or highly shared kernel result. The preorder also supplies the universe
instances of a book symbol in the order used for equation transport. -/
private def inspectExpr {α : Type} (e : Expr) (initial : α)
    (constant : α → Name → List Lean.Level → Work α) : Work (α × Nat) :=
  Work.forWorklist [(e, Codec.depthLimit)] (initial, 0) fun (node, room) rest (acc, weight) => do
    let room + 1 := room | Work.exhausted
    let w := weight + 1
    match node with
    | .app f a | .lam _ f a _ | .forallE _ f a _ => return ((f, room) :: (a, room) :: rest, acc, w)
    | .letE _ t v b _ => return ((t, room) :: (v, room) :: (b, room) :: rest, acc, w)
    | .proj _ _ b => return ((b, room) :: rest, acc, w)
    | .const n ls =>
      let lw ← levelsWeight room ls
      return (rest, ← constant acc n ls, w + lw)
    | .sort l => return (rest, acc, w + (← levelWeight room l))
    | .bvar _ | .fvar _ | .lit _ => return (rest, acc, w)
    | .mvar _ | .mdata .. => Work.engineFault "metavariable or metadata in a kernel query"

private def exprWeight (e : Expr) : Work Nat := do
  return (← inspectExpr e () fun _ _ _ => pure ()).2

private def levelsAt (e : Expr) (symbol : Name) : Work (List (List Lean.Level)) := do
  let (instances, _) ← inspectExpr e [] fun found n ls => do
    if n != symbol then return found
    for prior in found do
      -- Comparing with each distinct prior instance can visit all of ls again.
      discard <| levelsWeight Codec.depthLimit ls
      Work.spend
      if ls == prior then return found
    return ls :: found
  return instances

private structure FormContext where
  locals : LocalContext := {}
  /-- The total size of the local types and let values available to a query. -/
  weight : Nat := 0

private def queryResult {α : Type} (atName : Name) (answer : Except Lean.Kernel.Exception α) : Work α :=
  match answer with
  | .ok v => pure v
  | .error ex => do
    let cause ← classify (fun e => do discard <| exprWeight e; return toString e) ex
    match failure (α := α) .engine cause with
    | .unavailable (.engine why) => Work.engineFault s!"forming {atName}: {why}"
    | .unavailable l => Work.unavailable l
    | .refused r => Work.engineFault r.message
    | .ok v => pure v

-- Charge the operands and the local telescope before closing a bounded kernel probe.
private def checkType (k : Kernel) (ctx : FormContext) (e : Expr) (function := false) :
    Work (Except Lean.Kernel.Exception Expr) := do
  discard <| exprWeight e
  Work.spend (1 + ctx.weight)
  match Kernel.observeType k.env ctx.locals e function with
  | .error ex => return .error ex
  | .ok answer =>
    if answer.2.2.hasFVar then
      let weight ← exprWeight answer.2.2
      Work.spend (weight + answer.1.size)
    return .ok (Kernel.reopenType answer)

private def defEq (k : Kernel) (ctx : FormContext) (owner : Name) (a b : Expr) : Work Bool := do
  discard <| exprWeight a
  discard <| exprWeight b
  Work.spend (1 + ctx.weight)
  queryResult owner (Kernel.equalTypes k.env ctx.locals a b)

/-- Only these typing errors can call for an equation. An unknown constant or a stopped
kernel cannot be treated as a failed trial, even inside a proposed congruence family. -/
private def forms (k : Kernel) (ctx : FormContext) (owner : Name) (e : Expr) : Work Bool := do
  match ← checkType k ctx e with
  | .error (.funExpected ..) | .error (.typeExpected ..) | .error (.letTypeMismatch ..)
  | .error (.exprTypeMismatch ..) | .error (.appTypeMismatch ..) | .error (.invalidProj ..) => return false
  | answer => discard <| queryResult owner answer; return true

private structure ConversionStep where
  before : Expr
  after : Expr
  equality : Expr

private def closeBinder (body x : Expr) : Work Expr := do
  discard <| exprWeight body
  return body.abstract #[x]

private def openBinder (body value : Expr) : Work Expr := do
  discard <| exprWeight body
  -- A fresh local or the right side of a global equation is closed with respect to bvars.
  -- Inserting it beneath another binder therefore takes no lifting traversal.
  if value.hasLooseBVars then Work.engineFault "open replacement in a presentation"
  return body.instantiate1 value

/-- Reduce the head spine and select fields only from the owning constructor.
Every substitution sees a term already charged by its occurrence count. -/
private def contractHead (k : Kernel) (e : Expr) : Work Expr := do
  discard <| exprWeight e
  let e := e.headBeta
  discard <| exprWeight e
  let .proj family i base := e.getAppFn | return e
  let base := base.headBeta
  discard <| exprWeight base
  let .const name _ := base.getAppFn | return e
  let some (.ctorInfo ctor) := k.env.find? name | return e
  unless ctor.induct == family do return e
  let some field := base.getAppArgs[ctor.numParams + i]? | return e
  let selected := mkAppN field e.getAppArgs
  discard <| exprWeight selected
  return selected.headBeta

/-- Contract beta redexes and fields of actual constructors. A named definition
stays opaque here, including a dictionary passed whole to a bracket theorem. -/
private def compact (k : Kernel) : Nat → Expr → Work Expr
  | 0, _ => Work.exhausted
  | n+1, e => do
    Work.spend
    let visit := compact k n
    match e with
    | .app f x => contractHead k (.app (← visit f) (← visit x))
    | .proj name i b => contractHead k (.proj name i (← visit b))
    | .lam name t b bi => return .lam name (← visit t) (← visit b) bi
    | .forallE name t b bi => return .forallE name (← visit t) (← visit b) bi
    | .letE name t v b nd => return .letE name (← visit t) (← visit v) (← visit b) nd
    | .bvar _ | .fvar _ | .const .. | .sort _ | .lit _ => return e
    | .mvar _ | .mdata .. => Work.engineFault "metavariable or metadata in a presentation"

private def rewriteType? (k : Kernel) (ctx : FormContext) (symbol equation : Name)
    (ls : List Lean.Level) (type : Expr) (sort : Lean.Level) (fieldsOnly := false) : Work (Option ConversionStep) := do
  let eqn := mkConst equation ls
  let statement ← queryResult equation (← checkType k ctx eqn)
  let .app (.app (.app (.const ``Eq [u]) domain) lhs) rhs := statement
    | Work.engineFault s!"expected a whole-value equation at {equation}"
  discard <| exprWeight lhs
  unless lhs == mkConst symbol ls do Work.engineFault s!"wrong equation owner at {equation}"
  let weight ← exprWeight type
  if !fieldsOnly && type == lhs then return some ⟨type, rhs, eqn⟩
  Work.spend weight
  let hole := mkFVar ⟨`Arta.ViewSymbol⟩
  let marked := type.replace fun e =>
    if !fieldsOnly then if e == lhs then some hole else none
    else match e with
      | .proj family index base =>
        if base.getAppFn == lhs then some (.proj family index (mkAppN hole base.getAppArgs)) else none
      | _ => none
  if fieldsOnly && marked == type then
    return some ⟨type, type, mkApp2 (mkConst ``Eq.refl [sort.succ]) (mkSort sort) type⟩
  let body ← closeBinder marked hole
  let family := mkLambda `symbol .default domain body
  let proof := mkAppN (mkConst ``congrArg [u, sort.succ]) #[domain, mkSort sort, lhs, rhs, family, eqn]
  unless ← forms k ctx equation proof do return none
  return some ⟨type, ← openBinder body rhs, proof⟩

private def transport (k : Kernel) (ctx : FormContext) (owner : Name)
    (rules : Array (Global k.interface × Global k.interface))
    (value expected : Expr) : Work Expr := do
  let mut actual ← queryResult owner (← checkType k ctx value)
  if ← defEq k ctx owner actual expected then return value
  let .sort sort ← queryResult owner (← checkType k ctx (.forallE .anonymous expected expected .default)) | Work.engineFault s!"expected a type at {owner}"
  let mut goal := expected
  let mut forward := value
  let mut backward := []
  for (bookSymbol, bookEquation) in rules do
    Work.spend
    let symbol := bookSymbol.header.name
    let equation := bookEquation.header.name
    for ls in ← levelsAt goal symbol do
      if let some step ← rewriteType? k ctx symbol equation ls goal sort then
        backward := step :: backward
        goal := step.after
    if ← defEq k ctx owner actual goal then break
    for ls in ← levelsAt actual symbol do
      if let some step ← rewriteType? k ctx symbol equation ls actual sort then
        forward := mkApp4 (mkConst ``Eq.mp [sort]) step.before step.after step.equality forward
        actual := step.after
    if ← defEq k ctx owner actual goal then break
  unless ← defEq k ctx owner actual goal do Work.engineFault s!"no checked equation transport at {owner}"
  backward.foldlM (init := forward) fun v step => do
    Work.spend
    return mkApp4 (mkConst ``Eq.mpr [sort]) step.before step.after step.equality v

/-- Descend only after the enclosing term has failed its trial. An opened body differs from
the original subtree only by replacing variables with fresh locals. Each recursive call is
on a child; the depth limit and the shared balance also apply to the repairs it constructs. -/
private def repair (k : Kernel) (rules : Array (Global k.interface × Global k.interface)) (owner : Name)
    (room : Nat) (ctx : FormContext) (e : Expr) : Work Expr := do
  let room + 1 := room | Work.exhausted
  Work.spend
  let visit (c : FormContext) (child : Expr) : Work Expr := do
    if ← forms k c owner child then return child
    repair k rules owner room c child
  let id : FVarId := ⟨.num `Arta.Binder ctx.locals.numIndices⟩
  let x := mkFVar id
  match e with
  | .app f a =>
    let f ← visit ctx f
    let a ← visit ctx a
    let .forallE _ dom _ _ ← queryResult owner (← checkType k ctx f true) | Work.engineFault s!"expected a function at {owner}"
    return .app f (← transport k ctx owner rules a dom)
  | .lam n t b bi | .forallE n t b bi =>
    let t ← visit ctx t
    let localWeight ← exprWeight t
    let nested := ⟨ctx.locals.mkLocalDecl id n t bi, ctx.weight + localWeight + 1⟩
    let body ← closeBinder (← visit nested (← openBinder b x)) x
    return if e.isLambda then .lam n t body bi else .forallE n t body bi
  | .letE n t v b flag =>
    let t ← visit ctx t
    let v ← transport k ctx owner rules (← visit ctx v) t
    let localWeight := (← exprWeight t) + (← exprWeight v)
    -- The kernel opens both let forms with a value. Keep the elaborator's hint on reclosure.
    let nested := ⟨ctx.locals.mkLetDecl id n t v, ctx.weight + localWeight + 1⟩
    return .letE n t v (← closeBinder (← visit nested (← openBinder b x)) x) flag
  | .proj n i b => return .proj n i (← visit ctx b)
  | _ => Work.engineFault s!"ill-typed atomic term at {owner}"


/-- Apply just the equations selected by the reader. A later accessor can expose
a field of an earlier dictionary. The declaration order bounds the number of passes. -/
private def forwardType (k : Kernel) (ctx : FormContext) (rules : Array (Global k.interface × Global k.interface))
    (fields : NameSet) (sort : Lean.Level) (type : Expr) : Work (Expr × List ConversionStep) := do
  let mut current := type
  let mut steps := []
  for _ in [:rules.size + 2] do
    Work.spend
    let mut changed := false
    for (g, eq) in rules do
      Work.spend
      for ls in ← levelsAt current g.header.name do
        let some step ← rewriteType? k ctx g.header.name eq.header.name ls current sort (fields.contains g.header.name)
          | Work.engineFault s!"cannot normalize the field of {g.header.name}"
        if step.after == current then continue
        let next ← compact k Codec.depthLimit step.after
        unless ← defEq k ctx g.header.name step.after next do
          Work.engineFault s!"accessor contraction changed the type at {g.header.name}"
        steps := {step with after := next} :: steps
        current := next
        changed := true
    if !changed then return (current, steps)
  Work.engineFault "projection normalization exhausted the declaration graph"

private def forwardOperand (k : Kernel) (rules : Array (Global k.interface × Global k.interface))
    (fields : NameSet) (ctx : FormContext) : Nat → Expr → Expr → Work Expr
  | 0, _, value => do
    if value.isFVar then return value
    let type ← queryResult `operand (← checkType k ctx value)
    let .sort sort ← queryResult `operand (← checkType k ctx (.forallE .anonymous type type .default))
      | Work.engineFault "expected a type for the closer operand"
    let (_, steps) ← forwardType k ctx rules fields sort type
    Work.spend steps.length
    return steps.foldr (init := value) fun step v => mkApp4 (mkConst ``Eq.mp [sort]) step.before step.after step.equality v
  | n+1, header, value => do
    Work.spend
    let id : FVarId := ⟨.num `Arta.Binder ctx.locals.numIndices⟩
    let x := mkFVar id
    match header, value with
    | .forallE name type body bi, .lam _ _ operand _ =>
      let nested := ⟨ctx.locals.mkLocalDecl id name type bi, ctx.weight + (← exprWeight type) + 1⟩
      let b ← forwardOperand k rules fields nested n (← openBinder body x) (← openBinder operand x)
      return .lam name type (← closeBinder b x) bi
    | .letE name type v body nd, .letE _ _ _ operand _ =>
      let nested := ⟨ctx.locals.mkLetDecl id name type v, ctx.weight + (← exprWeight type) + (← exprWeight v) + 1⟩
      let b ← forwardOperand k rules fields nested n (← openBinder body x) (← openBinder operand x)
      return .letE name type v (← closeBinder b x) nd
    | _, _ => Work.engineFault "the operand and the claim have different telescopes"

end Adapter

set_option genSizeOf false in
/-- One witness as a scoped term and as the corresponding native expression. Only
the adapter can construct the pair. Its lifetime is one reply. -/
structure WitnessTerm (I : Frozen) (u : Nat) (s : Scope) where
  private mk ::
  term : Tm I u s
  private native : Adapter.NativeTerm
  private frame : Vector Lean.Name u
  private compile : Vector Lean.Name u → Work Adapter.NativeTerm

namespace WitnessTerm
open Lean (Name)

private def parameters (u : Nat) : Work (Vector Name u) := do
  Work.spend u
  return .ofFn fun i => .num `u i.val

private def ofTermWith {I : Frozen} {u : Nat} {s : Scope} (ps : Vector Name u) (t : Tm I u s) :
    Work (WitnessTerm I u s) := do
  return ⟨t, ← Adapter.nativeTree ps t, ps, fun frame => Adapter.nativeTree frame t⟩

private def nativeIn {I : Frozen} {u : Nat} {s : Scope} (w : WitnessTerm I u s) (ps : Vector Name u) :
    Work Adapter.NativeTerm := do
  Work.spend u
  if w.frame == ps then return w.native
  w.compile ps

/-- Compile an ordinary trusted term when it joins a decoded witness. -/
def ofTerm {I : Frozen} {u : Nat} {s : Scope} (t : Tm I u s) : Work (WitnessTerm I u s) := do
  ofTermWith (← parameters u) t

private def layer {I : Frozen} {u : Nat} {s : Scope} (ps : Vector Name u)
    (t : Layer I u Hint (WitnessTerm I u) s) : Work (WitnessTerm I u s) := do
  return ⟨← Tm.build (← t.mapM id (fun c => pure c.term)),
    ← Adapter.nativeLayer ps Codec.depthLimit (← t.mapM id (fun c => pure c.native)), ps,
    fun frame => do Adapter.nativeLayer frame Codec.depthLimit (← t.mapM id (·.nativeIn frame))⟩

private def rebaseLayer {I J : Frozen} {u : Nat} {s : Scope} (ps : Vector Name u)
    (names : Rebase I J u []) : Layer I u Hint (WitnessTerm J u) s → Work (WitnessTerm J u s)
  | .const g us => do
    let closed ← names.const g us
    return ⟨← closed.thin (fun {_} (i : At _ []) => nomatch i), ← Adapter.nativeTree ps closed, ps, fun frame => Adapter.nativeTree frame closed⟩
  | .var pos => layer ps (.var pos)
  | .sort l => layer ps (.sort l)
  | .lit v => layer ps (.lit v)
  | .app f x => layer ps (.app f x)
  | .bind k b h d body => layer ps (.bind k b h d body)
  | .letE id h flag t v b => layer ps (.letE id h flag t v b)
  | .proj g i b => do
    let ⟨h, same⟩ ← names.owner g
    layer ps (.proj h (i.cast same.symm) b)

/-- The cache belongs to this one decoding under this interface, renaming and
universe frame. Sibling binder occurrences get distinct scopes. -/
def decode {I J : Frozen} (a : Arena .witness) (ps : Array Name) (owner : Name) (kind : WitnessKind)
    (s : Scope) (root : Fin a.termCount) (names : Rebase I J ps.size []) : Work (WitnessTerm J ps.size s) := do
  let read (frame : Vector Name ps.size) := a.foldWitness I ps owner kind s root (rebaseLayer frame names)
  let w ← read ps.toVector
  -- The source universes and scope stay fixed. Only their native spellings change.
  return {w with compile := fun frame => do return (← read frame).native}


private def keepLocal {x : BinderId} {outer : Scope} : {s : Scope} → At x s → Work (At x (s ++ outer))
  | _, .here => pure .here
  | _, .there i => do Work.spend; return .there (← keepLocal i)

private def olderLocal {x : BinderId} {outer : Scope} (i : At x outer) :
    (s : Scope) → Work (At x (s ++ outer))
  | [] => pure i
  | _ :: rest => do Work.spend; return .there (← olderLocal i rest)

/-- Interpret an auxiliary at its actual universes, under the earlier auxiliary
lets. Incoming indices are still decoded in the wire scope alone. Only the
renaming of an ordinal can reference the older let telescope. -/
def specialize {I J : Frozen} {u : Nat} (a : Arena .witness) (ps : Array Name)
    (owner : Name) (root : Fin a.termCount) (outer : Scope) (levels : Vector (Level u) ps.size)
    (names : Rebase I J u outer) : Work (WitnessTerm J u outer) := do
  let nativeParams ← parameters u
  let node (frame : Vector Name u) {s : Scope} (v : Layer I ps.size Hint (fun w => WitnessTerm J u (w ++ outer)) s) :
      Work (WitnessTerm J u (s ++ outer)) := do
    match v with
    | .const g us =>
      let term ← names.const g (← us.mapM (·.instantiate levels))
      let term ← term.thin fun i => olderLocal i s
      ofTermWith frame term
    | .sort l => layer frame (.sort (← l.instantiate levels))
    | .var i => layer frame (.var (← keepLocal i))
    | .lit n => layer frame (.lit n)
    | .proj g i b =>
      let ⟨h, fields⟩ ← names.owner g
      layer frame (.proj h (i.cast fields.symm) b)
    | .app f x => layer frame (.app f x)
    | .bind k b h d body => layer frame (.bind k b h d body)
    | .letE b h flag t value body => layer frame (.letE b h flag t value body)
  let read (frame : Vector Name u) := a.foldWitness (C := fun s => WitnessTerm J u (s ++ outer))
    I ps owner .closer [] root (@node frame)
  let w ← read nativeParams
  return {w with compile := fun frame => do return (← read frame).native}

def closeLet {I : Frozen} {u : Nat} {s : Scope} (id : BinderId) (hint : Name)
    (type value : WitnessTerm I u s) (body : WitnessTerm I u (id :: s)) : Work (WitnessTerm I u s) := do
  let ps := type.frame
  let align {w : Scope} (c : WitnessTerm I u w) : Work (WitnessTerm I u w) := do
    return {c with native := ← c.nativeIn ps, frame := ps}
  layer ps (.letE id {name := hint} false type (← align value) (← align body))

/-- Abstract the open witness over the checked claim's own telescope. The
body receives its actual scope, including binder identities refreshed by the
view. Shared subterms are compiled once in that scope. -/
def underClaim {I : Frozen} {u : Nat} (claim : Tm I u []) (binders : Nat)
    (body : ∀ {s : Scope}, Tm I u s → Work (WitnessTerm I u s)) : Work (WitnessTerm I u []) :=
  go claim binders
where
  go {s : Scope} (term : Tm I u s) : Nat → Work (WitnessTerm I u s)
    | 0 => body term
    | n+1 => do
      match ← term.installLayer with
      | .bind .pi id hint domain inner =>
        let compiled ← go inner n
        layer compiled.frame (.bind .lam id hint (← ofTermWith compiled.frame domain) compiled)
      | .letE id hint flag type value inner =>
        let compiled ← go inner n
        layer compiled.frame (.letE id hint flag (← ofTermWith compiled.frame type)
          (← ofTermWith compiled.frame value) compiled)
      | _ => Work.engineFault "the presented claim does not bind the formed context"

end WitnessTerm

/-- Check the closed proof (including its local auxiliary lets) at the fixed claim in this
signature. The provisional theorem is discarded. Only a submitted typing error is a refusal. -/
private def Kernel.checkNativeCandidate {u : Nat} (k : Kernel) (proposer : Adapter.Proposer)
    (subject : Lean.Name) (ps : Vector Lean.Name u) (type proof : Lean.Expr) : Work Unit := do
  Work.spend
  let name ← Adapter.freshProbe k `_arta_candidate
  let decl := Lean.Declaration.thmDecl {name, levelParams := ps.toList, type, value := proof}
  match Adapter.addDecl k ⟨decl⟩ with
  | .ok _ => return ()
  | .error ex =>
    -- The reader allocated this theorem's name. Report it for a typing error without
    -- rendering the worker's term. Resource and engine limits retain their original causes.
    let cause := (Adapter.classify (m := Id) (fun _ => "") ex).map fun _ =>
      ⟨s!"kernel: the kernel rejects theorem {subject} at its declared type"⟩
    match Adapter.failure (α := Unit) proposer cause with
    | .ok _ => return ()
    | .refused why => refuse why.message
    | .unavailable why => Work.unavailable why

def Kernel.checkCandidate {u : Nat} (k : Kernel) (proposer : Adapter.Proposer)
    (claim value : Tm k.interface u []) (subject : Lean.Name := `_arta_candidate) : Work Unit := do
  let ps ← WitnessTerm.parameters u
  k.checkNativeCandidate proposer subject ps (← Adapter.nativeTerm ps claim) (← Adapter.nativeTerm ps value)

/-- Check the already compiled witness without expanding its shared proof. -/
def Kernel.checkWitness {u : Nat} (k : Kernel) (proposer : Adapter.Proposer)
    (claim : Tm k.interface u []) (value : WitnessTerm k.interface u [])
    (subject : Lean.Name := `_arta_candidate) : Work Unit := do
  let ps := value.frame
  k.checkNativeCandidate proposer subject ps (← Adapter.nativeTerm ps claim) value.native.expr

def ViewPrefix.checkWitness {u : Nat} (p : ViewPrefix) (proposer : Adapter.Proposer)
    (claim : Tm p.interface u []) (value : WitnessTerm p.interface u [])
    (subject : Lean.Name := `_arta_candidate) : Work Unit :=
  p.kernel.checkWitness proposer claim value subject

/-- Check a closed candidate before readback into the real signature. -/
def ViewPrefix.checkCandidate {u : Nat} (p : ViewPrefix) (proposer : Adapter.Proposer)
    (claim value : Tm p.interface u []) (subject : Lean.Name := `_arta_candidate) : Work Unit :=
  p.kernel.checkCandidate proposer claim value subject

/-- Present a closed term in this prefix. Each pair is a bodyless symbol and its whole-value
equation, in reverse declaration order. Preserve a term that already checks, including its
binder identities. Recheck every repaired result before reading it back into the same interface. -/
def ViewPrefix.form {u : Nat} (p : ViewPrefix) (rules : Array (Global p.interface × Global p.interface))
    (owner : Lean.Name) (term : Tm p.interface u []) : Work (Tm p.interface u []) := Work.ofEngine do
  Work.spend u
  let ps : Vector Lean.Name u := .ofFn fun i => .num `u i.val
  let e ← Adapter.nativeTerm ps term
  if ← Adapter.forms p.kernel {} owner e then return term
  let formed ← Adapter.repair p.kernel rules owner Codec.depthLimit {} e
  discard <| Adapter.queryResult owner (← Adapter.checkType p.kernel {} formed)
  Adapter.scopedTerm p.interface ps owner formed

/-- The original claim and its presentation after applying the slot's selected
accessors. Only the adapter builds the inverse from its checked equations. -/
structure ForwardClaim (I : Frozen) (u : Nat) where
  private mk ::
  original : Tm I u []
  type : Tm I u []
  recover? : Option (Tm I u [] → Work (Tm I u []))

def ForwardClaim.unchanged {I : Frozen} {u : Nat} (type : Tm I u []) : ForwardClaim I u :=
  ⟨type, type, none⟩

def ViewPrefix.forwardClaim {u : Nat} (p : ViewPrefix) (rules : Array (Global p.interface × Global p.interface))
    (fields : Lean.NameSet) (type : Tm p.interface u []) : Work (ForwardClaim p.interface u) := Work.ofEngine do
  if rules.isEmpty then return .unchanged type
  let ps ← WitnessTerm.parameters u
  let e ← Adapter.nativeTerm ps type
  let (after, steps) ← Adapter.forwardType p.kernel {} rules fields .zero e
  if steps.isEmpty then return .unchanged type
  let next ← Adapter.scopedTerm p.interface ps `goal after
  return ⟨type, next, some fun proof => do
    let v ← Adapter.nativeTerm ps proof
    let restored ← steps.foldlM (init := v) fun acc step => do
      Work.spend
      return Lean.mkApp4 (Lean.mkConst ``Eq.mpr [.zero]) step.before step.after step.equality acc
    Adapter.scopedTerm p.interface ps `goal restored⟩

def ViewPrefix.forwardOperand {u : Nat} (p : ViewPrefix) (rules : Array (Global p.interface × Global p.interface))
    (fields : Lean.NameSet) (locals : Nat) (claim value : Tm p.interface u []) : Work (Tm p.interface u []) := Work.ofEngine do
  if rules.isEmpty then return value
  let ps ← WitnessTerm.parameters u
  let term ← Adapter.forwardOperand p.kernel rules fields {} locals (← Adapter.nativeTerm ps claim) (← Adapter.nativeTerm ps value)
  Adapter.scopedTerm p.interface ps `operand term

/-- Install an ordered chapter on the caller's shaping balance. Each projected unit sees its
predecessors. Only a completed prefix supplies the cached entries to subsequent slots. -/
def ViewPrefix.installChapter {α : Type} (host : Kernel) (units : Array α)
    (install : ViewPrefix → α → Work ViewPrefix) : Work ViewPrefix := Work.ofEngine do
  let mut p := ViewPrefix.start host
  for unit in units do
    Work.spend
    p ← install p unit
  return p

/-- Metadata of a declaration in the installed export. The projection reads a
whole inductive unit from the same arena used to install its real kernel. -/
def Kernel.baseRecord (k : Kernel) (name : Lean.Name) : Work RecordView := k.base.recordView name

/-- Universe binders of the checked declaration, including members introduced
by a written heading after the base export was installed. -/
def Kernel.levelParameters (k : Kernel) (name : Lean.Name) : Work (Array Lean.Name) := do
  Work.spend
  let some ci := k.env.find? name | Work.engineFault s!"absent checked declaration {name}"
  Work.forWorklist ci.levelParams #[] fun level rest levels => pure (rest, levels.push level)

/-- The checked host supplies transparent definitions and host computation rules.
Each book recursor uses its own checked family record. The verifier has already
moved a restricted leaf into the full slot interface, including its ordinal names. -/
def ViewPrefix.reduction (p : ViewPrefix) (J : Frozen) {u : Nat} : Reduction J u [] :=
  .ofView p.kernel.base J p.recursors

/-- Inspect the type or transparent value of a declaration in the installed prefix. A generated
term retains the interface in which it was checked. Every global it uses is checked again by the
inclusion as the term moves into this prefix. -/
def Kernel.declaration (k : Kernel) (name : Lean.Name) (part : DeclPart) :
    Work ((u : Nat) × Tm k.interface u []) := do
  Work.spend
  let some member := k.members.find? name | return ← k.base.declaration k.interface name part
  let term ← match part with
    | .type => pure member.type
    | .transparentValue => match member.value with
      | some value => pure value
      | none => refuse s!"no transparent value for {name}"
  return ⟨member.u, ← Work.ofEngine (term.rebase (.inclusion member.prefixInterface k.interface) (fun pos => pure pos))⟩

/-- A shaper follows a theorem's signature, and a definition's signature and
body. Exported declarations retain their arena indices. A written heading has
its checked type and value in the real chapter instead. -/
def Kernel.unitReferences (k : Kernel) (n : Lean.Name) : Work (Array Lean.Name) := do
  let d ← k.interface.resolve n
  let body := d.header.kind == .definition
  if (k.members.find? n).isNone then
    return ← k.base.references n (if body then .whole else .signature)
  let ⟨_, type⟩ ← k.declaration n .type
  let refs := (← type.references).globals
  if !body then return refs
  let ⟨_, value⟩ ← k.declaration n .transparentValue
  return refs ++ (← value.references).globals

/-- Unfold the transparent definitions and recursor rules of this installed prefix. -/
def Kernel.reduction (k : Kernel) {u : Nat} {s : Scope} : Reduction k.interface u s :=
  .ofDeclarations k.base k.interface k.declaration

private def MemberSite.source? {p : ExtensionPurpose} : MemberSite p → Option Slice
  | .range s _ => some s.source
  | .heading s _ => some s.source
  | .auxiliary .. | .equation .. | .closerResult .. => none

/-- The original written heading or range occurrence that introduced a chapter member. -/
def Kernel.declarationSource (k : Kernel) (name : Lean.Name) : Work (Option Slice) := do
  Work.spend
  return (k.members.find? name).bind fun record => record.site.2.source?

/-- A span as its author finds it: the bytes of the file as saved, which a byte-order mark and
CR LF line endings shift from the kept text's. Every span in a message goes through here. -/
private def Slice.location (s : Slice) :=
  let (start, stop) := s.source.fileSpan s.start s.stop
  s!"bytes [{start},{stop})"

private def MemberSite.origin {p : ExtensionPurpose} : MemberSite p → Origin
  | .range s _ => .book s.book s.chapter s.declaration
  | .heading s _ => .book s.book s.chapter s.declaration
  | .auxiliary .. | .closerResult .. => .slot
  | .equation owner ordinal => .equation owner.book owner.chapter owner.declaration ordinal

private def MemberSite.collision {p : ExtensionPurpose} (site : MemberSite p) : String :=
  match site with
  | .range s _ => s!"reserved range name already declared: {site.name} at {s.source.location}"
  | .heading s _ => s!"heading already declared: {site.name} at {s.source.location}"
  | .auxiliary .. => s!"reserved auxiliary name already declared: {site.name}"
  | .closerResult .. => s!"reserved closer result already declared: {site.name}"
  | .equation .. => s!"reserved equation name already declared: {site.name}"

/-- How a refusal names a generated declaration: a written one by the span that introduced it. -/
private def MemberSite.describe {p : ExtensionPurpose} (site : MemberSite p) : String :=
  match site with
  | .range s _ => s!"generated declaration {site.name} at {s.source.location}"
  | .heading s _ => s!"written heading {site.name} at {s.source.location}"
  | .auxiliary .. => s!"theorem {site.name}"
  | .closerResult .. => s!"checked closer result {site.name}"
  | .equation .. => s!"defining equation {site.name}"

/-- A kernel rejection of reader-checked contents cites the occurrence that introduced them. -/
private def Adapter.insertGenerated {p : ExtensionPurpose} (k : Kernel) (proposal : Proposal)
    (site : MemberSite p) : Work Kernel := do
  Work.spend
  match addDecl k proposal with
  | .ok next => return next
  | .error ex =>
    match p, site, classify (m := Id) (fun _ => "") ex with
    | _, .range .., .ok _ | _, .range .., .error (.engine _)
    | _, .heading .., .ok _ | _, .heading .., .error (.engine _) =>
      Work.engineFault s!"kernel rejected {site.describe}"
    | _, .range .., .error limit | _, .heading .., .error limit
    | _, .auxiliary .., .error limit | _, .equation .., .error limit
    | _, .closerResult .., .error limit => Work.unavailable limit
    | _, .closerResult .., .ok _ | _, .equation .., .ok _ =>
      Work.engineFault s!"kernel rejected {site.describe}"
    | _, .auxiliary .., .ok _ => refuse s!"the kernel rejects {site.describe} at its declared type"

private structure PreparedMember (I : Frozen) (u : Nat) where
  type : Tm I u []
  transparentValue : Option (Tm I u [])
  proposal : Proposal

private def DeclarationForm.kind : DeclarationForm → Kind
  | .domain => .postulate false
  | .definition => .definition
  | .theoremHeader | .theoremBody | .equation _ => .theorem

private def Adapter.theoremMember {I : Frozen} {u : Nat} (name : Lean.Name) (ps : Vector Lean.Name u)
    (type proof : Tm I u []) : Work (PreparedMember I u) := do
  let nativeType ← nativeTerm ps type
  let nativeProof ← nativeTerm ps proof
  return ⟨type, none, ⟨.thmDecl {
    name, levelParams := ps.toList, type := nativeType, value := nativeProof}⟩⟩

private def Adapter.prepareEquation {u : Nat} (k : Kernel) (name : Lean.Name) (ps : Vector Lean.Name u)
    (owner : Global k.interface) (holes : Array (Class u)) (sort : Level u) :
    Work (PreparedMember k.interface u) := do
  let n := owner.header.name
  let some (.defnInfo d) := k.env.toKernelEnv.find? n | Work.engineFault s!"expected an installed definition at {n}"
  unless d.safety == .safe && d.all == [n] do Work.engineFault s!"unsupported equation owner {n}"
  Work.spend u
  unless d.levelParams == ps.toList do Work.engineFault s!"equation universe parameters differ from {n}"
  if h : owner.header.arity = u then
    let params := h.symm ▸ ps
    let type ← scopedTerm k.interface params n d.type
    let value ← scopedTerm k.interface params n d.value
    let eqn ← HelperProjection.definingEquation owner k.formation type value (h.symm ▸ holes) (h.symm ▸ sort)
    theoremMember name ps (h ▸ eqn.statement) (h ▸ eqn.proof)
  else Work.engineFault s!"equation arity differs from {n}"

private def Adapter.prepareGenerated {u : Nat} (k : Kernel) (ps : Vector Lean.Name u)
    {p : ExtensionPurpose} (site : MemberSite p) (terms : GeneratedTerms k.interface u site.form) :
    Work (PreparedMember k.interface u) :=
  match site.form, terms with
  | _, .domain statement | _, .theoremHeader statement => do
    let ctx : Ctx k.interface u [] ← Ctx.empty
    let checks ← k.formationProposals ctx statement .proposition none
    for probe in checks do discard <| insertGenerated k probe site
    let native ← nativeTerm ps statement
    -- Only the statement enters the shaping kernel. The proof belongs in the solution.
    return ⟨statement, none, ⟨.axiomDecl {
      name := site.name, levelParams := ps.toList, type := native, isUnsafe := false}⟩⟩
  | _, .definition type value => do
    let nativeType ← nativeTerm ps type
    let nativeValue ← nativeTerm ps value
    return ⟨type, some value, ⟨.defnDecl {
      name := site.name, levelParams := ps.toList, type := nativeType, value := nativeValue, hints := .abbrev, safety := .safe}⟩⟩
  | _, .theoremBody type proof => theoremMember site.name ps type proof
  | _, .equation owner _ holes sort => prepareEquation k site.name ps owner holes sort

private def MemberSite.prepare {α : Type} {p : ExtensionPurpose} : MemberSite p → Work α → Work α
  | .range .., act | .heading .., act | .closerResult .., act => Work.ofEngine act
  | .auxiliary .., act | .equation .., act => act

private def MemberSite.judge {α : Type} {p : ExtensionPurpose} : MemberSite p → Work α → Work α
  | .heading .., act => act
  | .auxiliary _ _ source, act => source.judge act
  | .range .., act | .equation .., act | .closerResult .., act => Work.ofEngine act

private inductive ResultSequence (I : Frozen) (u : Nat) where
  | parent (claim : Tm I u [])
  | falseThenParent {s : Scope} (ctx : Ctx I u s) (goal : Tm I u s)

/-- Apply the checked refutation to the original assumptions, skipping local
definitions as the telescope does when it closes a value. -/
private def parentOfFalse {I : Frozen} {u : Nat} {s : Scope} (slot : Closer.RecordSite)
    (ctx : Ctx I u s) (goal : Tm I u s) : Work (GeneratedTerms I u .theoremBody) := do
  Work.spend u
  let mut call ← Tm.global (slot.resultName .falseWitness) (Array.ofFn (Level.param (u := u)))
  let entries ← ctx.dependencies
  for h : i in [:entries.size] do
    Work.spend
    match entries[i].role with
    | .definition => pure ()
    | .fact | .dataVar | .bound =>
      let ⟨_,pos⟩ ← At.lookup s (entries.size - 1 - i)
      call ← Tm.build (.app call (← Tm.build (.var pos)))
  let elim ← Tm.global ``False.elim #[.zero]
  let body ← Tm.build (.app (← Tm.build (.app elim goal)) call)
  return .theoremBody (← ctx.close .type goal) (← ctx.close .value body)

/-- Reserve a name for a declaration that enters an installed kernel after its host. The name
is absent from this interface, and it is not one that the toolchain kernel finds by name: the
types of literals, `Nat` arithmetic and quotients stay the pinned host's, whether or not this
host declares them. `Kernel.extend` reserves every name here and nowhere else. -/
private def Kernel.reserve (k : Kernel) (J : Frozen) (name : Lean.Name) (collision : String) :
    Work (PLift (J.Fresh name)) := do
  let fresh ← J.reserve name collision
  if k.foundation.declares name then refuse collision
  return fresh

/-- A closer supplies either its parent proof, or its refutation followed by
the parent that cites it. Ordinary members share the same checked insertion. A worker view
supplies one whole unit: a bodyless book symbol, or a family with its constructors and recursors. -/
inductive ExtensionBatch (k : Kernel) where
  | private declarations {p : ExtensionPurpose} (steps : List (GeneratedDeclaration k.interface p))
  | private result (slot : Closer.RecordSite) (ps : Array Lean.Name) (parts : ResultSequence k.interface ps.size)
      (value : WitnessTerm k.interface ps.size [])
  | private viewEntry (records : Arena .declarations) (book chapter declaration : Nat)

/-- Carry the native witness already checked by this slot into its real chapter. -/
def ExtensionBatch.checkedParent {k : Kernel} (slot : Closer.RecordSite) (ps : Array Lean.Name)
    (claim : Tm k.interface ps.size []) (value : WitnessTerm k.interface ps.size []) : ExtensionBatch k :=
  .result slot ps (.parent claim) value

/-- The refutation is checked before the parent can cite it. The reader's
context determines the two statements, and its site determines both names. -/
def ExtensionBatch.checkedContradiction {k : Kernel} {s : Scope} (slot : Closer.RecordSite) (ps : Array Lean.Name)
    (ctx : Ctx k.interface ps.size s) (goal : Tm k.interface ps.size s) (value : WitnessTerm k.interface ps.size []) :
    ExtensionBatch k :=
  .result slot ps (.falseThenParent ctx goal) value

/-- Construct the ordinary batch shared by the heading, range and auxiliary readers. -/
def ExtensionBatch.ofDeclarations {k : Kernel} {p : ExtensionPurpose}
    (steps : List (GeneratedDeclaration k.interface p)) : ExtensionBatch k := .declarations steps

instance extensionMembers {k : Kernel} {p : ExtensionPurpose} (ds : List (GeneratedDeclaration k.interface p)) :
    CoeDep _ ds (ExtensionBatch k) := ⟨.ofDeclarations ds⟩

/-- Grow the installed kernel in dependency order. Each new header enters the interface only
after the kernel checks its declaration. On failure the caller still has its original prefix. -/
def Kernel.extend (k : Kernel) (input : ExtensionBatch k) :
    Work {next : Kernel // Inclusion k.interface next.interface} := do
  match input with
  | .declarations steps => steps.foldlM member ⟨k, .identity _⟩
  | .viewEntry records book chapter declaration => entry records book chapter declaration
  | .result slot ps parts witness =>
    let part : Closer.CloserResultPart := match parts with | .parent _ => .parent | .falseThenParent .. => .falseWitness
    let first ← advance ⟨k, .identity _⟩ (.closerResult slot part) ps fun _ => do
      let type ← match parts with
        | .parent claim => pure claim
        | .falseThenParent ctx _ => ctx.close .type (← Tm.global ``False #[])
      let compiled ← witness.nativeIn ps.toVector
      let nativeType ← Adapter.nativeTerm ps.toVector type
      return ⟨type, none, ⟨.thmDecl {
        name := slot.resultName part, levelParams := ps.toList, type := nativeType, value := compiled.expr}⟩⟩
    match parts with
    | .parent _ => return first
    | .falseThenParent ctx goal =>
      member first ⟨.closerResult slot .parent, ps, fun _ inc =>
        do parentOfFalse slot (← inc.context ctx) (← inc.term goal)⟩
where
  advance {purpose : ExtensionPurpose} (prev : {next : Kernel // Inclusion k.interface next.interface})
      (site : MemberSite purpose) (ps : Array Lean.Name)
      (build : Unit → Work (PreparedMember prev.val.interface ps.size)) :
      Work {next : Kernel // Inclusion k.interface next.interface} := site.judge do
    let current := prev.val
    let name := site.name
    Work.spend ps.size
    Work.parse ((checkParameters ps).mapError fun why => s!"{why} in {site.describe}")
    let fresh ← current.reserve current.interface name site.collision
    let member ← build ()
    let checked ← Adapter.insertGenerated current member.proposal site
    let header : Header := {
      name, arity := ps.size, kind := site.form.kind, transparent := member.transparentValue.isSome
      origin := site.origin, formers := ← member.type.formers}
    let record : InstalledMember := ⟨current.interface, ps.size, member.type, member.transparentValue, ⟨purpose,site⟩⟩
    let ⟨J, includes⟩ := prev.property.adjoin header fresh.down
    return ⟨{checked with signature := J, members := checked.members.insert name record}, includes⟩
  member {p : ExtensionPurpose} (prev : {next : Kernel // Inclusion k.interface next.interface})
      (d : GeneratedDeclaration k.interface p) : Work {next : Kernel // Inclusion k.interface next.interface} :=
    advance prev d.site d.levels fun _ => do
      let terms ← d.site.prepare (d.build prev.val.interface prev.property)
      Adapter.prepareGenerated prev.val d.levels.toVector d.site terms
  -- A view's unit enters whole: a family's members name each other, and the kernel generates
  -- its constructors and recursors. Every name is reserved as a member's is, so the scope that
  -- decodes the unit holds no duplicate and no foundation name before the kernel sees it. The
  -- returned kernel has the headers only once the kernel has checked the unit.
  entry (records : Arena .declarations) (book chapter declaration : Nat) :
      Work {next : Kernel // Inclusion k.interface next.interface} := do
    let headers ← Frozen.viewEntryHeaders records book chapter declaration
    let scope ← (Inclusion.identity k.interface).adjoinUnit headers fun J name =>
      k.reserve J name s!"view entry already declared: {name}"
    let checked ← Adapter.installUnit records scope.val k records.declarations
    return ⟨{checked with signature := scope.val}, scope.property⟩

/-- Give the pure reader the operation on the installed handle. -/
def Kernel.extension : Extension Kernel Kernel.interface := ⟨fun k steps => k.extend (.declarations steps)⟩

/-- Only the chapter shaper receives the capability indexed by written headings. -/
def Kernel.headingExtension : Extension Kernel Kernel.interface .heading := ⟨fun k steps => k.extend (.declarations steps)⟩

/-- Check one worker entry at the preceding prefix. It enters through `Kernel.extend`, as every
declaration after the host does, so its names are reserved there: a view cannot shadow a name
of its prefix or take one that the toolchain kernel finds by name. For a family, its own new
names are in scope while decoding its types. The kernel generates the constructors and
recursors, and their records are compared before the extended interface becomes visible. -/
def ViewPrefix.add {I : Frozen} (p : ViewPrefix) (entry : Record I)
    (book chapter decl treeLimit : Nat) : Work ViewPrefix := Work.ofEngine do
  match entry with
  | .theorem .. => refuse "a worker entry cannot contain a theorem body"
  | .postulate _ | .inductive .. => pure ()
  let a ← Codec.viewEntryArena entry treeLimit
  let ⟨k, _⟩ ← p.kernel.extend (.viewEntry a book chapter decl)
  let mut rules := p.recursors
  if let .inductive _ recs := entry then
    for r in recs do
      Work.spend
      rules := rules.insert r.constant.name a
  return ⟨k, ← p.cache.extend k.interface entry a, p.host, rules⟩

/-- Build a family under fresh names for its own members, and install the entire record at
the preceding prefix. The temporary scope is used only to write the record. The returned
interface takes every header from the kernel-checked unit. -/
def ViewPrefix.addFamily {I : Frozen} (p : ViewPrefix) (members : Array (Global I × Lean.Name))
    (build : (J : Frozen) → Work (Array (InductiveType J) × Array (Recursor J)))
    (book chapter decl treeLimit : Nat) : Work ViewPrefix := Work.ofEngine do
  let scope ← Frozen.familyScope p.interface members
  let (types, recursors) ← build scope
  Work.spend types.size
  let count := types.foldl (fun n t => n + 1 + t.ctors.size) recursors.size
  unless members.size == count do refuse "family record and renaming have different member counts"
  let next ← p.add (.inductive types recursors) book chapter decl treeLimit
  -- The scoped names are distinct and fresh. Finding all of them accounts for the whole unit.
  for (source, target) in members do
    let h := (← next.interface.resolve target).header
    unless h.kind == source.header.kind && h.arity == source.header.arity && h.fields == source.header.fields do
      refuse s!"renamed family member differs at {target}"
  return next

end ArtaEngine.Core
