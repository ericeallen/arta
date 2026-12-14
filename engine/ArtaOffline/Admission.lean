import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.Old
import Lean.Compiler.IR.CompilerM
import Lean.Util.Path
import LeanExport.Parse
import ArtaEngine.Core.Source
import ArtaOffline.Structural
import ArtaOffline.CallingConvention

/-! # Offline Almanac name admission

Building the Almanac name-admission table from a pinned Lean installation.

The offline builder reads one pinned installation: every module of the import closure at
`OLeanLevel.private` with extensions loaded, and each `module`'s server and private parts, `.ir.sig`
and `.ir`. It indexes the runtime registrations of every module at every level (exported, server and
private olean entries, and IR entries), then decides each reviewed row:

1. purity of the target `d` itself: a safe declaration, not opaque (which covers `partial def`), no
   unsafe-rec auxiliary in the environment or the IR, no `extern` or `implemented_by`, not an
   initializer, the target or the named initializer of an initializer pair;
2. `d` itself and its whole declared type in the mathematical fragment (`uncertified?`, which
   starts at `d`, not at its type): `d` and every constant at any position of its type are a
   family the reviewed nomination names (or a constructor or recursor of one), or a declaration
   whose own declared type passes the same check, looked through to its definition when it is a
   type former. So a family is admitted as a row only when it is nominated, and a name
   `neverNominated` covers is never admitted, whatever its type. `IO`, `EIO`, `BaseIO`, `ST` (and
   their `EST`, `EStateM` and world-token parts) are also excluded at any depth through every
   definition the type mentions (`runtimeHead?`);
3. the logical dependency closure: every constant reached through types, values and recursor
   rules (private proofs included) exists, and its only axioms are the pinned foundation's, each
   with the foundation's own record (`AdmittedAxioms`). A dependency's runtime attributes do not
   propagate to `d`, and `csimp` redirects are not followed.

A row's spelling is the target or an alias of it (`export`); an alias inherits its target's
decision. An installation whose artifacts are incomplete gives no table at all. Term traversals
are the total structural ones of `ArtaEngine.Structural`, under a node budget whose exhaustion
excludes the row.

Before any row is decided, the reviewed Almanac declarations (`build`'s `declared`) are checked
against the installation by `CallingConvention.check`: each target exists, is safe, has the
declared universe arity and exactly the declared kernel type. One mismatch refuses the whole
table.

The nomination is an input (`build`'s `families`): the reviewed signature names the mathematical
families and classes, never one that `neverNominated` names. Each declaration's module must
introduce its spelling. Reviewed exceptions are the caller's: a row the table excludes is
admitted only under a listed exception. -/
namespace ArtaEngine.Admission
open Lean

/-! ## Admitted foundation axioms and exclusion diagnostics -/

/-- The admitted axioms as kernel records: the axioms of the installation's pinned foundation,
as the distribution's own reader gives them from its bytes. The engine reads the same bytes into
its arena (`Core.Foundation`); offline admission works on kernel terms, so it takes this reading
of them. Only `read` builds one, from an artifact that matches the build's pin. -/
structure AdmittedAxioms where
  private mk ::
  private records : Array AxiomVal

/-- The admitted axioms of the foundation the build pinned. An artifact of any other bytes is
refused, as `Core.Foundation.read` refuses it. -/
def AdmittedAxioms.read (foundation : Core.Artifact) (pin : Core.Pin) : IO AdmittedAxioms := do
  unless foundation.matches pin do throw (IO.userError "foundation SHA-256 differs from the build's pin")
  let stream ← IO.mkRef ({ data := foundation.bytes } : IO.FS.Stream.Buffer)
  let parsed ← LeanExport.parseStream (.ofBuffer stream)
  return ⟨parsed.constOrder.filterMap fun n =>
    match (parsed.constMap[n]? : Option ConstantInfo) with
    | some (.axiomInfo a) => some a
    | _ => none⟩

/-- The admitted axioms of an installation: its foundation file, read exactly, under the pin the
build compiles in (engine/kernel/foundation.sha256), so that no file of the installation decides
which foundation is admitted. -/
def AdmittedAxioms.load (foundation : System.FilePath) : IO AdmittedAxioms := do
  let pin ← IO.ofExcept (Core.Pin.ofRecord (include_str "../engine/kernel/foundation.sha256"))
  let size := (← foundation.metadata).byteSize.toNat
  match ← Core.Artifact.load foundation (8 * (1 + size)) with
  | .ok (artifact, _) => AdmittedAxioms.read artifact pin
  | .refused why => throw (IO.userError s!"{foundation}: {why.message}")
  | .unavailable why => throw (IO.userError s!"{foundation}: {reprStr why}")

/-- The names of the admitted axioms, in the foundation's order. -/
def AdmittedAxioms.names (admitted : AdmittedAxioms) : Array Name := admitted.records.map (·.name)

/-- An axiom is admitted exactly when it is safe and is one of the pinned foundation's records:
the same name, universe parameters and type. -/
def AdmittedAxioms.admits (admitted : AdmittedAxioms) (a : AxiomVal) : Bool :=
  !a.isUnsafe && admitted.records.any fun pinned =>
    a.name == pinned.name && a.levelParams == pinned.levelParams && a.isUnsafe == pinned.isUnsafe &&
      Structural.Expr.same a.type pinned.type

/-- Why a row's target is excluded. -/
inductive Exclusion where
  | unresolved (spelling : Name)
  | unsafeDecl
  | opaque
  | unsafeRecAuxiliary (aux : Name)
  | implementation (attr : String)
  | initializer
  | runtimeType (head : Name)
  /-- A type head that is neither a scoped variable, a sort, a nominated family nor a definition
  over such types. -/
  | uncertifiedFamily (head : Name) (via : List Name)
  | extraAxiom (axiomName : Name)
  | missingDependency (dep : Name)
  /-- A traversal of the type or closure ran past its node budget. -/
  | traversalBudget
  deriving BEq, Repr

/-- Format an `Exclusion` reason for audit reports. -/
def Exclusion.describe : Exclusion → String
  | .unresolved s => s!"spelling {s} resolves to no declaration"
  | .unsafeDecl => "unsafe or not .safe"
  | .opaque => "opaque (including partial def)"
  | .unsafeRecAuxiliary a => s!"unsafe-rec auxiliary {a}"
  | .implementation a => s!"carries {a}"
  | .initializer => "initializer or initializer-pair member"
  | .runtimeType h => s!"reaches runtime constant {h}"
  | .uncertifiedFamily h [] => s!"step 2 reaches {h}, which is not a nominated mathematical family"
  | .uncertifiedFamily h via =>
    s!"step 2 reaches {h}, which is not a nominated mathematical family (via {" → ".intercalate (via.map toString)})"
  | .extraAxiom a => s!"logical closure uses axiom {a}"
  | .missingDependency d => s!"logical closure misses {d}"
  | .traversalBudget => "traversal budget exhausted"

/-- Admission outcome for one reviewed row: admitted, or excluded with every failed check. -/
inductive Decision where
  | admit
  /-- Every failed check, in step order. -/
  | exclude (target : Name) (why : List Exclusion)
  deriving BEq, Repr

/-- One reviewed row: a spelling and the declaration it proposes. -/
structure Row where
  spelling : Name
  target : Name

/-! ## Runtime registration indexing and completeness checks -/

/-- Runtime registrations of the installation, at every level. -/
structure Index where
  externs : NameSet := {}
  implementedBy : NameSet := {}
  /-- Both members of every initializer pair, olean and IR entries alike. -/
  initializers : NameSet := {}
  irDecls : NameSet := {}

private def collect {α : Type} [Inhabited α] {β σ : Type} [Inhabited σ]
    (ext : PersistentEnvExtension α β σ) (env : Environment) (names : α → List Name) (s : NameSet) :
    NameSet := Id.run do
  let mut s := s
  for m in [0:env.header.moduleNames.size] do
    let entries := ext.getModuleEntries env m (level := .exported) ++
      ext.getModuleEntries env m (level := .server) ++ ext.getModuleIREntries env m
    for e in entries do
      for n in names e do s := s.insert n
  return s

/-- Collect `extern`, `implemented_by`, initializer, and IR registrations across every module. -/
def index (env : Environment) : Index :=
  let pair (e : Name × Name) : List Name := [e.1, e.2]
  { externs := collect externAttr.ext env (fun e => [e.1]) {}
    implementedBy := collect Compiler.implementedByAttr.ext env (fun e => [e.1]) {}
    initializers := collect builtinInitAttr.ext env pair (collect regularInitAttr.ext env pair {})
    irDecls := collect IR.declMapExt env (fun d => [d.name]) {} }

/-- Every module of a `module` file has its five artifacts; a legacy file carries everything in
its `.olean`. Returns the first missing artifact. -/
def missingArtifact (env : Environment) : IO (Option System.FilePath) := do
  for m in env.header.moduleNames do
    let olean ← findOLean m
    unless ← olean.pathExists do return some olean
    let main ← readModuleData olean
    if main.1.isModule then
      for ext in ["olean.server", "olean.private", "ir.sig", "ir"] do
        let f := olean.withExtension ext
        unless ← f.pathExists do return some f
  return none

/-! ## Mathematical-fragment certification (step 2) and logical closure (step 3) -/

/-- The runtime monads and the parts they are built from. Step 2 reads this one list twice: by
exact name, for the type formers it excludes at any depth (`runtimeTypes`), and by prefix, for
the families that are never nominated (`neverNominated`). -/
private def runtimeFamilies : List Name := [``IO, ``EIO, ``BaseIO, ``ST, ``EST, ``EStateM, ``IO.RealWorld]

/-- Step 2 excludes the runtime monads and their parts at any depth of a declared type. -/
def runtimeTypes : NameSet := runtimeFamilies.foldl (·.insert ·) {}

/-- A type former: a declaration whose declared type, after its Π telescope, is a sort. Step 2
looks through these (aliases, class predicates such as `LT.lt`, `Not`, `autoParam`) to their
definitions as well as checking them as written. The codomain is read through `mdata`, `let` and
definitions at its head, so `MyType` in `abbrev MyType := Type; abbrev Bad : MyType := Float`
makes `Bad` a type former. Out of fuel, the answer is `true`: the caller then visits the
definition too, which can only exclude more. -/
def isTypeFormer (env : Environment) (type : Expr) : Bool :=
  go Structural.termBudget type
where
  go : Nat → Expr → Bool
    | 0, _ => true
    | _ + 1, .sort _ => true
    | fuel + 1, .forallE _ _ b _ => go fuel b
    | fuel + 1, .mdata _ x => go fuel x
    | fuel + 1, .letE _ _ v b _ => go fuel (b.instantiate1 v)
    | fuel + 1, e =>
      match e.getAppFn with
      | .const c _ =>
        match env.find? c with
        | some (.defnInfo d) => go fuel (d.value.beta e.getAppArgs)
        | _ => false
      | _ => false

/-- Step 2, any depth: no runtime type former among `d` itself, its declared type and,
transitively, the definitions they mention (`d`'s own definition when it is a type former, as in
`uncertified?`). -/
def runtimeHead? (env : Environment) (d : Name) (type : Expr) : Except Exclusion (Option Name) :=
  if runtimeTypes.contains d then .ok (some d) else
  let own := match env.find? d with
    | some (.defnInfo v) => if isTypeFormer env v.type then [v.value] else []
    | _ => []
  go Structural.termBudget (type :: own) (({} : NameSet).insert d)
where
  go : Nat → List Expr → NameSet → Except Exclusion (Option Name)
    | _, [], _ => .ok none
    | 0, _ :: _, _ => .error .traversalBudget
    | fuel + 1, e :: rest, seen => do
      let consts ← (Structural.constants Structural.termBudget e).mapError fun _ => .traversalBudget
      let mut todo := rest
      let mut seen := seen
      for c in consts.toArray do
        if runtimeTypes.contains c then return some c
        if seen.contains c then continue
        seen := seen.insert c
        -- An alias: a definition whose value is visited as part of the type.
        if let some (.defnInfo d) := env.find? c then todo := d.value :: todo
      go fuel todo seen

/-- Why a declared type is outside the mathematical fragment: `head` is the family that is not
nominated (or the term that is not a type, such as a free variable), and `via` the constants
through whose declared types or definitions step 2 reached it, outermost first. -/
structure Uncertified where
  head : Name
  via : List Name
  deriving BEq, Repr

/-- The mathematical fragment excludes runtime monads and their parts, world tokens, tasks,
thunks, references and handles at every depth. It also excludes syntax, environment, elaborator
and code objects (everything under `Lean`), system objects, dynamic values, machine floats,
byte arrays and `USize`, whose width is the platform's.
Step 2 rejects any constant under one of these names, including definitions such as `Dynamic`
and `IO`. `decideRows` also refuses a nomination that names one. -/
def neverNominated (n : Name) : Bool :=
  (runtimeFamilies ++ [``Task, ``Thunk, ``ST.Ref,
   `Lean, `System, ``Dynamic, ``Float, ``Float32, ``FloatArray, ``ByteArray, ``USize, ``NonScalar,
   ``PNonScalar]).any (·.isPrefixOf n)

/-- Step 2's decisions so far. A constant's decision depends only on the installation and the
nomination, so one cache serves every row of a build. `consulted` records every family step 2
looked up, with the row target whose check first reached it: that is the evidence for a
nomination. -/
structure Step2Cache where
  decided : Std.HashMap Name (Option Uncertified) := {}
  consulted : Std.HashMap Name Name := {}

/-- Record the first `n` constants of `via` as uncertified, each with the rest of the path. -/
private def markUncertified (head : Name) :
    Nat → List Name → Std.HashMap Name (Option Uncertified) → Std.HashMap Name (Option Uncertified)
  | 0, _, d | _, [], d => d
  | n + 1, c :: rest, d => markUncertified head n rest (d.insert c (some ⟨head, rest⟩))

private inductive Step2Item where
  /-- A subterm to visit, reached through the constants `path` (innermost first). -/
  | visit (e : Expr) (path : List Name)
  /-- Every subterm reached through `c` passed: `c` is certified. -/
  | finish (c : Name)

/-- Step 2 visits **every** subterm of the declared type. Every constant occurring in it (type,
value, implicit, instance and projection-receiver positions alike) must be certified:

* not a name `neverNominated` covers; and
* a family (inductive type, structure or class) the nomination names; a constructor or recursor
  of nominated families; a quotient primitive when `Quot` is nominated; and
* any other declaration (definition, theorem, opaque, axiom) whose own declared type is certified
  in turn, and, for a type former, whose definition is certified too.

Projections need their structure nominated, and literals their type (`Nat`, `String`). Nothing is
dropped when an alias is looked through: its arguments are visited as written and its definition
on its own, which together cover every constant of the unfolded term. So `autoParam` (whose own
type is `Sort u → Lean.Syntax → Sort u`) and its syntax argument exclude a target unless syntax
is nominated, which it never is, and `@LT.lt Float _ a b` reaches `Float` as an argument.

`nominated` is the reviewed nomination; returns the first uncertified constant with its path, or
the cache extended with everything decided. `root` names the row whose check this is, and the walk
starts at the constant `root` itself. The exclusions of steps 1 and 2 apply to the row target,
so step 2 certifies `root` by the same rules as any constant its type mentions. The path of a
failure starts with `root` unless `root` itself failed. -/
def uncertified? (env : Environment) (nominated : Name → Bool) (cache : Step2Cache) (root : Name) :
    Except Exclusion (Option Uncertified) × Step2Cache := Id.run do
  let mut cache := cache
  let mut todo : List Step2Item := [.visit (.const root []) []]
  let mut active : NameSet := {}
  for _ in [0:Structural.termBudget] do
    match todo with
    | [] => return (.ok none, cache)
    | .finish c :: rest =>
      todo := rest
      active := active.erase c
      cache := { cache with decided := cache.decided.insert c none }
    | .visit e path :: rest =>
      todo := rest
      let fail (cache : Step2Cache) (head : Name) (inner : List Name) :=
        let via := path.reverse ++ inner
        (Except.ok (some (Uncertified.mk head via)),
          { cache with decided := markUncertified head path.length via cache.decided })
      match e with
      | .bvar _ | .sort _ => pure ()
      | .fvar _ | .mvar _ => return fail cache `«free variable» []
      | .lit (.natVal _) => todo := .visit (.const ``Nat []) path :: todo
      | .lit (.strVal _) => todo := .visit (.const ``String []) path :: todo
      | .mdata _ x => todo := .visit x path :: todo
      | .app f a => todo := .visit f path :: .visit a path :: todo
      | .lam _ t b _ | .forallE _ t b _ => todo := .visit t path :: .visit b path :: todo
      | .letE _ t v b _ => todo := .visit t path :: .visit v path :: .visit b path :: todo
      | .proj s _ x => todo := .visit (.const s []) path :: .visit x path :: todo
      | .const c _ =>
        if let some d := cache.decided.get? c then
          match d with
          | none => continue
          | some u => return fail cache u.head (c :: u.via)
        -- A constant reached again through its own check (no kernel declaration allows this) or
        -- missing from the installation is not certified.
        if active.contains c || neverNominated c then return fail cache c []
        let some ci := env.find? c | return fail cache c []
        -- The families this constant needs nominated.
        let needs : List Name := match ci with
          | .inductInfo _ => [c]
          | .ctorInfo v => [v.induct]
          | .recInfo v => v.all
          | .quotInfo _ => [``Quot]
          | _ => []
        cache := needs.foldl (init := cache) fun cache n =>
          if cache.consulted.contains n then cache else { cache with consulted := cache.consulted.insert n root }
        if let some n := needs.find? (!nominated ·) then
          return fail cache n (if n == c then [] else [c])
        let inner := c :: path
        let value : List Step2Item := match ci with
          | .defnInfo d => if isTypeFormer env d.type then [.visit d.value inner] else []
          | _ => []
        active := active.insert c
        todo := .visit ci.type inner :: value ++ .finish c :: todo
  return (.error .traversalBudget, cache)

/-- Step 3: the logical closure's axioms and completeness. `clean` holds constants whose closure
already passed. Returns the failure, if any, and the constants visited. -/
def closureFailure (env : Environment) (admitted : AdmittedAxioms) (clean : NameSet) (root : Name) :
    Option Exclusion × NameSet :=
  Id.run do
    let consts (e : Expr) : Option (List Name) :=
      (Structural.constants Structural.termBudget e).toOption.map (·.toList)
    let mut todo := [root]
    let mut seen : NameSet := {}
    while true do
      let n :: rest := todo | break
      todo := rest
      if seen.contains n || clean.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | return (some (.missingDependency n), seen)
      if let .axiomInfo a := ci then
        unless admitted.admits a do return (some (.extraAxiom n), seen)
      let values : List Expr := match ci with
        | .defnInfo d => [d.value]
        | .thmInfo t => [t.value]
        | .opaqueInfo o => [o.value]
        | .recInfo r => r.rules.map (·.rhs)
        | _ => []
      let names : List Name := match ci with
        | .inductInfo i => i.all ++ i.ctors
        | .ctorInfo c => [c.induct]
        | .recInfo r => r.all
        | _ => []
      let mut more := names
      for e in ci.type :: values do
        match consts e with
        | some cs => more := cs ++ more
        | none => return (some .traversalBudget, seen)
      todo := more ++ todo
    return (none, seen)

/-! ## Row decision and table construction -/

/-- Steps 1 to 3 for one target, recording every failed check. `cache` carries step 2's
decisions across the rows of a build. -/
def decide (env : Environment) (admitted : AdmittedAxioms) (idx : Index) (families : NameSet) (clean : NameSet)
    (cache : Step2Cache) (d : Name) : Decision × NameSet × Step2Cache := Id.run do
  let some ci := env.find? d | return (.exclude d [.missingDependency d], {}, cache)
  let aux := Compiler.mkUnsafeRecName d
  let failed : List (Bool × Exclusion) := [
    (ci.isUnsafe || match ci with | .defnInfo v => v.safety != .safe | _ => false, .unsafeDecl),
    (ci matches .opaqueInfo _, .opaque),
    (env.contains aux || idx.irDecls.contains aux, .unsafeRecAuxiliary aux),
    (idx.externs.contains d || isExtern env d, .implementation "extern"),
    (idx.implementedBy.contains d || (Compiler.getImplementedBy? env d).isSome, .implementation "implemented_by"),
    (idx.initializers.contains d || hasInitAttr env d || isIOUnitInitFn env d, .initializer)]
  let mut why := failed.filterMap fun (bad, w) => if bad then some w else none
  match runtimeHead? env d ci.type with
  | .ok (some h) => why := why ++ [.runtimeType h]
  | .ok none => pure ()
  | .error w => why := why ++ [w]
  let (step2, cache) := uncertified? env families.contains cache d
  match step2 with
  | .ok (some u) => why := why ++ [.uncertifiedFamily u.head (u.via.dropWhile (· == d))]
  | .ok none => pure ()
  | .error w => why := why ++ [w]
  let (closure, visited) := closureFailure env admitted clean d
  if let some w := closure then why := why ++ [w]
  if why.isEmpty then return (.admit, visited, cache) else return (.exclude d why, {}, cache)

/-- The spelling names the target itself or is an alias of it. -/
def resolves (env : Environment) (row : Row) : Bool :=
  row.spelling == row.target || (getAliases env row.spelling (skipProtected := false)).contains row.target

/-- The reviewed declaration's module introduces its spelling: the target's own module when the
spelling is the target, or a module that exports the spelling as an alias of the target. -/
def introducedBy (env : Environment) (name target «module» : Name) : Bool :=
  match env.getModuleIdx? «module» with
  | none => false
  | some m =>
    if name == target then env.getModuleIdxFor? target == some m
    else (aliasExtension.getModuleEntries env m).any fun (a, t) => a == name && t == target

/-- Why an installation cannot have a table: no verdict for every call that needs one. -/
inductive InstallError where
  | missingArtifact (file : System.FilePath)
  | importFailed (why : String)
  /-- A reviewed declaration's target, universe arity or kernel type differs from the installation. -/
  | callingConvention (why : String)
  /-- A reviewed declaration's module does not introduce its spelling. -/
  | introducingModule (name «module» : Name)
  /-- The nomination names a family that is never mathematical. -/
  | nomination (family : Name)

/-- Format an `InstallError` for CLI output. -/
def InstallError.describe : InstallError → String
  | .missingArtifact f => s!"missing artifact {f}"
  | .importFailed w => s!"import failed: {w}"
  | .callingConvention w => s!"reviewed declaration does not match the installation: {w}"
  | .introducingModule n m => s!"reviewed declaration {n}: module {m} does not introduce it"
  | .nomination f => s!"the nomination names {f}, which is never mathematical"

/-- The pinned installation that `roots` close, at `OLeanLevel.private` with extensions, provided
every module's artifacts are present. -/
def load (roots : Array Name) : IO (Except InstallError Environment) := do
  let env ← try
      unsafe enableInitializersExecution
      importModules (roots.map ({ module := · })) {} (loadExts := true) (level := .private)
    catch e => return .error (.importFailed (toString e))
  if let some f ← missingArtifact env then return .error (.missingArtifact f)
  return .ok env

/-- The table for `rows` over `env`, with the installation's admitted axioms and the families the
reviewed signature nominates, after checking the nomination and the reviewed declarations
`declared` against the installation. Also returns step 2's cache, whose `consulted` families are
the evidence for the nomination. -/
def decideRows (env : Environment) (admitted : AdmittedAxioms) (declared : Array CallingConvention.NameDecl)
    (rows : Array Row) (families : NameSet) : Except InstallError (Array (Row × Decision) × Step2Cache) := do
  if let some f := families.toList.find? neverNominated then throw (.nomination f)
  if let .error w := CallingConvention.check env.find? declared then
    throw (.callingConvention w)
  for d in declared do
    let read (s : String) := (CallingConvention.readName (.str s)).toOption.getD .anonymous
    unless introducedBy env (read d.name) (read d.target) (read d.module) do
      throw (.introducingModule (read d.name) (read d.module))
  let idx := index env
  let mut clean : NameSet := {}
  let mut cache : Step2Cache := {}
  let mut out := #[]
  for row in rows do
    if !resolves env row then
      out := out.push (row, .exclude row.target [.unresolved row.spelling])
      continue
    let (decision, visited, cache') := decide env admitted idx families clean cache row.target
    cache := cache'
    if decision == .admit then clean := visited.foldl (init := clean) (·.insert ·)
    out := out.push (row, decision)
  return (out, cache)

/-- Build the table for `rows` over the installation that `roots` close (`load`, then
`decideRows`). -/
def build (roots : Array Name) (admitted : AdmittedAxioms) (declared : Array CallingConvention.NameDecl)
    (rows : Array Row) (families : NameSet) :
    IO (Except InstallError (Array (Row × Decision))) := do
  match ← load roots with
  | .error e => return .error e
  | .ok env => return (decideRows env admitted declared rows families).map (·.1)

end ArtaEngine.Admission
