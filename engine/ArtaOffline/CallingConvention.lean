import Lean.Data.Json.FromToJson
import Lean.Data.Json.Parser
import Lean.Data.NameMap
import Lean.Declaration

/-! # Offline Almanac calling-convention codec

Encode and check reviewed Almanac name declarations (`format: "arta.almanac.names"`, version 1),
pairing each host declaration's kernel type with reviewed binder names and `BinderInfo` visibility.

**Kernel owns types; Almanac owns binder conventions.** `checkedType` traverses a real kernel
`Expr` alongside a declared JSON tree, verifying every constant, level, literal, and projection
against the kernel while substituting only the reviewed binder names and `BinderInfo` (preserving
kernel `letE` `nondep` flags). A single missing target, unsafe/partial declaration, or structural
type mismatch in `check` refuses the entire Almanac table.

**Compact bottom-up term pool (`Signature`).** Because expanded Mathlib type-class arguments repeat
heavily, `Signature.ofType` keeps the outer `forallE` telescope readable in `binders` and interns
all domain/result subterms bottom-up in `terms : Array Json` (`Signature.expand` reverses this).

**Parts.** `nameData`, `readName`, `typeData`, and `checkedType` handle JSON encoding and checking;
`Parameter`, `Signature`, `Signature.ofType`, and `Signature.expand` handle pooled signatures;
`NameDecl`, `Entry`, `Table`, `check`, and `readDeclarations` load and verify the JSONL table.
-/

namespace ArtaEngine.CallingConvention
open Lean

/-! ## Name, visibility, and term JSON codecs -/

/-- Most names have a reversible dotted spelling. Arrays preserve individual string
and numeric components where that spelling would lose information. -/
def nameData (name : Name) : Json :=
  if !name.isAnonymous && name.toString.toName == name then .str name.toString
  else .arr (parts name)
where
  parts : Name → Array Json
    | .anonymous => #[]
    | .str parent s => (parts parent).push (.str s)
    | .num parent i => (parts parent).push (toJson i)

/-- Decode a `Lean.Name` from either a round-trippable dotted string or a component array. -/
def readName : Json → Except String Name
  | .str s => do
    let n := s.toName
    unless nameData n == .str s do throw s!"ambiguous name {s}"
    return n
  | .arr parts => parts.foldlM (init := .anonymous) fun parent part => do
    match part with
    | .str s => return Name.str parent s
    | _ => return Name.num parent (← part.getNat?)
  | _ => throw "expected a name"

private def visibility : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instance"

private def readVisibility : Json → Except String BinderInfo
  | .str "explicit" => .ok .default
  | .str "implicit" => .ok .implicit
  | .str "strictImplicit" => .ok .strictImplicit
  | .str "instance" => .ok .instImplicit
  | _ => .error "invalid binder visibility"

private def levelData (params : List Name) : Level → Except String Json
  | .zero => return toJson 0
  | .param n => do
    let some i := params.idxOf? n | throw s!"undeclared universe {n}"
    return .arr #["param", toJson i]
  | .succ u => return .arr #["succ", ← levelData params u]
  | .max u v => return .arr #["max", ← levelData params u, ← levelData params v]
  | .imax u v => return .arr #["imax", ← levelData params u, ← levelData params v]
  | .mvar _ => throw "unresolved universe in declaration"

/-- The leaves retain de Bruijn indices, universe arguments and literal values. -/
private def atom (params : List Name) : Expr → Except String Json
  | .bvar i => return toJson i
  | .const n [] => return .arr #["const", nameData n]
  | .const n us => return .arr #["const", nameData n, .arr (← us.toArray.mapM (levelData params))]
  | .sort u => return .arr #["sort", ← levelData params u]
  | .lit (.natVal i) => return .arr #["nat", toJson i]
  | .lit (.strVal s) => return .arr #["string", .str s]
  | _ => throw "expected a closed kernel type"

/-- Encode each source node once per occurrence. An audit keeps the full node;
the compact file stores it in a pool and embeds its index in each parent. -/
private def encodeType {α : Type} {m : Type → Type} [Monad m] [MonadLiftT (Except String) m]
    (params : List Name) (ref : α → Json) (store : Json → m α) (type : Expr) : m α := visit type
where
  visit : Expr → m α
    | .mdata _ body => visit body
    | .app f a => do store (.arr #["app", ref (← visit f), ref (← visit a)])
    | .forallE n d b bi => do store (.arr #["pi", visibility bi, nameData n, ref (← visit d), ref (← visit b)])
    | .lam n d b bi => do store (.arr #["lambda", visibility bi, nameData n, ref (← visit d), ref (← visit b)])
    | .letE n d v b _ => do store (.arr #["let", nameData n, ref (← visit d), ref (← visit v), ref (← visit b)])
    | .proj n i b => do store (.arr #["proj", nameData n, toJson i, ref (← visit b)])
    | e => do store (← liftM (atom params e))

/-- Serialize `type` into an unpooled nested JSON tree for auditing. -/
def typeData (params : List Name) (type : Expr) : Except String Json :=
  encodeType params id pure type

/-- Match the complete type and restore the reviewed annotations at *each occurrence*.
Two occurrences that share a kernel node can have different calling conventions. -/
def checkedType (params : List Name) (kernel : Expr) (declared : Json) : Except String Expr := do
  match kernel with
  | .mdata _ body => checkedType params body declared
  | .app f a =>
    let .arr #[.str "app", fn, arg] := declared | throw "expected application"
    return .app (← checkedType params f fn) (← checkedType params a arg)
  | .forallE _ d b _ =>
    let .arr #[.str "pi", vis, name, domain, body] := declared | throw "expected function type"
    return .forallE (← readName name) (← checkedType params d domain)
      (← checkedType params b body) (← readVisibility vis)
  | .lam _ d b _ =>
    let .arr #[.str "lambda", vis, name, domain, body] := declared | throw "expected lambda"
    return .lam (← readName name) (← checkedType params d domain)
      (← checkedType params b body) (← readVisibility vis)
  | .letE _ d v b nondep =>
    let .arr #[.str "let", name, domain, value, body] := declared | throw "expected let"
    return .letE (← readName name) (← checkedType params d domain)
      (← checkedType params v value) (← checkedType params b body) nondep
  | .proj n i b =>
    let .arr #[.str "proj", owner, idx, body] := declared | throw "expected projection"
    unless owner == nameData n && idx == toJson i do throw "different projection"
    return .proj n i (← checkedType params b body)
  | e =>
    unless (← atom params e) == declared do throw "different kernel type"
    return e
termination_by structural kernel

/-! ## Pooled signatures and Almanac table checking -/

/-- One outer telescope binder in a pooled `Signature`: visibility, name, and domain pool index. -/
structure Parameter where
  visibility : String
  name : Json
  domain : Nat
  deriving FromJson, ToJson

/-- The outer telescope stays readable. Types use a local, bottom-up array of
subterms, since expanded type-class arguments can repeat thousands of times. -/
structure Signature where
  binders : Array Parameter
  result : Nat
  terms : Array Json
  deriving FromJson, ToJson

private def mapOperands {m : Type → Type} [Monad m] (f : Json → m Json) : Json → m Json
  | .arr #[.str "app", fn, arg] => return .arr #["app", ← f fn, ← f arg]
  | .arr #[.str "pi", vis, n, d, b] => return .arr #["pi", vis, n, ← f d, ← f b]
  | .arr #[.str "lambda", vis, n, d, b] => return .arr #["lambda", vis, n, ← f d, ← f b]
  | .arr #[.str "let", n, d, v, b] => return .arr #["let", n, ← f d, ← f v, ← f b]
  | .arr #[.str "proj", n, i, b] => return .arr #["proj", n, i, ← f b]
  | leaf => pure leaf

private structure Pool where
  indices : Std.HashMap Json Nat := {}
  terms : Array Json := #[]
  deriving Inhabited

private def intern (node : Json) : StateT Pool (Except String) Nat := do
  let pool ← get
  if let some i := pool.indices[node]? then return i
  let i := pool.terms.size
  set { pool with indices := pool.indices.insert node i, terms := pool.terms.push node }
  return i

/-- Compress `type` into a `Signature` by splitting off leading `forallE` binders and interning all
domain and result subterms in a bottom-up `Pool`. -/
def Signature.ofType (params : List Name) (type : Expr) : Except String Signature := do
  let (sig, pool) ← (telescope type #[]).run {}
  return { sig with terms := pool.terms }
where
  telescope (type : Expr) (binders : Array Parameter) : StateT Pool (Except String) Signature := do
    match type with
    | .mdata _ body => telescope body binders
    | .forallE n d b bi =>
      let domain ← encodeType params toJson intern d
      telescope b (binders.push ⟨visibility bi, nameData n, domain⟩)
    | body => return ⟨binders, ← encodeType params toJson intern body, #[]⟩

/-- Reconstruct the full nested JSON type tree from a pooled `Signature`. -/
def Signature.expand (sig : Signature) : Except String Json := do
  let mut terms := #[]
  for node in sig.terms do
    let term ← mapOperands (fun i => do getTerm terms (← i.getNat?)) node
    terms := terms.push term
  let mut body ← getTerm terms sig.result
  for b in sig.binders.reverse do
    body := .arr #["pi", b.visibility, b.name, ← getTerm terms b.domain, body]
  return body
where
  getTerm (terms : Array Json) (i : Nat) : Except String Json :=
    terms[i]?.elim (.error s!"invalid type reference {i}") .ok

structure NameDecl where
  /-- Module which introduces this spelling (including an explicit re-export). -/
  «module» : String
  name : String
  target : String
  universes : Nat
  type : Signature
  deriving FromJson, ToJson

/-- Validated Almanac row pairing a target constant with its convention-annotated kernel `type`. -/
structure Entry where
  «module» : Name
  target : Name
  type : Expr
  levelParams : List Name

/-- Map from Almanac spelling to its validated `Entry`. -/
abbrev Table := NameMap Entry

/-- Look up `name` in `table`, returning an error when absent. -/
def Table.require (table : Table) (name : Name) : Except String Entry :=
  (table.find? name).elim (.error s!"no Almanac declaration for {name}") .ok

/-- Required first-line JSON header of an Almanac name-declarations file. -/
def formatHeader : Json := Json.mkObj [("format", "arta.almanac.names"), ("version", 1)]

/-- A missing target or a stale signature refuses the entire table. The lookup is
supplied by the caller, which owns the checked kernel environment. -/
def check (lookup : Name → Option ConstantInfo) (rows : Array NameDecl) : Except String Table := do
  let mut table : Table := {}
  for row in rows do
    let name ← readName (.str row.name)
    let target ← readName (.str row.target)
    let mod ← readName (.str row.module)
    if table.contains name then throw s!"duplicate name {name}"
    let some ci := lookup target | throw s!"{name}: missing kernel declaration {target}"
    unless ci.name == target && !ci.isUnsafe && !ci.isPartial do
      throw s!"{name}: invalid kernel declaration {target}"
    unless ci.levelParams.length == row.universes do throw s!"{name}: different universe arity"
    let type ← (row.type.expand >>= checkedType ci.levelParams ci.type).mapError fun e => s!"{name}: {e}"
    table := table.insert name ⟨mod, target, type, ci.levelParams⟩
  return table

/-- Parse a JSONL Almanac declarations file, verifying line 1 matches `formatHeader`. -/
def readDeclarations (path : System.FilePath) : IO (Array NameDecl) := do
  let lines ← IO.FS.lines path
  unless (lines[0]?.bind fun line => (Json.parse line).toOption) == some formatHeader do
    throw <| IO.userError s!"{path}: expected Almanac name declarations version 1"
  let mut rows := #[]
  for i in [1:lines.size] do
    match Json.parse lines[i]! >>= fromJson? with
    | .error message => throw <| IO.userError s!"{path}:{i+1}: {message}"
    | .ok row => rows := rows.push row
  return rows

end ArtaEngine.CallingConvention
