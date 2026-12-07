module
public import ArtaReader.Key
public import Lean.Data.Json.Parser

public section

namespace ArtaReader
open Lean

abbrev field := Json.getObjVal?

def readIndexBelow (size : Nat) (j : Json) : Read (Fin size) := do
  let i ← j.getNat?
  if h : i < size then return ⟨i, h⟩
  throw s!"invalid backward reference {i} in table of size {size}"

private def readIndex (xs : Array α) (j : Json) : Read (Fin xs.size) := readIndexBelow xs.size j

def lookupIndex (xs : Array α) (j : Json) : Read α := do
  return xs[← readIndex xs j]

def decBinder : String → Read BinderInfo
  | "explicit" | "default" => return .default
  | "implicit" => return .implicit
  | "strictImplicit" => return .strictImplicit
  | "instance" | "instImplicit" => return .instImplicit
  | s => throw s!"unknown binder visibility {s}"

private structure ExprNode where
  term : Expr
  operands : List Nat

/-- The export forms whose public interface can introduce a notation head. -/
inductive SignatureKind where
  | definition (safe : Bool)
  | inductiveType (safe : Bool)
  | constructor (safe : Bool) (info : Constructor)
  | other

structure SignatureSource where
  name : Name
  levels : List Name
  type : Expr
  kind : SignatureKind
  value : Option Expr := none

private structure ExportDecl where
  signature : Signature
  typeRoot : Nat
  valueRoot : Option Nat

private abbrev Declarations := Std.HashMap Name ExportDecl

private structure Arena where
  names : Array Name := #[.anonymous]
  levels : Array Level := #[.zero]
  exprs : Array ExprNode := #[]
  declarations : Declarations := {}
  reflDecls : Array Canonical.ReflDecl := #[]

private def pair (j : Json) : Read (Json × Json) := do
  let a ← j.getArr?
  let #[x,y] := a | throw "expected a pair"
  return (x,y)

private def readLevel (s : Arena) (tag : String) (j : Json) : Read Level := do
  match tag with
  | "succ" => return .succ (← lookupIndex s.levels j)
  | "param" => return .param (← lookupIndex s.names j)
  | "max" | "imax" =>
    let (a, b) ← pair j
    let l ← lookupIndex s.levels a
    let r ← lookupIndex s.levels b
    return if tag == "max" then .max l r else .imax l r
  | _ => throw s!"unknown export level {tag}"

private def readExpr (s : Arena) (tag : String) (j : Json) : Read ExprNode := do
  let (e, operands) ← decode.run []
  return ⟨e, operands⟩
where decode : StateT (List Nat) Read Expr := do
  let term := fun k => (do
    let i ← liftM (field j k >>= readIndex s.exprs)
    modify (i.val :: ·)
    return s.exprs[i].term : StateT (List Nat) Read Expr)
  let name := fun k => field j k >>= lookupIndex s.names
  match tag with
  | "const" =>
    let us ← liftM ((← (← field j "us").getArr?).mapM (lookupIndex s.levels))
    return .const (← name "name") us.toList
  | "bvar" => return .bvar (← j.getNat?)
  | "sort" => return .sort (← lookupIndex s.levels j)
  | "app" => return .app (← term "fn") (← term "arg")
  | "lam" | "forallE" =>
    let n ← name "name"
    let t ← term "type"
    let b ← term "body"
    let bi ← decBinder (← (← field j "binderInfo").getStr?)
    return if tag == "lam" then .lam n t b bi else .forallE n t b bi
  | "letE" =>
    return .letE (← name "name") (← term "type") (← term "value") (← term "body") (← (← field j "nondep").getBool?)
  | "proj" => return .proj (← name "typeName") (← (← field j "idx").getNat?) (← term "struct")
  | "natVal" =>
    let some n := (← j.getStr?).toNat? | throw "invalid exported natural literal"
    return .lit (.natVal n)
  | "strVal" => return .lit (.strVal (← j.getStr?))
  | _ => throw s!"unknown export expression {tag}"

private def SignatureSource.atRoots (d : SignatureSource) (typeRoot : Nat) (valueRoot : Option Nat) :
    Read ExportDecl := do
  let safeHead := match d.kind with
    | .definition safe | .inductiveType safe | .constructor safe _ => safe
    | .other => false
  let pathBody ← if pathDefinitions.contains d.name then do
    let .definition _ := d.kind | throw s!"fixed path is not a definition: {d.name}"
    let some e := d.value | throw s!"missing value for path definition {d.name}"
    some <$> ClosedExpr.ofExpr e
    else pure none
  let templateBody ← match d.kind, d.name, d.value with
    | .definition true, .str _ "_template", some e => some <$> ClosedExpr.ofExpr e
    | _, _, _ => pure none
  let constructorInfo := match d.kind with | .constructor _ c => some c | _ => none
  let signature : Signature := {
    levels := d.levels, type := ← ClosedExpr.ofExpr d.type, pathBody, templateBody, constructorInfo, safeHead }
  return ⟨signature, typeRoot, valueRoot⟩

private def recordSignature (s : Arena) (decls : Declarations) (tag : String) (j : Json) : Read Declarations := do
  let n ← lookupIndex s.names (← field j "name")
  if decls.contains n then throw s!"duplicate exported declaration: {n}"
  let us ← (← (← field j "levelParams").getArr?).mapM (lookupIndex s.names)
  let typeRoot ← readIndex s.exprs (← field j "type")
  let valueRoot ← (field j "value").toOption.mapM (readIndex s.exprs)
  let kind ← match tag with
    | "def" => pure (.definition ((← (← field j "safety").getStr?) == "safe"))
    | "types" => pure (.inductiveType (!(← (← field j "isUnsafe").getBool?)))
    | "ctors" => pure <| .constructor (!(← (← field j "isUnsafe").getBool?)) {
        inductiveName := ← lookupIndex s.names (← field j "induct")
        params := ← (← field j "numParams").getNat?
        fields := ← (← field j "numFields").getNat? : Constructor }
    | _ => pure .other
  let d : SignatureSource := ⟨n, us.toList, s.exprs[typeRoot].term, kind, valueRoot.map fun i => s.exprs[i].term⟩
  return decls.insert n (← d.atRoots typeRoot.val (valueRoot.map Fin.val))

private def record (s : Arena) (j : Json) : Read Arena := do
  let keys := (← j.getObj?).toList
  let indexed := fun key size => do
    let i ← (← field j key).getNat?
    unless i == size do throw s!"out-of-order export {key} {i}, expected {size}"
    let [(tag, value)] := keys.filter (·.1 != key) | throw "expected a single tagged export node"
    return (tag, value)
  if (field j "ie").isOk then
    let (tag, v) ← indexed "ie" s.exprs.size
    return {s with exprs := s.exprs.push (← readExpr s tag v)}
  if (field j "in").isOk then
    let (tag, v) ← indexed "in" s.names.size
    let pre ← lookupIndex s.names (← field v "pre")
    let n ← match tag with
      | "str" => pure (Name.str pre (← (← field v "str").getStr?))
      | "num" => pure (Name.num pre (← (← field v "i").getNat?))
      | _ => throw "unknown export name node"
    return {s with names := s.names.push n}
  if (field j "il").isOk then
    let (tag, v) ← indexed "il" s.levels.size
    return {s with levels := s.levels.push (← readLevel s tag v)}
  let [(tag, v)] := keys | throw "expected one declaration"
  if tag == "inductive" then
    let mut decls := s.declarations
    for part in ["types", "ctors", "recs"] do
      decls ← (← (← field v part).getArr?).foldlM (fun acc row => recordSignature s acc part row) decls
    return {s with declarations := decls}
  unless ["axiom","def","opaque","thm","quot"].contains tag do throw s!"unknown export record {tag}"
  let decls ← recordSignature s s.declarations tag v
  if tag == "thm" then
    let n ← lookupIndex s.names (← field v "name")
    if (`Arta.KeyAgreement).isPrefixOf n then
      let some d := decls[n]? | throw "missing agreement declaration"
      let body ← Term.fromExport [] (← lookupIndex s.exprs (← field v "value")).term
      return {s with declarations := decls, reflDecls := s.reflDecls.push ⟨d.signature.levels, d.signature.type, body⟩}
  return {s with declarations := decls}

private def parameterMarker (n : Name) : Bool := n == `autoParam || n == `optParam

/-- Follow references in the completed export, including references within an
inductive block. Propagating from the two markers visits each marked node once,
even when declarations form a cycle or share a large expression. -/
private def completeSignatures (prior : Signatures) (decls : Declarations) (nodes : Array α)
    (dependencies : α → List Nat × List Name) : Signatures := Id.run do
  let mut parents : Array (List Nat) := Array.replicate nodes.size []
  let mut marked : Std.HashSet Nat := {}
  let mut todo := []
  for node in nodes, i in [:nodes.size] do
    let (operands, names) := dependencies node
    let mut children := operands
    let mut seed := false
    for n in names do
      if parameterMarker n then seed := true
      if let some d := decls[n]? then
        children := d.typeRoot :: d.valueRoot.toList ++ children
      else if let some d := prior[n]? then
        seed := seed || d.forbiddenBinder || d.valueUsesForbiddenParam
    if seed then
      marked := marked.insert i
      todo := i :: todo
    for child in children do parents := parents.modify child (i :: ·)
  for _ in [:nodes.size] do
    let i :: rest := todo | break
    todo := rest
    for parent in parents[i]! do
      unless marked.contains parent do
        marked := marked.insert parent
        todo := parent :: todo
  return decls.fold (init := prior) fun sigs n d =>
    sigs.insert n {d.signature with
      forbiddenBinder := marked.contains d.typeRoot
      valueUsesForbiddenParam := d.valueRoot.any marked.contains}

/-- A chapter supplies kernel expressions directly. Its bounded traversal gives
the globals in each root. The same declaration and dependency rules apply to
these roots as to an indexed export, including forward references in a block. -/
def extendSignatures [Monad m] [MonadLiftT Read m] (prior : Signatures) (records : Array SignatureSource)
    (globals : Expr → m (List Name)) : m Signatures := do
  let mut roots := #[]
  let mut decls : Declarations := {}
  for d in records do
    if prior.contains d.name || decls.contains d.name then
      liftM (m := Read) (throw s!"duplicate declaration in scope: {d.name}")
    let typeRoot := roots.size
    roots := roots.push (← globals d.type)
    let valueRoot := d.value.map fun _ => roots.size
    if let some value := d.value then roots := roots.push (← globals value)
    decls := decls.insert d.name (← liftM (d.atRoots typeRoot valueRoot))
  for names in roots do
    for n in names do
      unless prior.contains n || decls.contains n || parameterMarker n do
        liftM (m := Read) (throw s!"declaration reference absent from the signature prefix: {n}")
  return completeSignatures prior decls roots (fun names => ([], names))

structure ExportPrefix where
  sigs : Signatures
  names : Array Name
  levels : Array Level
  exprCount : Nat
  reflDecls : Array Canonical.ReflDecl

/-- Decode the export that the driver froze. The same bytes can be supplied to
the kernel and to the library without giving the library access to a file. -/
def readPrefix (bytes : ByteArray) : Read ExportPrefix := do
  let some text := String.fromUTF8? bytes | throw "inert export is not valid UTF-8"
  let mut s : Arena := {}
  let mut lineNo := 0
  for line in text.lines do
    lineNo := lineNo + 1
    let row ← (Json.parse line.toString).mapError fun e => s!"inert export, line {lineNo}: {e}"
    if lineNo == 1 then
      let version ← (← field (← field (← field row "meta") "format") "version").getStr?
      unless version == "3.1.0" do throw s!"unsupported export format {version}"
    else
      s ← (record s row).mapError fun e => s!"inert export, line {lineNo}: {e}"
  if lineNo == 0 then throw "empty inert export"
  if s.declarations.isEmpty then throw "inert export contains no declarations"
  let sigs := completeSignatures {} s.declarations s.exprs fun node =>
    (node.operands, match node.term with | .const n _ | .proj n _ _ => [n] | _ => [])
  return ⟨sigs, s.names, s.levels, s.exprs.size, s.reflDecls⟩

def readSignatures (bytes : ByteArray) : Read Signatures := return (← readPrefix bytes).sigs

end ArtaReader
