import ArtaReader.BookInput
import Lean.Data.Json.Printer

open Lean ArtaReader

-- A small caller's allowance lets the budget-exhaustion control trigger on eight pool edges.
private def row (depth : Nat) (target : Json) (typeRoot : Nat := depth) : Json := Id.run do
  let mut nodes := #[Json.arr #["sort", .arr #["zero"]]]
  for i in [:depth] do
    nodes := nodes.push (.arr #["forall", .arr #["x"], "explicit", i, i])
  return Json.mkObj [
    ("owner", .arr #["Book", "op"]),
    ("pattern", Json.mkObj [("written", "x ⊕ y"), ("symbols", .arr #["⊕"]),
      ("fields", .arr #[.arr #["x", "proposition"], .arr #["y", "proposition"]])]),
    ("group", "conjunction"), ("groups", .arr #[]), ("tighter", .arr #[]), ("target", target),
    ("nodes", .arr nodes), ("type", typeRoot), ("parameters", .arr #[0, 1])]

private def checkRows (rs : Array Json) (fuel : Nat)
    (definition : Name → Read Signature := fun _ => throw "kernel check required") : Canonical.Check Unit :=
  let sigs := (({} : Signatures).insert `And {levels := [], type := .sort .zero}).insert `Eq
    {levels := [`u], type := .sort .zero} |>.insert `Not {levels := [], type := .sort .zero}
  let ctx := Context.empty sigs {chapterNames := .ofList [`Book.op._template]}
  FormulaRead.result (do
    discard <| readBookTable definition ctx rs 1024) fuel

private def checkRow (r : Json) (fuel : Nat)
    (definition : Name → Read Signature := fun _ => throw "kernel check required") : Canonical.Check Unit :=
  checkRows #[r] fuel definition

#guard (checkRow (row 8 (.arr #["And"])) 128) matches .error (.noVerdict "notation search budget exhausted")
#guard (checkRow (row 1 (.arr #["And"])) 128) matches
  .error (.refused "bookRows[0].target: template type differs from the kernel declaration of And")
#guard (checkRow (row 1 (Json.mkObj [("body", 0)])) 128) matches .error (.noVerdict "bookRows[0]: kernel check required")

private def sample := row 0 (.arr #["And"])

-- Machine fields have the same verdict at the request root and inside a row, located at the row.
#guard (checkRow Json.null 128) matches .error (.noVerdict "bookRows[0]: object expected")
#guard (checkRow (Json.mkObj []) 128) matches .error (.noVerdict "bookRows[0]: unexpected notation declaration fields")
#guard (checkRow (sample.setObjVal! "group" Json.null) 128) matches .error (.noVerdict _)
#guard (checkRow (sample.setObjVal! "type" 8) 128) matches .error (.noVerdict _)
#guard (checkRow (sample.setObjVal! "nodes" (.arr #[.arr #["unknown"]])) 128) matches
  .error (.noVerdict "bookRows[0]: nodes[0]: unknown context expression")
#guard (checkRow (sample.setObjVal! "nodes" (.arr #[.arr #["app", 7, 7]])) 128) matches .error (.noVerdict _)
#guard (checkRow (sample.setObjVal! "nodes" (.arr #[.arr #["proj", .arr #["Missing"], 0, 0]])) 128) matches
  .error (.noVerdict "bookRows[0]: nodes[0]: projection type absent from inert export: Missing")
#guard (checkRow (row 0 (.arr #["Or"])) 128) matches
  .error (.noVerdict "bookRows[0]: template head absent from kernel interface: Or")
#guard (checkRow (sample.setObjVal! "nodes" (.arr #[.arr #["local", 0]])) 128) matches
  .error (.refused "bookRows[0].target: open expression at an exported declaration root")
#guard (checkRow (sample.setObjVal! "nodes" (.arr #[.arr #["mvar", .arr #["m"]]])) 128) matches
  .error (.refused "bookRows[0].target: unresolved term metavariable in input")
-- A wire defect gets no verdict wherever it is: before or after an authored defect, in another
-- row or in the same one.
private def misgrouped := sample.setObjVal! "group" "nosuchband"
#guard (checkRows #[misgrouped, Json.mkObj []] 128) matches
  .error (.noVerdict "bookRows[1]: unexpected notation declaration fields")
#guard (checkRows #[Json.mkObj [], misgrouped] 128) matches
  .error (.noVerdict "bookRows[0]: unexpected notation declaration fields")
#guard (checkRow (misgrouped.setObjVal! "groups" (.arr #[.arr #[1, 2, 3]])) 128) matches
  .error (.noVerdict "bookRows[0]: invalid associativity declaration")
#guard (checkRow (sample.setObjVal! "nodes" (.arr #[.arr #["mvar", .arr #["m"]], .arr #["unknown"]])) 128) matches
  .error (.noVerdict "bookRows[0]: nodes[1]: unknown context expression")
-- An author's refusal of one part of a row names that part's place in the row.
#guard (checkRow misgrouped 128) matches
  .error (.refused "bookRows[0].group: unknown fixed precedence group 'nosuchband'")
#guard (checkRow (sample.setObjVal! "groups" (.arr #[.arr #["conjunction", "sideways"]])) 128) matches
  .error (.refused "bookRows[0].groups[0]: unknown associativity")
#guard (checkRow (sample.setObjVal! "tighter" (.arr #[.arr #["conjunction", "nosuchband"]])) 128) matches
  .error (.refused "bookRows[0].tighter[0]: unknown fixed precedence group 'nosuchband'")
#guard (checkRow (sample.setObjVal! "parameters" (.arr #[0, 5])) 128) matches
  .error (.refused "bookRows[0].parameters[1]: field ordinal outside notation declaration")
#guard (checkRow (sample.setObjVal! "pattern" (Json.mkObj [("big", "⊕"), ("domain", "sideways")])) 128) matches
  .error (.refused "bookRows[0].pattern.domain: R5: unknown generator domain")
-- A target the author may name but the engine did not declare is a defect of the engine's input,
-- before or after an authored row, and in the same row.
private def missingHead := row 0 (.arr #["Or"])
private def templateRow := row 0 (Json.mkObj [("body", 0)])
private def unavailableHead := row 0 (.arr #["NoSuch", "head"])
#guard (checkRows #[misgrouped, missingHead] 128) matches
  .error (.noVerdict "bookRows[1]: template head absent from kernel interface: Or")
#guard (checkRows #[missingHead, misgrouped] 128) matches
  .error (.noVerdict "bookRows[0]: template head absent from kernel interface: Or")
#guard (checkRow (missingHead.setObjVal! "group" "nosuchband") 128) matches
  .error (.noVerdict "bookRows[0]: template head absent from kernel interface: Or")
#guard (checkRows #[misgrouped, templateRow] 128) matches .error (.noVerdict "bookRows[1]: kernel check required")
#guard (checkRow (templateRow.setObjVal! "group" "nosuchband") 128) matches
  .error (.noVerdict "bookRows[0]: kernel check required")
-- A target the author may not name stays the author's defect, refused at the row's target.
#guard (checkRow unavailableHead 128) matches
  .error (.refused "bookRows[0].target: name unavailable at this position: NoSuch.head")
-- A declared head the author may not name still has its universes, so an undeclared one in the
-- client's wire gets no verdict. Universe 0 of Eq is declared, so its control is the author's
-- refusal; an undeclared head's universes are unknown, so unavailableHead stays an author refusal.
private def universeNodes (i : Nat) : Json := .arr #[.arr #["sort", .arr #["universe", i]]]
#guard (checkRow ((row 0 (.arr #["Eq"])).setObjVal! "nodes" (universeNodes 3)) 128) matches
  .error (.noVerdict "bookRows[0]: nodes[0]: undeclared template universe")
#guard (checkRow ((row 0 (.arr #["Not"])).setObjVal! "nodes" (universeNodes 0)) 128) matches
  .error (.noVerdict "bookRows[0]: nodes[0]: undeclared template universe")
#guard (checkRow ((row 0 (.arr #["Eq"])).setObjVal! "nodes" (universeNodes 0)) 128) matches
  .error (.refused "bookRows[0].target: name unavailable at this position: Eq")
#guard (checkRow (unavailableHead.setObjVal! "nodes" (universeNodes 3)) 128) matches
  .error (.refused "bookRows[0].target: name unavailable at this position: NoSuch.head")
-- For templates, when the checked driver declares an unavailable template, its universes are the
-- declaration's. The bare reader declares none, so they stay unknown.
private def unavailableTemplate (i : Nat) : Json :=
  ((row 0 (Json.mkObj [("body", 0)])).setObjVal! "owner" (.arr #["Book", "t"])).setObjVal! "nodes" (universeNodes i)
private def declaresTemplate : Name → Read Signature := fun n =>
  if n == `Book.t._template then pure {levels := [`u], type := .sort .zero} else throw "kernel check required"
#guard (checkRow (unavailableTemplate 3) 128 declaresTemplate) matches
  .error (.noVerdict "bookRows[0]: nodes[0]: undeclared template universe")
#guard (checkRow (unavailableTemplate 0) 128 declaresTemplate) matches .error (.refused
  "bookRows[0].target: template definition unavailable at this position: Book.t._template")
#guard (checkRow (unavailableTemplate 3) 128) matches .error (.refused
  "bookRows[0].target: template definition unavailable at this position: Book.t._template")
-- A no verdict names the position of the machine input, so one fault in two rows, or in two nodes
-- of a row, gives distinct locations.
private def eqNodes (universes : Array Nat) (typeRoot : Nat) : Json :=
  ((row 0 (.arr #["Eq"])).setObjVal! "nodes" (.arr (universes.map fun (i : Nat) => .arr #["sort", .arr #["universe", i]]))).setObjVal!
    "type" typeRoot
#guard (checkRows #[eqNodes #[3] 0, sample] 128) matches
  .error (.noVerdict "bookRows[0]: nodes[0]: undeclared template universe")
#guard (checkRows #[sample, eqNodes #[3] 0] 128) matches
  .error (.noVerdict "bookRows[1]: nodes[0]: undeclared template universe")
#guard (checkRow (eqNodes #[0, 3] 1) 128) matches
  .error (.noVerdict "bookRows[0]: nodes[1]: undeclared template universe")

-- The phase order as a property. Over seeded shuffles of mixed rows, a request holding any defect of
-- the engine's input gets no verdict, and one holding only authored defects is refused.
private def engineDefects : List Json :=
  [Json.mkObj [], misgrouped.setObjVal! "groups" (.arr #[.arr #[1, 2, 3]]), missingHead, templateRow,
    sample.setObjVal! "nodes" (.arr #[.arr #["mvar", .arr #["m"]], .arr #["unknown"]]),
    (row 0 (.arr #["Eq"])).setObjVal! "nodes" (.arr #[.arr #["sort", .arr #["universe", 3]]])]
private def authoredDefects : List Json :=
  [misgrouped, unavailableHead, sample.setObjVal! "nodes" (.arr #[.arr #["mvar", .arr #["m"]]])]

private def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- A seeded subset of a pool, in a seeded order, and whether it holds a defect of the engine's input
(the pool's flag). An empty draw is `fallback`. -/
private def seededDraw (pool : List (α × Bool)) (fallback : α × Bool) (seed : Nat) : List α × Bool := Id.run do
  let mut s := lcg (seed + 1)
  let mut keyed : List (Nat × α × Bool) := []
  for (r, engine) in pool do
    s := lcg s
    if (s >>> 33) % 2 == 0 then
      s := lcg s
      keyed := (s >>> 16, r, engine) :: keyed
  let chosen := (keyed.mergeSort fun a b => a.1 ≤ b.1).map (·.2)
  let chosen := if chosen.isEmpty then [fallback] else chosen
  return (chosen.map (·.1), chosen.any (·.2))

private def mixedRows : Nat → List Json × Bool :=
  seededDraw (engineDefects.map (·, true) ++ authoredDefects.map (·, false)) (misgrouped, false)

private def phaseOrderHolds (seed : Nat) : Bool :=
  let (rows, engine) := mixedRows seed
  match checkRows rows.toArray (2 ^ 20), engine with
  | .error (.noVerdict _), true => true
  | .error (.refused _), false => true
  | _, _ => false

#guard (List.range 256).all phaseOrderHolds
#guard ((List.range 256).map (fun seed => (mixedRows seed).2)).contains false
#guard ((List.range 256).map (fun seed => (mixedRows seed).1.length)).any (· ≥ 5)

-- The same holds at the request: an unresolved metavariable or an anonymous visible local in the
-- telescope hides no defect of the engine's input, in the telescope, the expected expression or a row.
private def entry (name : Json) (type : Nat) : Json := Json.mkObj [("name", name), ("type", type),
  ("value", .null), ("nondep", .null), ("binder", "explicit"), ("kind", "default")]

private def requestWith (nodes : Array Json) (entries : Array Json) (rows : Array Json)
    (expected : Json := .null) (instances : Array Json := #[]) : Json :=
  Json.mkObj [("version", 1), ("source", "P"), ("start", 0), ("generalize", false), ("quotation", false),
    ("nodes", .arr nodes),
    ("scope", Json.mkObj [("module", .arr #[]), ("namespace", .arr #[]), ("opens", .arr #[]), ("scoped", .arr #[]),
      ("moduleConstants", .arr #[.arr #["Book", "op", "_template"]])]),
    ("telescope", .arr entries), ("instances", .arr instances), ("expected", expected), ("bookRows", .arr rows)]

private def requestAnswer (j : Json) : Except Search.Failure String :=
  Search.evaluate (do
    match ← decodeBookRequest (fun _ => throw "kernel check required") {} j 1024 with
    | .ok _ => pure "admitted"
    | .error why => pure s!"refused: {why.message}") 4096

private def sortNode : Json := .arr #["sort", .arr #["zero"]]
private def mvarNode : Json := .arr #["mvar", .arr #["m"]]
private def named : Json := .arr #["P"]
private def anonymous : Json := .arr #[]
-- Nodes: 0 a sort, 1 an unresolved metavariable, 2 a local outside every telescope, 3 a loose bvar,
-- 4 a number where a type belongs.
private def defects : Array Json := #[sortNode, mvarNode, .arr #["local", 5], .arr #["bvar", 0], .arr #["nat", 0]]

-- The cascade rule. After an unresolved metavariable, a later entry is still checked for everything
-- decided without types, so a local out of range gets no verdict. A typing failure there may just
-- follow from the hole, so only the hole is reported.
#guard requestAnswer (requestWith defects #[entry named 4] #[]) matches .error (.grammar _)
#guard requestAnswer (requestWith defects #[entry named 1, entry named 4] #[]) matches
  .ok "refused: unresolved term metavariable in input"

#guard requestAnswer (requestWith defects #[entry named 1] #[]) matches
  .ok "refused: unresolved term metavariable in input"
#guard requestAnswer (requestWith #[sortNode] #[entry anonymous 0] #[]) matches
  .ok "refused: visible local has an anonymous name"
-- Even an unused node with an unresolved metavariable comes before an anonymous local.
#guard requestAnswer (requestWith defects #[entry anonymous 0] #[]) matches
  .ok "refused: unresolved term metavariable in input"
#guard requestAnswer (requestWith defects #[entry named 1] #[Json.mkObj []]) matches
  .error (.grammar "bookRows[0]: unexpected notation declaration fields")
#guard requestAnswer (requestWith (defects.push (.arr #["unknown"])) #[entry named 1] #[]) matches
  .error (.grammar "nodes[5]: unknown context expression")
#guard requestAnswer (requestWith defects #[entry anonymous 0] #[Json.mkObj []]) matches
  .error (.grammar "bookRows[0]: unexpected notation declaration fields")
#guard requestAnswer (requestWith defects #[entry named 1, entry named 2] #[]) matches
  .error (.grammar "telescope[1]: local 5 outside telescope")
#guard requestAnswer (requestWith defects #[entry named 1, entry named 3] #[]) matches
  .error (.grammar "telescope[1]: loose bound variable 0")
#guard requestAnswer (requestWith defects #[entry anonymous 0, entry named 2] #[]) matches
  .error (.grammar "telescope[1]: local 5 outside telescope")
#guard requestAnswer (requestWith defects #[entry named 2, entry anonymous 0] #[]) matches
  .error (.grammar "telescope[0]: local 5 outside telescope")
#guard requestAnswer (requestWith defects #[entry anonymous 2] #[]) matches
  .error (.grammar "telescope[0]: local 5 outside telescope")
#guard requestAnswer (requestWith defects #[entry named 1] #[] (expected := 2)) matches
  .error (.grammar "expected: local 5 outside telescope")
#guard requestAnswer (requestWith defects #[entry anonymous 0] #[] (expected := 2)) matches
  .error (.grammar "expected: local 5 outside telescope")
#guard requestAnswer (requestWith defects #[entry named 1] #[missingHead]) matches
  .error (.grammar "bookRows[0]: template head absent from kernel interface: Or")
#guard requestAnswer (requestWith defects #[entry anonymous 0] #[templateRow]) matches
  .error (.grammar "bookRows[0]: kernel check required")

-- The instance class needs no typing, so it is checked on every entry: a wrong class gets no verdict
-- before or after an unresolved metavariable. Nodes 5 to 9 are locals 0 to 4, for the instances'
-- terms. A class whose head is the hole is left to the author's refusal.
private def instanceNodes : Array Json := defects ++ (List.range 5).toArray.map fun i => .arr #["local", .num (.fromNat i)]
private def wrongClass (position : Nat) : Json :=
  Json.mkObj [("term", .num (.fromNat (5 + position))), ("class", .arr #["Wrong"])]
#guard requestAnswer (requestWith instanceNodes #[entry named 1, entry named 0] #[] (instances := #[wrongClass 1]))
  matches .error (.grammar "telescope[1]: active instance has the wrong class")
#guard requestAnswer (requestWith instanceNodes #[entry named 0, entry named 1] #[] (instances := #[wrongClass 0]))
  matches .error (.grammar "telescope[0]: active instance has the wrong class")
-- An instance's own fields are located at the instance.
#guard requestAnswer (requestWith instanceNodes #[entry named 0] #[] (instances := #[wrongClass 0, wrongClass 0]))
  matches .error (.grammar "instances[1]: duplicate active instance")
#guard requestAnswer (requestWith instanceNodes #[entry named 1] #[] (instances := #[wrongClass 0])) matches
  .ok "refused: unresolved term metavariable in input"

-- The phase order over seeded shuffles of telescope entries: a wrong-class instance, a local out of
-- range and a loose bound variable are the engine's; an unresolved metavariable and an anonymous
-- visible local are the author's. Each entry's type is closed, so any order is a telescope.
private def entryPool : List ((Json × Bool) × Bool) :=
  [((entry named 0, true), true), ((entry named 2, false), true), ((entry named 3, false), true),
    ((entry named 1, false), false), ((entry anonymous 0, false), false)]

private def entryOrderHolds (seed : Nat) : Bool :=
  let (chosen, engine) := seededDraw entryPool ((entry named 1, false), false) seed
  let instances := chosen.zipIdx.filterMap fun ((_, inst), i) => if inst then some (wrongClass i) else none
  match requestAnswer (requestWith instanceNodes (chosen.map (·.1)).toArray #[] (instances := instances.toArray)),
      engine with
  | .error (.grammar _), true => true
  | .ok answer, false => answer.startsWith "refused: "
  | _, _ => false

#guard (List.range 256).all entryOrderHolds
-- Both orders of a wrong-class instance and an unresolved metavariable are drawn.
private def drawsInOrder (first second : Json) : Bool := (List.range 256).any fun seed =>
  ((seededDraw entryPool ((entry named 1, false), false) seed).1.map (·.1)).filter
    (fun e => e == first || e == second) == [first, second]
#guard drawsInOrder (entry named 1) (entry named 0)
#guard drawsInOrder (entry named 0) (entry named 1)

-- The checked driver can supply the signature. Its body root has the same allowance as its type.
#guard (checkRow (row 8 (Json.mkObj [("body", 8)]) 0) 128
  (fun _ => pure {levels := [], type := .sort .zero})) matches .error (.noVerdict "notation search budget exhausted")

/-! A template row's four comparisons in `Template.ofBody`, of the checked template with the current
signature and of the row's frozen copies with the checked template, spend the row's allowance: one step
per node pair compared, universe-level nodes included. Each guard's allowance covers the row's other
work, 8,780 steps for the first row and 586 for the second, but not the comparisons, which add 24,586
(16,392 term nodes and the level `0` of each of their 8,194 sorts) and 10,254. -/

/-- `X 0 = Sort 0` and `X (k + 1) = X k → X k`: a tree of 2^(k+1) - 1 nodes. -/
private def arrowTower : Nat → Term Γ
  | 0 => .sort .zero
  | k + 1 => .forallE {name := `a} (arrowTower k) (arrowTower k) .default

/-- `arrowTower k` as row nodes: `Sort 0`, then k shared arrows. -/
private def arrowTowerNodes (k : Nat) : Array Json :=
  #[Json.arr #["sort", .arr #["zero"]]] ++ (List.range k).toArray.map fun i => .arr #["forall", .arr #["a"], "explicit", i, i]

/-- `L 0 = 0` and `L (k + 1) = max (L k) (L k)`: a level of 2^(k+1) - 1 nodes. -/
private def maxTower : Nat → Level
  | 0 => .zero
  | k + 1 => .max (maxTower k) (maxTower k)

/-- `maxTower k` as a row spells it, a tree. -/
private def maxTowerJson : Nat → Json
  | 0 => .arr #["zero"]
  | k + 1 => .arr #["max", maxTowerJson k, maxTowerJson k]

/-- `Book.op._template`, of type `∀ x y : X, R` and value `fun x y : X => x y`. -/
private def opTemplate (X R : {Γ : Binders} → Term Γ) : Signature :=
  { levels := [], safeHead := true,
    type := .forallE {name := `x} X (.forallE {name := `y} X R .default) .default,
    templateBody := some (.lam {name := `x} X (.lam {name := `y} X (.app (.var ⟨1, by decide⟩) (.var ⟨0, by decide⟩))
      .default) .default) }

/-- The row that writes `x ⊕ y` for `opTemplate`, given the nodes `x` of `X` and `r` of `R` in `pool`. -/
private def opRow (pool : Array Json) (x r : Nat) : Json :=
  let node (k : Nat) : Json := ((pool.size + k : Nat) : Json)
  let nodes := pool ++ #[.arr #["forall", .arr #["y"], "explicit", x, r], .arr #["forall", .arr #["x"], "explicit", x, node 0],
    .arr #["bvar", 1], .arr #["bvar", 0], .arr #["app", node 2, node 3],
    .arr #["lam", .arr #["y"], "explicit", x, node 4], .arr #["lam", .arr #["x"], "explicit", x, node 5]]
  ((row 0 (Json.mkObj [("body", node 6)])).setObjVal! "nodes" (.arr nodes)).setObjVal! "type" (node 1)

/-- The row read against a kernel interface whose only declaration is the template it writes for. -/
private def checkTemplate (template : Signature) (r : Json) (fuel : Nat) : Canonical.Check Unit :=
  let ctx := Context.empty (({} : Signatures).insert `Book.op._template template)
    {chapterNames := .ofList [`Book.op._template]}
  FormulaRead.result (discard <| readBookTable (fun _ => pure template) ctx #[r] 1024) fuel

-- A type and a value of about 4,096 nodes each, X being a tree of 2,047 nodes.
private def wideTemplate := opTemplate (arrowTower 10) (.sort .zero)
private def wideTemplateRow := opRow (arrowTowerNodes 10) 10 0
#guard checkTemplate wideTemplate wideTemplateRow Search.defaultFuel matches .ok ()
#guard checkTemplate wideTemplate wideTemplateRow 12000 matches .error (.noVerdict "notation search budget exhausted")
-- Few term nodes, but each of the five sorts carries a level of 1,023 nodes.
private def levelTemplate := opTemplate (.sort (maxTower 9)) (.sort (maxTower 9))
private def levelTemplateRow := opRow #[.arr #["sort", maxTowerJson 9]] 0 0
#guard checkTemplate levelTemplate levelTemplateRow Search.defaultFuel matches .ok ()
#guard checkTemplate levelTemplate levelTemplateRow 2000 matches .error (.noVerdict "notation search budget exhausted")

private def decodeSpine (binders : Nat) : Except Search.Failure Unit :=
  let spine := (List.range binders).foldl (init := Expr.sort .zero) fun body _ =>
    .forallE `x (.sort .zero) body .default
  Search.evaluate (discard <| Term.fromWire [] spine) 4096

#guard decodeSpine 1023 matches .ok ()
#guard decodeSpine 1024 matches .error .exhausted

/-! An export decodes through the same decoder, on an allowance of one step per byte of the export
(`readPrefix`). An exhausted load is `.exhausted` itself, never a grammar failure that reads alike. -/

/-- An inert export: names `T` and `u`, the `il` and `ie` lines given, then the axiom `T` at the last
expression line, with the universe parameter `u`. -/
private def exportOf (levelLines exprLines : List Json) : ByteArray :=
  let line (key : String) (i : Nat) (tag : String) (value : Json) := Json.mkObj [(key, i), (tag, value)]
  let names := [line "in" 1 "str" (Json.mkObj [("pre", 0), ("str", "T")]),
    line "in" 2 "str" (Json.mkObj [("pre", 0), ("str", "u")])]
  let axiom_ := Json.mkObj [("axiom", Json.mkObj [("levelParams", Json.arr #[2]), ("name", 1),
    ("type", ((exprLines.length - 1 : Nat) : Json))])]
  let header := Json.mkObj [("meta", Json.mkObj [("format", Json.mkObj [("version", "3.1.0")])])]
  "\n".intercalate ((header :: names ++ levelLines ++ exprLines ++ [axiom_]).map Json.compress) |>.toUTF8

private def exprLine (i : Nat) (tag : String) (value : Json) : Json := Json.mkObj [("ie", i), (tag, value)]

/-- The type is `decodeSpine`'s: n binders over `Sort 0`, a path of n + 1 nodes. -/
private def spineExport (n : Nat) : ByteArray :=
  exportOf [] (exprLine 0 "sort" 0 :: (List.range n).map fun i => exprLine (i + 1) "forallE"
    (Json.mkObj [("name", 1), ("type", 0), ("body", i), ("binderInfo", "default")]))

/-- k lines `app i i` over `Sort 0`: a tree of 2^(k+1) - 1 nodes from k + 1 short lines. -/
private def wideExport (k : Nat) : ByteArray :=
  exportOf [] (exprLine 0 "sort" 0 :: (List.range k).map fun i => exprLine (i + 1) "app"
    (Json.mkObj [("fn", i), ("arg", i)]))

/-- A type `Sort L`, where `L` is the last of the given level lines. -/
private def levelExport (levelLines : List Json) : ByteArray :=
  exportOf levelLines [exprLine 0 "sort" levelLines.length]

private def levelLine (i : Nat) (tag : String) (value : Json) : Json := Json.mkObj [("il", i), (tag, value)]

/-- `param u`, then k lines `max i i`: a level of 2^(k+1) - 1 nodes. -/
private def doublingLevels (k : Nat) : List Json :=
  levelLine 1 "param" 2 :: (List.range k).map fun i => levelLine (i + 2) "max" (Json.arr #[((i + 1 : Nat) : Json), ((i + 1 : Nat) : Json)])

/-- n lines `succ` over the zero level: a level of n + 1 nodes. -/
private def succLevels (n : Nat) : List Json :=
  (List.range n).map fun i => levelLine (i + 1) "succ" i

-- The depth cap: the spine of 1,023 binders reads and the one of 1,024 gets no verdict.
#guard (readSignatures (spineExport 1023)) matches .ok _
#guard (readSignatures (spineExport 1024)) matches .error .exhausted
-- The load's allowance: 16 lines decode to 131,071 occurrences, more than the export's bytes, and
-- 64 lines, 2^65 - 1 occurrences, stop within the bytes too.
#guard (wideExport 16).size < 2 ^ 17 - 1
#guard (readSignatures (wideExport 16)) matches .error .exhausted
#guard (readSignatures (wideExport 64)) matches .error .exhausted
-- Universe levels are bounded where the export builds them: a level of 1,023 or 1,024 nodes reads,
-- and one of 2,047 or 1,025 nodes gets no verdict.
#guard (readSignatures (levelExport (doublingLevels 9))) matches .ok _
#guard (readSignatures (levelExport (doublingLevels 10))) matches .error .exhausted
#guard (readSignatures (levelExport (succLevels 1023))) matches .ok _
#guard (readSignatures (levelExport (succLevels 1024))) matches .error .exhausted

-- A direct caller may wrap an instance's class type in metadata, at the type or inside its
-- application, and the class check reads through it as decoding does.
private def classSigs : Signatures :=
  (({} : Signatures).insert `C {levels := [], type := .sort (.succ .zero)}).insert `F
    {levels := [], type := .forallE {name := `x} (.sort (.succ .zero)) (.sort (.succ .zero)) .default}
private def snapshotWith (type : Expr) (cls : Name) : Except Search.Failure Unit :=
  Search.evaluate (discard <| Context.fromSnapshot classSigs {} `fresh [⟨`inst, type, none, .instImplicit, true, some cls⟩])
#guard snapshotWith (.const `C []) `C matches .ok ()
#guard snapshotWith (.mdata {} (.const `C [])) `C matches .ok ()
#guard snapshotWith (.mdata {} (.app (.mdata {} (.const `F [])) (.sort .zero))) `F matches .ok ()
#guard snapshotWith (.mdata {} (.const `C [])) `F matches .error (.grammar "telescope[0]: active instance has the wrong class")

-- One admission (rows 16 and 49). These rows pass every check of their parts, so they reach admission:
-- `Not` and `And` are safe heads with their kernel types, and the chapter may name `Not`.
private def admissionContext : Context [] :=
  let prop : ClosedExpr := .sort .zero
  let notSig : Signature := {levels := [], safeHead := true, type := .forallE {name := `a} prop (.sort .zero) .default}
  let andSig : Signature := {levels := [], safeHead := true,
                             type := .forallE {name := `a} prop (.forallE {name := `b} (.sort .zero) (.sort .zero) .default) .default}
  Context.empty ((({} : Signatures).insert `Not notSig).insert `And andSig) {chapterNames := .ofList [`Not]}

/-- A row of one or two proposition fields, meaning `Not` or `And`. -/
private def logicRow (owner written : String) (arity : Nat) (group : Json) (symbols : Array Json := #[]) : Json :=
  let (target, nodes) := if arity == 1
    then ("Not", #[Json.arr #["sort", .arr #["zero"]], .arr #["forall", .arr #["a"], "explicit", 0, 0]])
    else ("And", #[Json.arr #["sort", .arr #["zero"]], .arr #["forall", .arr #["b"], "explicit", 0, 0],
      .arr #["forall", .arr #["a"], "explicit", 0, 1]])
  Json.mkObj [("owner", .arr #["Book", .str owner]),
    ("pattern", Json.mkObj [("written", .str written), ("symbols", .arr symbols),
      ("fields", .arr ((#["p", "q"].extract 0 arity).map fun f => .arr #[.str f, "proposition"]))]),
    ("group", group), ("groups", .arr #[]), ("tighter", .arr #[]), ("target", .arr #[.str target]),
    ("nodes", .arr nodes), ("type", .num (.fromNat arity)),
    ("parameters", .arr ((List.range arity).toArray.map fun i => .num (.fromNat i)))]

private def declareRows (rs : Array Json) : Canonical.Check Unit :=
  FormulaRead.result (discard <| readBookTable (fun _ => throw "kernel check required") admissionContext rs 1024) (2 ^ 20)

#guard declareRows #[logicRow "meet" "p ◇ q" 2 "conjunction" #["◇"]] matches .ok ()
-- A fixed infix as a field separator, a W2-D control step 5 refuses: after `⟦P` the fixed `=` and the
-- row's separator compete (A3b).
#guard declareRows #[logicRow "separate" "⟦p = q⟧" 2 "addition"] matches .error (.refused
  "bookRows[0].pattern.written bytes [0,11): admission: A3b at Book.separate, with the fixed row 'infix='")

private def fieldRow (owner : Name) (pattern : Pattern) (group : Group) : BookRow :=
  ⟨owner, pattern, group, .priorField 0 (List.finRange pattern.arity)⟩
private def binary (s : String) : Pattern := .pieces [.field .proposition, .literal s .binary, .field .proposition]

/-- Rows declared in order on the empty table, each with its group declarations and edges. -/
private def declareTable (rows : List (BookRow × List (Group × Association) × List (Group × Group))) :
    Canonical.Check Unit :=
  FormulaRead.result (discard <| rows.foldlM (init := BookTable.empty) fun t (r, groups, edges) =>
    t.declare r ⟨0, 1⟩ groups edges) (2 ^ 20)

#guard Admission.fixedAdmitted.get.isSome

-- Row 16: the fixed list already reads `[p]` (A2). A request's row would also meet R4 after declaring.
private def bracket : Pattern := .pieces [.literal "[" .opening, .field .proposition, .literal "]" .closing]
#guard declareTable [(fieldRow `Book.bracket bracket (.fixed .application), [], [])] matches
  .error (.refused "admission: A2 at Book.bracket, with the fixed row 'list1'")

-- Row 49: a book group below the generators, then a generator row restating that edge (G3).
private def belowGenerators : BookRow × List (Group × Association) × List (Group × Group) :=
  (fieldRow `Book.g (binary "⊕") (.book `Book.g), [(.book `Book.g, .left)], [(.book `Book.g, .fixed .generator)])
#guard declareTable [belowGenerators] matches .ok ()
#guard declareTable [belowGenerators, (fieldRow `Book.big (.big "◇" .collection) (.fixed .generator), [],
  [(.book `Book.g, .fixed .generator)])] matches .error (.refused "admission: G3 at Book.big")

-- Binary √ and ¬ stay refused, by the pattern rule beside `*`.
#guard declareTable [(fieldRow `Book.root (binary "√") (.fixed .addition), [], [])] matches
  .error (.refused "'√' is a prefix operator")
#guard declareTable [(fieldRow `Book.negate (binary "¬") (.fixed .addition), [], [])] matches
  .error (.refused "'¬' is a prefix operator")

-- Row 63: the parser's bands associate negative and negation right, as admission's fixed groups do.
-- A declaration may restate that association, and may not give either group another.
private def restating (band : Band) (side : Association) : BookRow × List (Group × Association) × List (Group × Group) :=
  (fieldRow `Book.join (binary "⊕") (.fixed .addition), [(.fixed band, side)], [])
#guard declareTable [restating .negation .right] matches .ok ()
#guard declareTable [restating .negative .right] matches .ok ()
#guard declareTable [restating .negation .neither] matches
  .error (.refused "admission: G1 at Book.join, with the fixed row 'precedence'")
#guard declareTable [restating .negative .left] matches
  .error (.refused "admission: G1 at Book.join, with the fixed row 'precedence'")
