import ArtaModules.Inert
import ConLeche.Driver.Worker

open ArtaModules ConLeche ConLeche.Cached ConLeche.Modular

private def closed {α : Type} (x : Except CheckError α) : IO α :=
  match x with
  | .ok v => pure v
  | .error why => throw (IO.userError (toString why))

private def decoded (bytes : ByteArray) : IO (Array Declaration) := do
  return (← closed ((Frontend.parseBytes bytes).mapError Prod.fst)).decls

private def owns (ds : Array Declaration) (n : Name) : Except CheckError Nat := do
  let some i := (Array.finRange ds.size).find? (fun i => (declNames ds[i]).contains n)
    | throw (.invalid s!"fixture has no owner for {n}")
  return i.val

/-- Independently select the transitive context. The worker must check every read of
these supplied records, including reads invisible in their type. -/
private def closure (records : Array Declaration) (roots : List Name) : Except CheckError (Array Nat) := do
  let mut queued : Std.HashSet Nat := {}
  let mut selected := #[]
  let add (xs : Array Nat) (seen : Std.HashSet Nat) (ns : List Name) := do
    ns.foldlM (init := (xs, seen)) fun (acc, visited) n => do
      let i ← owns records n
      return if visited.contains i then (acc, visited) else (acc.push i, visited.insert i)
  (selected, queued) ← add selected queued roots
  for i in [:records.size] do
    let some k := selected[i]? | break
    let some d := records[k]? | throw (.internal "invalid fixture position")
    (selected, queued) ← add selected queued (recordReads d).toList
  let ds := selected.map (records[·]!)
  let order ← Driver.readOrder ds (ds.map (fun d => (recordReads d).toList))
  return order.map (selected[·]!)

private def bad (plans : Array Plan) (why : String) : IO Unit :=
  match checkPlans plans with
  | .ok _ => throw (IO.userError s!"accepted a development requiring {why}")
  | .error (.invalid actual) => unless actual.contains why do throw (IO.userError actual)
  | .error e => throw (IO.userError s!"wrong failure: {e}")

private def header := "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n"
private def readShift := header ++
  "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}\n" ++
  "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"shiftLeft\"}}\n" ++
  "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"Shift\"}}\n" ++
  "{\"const\":{\"name\":1,\"us\":[]},\"ie\":0}\n" ++
  "{\"forallE\":{\"binderInfo\":\"default\",\"body\":0,\"name\":0,\"type\":0},\"ie\":1}\n" ++
  "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":0,\"type\":0},\"ie\":2}\n" ++
  "{\"const\":{\"name\":2,\"us\":[]},\"ie\":3}\n" ++
  "{\"def\":{\"all\":[3],\"hints\":\"abbrev\",\"levelParams\":[],\"name\":3,\"safety\":\"safe\",\"type\":2,\"value\":3}}\n"

/-- Both implementations declare the same theorem. Body 1 uses the constructor
directly, body 4 passes the same proof through the identity at True. -/
private def theoremWire (name proofName : String) (body : Nat) := header ++
  r#"{"in":1,"str":{"pre":0,"str":"True"}}"# ++ "\n" ++
  (if proofName == "intro" then r#"{"in":2,"str":{"pre":1,"str":"intro"}}"#
   else r#"{"in":2,"str":{"pre":0,"str":"Fact"}}"#) ++ "\n" ++
  r#"{"in":3,"str":{"pre":0,"str":"NAME"}}"#.replace "NAME" name ++ "\n" ++
  r#"{"const":{"name":1,"us":[]},"ie":0}"# ++ "\n" ++
  r#"{"const":{"name":2,"us":[]},"ie":1}"# ++ "\n" ++
  r#"{"bvar":0,"ie":2}"# ++ "\n" ++
  r#"{"ie":3,"lam":{"binderInfo":"default","body":2,"name":0,"type":0}}"# ++ "\n" ++
  r#"{"app":{"arg":1,"fn":3},"ie":4}"# ++ "\n" ++
  r#"{"thm":{"all":[3],"levelParams":[],"name":3,"type":0,"value":BODY}}"#.replace "BODY" (toString body) ++ "\n"

private def replacement (wire : ByteArray) (forms : Array Declaration) : IO Unit := do
  let positions ← closed (closure forms [.str .anonymous "True"])
  let root : Plan := ⟨[], #[], wire, positions.map (fun i => (declNames forms[i]!).head!)⟩
  let ctx := (Array.range positions.size).map (fun i => (⟨0,i⟩ : ImportRef))
  let provider : Nat → Plan := fun body =>
    ⟨[0], ctx, (theoremWire "Fact" "intro" body).toUTF8, #[.str .anonymous "Fact"]⟩
  let transit : Plan := ⟨[1], #[], header.toUTF8, #[]⟩
  let reader : Plan := ⟨[2], ctx.push ⟨1,0⟩, (theoremWire "Use" "Fact" 1).toUTF8, #[.str .anonymous "Use"]⟩
  let plans := fun body => #[root, provider body, transit, reader]
  let previous ← closed (checkPlans (plans 1))
  let some owner := (Array.finRange previous.chapters.size)[1]? | throw (IO.userError "missing provider")
  let fresh ← closed (recheckOwner previous owner (plans 4))
  unless previous.checkedPositions == #[0,1,2,3] && fresh.checkedPositions == #[1] do
    throw (IO.userError s!"wrong fresh jobs: {previous.checkedPositions} then {fresh.checkedPositions}")
  match recheckOwner previous owner (plans 0) with
  | .error (.invalid why) => unless why.contains "type mismatch" do throw (IO.userError why)
  | .error e => throw (IO.userError (toString e))
  | .ok _ => throw (IO.userError "reused a changed proof whose type is wrong")
  IO.println "Replacing the proof reran only its owner. An invalid replacement was rejected."

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected reordered foundation")
  let wire ← IO.FS.readBinFile file
  let raw ← decoded wire
  let pre ← closed (Frontend.builtinPreludeE.mapError Prod.fst)
  let early ← closed (owns raw natShiftLeftName)
  unless early < (← closed (owns raw natBleName)) && early < (← closed (owns raw natSubName)) do
    throw (IO.userError "shiftLeft did not precede both dependencies")
  let prepared := Frontend.prepareD pre raw
  let ds := prepared.decls
  let shift ← closed (owns ds natShiftLeftName)
  unless (← closed (owns ds natBleName)) < shift && (← closed (owns ds natSubName)) < shift &&
      !prepared.hoisted.isEmpty do throw (IO.userError "pinned preparation did not hoist the ground")
  for op in [natDivName, natModName] do
    let pos ← closed (owns ds op)
    let earlier := Std.HashSet.ofList ((ds.extract 0 pos).toList.flatMap declNames)
    let ground := Driver.pinGround natOpPinSets op
    unless ground.contains eqName do throw (IO.userError s!"missing certificate ground for {op}")
    for n in ground do
      if n != op && ds.any (fun d => (declNames d).contains n) && !earlier.contains n then
        throw (IO.userError s!"late certificate dependency {n} for {op}")
  let iff := Name.str .anonymous "Iff"
  let block := ds[← closed (owns ds iff)]!
  unless !(declTables block).isEmpty do throw (IO.userError "fixture lacks a projection table")
  let forms := ds.map presentation
  let positions ← closed (closure forms [natShiftLeftName, iff])
  let exported := positions.map fun i => (declNames ds[i]!).head!
  let base : Plan := ⟨[], #[], wire, exported⟩
  let ctx := (Array.range positions.size).map fun i => (⟨0,i⟩ : ImportRef)
  let importer : Plan := ⟨[0], ctx, readShift.toUTF8, #[.str .anonymous "Shift"]⟩
  let shiftSlot := positions.idxOf shift
  let bleSlot := positions.idxOf (← closed (owns ds natBleName))
  let withoutBle := ctx.filter fun r => r.slot != bleSlot
  let lateBle := withoutBle.push ⟨0,bleSlot⟩
  let clean ← closed (checkPlans #[base, importer])
  unless clean.chapters.size == 2 && bleSlot < shiftSlot do throw (IO.userError "wrong development")
  bad #[base, {importer with context := withoutBle}] "missing context read"
  bad #[base, {importer with context := lateBle}] "before its record"
  bad #[base, {importer with imports := []}] "outside the imports"
  bad #[base, {importer with rawOwn := (readShift.replace "\"value\":3" "\"value\":0").toUTF8}]
    "type mismatch"
  IO.println s!"LocalOk controls passed for the foundation ({ds.size} verified jobs) and the importer ({ctx.size} context records, one own job)."
  replacement wire forms
