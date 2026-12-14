import ArtaReader.Elaborate
import ArtaReader.Input
import ArtaReader.BookInput

open Lean ArtaReader

/-- A closed root through the reader's one decoder, on an allowance of its own. -/
private def closedRoot (e : Lean.Expr) : ArtaReader.Read ArtaReader.ClosedExpr :=
  (ArtaReader.Search.evaluate (ArtaReader.ClosedExpr.fromWire e)).mapError toString

private def x : Binder := {name := `x}
private def y : Binder := {name := `y}

-- These judgments cannot be stated with an unbound index, with another
-- telescope of the same length, or with an ordinary variable as a citation.
#check_failure (Term.var (0 : Fin 1) : Term [])
#check_failure (show Term [y] from (Term.var 0 : Term [x]))
#check_failure (⟨0, by decide⟩ : FactRef [x])
#check_failure (⟨0, by decide⟩ : FactRef [{name := `h, role := .proofLocal}])
#check_failure (Context.mk)
#check_failure (Library.mk)
#check_failure (inferInstance : ToString (Term []))
#check_failure (inferInstance : Repr (Term []))

example (g : Context Γ) (t : Term Γ) (fuel : Nat) (e : Lean.Expr) (h : ((g.close t).erase 0).run' fuel = some e) :
    Term.ScopedAt 0 e :=
  Term.erase_scoped (g.close t) h

example (h : FactRef ({name := `x} :: Γ)) : ∃ old : FactRef Γ, h.val = old.val.succ :=
  fact_under_formula_binder _ h

example (initial : InitialContext) (cites : FactRef initial.binders) : False :=
  initial.noCitations cites

private def anonymousLocal (visible : Bool) : CapturedLocal :=
  ⟨.anonymous, .sort .zero, none, .default, visible, none⟩

private def anonymousSnapshot (visible : Bool) : Search InitialContext :=
  liftM (Context.fromSnapshot {} {} `fresh [anonymousLocal visible])

#guard Search.evaluate (anonymousSnapshot true) matches .error (.grammar "visible local has an anonymous name")
#guard Search.evaluate (anonymousSnapshot false) matches .ok _

-- The wire carries the raw Arta spelling. Lean source escapes the same name.
private def greekBinderRoundTrip (name : Name) (spelling : String) : Search Bool := do
  let (root, wire) ← (Term.lam (Γ := []) {name} (.sort .zero) (.var 0) .default).wire.run {}
  let some (.arr #[.str "lam", .arr #[.str written], _, _, _]) := wire.nodes[root]? | return false
  let decoded ← readNodes {} wire.nodes wire.nodes.size
  let some (.lam restored (.sort .zero) (.bvar 0) .default) := decoded[root]? | return false
  return written == spelling && restored == name && restored.toString == s!"«{spelling}»" &&
    restored.toString.toName == name

#guard Search.evaluate (greekBinderRoundTrip `«λ» "λ") matches .ok true
#guard Search.evaluate (greekBinderRoundTrip `«Π» "Π") matches .ok true
#guard Search.evaluate (greekBinderRoundTrip `«Σ» "Σ") matches .ok true

-- Inferring the binder visits the application and its two operands before
-- elaborating them, and applying `f` checks its one argument. Both passes draw on
-- the caller's remaining work, including the comparisons of types and levels.
private def inferFunction : Search Bool := do
  let c ← (Context.empty {}).bind `f (.forallE {name := `p} (.sort .zero) (.sort .zero) .default)
  let formula ← parse c.scope _ "fun i ↦ f i"
  return (← elaborate c formula none).isOk

#guard Search.evaluate inferFunction 15 matches .error .exhausted
#guard Search.evaluate inferFunction 16 matches .ok true

private def resolveFin (scope : Scope) : Read HostName := do
  let id ← Lexicon.check .publicName "Fin"
  let .global ref ← (Library.atScope scope).resolve scope [] id | throw "unexpected local"
  return ref.val

private def globalFin (scope : Scope) := (resolveFin scope).toOption
private def bookFin : Scope :=
  {namespaceName := `Book.Chapter.Section, chapterNames := .ofList [`Book.Chapter.Fin]}

#guard resolveFin bookFin matches .error "name outside the fixed interface or scope: Fin (Book.Chapter.Fin)"
#guard globalFin {bookFin with chapterNames := {}} == some .fin
#guard resolveFin {bookFin with namespaceName := `Other, opens := [.simple `Book.Chapter []]} matches
  .error "ambiguous name: Fin (Fin, Book.Chapter.Fin)"
#guard globalFin {bookFin with namespaceName := `Other, opens := [.simple `Book.Chapter [`Fin]]} == some .fin
#guard (globalFin {opens := [.alias `Fin `Other.Imported]}).isNone
#guard globalFin {opens := [.alias `Fin `Fin, .alias `Fin `Fin]} == some .fin

-- A visible binder cannot shadow any public spelling in the fixed host table.
#guard Lexicon.fixedSpellings.all fun (spelling, _) =>
  match checkBinder {} [] {name := .str .anonymous spelling} with
  | .error reason => reason == s!"fixed name cannot be rebound: {spelling}"
  | .ok _ => false

-- A fixture reader that revisits the same operand must fail on the second visit.
private def readOperands (second : Range.Position) : FormulaRead Range.WrittenNodes := do
  let c := Context.empty {}
  let read := fun path => Range.recordWritten (m := Range.ReadingM) path c (.sort .zero)
  let (_, state) ← (do discard <| read (Range.Position.root.child 0); discard <| read second).run Range.ReadingState.oracle
  return state.written

#guard (readOperands (Range.Position.root.child 0)).result matches .error (.refused "a written subtree was elaborated twice at [0]")
#guard (readOperands (Range.Position.root.child 1)).result.toOption.any fun rows =>
  rows.size == 2 && (rows.find? (Range.Position.root.child 0)).isSome && (rows.find? (Range.Position.root.child 1)).isSome

-- Closed subtraction is evaluated in integers, including an empty inclusive range.
#guard (Range.bounds (Γ := []) (.add (.numeral 1) (.numeral 1)) (.sub (.numeral 0) (.numeral 1))).toOption ==
  some ⟨2, -1⟩
#guard (Range.bounds (Γ := []) (.sub (.numeral 0) (.numeral 1)) (.numeral 5)) matches .error (.refused _)
#guard (Range.bounds (Γ := [x]) (.numeral 0) (.coordinate ⟨0, by decide⟩)) matches .error (.noVerdict _)

-- A client can decode the exact bytes passed to the kernel without a filesystem capability.
example : ByteArray → Except Search.Failure Signatures := readSignatures
private def tinyExport := String.intercalate "\n" [
  r#"{"meta":{"format":{"version":"3.1.0"}}}"#, r#"{"in":1,"str":{"pre":0,"str":"N"}}"#,
  r#"{"ie":0,"sort":0}"#, r#"{"axiom":{"levelParams":[],"name":1,"type":0}}"#]
#guard (readSignatures tinyExport.toUTF8).toOption.any (·.contains `N)
#guard (readSignatures (tinyExport ++ "\n").toUTF8).toOption.any (·.contains `N)
#guard (readSignatures ⟨#[0xff]⟩) matches .error (.grammar "inert export is not valid UTF-8")
#guard match readSignatures (tinyExport ++ "\n{}").toUTF8 with
  | .error (.grammar e) => e.contains "line 5"
  | _ => false

-- Only the indicated root mentions w. Declaring it must make the same record admissible.
private def checksUniverse (name : Name) (record : String) : Bool := Id.run do
  let wire := String.intercalate "\n" [
    r#"{"meta":{"format":{"version":"3.1.0"}}}"#, r#"{"in":1,"str":{"pre":0,"str":"w"}}"#,
    r#"{"il":1,"param":1}"#, r#"{"ie":0,"sort":0}"#, r#"{"ie":1,"sort":1}"#,
    r#"{"in":2,"str":{"pre":0,"str":"leak"}}"#, r#"{"in":3,"str":{"pre":0,"str":"AddMonoid"}}"#,
    r#"{"in":4,"str":{"pre":3,"str":"toAdd"}}"#, r#"{"in":5,"str":{"pre":2,"str":"_template"}}"#,
    r#"{"in":6,"str":{"pre":0,"str":"Arta"}}"#, r#"{"in":7,"str":{"pre":6,"str":"KeyAgreement"}}"#,
    r#"{"in":8,"str":{"pre":7,"str":"test"}}"#, record]
  let .error (.grammar reason) := readSignatures wire.toUTF8 | return false
  let declared := wire.replace r#""levelParams":[]"# r#""levelParams":[1]"#
  return reason.contains s!"declaration {name} names universe w, which it does not declare" &&
    (readSignatures declared.toUTF8).toOption.any (·.contains name)

#guard checksUniverse `leak r#"{"axiom":{"levelParams":[],"name":2,"type":1}}"#
#guard checksUniverse `AddMonoid.toAdd r#"{"def":{"levelParams":[],"name":4,"safety":"safe","type":0,"value":1}}"#
#guard checksUniverse `leak._template r#"{"def":{"levelParams":[],"name":5,"safety":"safe","type":0,"value":1}}"#
#guard checksUniverse `Arta.KeyAgreement.test r#"{"thm":{"levelParams":[],"name":8,"type":0,"value":1}}"#

-- The export's record kind says which constants Lean's kernel never unfolds (R1-F6): axiom and
-- opaque records, inductive types and constructors never do; def, thm, quot and recursor records may.
private def recordKindsExport := String.intercalate "\n" [
  r#"{"meta":{"format":{"version":"3.1.0"}}}"#,
  r#"{"in":1,"str":{"pre":0,"str":"A"}}"#, r#"{"in":2,"str":{"pre":0,"str":"O"}}"#,
  r#"{"in":3,"str":{"pre":0,"str":"D"}}"#, r#"{"in":4,"str":{"pre":0,"str":"T"}}"#,
  r#"{"in":5,"str":{"pre":0,"str":"Q"}}"#, r#"{"in":6,"str":{"pre":0,"str":"I"}}"#,
  r#"{"in":7,"str":{"pre":6,"str":"mk"}}"#, r#"{"in":8,"str":{"pre":6,"str":"rec"}}"#,
  r#"{"ie":0,"sort":0}"#,
  r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#,
  r#"{"opaque":{"isUnsafe":false,"levelParams":[],"name":2,"type":0,"value":0}}"#,
  r#"{"def":{"levelParams":[],"name":3,"safety":"safe","type":0,"value":0}}"#,
  r#"{"thm":{"levelParams":[],"name":4,"type":0,"value":0}}"#,
  r#"{"quot":{"kind":"type","levelParams":[],"name":5,"type":0}}"#,
  r#"{"inductive":{"ctors":[{"induct":6,"isUnsafe":false,"levelParams":[],"name":7,"numFields":0,"numParams":0,"type":0}],"recs":[{"levelParams":[],"name":8,"type":0}],"types":[{"isUnsafe":false,"levelParams":[],"name":6,"type":0}]}}"#]
#guard (readSignatures recordKindsExport.toUTF8).toOption.any fun sigs =>
  [(`A, true), (`O, true), (`D, false), (`T, false), (`Q, false), (`I, true), (`I.mk, true), (`I.rec, false)].all
    fun (n, never) => (sigs[n]?).any (·.neverUnfolds == never)

-- Constructor types name the inductive before the block installs either declaration.
private def inductiveExport := String.intercalate "\n" [
  r#"{"meta":{"format":{"version":"3.1.0"}}}"#,
  r#"{"in":1,"str":{"pre":0,"str":"optParam"}}"#, r#"{"in":2,"str":{"pre":0,"str":"Family"}}"#,
  r#"{"in":3,"str":{"pre":2,"str":"mk"}}"#, r#"{"const":{"name":1,"us":[]},"ie":0}"#,
  r#"{"const":{"name":2,"us":[]},"ie":1}"#,
  r#"{"inductive":{"ctors":[{"induct":2,"isUnsafe":false,"levelParams":[],"name":3,"numFields":0,"numParams":0,"type":1}],"recs":[],"types":[{"isUnsafe":false,"levelParams":[],"name":2,"type":0}]}}"#]
#guard (readSignatures inductiveExport.toUTF8).toOption.any fun sigs =>
  (sigs[`Family.mk]?).any fun s => s.forbiddenBinder && !s.valueUsesForbiddenParam

-- Row keys must distinguish the binder mode and the dependency flag. Renaming
-- a bound variable alone leaves its key intact.
private def domain : Term [] := .sort (.succ .zero)
private def piX (b : Binder) (info : BinderInfo) : Term [] := .forallE b domain (.var 0) info
private def letX (flag : Bool) : Term [] := .letE x domain (.const `Nat []) (.var 0) flag
#guard piX x .default == piX y .default
#guard !(piX x .default == piX x .instImplicit)
#guard !(letX false == letX true)

-- Reading the right side of a conjunction enters a range guard. The row
-- lookup inside that guard must deliver its original verdict to the caller.
private def guardedAddition (why : Canonical.Error) : Canonical.Check Unit := FormulaRead.result do
  let c ← (Context.empty {}).bind `A (.sort (.succ .zero))
  let c ← c.bind `x (.var 0)
  let c ← c.bind `P (.sort .zero)
  let rows : FormulaRows := {
    outputLevels := fun _ => []
    resolve := fun _ cls _ _ _ => throw (if cls == `HAdd then why else .refused s!"unexpected class {cls}") }
  let tree ← parseFormula c.scope _ "P ∧ x + x = x"
  discard <| elaborateWith (some rows) c tree none

#guard guardedAddition (.noVerdict "row limit") matches .error (.noVerdict "row limit")
#guard guardedAddition (.refused "row conflict") matches .error (.refused "row conflict")

-- Equal spellings at different positions have different source locations.
private def carrierRefusal (text : String) : Canonical.Check Unit := FormulaRead.result do
  let c ← (Context.empty {}).bind `A (.sort (.succ .zero))
  let c ← c.bind `B (.sort (.succ .zero))
  let c ← c.bind `α (.var 1)
  let c ← c.bind `β (.var 1)
  let tree ← parseFormula c.scope _ text
  discard <| elaborateFormula c tree none

#guard carrierRefusal "  α = β" matches .error (.refused "no common carrier for bytes 2–4 and bytes 7–9")
#guard carrierRefusal "α = (α : B)" matches .error (.refused "no direct coercion from bytes 6–8 to bytes 11–12")

#guard carrierRefusal "α β" matches .error (.refused "no function row for bytes 0–2")
#guard carrierRefusal "α → B" matches .error (.refused "expected a type, found bytes 0–2")

private def extraArgument (text : String) : Canonical.Check Unit := FormulaRead.result do
  let c ← (Context.empty {}).bind `A (.sort (.succ .zero))
  let c ← c.bind `f (.forallE {name := `a} (.var 0) (.var 1) .default)
  let c ← c.bind `x (.var 1)
  let c ← c.bind `y (.var 2)
  discard <| elaborateFormula c (← parseFormula c.scope _ text) none

#guard extraArgument "f(x, y)" matches .error (.refused "no function row for bytes 0–1")
#guard extraArgument "(f x) y" matches .error (.refused "no function row for bytes 1–4")

-- A compact word retains each factor's UTF-8 interval. An ordinary selection
-- retains its stem and suffix. Spaces and the wide Greek letter count in bytes.
#guard (Search.evaluate (Tokens.read " αₙv₁")).toOption.any fun ts =>
  ts.any fun tokens => tokens.any fun t => t.text == "αₙv₁" && t.components == [(1,6),(6,10)]
#guard (Search.evaluate (Tokens.read " αₙ")).toOption.any fun ts =>
  ts.any fun tokens => tokens.any fun t => t.text == "αₙ" && t.components == [(1,3),(3,6)]

-- Only a generator header makes the following minus a prefix. Closing an
-- ordinary list leaves the minus between two operands.
private def minusRole (source : String) : Option TokenRole := do
  let [tokens] ← (Search.evaluate (Tokens.read source ["⊕"] ["⊕"])).toOption | none
  return (← tokens.find? (·.text == "-")).role

#guard minusRole "U⊕[v] - w" == some .binary
#guard minusRole "⊕[k ← S] -v" == some .leading

#guard (Search.evaluate (Tokens.read "v.  ")).toOption.any fun ts =>
  ts.any fun tokens => (tokens.map (·.text)) == ["v", "."]
#guard Search.evaluate (Tokens.read "polyId.{u} α x") matches .error (.grammar "byte 6: unknown character '.'")

-- Scalar numerals and scalar addition without scalarVectorSpace route through ScalarField.
private def scalarWithoutVS (withVS : Bool) (text : String) : Canonical.Check Expr := FormulaRead.result do
  let type0 := Expr.sort (.succ .zero)
  let typeU := Expr.sort (.succ (.param `u))
  let rc := Expr.const `Corpus.Axler.RealOrComplex []
  let carrier := Expr.const `Corpus.Axler.RealOrComplex.carrier []
  let sig (ls : List Name) (e : Expr) : Read Signature := return {levels := ls, type := ← closedRoot e}
  let mut sigs : Signatures := {}
  sigs := sigs.insert `Nat (← sig [] type0)
  sigs := sigs.insert `Corpus.Axler.RealOrComplex (← sig [] type0)
  sigs := sigs.insert `Corpus.Axler.RealOrComplex.carrier (← sig [] (.forallE `F rc type0 .default))
  sigs := sigs.insert `RCLike (← sig [`u] (.forallE `K typeU typeU .default))
  sigs := sigs.insert `Corpus.Axler.RealOrComplex.rclike (← sig []
    (.forallE `F rc (.app (.const `RCLike [.zero]) (.app carrier (.bvar 0))) .default))
  sigs := sigs.insert `Arta.Almanac.Field.ScalarField (← sig [`u] (.forallE `K typeU typeU .default))
  sigs := sigs.insert `Arta.Almanac.RealOrComplex.scalar_field (← sig [`u]
    (.forallE `K typeU (.forallE `i (.app (.const `RCLike [.param `u]) (.bvar 0))
      (.app (.const `Arta.Almanac.Field.ScalarField [.param `u]) (.bvar 1)) .instImplicit) .implicit))
  sigs := sigs.insert `Zero (← sig [`u] (.forallE `α typeU typeU .default))
  sigs := sigs.insert `Add (← sig [`u] (.forallE `α typeU typeU .default))
  sigs := sigs.insert `HAdd (← sig [`u, `v, `w]
    (.forallE `α (.sort (.succ (.param `u))) (.forallE `β (.sort (.succ (.param `v)))
      (.forallE `γ (.sort (.succ (.param `w))) (.sort (.succ (.max (.param `u) (.max (.param `v) (.param `w))))) .default) .default) .default))
  sigs := sigs.insert `instHAdd (← sig [`u]
    (.forallE `α typeU (.forallE `i (.app (.const `Add [.param `u]) (.bvar 0))
      (mkApp3 (.const `HAdd [.param `u, .param `u, .param `u]) (.bvar 1) (.bvar 1) (.bvar 1)) .instImplicit) .implicit))
  sigs := sigs.insert `HAdd.hAdd (← sig [`u, `v, `w]
    (.forallE `α (.sort (.succ (.param `u))) (.forallE `β (.sort (.succ (.param `v)))
      (.forallE `γ (.sort (.succ (.param `w)))
        (.forallE `i (mkApp3 (.const `HAdd [.param `u, .param `v, .param `w]) (.bvar 2) (.bvar 1) (.bvar 0))
          (.forallE `a (.bvar 3) (.forallE `b (.bvar 3) (.bvar 3) .default) .default) .instImplicit) .default) .default) .default))
  sigs := sigs.insert `OfNat (← sig [`u] (.forallE `α typeU (.forallE `n (.const `Nat []) typeU .default) .default))
  sigs := sigs.insert `OfNat.ofNat (← sig [`u]
    (.forallE `α typeU (.forallE `n (.const `Nat [])
      (.forallE `i (mkApp2 (.const `OfNat [.param `u]) (.bvar 1) (.bvar 0)) (.bvar 2) .instImplicit) .default) .implicit))
  sigs := sigs.insert `Zero.toOfNat0 (← sig [`u]
    (.forallE `α typeU (.forallE `i (.app (.const `Zero [.param `u]) (.bvar 0))
      (mkApp2 (.const `OfNat [.param `u]) (.bvar 1) (.lit (.natVal 0))) .instImplicit) .implicit))
  sigs := sigs.insert `Arta.Almanac.Field.ScalarField.toZero (← sig [`u]
    (.forallE `K typeU (.forallE `i (.app (.const `Arta.Almanac.Field.ScalarField [.param `u]) (.bvar 0))
      (.app (.const `Zero [.param `u]) (.bvar 1)) .instImplicit) .implicit))
  sigs := sigs.insert `Arta.Almanac.Field.ScalarField.toAdd (← sig [`u]
    (.forallE `K typeU (.forallE `i (.app (.const `Arta.Almanac.Field.ScalarField [.param `u]) (.bvar 0))
      (.app (.const `Add [.param `u]) (.bvar 1)) .instImplicit) .implicit))
  if withVS then
    sigs := sigs.insert `Corpus.Axler.VectorSpace (← sig [`u] (.forallE `V typeU (.forallE `F rc typeU .default) .default))
    sigs := sigs.insert `Corpus.Axler.scalarVectorSpace (← sig []
      (.forallE `F rc (mkApp2 (.const `Corpus.Axler.VectorSpace [.zero]) (.app carrier (.bvar 0)) (.bvar 0)) .default))
    sigs := sigs.insert `Corpus.Axler.VectorSpace.toZero (← sig [`u]
      (.forallE `V typeU (.forallE `F rc (.forallE `i (mkApp2 (.const `Corpus.Axler.VectorSpace [.param `u]) (.bvar 1) (.bvar 0))
        (.app (.const `Zero [.param `u]) (.bvar 2)) .instImplicit) .default) .implicit))
  let c ← (Context.empty sigs).bind `F (.const `Corpus.Axler.RealOrComplex [])
  let expected ← c.carrier (.var 0)
  let t ← elaborateFormula c (← parseFormula c.scope _ text) (some expected)
  liftM t.toWireExpr

private def hasConst : Expr → Name → Bool
  | .const c _, n => c == n
  | .app f a, n => hasConst f n || hasConst a n
  | .lam _ d b _, n | .forallE _ d b _, n => hasConst d n || hasConst b n
  | .letE _ t v b _, n => hasConst t n || hasConst v n || hasConst b n
  | .proj _ _ e, n | .mdata _ e, n => hasConst e n
  | _, _ => false

#guard match scalarWithoutVS false "0" with
  | .ok e => hasConst e `Arta.Almanac.Field.ScalarField.toZero
  | .error _ => false
#guard match scalarWithoutVS false "0 + 0" with
  | .ok e => hasConst e `Arta.Almanac.Field.ScalarField.toAdd
  | .error _ => false
#guard match scalarWithoutVS true "0" with
  | .ok e => hasConst e `Corpus.Axler.VectorSpace.toZero
  | .error _ => false

-- `i.val` on a Fin local reads as Fin.val bound i; non-Fin locals and other dotted paths are refused.
private def finValProbe (text : String) : Canonical.Check Expr := FormulaRead.result do
  let type0 := Expr.sort (.succ .zero)
  let nat := Expr.const `Nat []
  let fin := Expr.const `Fin []
  let sig (ls : List Name) (e : Expr) : Read Signature := return {levels := ls, type := ← closedRoot e}
  let mut sigs : Signatures := {}
  sigs := sigs.insert `Nat (← sig [] type0)
  sigs := sigs.insert `Fin (← sig [] (.forallE `n nat type0 .default))
  sigs := sigs.insert `Fin.val (← sig []
    (.forallE `n nat (.forallE `i (.app fin (.bvar 0)) nat .default) .implicit))
  sigs := sigs.insert `Eq (← sig [`u]
    (.forallE `α (.sort (.param `u)) (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) (.sort .zero) .default) .default) .implicit))
  let c ← (Context.empty sigs).bind `n (.const `Nat [])
  let c ← c.bind `i (.app (.const `Fin []) (.var 0))
  let c ← c.bind `x (.const `Nat [])
  let c ← c.bind `f (.forallE {name := `j} (.app (.const `Fin []) (.var 2)) (.const `Nat []) .default)
  let t ← elaborateFormula c (← parseFormula c.scope _ text) none
  liftM t.toWireExpr

#guard match finValProbe "i.val" with
  | .ok e => hasConst e `Fin.val
  | .error _ => false
#guard match finValProbe "∀ j, f j = j.val" with
  | .ok e => hasConst e `Fin.val
  | .error _ => false
#guard finValProbe "x.val" matches .error (.refused "expected a Fin local for bytes 0–5.val")
#guard finValProbe "i.other" matches .error (.refused "write an unqualified public name in place of i.other")
#guard finValProbe "Fin.val" matches .error (.refused "write an unqualified public name in place of Fin.val")
#guard finValProbe "Arta.Standing.val" matches .error (.refused "private host name: Arta.Standing.val")

-- A carrier space written where its universal set (Set V) is expected coerces to Set.univ V,
-- both in direct casts and in template rows; elements, propositions and other spaces are refused.
private def universalSetProbe (text : String) : Canonical.Check Expr := FormulaRead.result do
  let typeU := Expr.sort (.succ (.param `u))
  let prop := Expr.sort .zero
  let setU := Expr.const `Set [.param `u]
  let sig (ls : List Name) (e : Expr) (safe := true) : Read Signature :=
    return {levels := ls, type := ← closedRoot e, safeHead := safe}
  let mut sigs : Signatures := {}
  sigs := sigs.insert `Set (← sig [`u] (.forallE `α typeU typeU .default))
  sigs := sigs.insert `Set.univ (← sig [`u] (.forallE `α typeU (.app setU (.bvar 0)) .implicit))
  sigs := sigs.insert `Book.FinDim (← sig [`u]
    (.forallE `V typeU (.forallE `U (.app setU (.bvar 0)) prop .default) .implicit))
  let scope : Scope := {chapterNames := Std.HashSet.ofList [`Book.FinDim]}
  let c ← (Context.empty sigs scope).bind `V (.sort (.succ (.param `u)))
  let c ← c.bind `W (.sort (.succ (.param `u)))
  let c ← c.bind `U (.app (.const `Set [.param `u]) (.var 1))
  let c ← c.bind `v (.var 2)
  let c ← c.bind `p (.sort .zero)
  let c ← c.bind `P (.forallE {name := `S} (.app (.const `Set [.param `u]) (.var 4)) (.sort .zero) .default)
  let row := Json.mkObj [
    ("owner", .arr #[.str "Book", .str "findim"]),
    ("pattern", Json.mkObj [("written", .str "U is finite-dimensional"), ("symbols", .arr #[]),
      ("fields", .arr #[.arr #[.str "U", .str "term"]])]),
    ("group", .str "relation"), ("groups", .arr #[]), ("tighter", .arr #[]),
    ("target", .arr #[.str "Book", .str "FinDim"]),
    ("nodes", .arr #[
      .arr #[.str "sort", .arr #[.str "succ", .arr #[.str "universe", .num 0]]],
      .arr #[.str "const", .arr #[.str "Set"], .arr #[.arr #[.str "universe", .num 0]]],
      .arr #[.str "bvar", .num 0],
      .arr #[.str "app", .num 1, .num 2],
      .arr #[.str "sort", .arr #[.str "zero"]],
      .arr #[.str "forall", .arr #[.str "U"], .str "explicit", .num 3, .num 4],
      .arr #[.str "forall", .arr #[.str "V"], .str "implicit", .num 0, .num 5]]),
    ("type", .num 6),
    ("parameters", .arr #[.str "infer", .num 0])]
  let ⟨_, tree⟩ ← readBookFormula (fun n => throw s!"missing {n}") c #[row] 1024 text
  let t ← elaborateFormula c tree none
  liftM t.toWireExpr

#guard match universalSetProbe "V is finite-dimensional" with
  | .ok e => hasConst e `Book.FinDim && hasConst e `Set.univ
  | .error _ => false
#guard match universalSetProbe "U is finite-dimensional" with
  | .ok e => hasConst e `Book.FinDim && !hasConst e `Set.univ
  | .error _ => false
#guard match universalSetProbe "P V" with
  | .ok e => hasConst e `Set.univ
  | .error _ => false
#guard universalSetProbe "v is finite-dimensional" matches .error (.refused "operand type does not match template telescope")
#guard universalSetProbe "p is finite-dimensional" matches .error (.refused "operand type does not match template telescope")
#guard match universalSetProbe "P W" with
  | .error (.refused why) => why.startsWith "no direct coercion"
  | _ => false

-- `dim` and `IsOrthonormalBasis` in the fixed host library, gated by chapterRoot.
private def dimBasisProbe (expose : Bool) (text : String) (mixedFields := false) : Canonical.Check Expr := FormulaRead.result do
  let type0 := Expr.sort (.succ .zero)
  let typeU := Expr.sort (.succ (.param `u))
  let prop := Expr.sort .zero
  let nat := Expr.const `Nat []
  let rc := Expr.const `Corpus.Axler.RealOrComplex []
  let carrier := Expr.const `Corpus.Axler.RealOrComplex.carrier []
  let setU := Expr.const `Set [.param `u]
  let vs := Expr.const `Corpus.Axler.VectorSpace [.param `u]
  let ips := Expr.const `Corpus.Axler.InnerProductSpace [.param `u]
  let scalars := Expr.const `Arta.Standing.Scalars [.zero, .param `u]
  let sig (ls : List Name) (e : Expr) : Read Signature := return {levels := ls, type := ← closedRoot e}
  let mut sigs : Signatures := {}
  sigs := sigs.insert `Nat (← sig [] type0)
  sigs := sigs.insert `Fin (← sig [] (.forallE `n nat type0 .default))
  sigs := sigs.insert `Set (← sig [`u] (.forallE `α typeU typeU .default))
  sigs := sigs.insert `Set.univ (← sig [`u] (.forallE `α typeU (.app setU (.bvar 0)) .implicit))
  sigs := sigs.insert `Corpus.Axler.RealOrComplex (← sig [] type0)
  sigs := sigs.insert `Corpus.Axler.RealOrComplex.carrier (← sig [] (.forallE `F rc type0 .default))
  sigs := sigs.insert `Corpus.Axler.VectorSpace (← sig [`u] (.forallE `V typeU (.forallE `F rc typeU .default) .default))
  sigs := sigs.insert `Corpus.Axler.InnerProductSpace (← sig [`u] (.forallE `V typeU (.forallE `F rc typeU .default) .default))
  sigs := sigs.insert `Arta.Standing.Scalars (← sig [`v, `u]
    (.forallE `V (.sort (.succ (.param `u))) (.forallE `K (.sort (.succ (.param `v))) (.sort (.succ (.max (.param `v) (.param `u)))) .default) .default))
  sigs := sigs.insert `Corpus.Axler.InnerProductSpace.toVectorSpace (← sig [`u]
    (.forallE `V typeU (.forallE `F rc (.forallE `i (mkApp2 ips (.bvar 1) (.bvar 0)) (mkApp2 vs (.bvar 2) (.bvar 1)) .instImplicit) .default) .implicit))
  for (name, space) in [(`Corpus.Axler.InnerProductSpace.scalars, ips), (`Corpus.Axler.VectorSpace.scalars, vs)] do
    sigs := sigs.insert name (← sig [`u]
      (.forallE `V typeU (.forallE `F rc (.forallE `i (mkApp2 space (.bvar 1) (.bvar 0))
        (mkApp2 scalars (.bvar 2) (.app carrier (.bvar 1))) .instImplicit) .default) .implicit))
  sigs := sigs.insert `Corpus.Axler.dim (← sig [`u]
    (.forallE `F rc (.forallE `V typeU
      (.forallE `vs (mkApp2 vs (.bvar 0) (.bvar 1))
        (.forallE `sc (mkApp2 scalars (.bvar 1) (.app carrier (.bvar 2)))
          (.forallE `U (.app setU (.bvar 2)) nat .default) .instImplicit) .instImplicit) .implicit) .implicit))
  sigs := sigs.insert `Corpus.Axler.IsOrthonormalBasis (← sig [`u]
    (.forallE `F rc (.forallE `V typeU
      (.forallE `ip (mkApp2 ips (.bvar 0) (.bvar 1))
        (.forallE `sc (mkApp2 scalars (.bvar 1) (.app carrier (.bvar 2)))
          (.forallE `U (.app setU (.bvar 2))
            (.forallE `m nat
              (.forallE `e (.forallE `k (.app (.const `Fin []) (.bvar 0)) (.bvar 5) .default) prop .default) .implicit) .default) .instImplicit) .instImplicit) .implicit) .implicit))
  let chapterNames := if expose then
      Std.HashSet.ofList [`Corpus.Axler.InnerProductSpace, `Corpus.Axler.dim, `Corpus.Axler.IsOrthonormalBasis]
    else Std.HashSet.ofList [`Corpus.Axler.InnerProductSpace]
  let scope : Scope := {namespaceName := `Corpus.Axler, chapterNames}
  let fv (k : Nat) : Expr := .fvar ⟨.num .anonymous k⟩
  let loc (name : Name) (type : Expr) : CapturedLocal :=
    { name, type, value := none, info := .default, visible := true, activeClass := none }
  let locals : List CapturedLocal := [
    loc `F rc,
    loc `V typeU,
    loc `W typeU,
    { name := .anonymous, type := mkApp2 ips (fv 1) (fv 0), value := none, info := .instImplicit,
      visible := false, activeClass := some `Corpus.Axler.InnerProductSpace },
    loc `U (.app setU (fv 1)),
    loc `m nat,
    loc `e (.forallE `k (.app (.const `Fin []) (fv 5)) (fv 1) .default),
    loc `eW (.forallE `k (.app (.const `Fin []) (fv 5)) (fv 2) .default)]
  let locals := if mixedFields then locals ++ [loc `G rc,
    { name := .anonymous, type := mkApp2 vs (fv 1) (fv 8), value := none, info := .instImplicit,
      visible := false, activeClass := some `Corpus.Axler.VectorSpace }] else locals
  let ⟨_, c, _⟩ ← Context.fromSnapshot sigs scope `_test locals
  let t ← elaborateFormula c (← parseFormula c.scope _ text) none
  liftM t.toWireExpr

#guard match dimBasisProbe true "dim V" with
  | .ok e => hasConst e `Corpus.Axler.dim && hasConst e `Set.univ
  | .error _ => false
#guard match dimBasisProbe true "dim U" with
  | .ok e => hasConst e `Corpus.Axler.dim && !hasConst e `Set.univ
  | .error _ => false
#guard match dimBasisProbe true "IsOrthonormalBasis V e" with
  | .ok e => hasConst e `Corpus.Axler.IsOrthonormalBasis && hasConst e `Set.univ
  | .error _ => false
#guard match dimBasisProbe true "IsOrthonormalBasis V e" (mixedFields := true) with
  | .ok e => (e.getArg! 3).isAppOfArity `Corpus.Axler.InnerProductSpace.scalars 3
  | .error _ => false
#guard match dimBasisProbe false "dim V" with
  | .error (.refused why) => why.startsWith "name outside the fixed interface or scope: dim"
  | _ => false
#guard match dimBasisProbe true "IsOrthonormalBasis V eW" with
  | .error (.refused why) => why == "IsOrthonormalBasis expects a Fin-indexed list in the same space"
  | _ => false
#guard match dimBasisProbe true "dim m" with
  | .error (.refused why) => why.startsWith "expected a set or space"
  | _ => false

-- 'the following hold:' with labeled parts, read as a right-nested conjunction.
private def followingHoldProbe (text : String) : Canonical.Check Expr := FormulaRead.result do
  let type0 := Expr.sort (.succ .zero)
  let typeU := Expr.sort (.succ (.param `u))
  let prop := Expr.sort .zero
  let sig (ls : List Name) (e : Expr) : Read Signature := return {levels := ls, type := ← closedRoot e}
  let mut sigs : Signatures := {}
  sigs := sigs.insert `Nat (← sig [] type0)
  sigs := sigs.insert `Int (← sig [] type0)
  sigs := sigs.insert `Neg (← sig [`u] (.forallE `α typeU typeU .default))
  sigs := sigs.insert `Neg.neg (← sig [`u] (.forallE `α typeU (.forallE `i (.app (.const `Neg [.param `u]) (.bvar 0)) (.forallE `a (.bvar 1) (.bvar 2) .default) .instImplicit) .implicit))
  sigs := sigs.insert `Int.instNegInt (← sig [] (.app (.const `Neg [.zero]) (.const `Int [])))
  sigs := sigs.insert `Eq (← sig [`u] (.forallE `α (.sort (.param `u)) (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) prop .default) .default) .implicit))
  sigs := sigs.insert `And (← sig [] (.forallE `a prop (.forallE `b prop prop .default) .default))
  sigs := sigs.insert `Not (← sig [] (.forallE `a prop prop .default))
  let c ← (Context.empty sigs).bind `x (.const `Nat [])
  let c ← c.bind `y (.const `Nat [])
  let c ← c.bind `z (.const `Int [])
  let t ← elaborateFormula c (← parseFormula c.scope _ text) none
  liftM t.toWireExpr

#guard match followingHoldProbe "the following hold: (a) x = x; (b) y = y" with
  | .ok e => e.isAppOfArity `And 2 && !((e.getAppArgs[1]!).isAppOfArity `And 2)
  | .error _ => false
#guard match followingHoldProbe "the following hold: (a) x = x; (b) y = y; (c) z = z" with
  | .ok e => e.isAppOfArity `And 2 && (e.getAppArgs[1]!).isAppOfArity `And 2
  | .error _ => false
#guard match followingHoldProbe "the following hold: (first property) x = x; and (non-negative) y = y" with
  | .ok e => e.isAppOfArity `And 2
  | .error _ => false
#guard match followingHoldProbe "the following hold: (a) -z = -z; (b) ¬ (x = y)" with
  | .ok e => e.isAppOfArity `And 2 && hasConst e `Neg.neg && hasConst e `Not
  | .error _ => false
#guard match followingHoldProbe "(the following hold: (a) x = x; (b) y = y)" with
  | .ok e => e.isAppOfArity `And 2
  | .error _ => false
#guard match followingHoldProbe "the following hold: (a) x = x; (a) y = y" with
  | .error (.refused why) => why.contains "duplicate part label"
  | _ => false
#guard match followingHoldProbe "the following hold: () x = x; (b) y = y" with
  | .error (.refused why) => why.contains "empty part label"
  | _ => false
#guard match followingHoldProbe "the following hold (a) x = x; (b) y = y" with
  | .error (.refused why) => why.contains "expected ':'"
  | _ => false
#guard match followingHoldProbe "the following hold: (a) x = x;" with
  | .error (.refused _) => true
  | _ => false
#guard match followingHoldProbe "x = x ∧ the following hold: (a) x = x; (b) y = y" with
  | .error (.refused why) => why.contains "parentheses required around 'the following hold:'"
  | _ => false
#guard match followingHoldProbe "the following hold: (a) x; (b) y = y" with
  | .error (.refused _) => true
  | _ => false
#guard match followingHoldProbe "the" with
  | .error (.refused why) => why.contains "reserved word 'the'"
  | _ => false

-- Part-label tokenization is restricted to the active level of a 'the following hold:' list.
private def tokenRolesFor (source text : String) : Option (List TokenRole) := do
  let [tokens] ← (Search.evaluate (Tokens.read source)).toOption | none
  return (tokens.filter (·.text == text)).map (·.role)

#guard tokenRolesFor "a ; (b) - c" "-" == some [.binary]
#guard tokenRolesFor "a ; (b) = c" "=" == some [.binary]
#guard tokenRolesFor "a ; and (b) - c" "-" == some [.binary]
#guard tokenRolesFor "a ; (b)²" "²" == some [.superscript]
#guard tokenRolesFor "|a ; (b)|" "|" == some [.opening, .closing]
#guard match Search.evaluate (Tokens.read "a ; (b) -c") with
  | .error (.grammar why) => why.contains "invalid operator spacing at '-'"
  | _ => false
#guard tokenRolesFor "the following hold: (a) (x ; (y) - z); (b) -w" "-" == some [.binary, .leading]
#guard tokenRolesFor "(the following hold: (a) -x; (b) -y) ; (z) - w" "-" == some [.leading, .leading, .binary]
#guard tokenRolesFor "the following hold: (a) (the following hold: (first) -x; (second) -y); (b) -z" "-" ==
  some [.leading, .leading, .leading]
#guard tokenRolesFor "the following hold: (a) -x; and (b) -y" "-" == some [.leading, .leading]
#guard match Search.evaluate (Tokens.read "the following hold: and (a) -x") with
  | .error (.grammar why) => why.contains "invalid operator spacing at '-'"
  | _ => false
#guard match Search.evaluate (Tokens.read "the following hold: (a) x = x; and and (b) -y") with
  | .error (.grammar why) => why.contains "invalid operator spacing at '-'"
  | _ => false
#guard tokenRolesFor "the following hold: x ; (y) - z" "-" == some [.binary]
#guard match followingHoldProbe "the following hold: (a) (the following hold: (first) -z = -z; (second) ¬ (x = y)); (b) -z = -z" with
  | .ok e => e.isAppOfArity `And 2 && (e.getAppArgs[0]!).isAppOfArity `And 2
  | .error _ => false

-- The universal word quantifier 'for all v ∈ V,' (and 'For all', comma-separated binders, Set/carrier domains).
private def wordQuantifierProbe (text : String) : Canonical.Check Expr := FormulaRead.result do
  let type0 := Expr.sort (.succ .zero)
  let typeU := Expr.sort (.succ (.param `u))
  let prop := Expr.sort .zero
  let rc := Expr.const `Corpus.Axler.RealOrComplex []
  let setU := Expr.const `Set [.param `u]
  let mem := Expr.const `Membership [.param `u, .param `u]
  let sig (ls : List Name) (e : Expr) : Read Signature := return {levels := ls, type := ← closedRoot e}
  let mut sigs : Signatures := {}
  sigs := sigs.insert `Nat (← sig [] type0)
  sigs := sigs.insert `Eq (← sig [`u] (.forallE `α (.sort (.param `u)) (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) prop .default) .default) .implicit))
  sigs := sigs.insert `And (← sig [] (.forallE `a prop (.forallE `b prop prop .default) .default))
  sigs := sigs.insert `Set (← sig [`u] (.forallE `α typeU typeU .default))
  sigs := sigs.insert `Membership (← sig [`u, `v] (.forallE `α typeU (.forallE `γ (.sort (.succ (.param `v))) (.sort (.succ (.max (.param `u) (.param `v)))) .default) .default))
  sigs := sigs.insert `Membership.mem (← sig [`u, `v]
    (.forallE `α typeU (.forallE `γ (.sort (.succ (.param `v)))
      (.forallE `self (mkApp2 (.const `Membership [.param `u, .param `v]) (.bvar 1) (.bvar 0))
        (.forallE `s (.bvar 1) (.forallE `a (.bvar 3) prop .default) .default) .instImplicit) .implicit) .implicit))
  sigs := sigs.insert `Set.instMembership (← sig [`u]
    (.forallE `α typeU (mkApp2 mem (.bvar 0) (.app setU (.bvar 0))) .implicit))
  sigs := sigs.insert `Corpus.Axler.RealOrComplex (← sig [] type0)
  sigs := sigs.insert `Corpus.Axler.RealOrComplex.carrier (← sig [] (.forallE `F rc type0 .default))
  let c ← (Context.empty sigs).bind `F (.const `Corpus.Axler.RealOrComplex [])
  let c ← c.bind `V (.sort (.succ (.param `u)))
  let c ← c.bind `U (.app (.const `Set [.param `u]) (.var 0))
  let c ← c.bind `x (.var 1)
  let c ← c.bind `f (.forallE {name := `n} (.const `Nat []) (.var 3) .default)
  let c ← c.bind `p (.sort .zero)
  let t ← elaborateFormula c (← parseFormula c.scope _ text) none
  liftM t.toWireExpr

private def sameProbeResult (a b : Canonical.Check Expr) : Bool :=
  match a, b with
  | .ok x, .ok y => x == y
  | _, _ => false

#guard sameProbeResult (wordQuantifierProbe "for all v ∈ V, v = v") (wordQuantifierProbe "∀ v : V, v = v")
#guard sameProbeResult (wordQuantifierProbe "For all v ∈ V, v = v") (wordQuantifierProbe "∀ v : V, v = v")
#guard sameProbeResult (wordQuantifierProbe "for all u, v ∈ V, u = v") (wordQuantifierProbe "∀ u v : V, u = v")
#guard sameProbeResult (wordQuantifierProbe "for all a ∈ F, a = a") (wordQuantifierProbe "∀ a : F, a = a")
#guard sameProbeResult (wordQuantifierProbe "for all u ∈ U, u = u") (wordQuantifierProbe "∀ u ∈ U, u = u")
#guard sameProbeResult (wordQuantifierProbe "for all n, f n = x") (wordQuantifierProbe "∀ n, f n = x")
#guard sameProbeResult (wordQuantifierProbe "for all v : V, v = v") (wordQuantifierProbe "∀ v : V, v = v")
#guard match wordQuantifierProbe "the following hold: (a) for all v ∈ V, v = v; (b) for all a ∈ F, a = a" with
  | .ok e => e.isAppOfArity `And 2
  | .error _ => false
#guard match wordQuantifierProbe "for every v ∈ V, v = v" with
  | .error (.refused why) => why.contains "word quantifier"
  | _ => false
#guard match wordQuantifierProbe "for each v ∈ V, v = v" with
  | .error (.refused why) => why.contains "word quantifier"
  | _ => false
#guard match wordQuantifierProbe "for some v ∈ V, v = v" with
  | .error (.refused why) => why.contains "word quantifier"
  | _ => false
#guard match wordQuantifierProbe "For All v ∈ V, v = v" with
  | .error (.refused why) => why.contains "word quantifier"
  | _ => false
#guard match wordQuantifierProbe "there exists v ∈ V such that v = v" with
  | .error (.refused why) => why.contains "word quantifier"
  | _ => false
#guard match wordQuantifierProbe "for all v ∈ Type*, v = v" with
  | .error (.refused why) => why.contains "membership requires a collection"
  | _ => false
#guard match wordQuantifierProbe "for all v ∈ p, v = v" with
  | .error (.refused why) => why.contains "membership requires a collection"
  | _ => false
#guard match wordQuantifierProbe "for all v ∈ x, v = v" with
  | .error (.refused why) => why.contains "membership requires a collection"
  | _ => false
#guard match wordQuantifierProbe "for all v ∈ V" with
  | .error (.refused why) => why.contains "unexpected end of formula"
  | _ => false
#guard match wordQuantifierProbe "for all v, v ∈ V, v = v" with
  | .error (.refused why) => why.contains "binder already in scope"
  | _ => false
#guard match wordQuantifierProbe "for" with
  | .error (.refused why) => why.contains "reserved word 'for'"
  | _ => false

-- The domain of Corpus.Axler.LinearMap propagates into untyped numeral arguments.
private def linearMapNumeralProbe (text : String) : Canonical.Check Expr := FormulaRead.result do
  let type0 := Expr.sort (.succ .zero)
  let typeU := Expr.sort (.succ (.param `u))
  let typeV := Expr.sort (.succ (.param `v))
  let prop := Expr.sort .zero
  let nat := Expr.const `Nat []
  let rc := Expr.const `Corpus.Axler.RealOrComplex []
  let carrier := Expr.const `Corpus.Axler.RealOrComplex.carrier []
  let vsU := Expr.const `Corpus.Axler.VectorSpace [.param `u]
  let vsV := Expr.const `Corpus.Axler.VectorSpace [.param `v]
  let scalarsU := Expr.const `Arta.Standing.Scalars [.zero, .param `u]
  let lmap := Expr.const `Corpus.Axler.LinearMap [.param `u, .param `v]
  let zeroU := Expr.const `Zero [.param `u]
  let ofNatU := Expr.const `OfNat [.param `u]
  let addU := Expr.const `Add [.param `u]
  let haddU := Expr.const `HAdd [.param `u, .param `u, .param `u]
  let sig (ls : List Name) (e : Expr) : Read Signature := return {levels := ls, type := ← closedRoot e}
  let mut sigs : Signatures := {}
  sigs := sigs.insert `Nat (← sig [] type0)
  sigs := sigs.insert `Eq (← sig [`u] (.forallE `α (.sort (.param `u)) (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) prop .default) .default) .implicit))
  sigs := sigs.insert `Zero (← sig [`u] (.forallE `α typeU typeU .default))
  sigs := sigs.insert `OfNat (← sig [`u] (.forallE `α typeU (.forallE `n nat typeU .default) .default))
  sigs := sigs.insert `OfNat.ofNat (← sig [`u] (.forallE `α typeU (.forallE `n nat (.forallE `i (mkApp2 ofNatU (.bvar 1) (.bvar 0)) (.bvar 2) .instImplicit) .default) .implicit))
  sigs := sigs.insert `Zero.toOfNat0 (← sig [`u] (.forallE `α typeU (.forallE `i (.app zeroU (.bvar 0)) (mkApp2 ofNatU (.bvar 1) (.lit (.natVal 0))) .instImplicit) .implicit))
  sigs := sigs.insert `instOfNatNat (← sig [] (.forallE `n nat (mkApp2 (.const `OfNat [.zero]) nat (.bvar 0)) .default))
  sigs := sigs.insert `Add (← sig [`u] (.forallE `α typeU typeU .default))
  sigs := sigs.insert `HAdd (← sig [`u, `v, `w] (.forallE `α typeU (.forallE `β typeV (.forallE `γ (.sort (.succ (.param `w))) (.sort (.succ (.max (.max (.param `u) (.param `v)) (.param `w)))) .default) .default) .default))
  sigs := sigs.insert `HAdd.hAdd (← sig [`u, `v, `w]
    (.forallE `α typeU (.forallE `β typeV (.forallE `γ (.sort (.succ (.param `w)))
      (.forallE `i (mkApp3 (.const `HAdd [.param `u, .param `v, .param `w]) (.bvar 2) (.bvar 1) (.bvar 0))
        (.forallE `a (.bvar 3) (.forallE `b (.bvar 3) (.bvar 3) .default) .default) .instImplicit) .implicit) .implicit) .implicit))
  sigs := sigs.insert `instHAdd (← sig [`u] (.forallE `α typeU (.forallE `i (.app addU (.bvar 0)) (mkApp3 haddU (.bvar 1) (.bvar 1) (.bvar 1)) .instImplicit) .implicit))
  sigs := sigs.insert `Corpus.Axler.RealOrComplex (← sig [] type0)
  sigs := sigs.insert `Corpus.Axler.RealOrComplex.carrier (← sig [] (.forallE `F rc type0 .default))
  sigs := sigs.insert `Corpus.Axler.VectorSpace (← sig [`u] (.forallE `V typeU (.forallE `F rc typeU .default) .default))
  sigs := sigs.insert `Arta.Standing.Scalars (← sig [`v, `u]
    (.forallE `V (.sort (.succ (.param `u))) (.forallE `K (.sort (.succ (.param `v))) (.sort (.succ (.max (.param `v) (.param `u)))) .default) .default))
  sigs := sigs.insert `Corpus.Axler.VectorSpace.scalars (← sig [`u]
    (.forallE `V typeU (.forallE `F rc (.forallE `i (mkApp2 vsU (.bvar 1) (.bvar 0)) (mkApp2 scalarsU (.bvar 2) (.app carrier (.bvar 1))) .instImplicit) .default) .implicit))
  sigs := sigs.insert `Corpus.Axler.VectorSpace.toAdd (← sig [`u]
    (.forallE `V typeU (.forallE `F rc (.forallE `i (mkApp2 vsU (.bvar 1) (.bvar 0)) (.app addU (.bvar 2)) .instImplicit) .default) .implicit))
  sigs := sigs.insert `Corpus.Axler.VectorSpace.toZero (← sig [`u]
    (.forallE `V typeU (.forallE `F rc (.forallE `i (mkApp2 vsU (.bvar 1) (.bvar 0)) (.app zeroU (.bvar 2)) .instImplicit) .default) .implicit))
  sigs := sigs.insert `Corpus.Axler.LinearMap (← sig [`u, `v]
    (.forallE `F rc (.forallE `V typeU
      (.forallE `vs (mkApp2 vsU (.bvar 0) (.bvar 1))
        (.forallE `sc (mkApp2 scalarsU (.bvar 1) (.app carrier (.bvar 2)))
          (.forallE `W typeV
            (.forallE `vw (mkApp2 vsV (.bvar 0) (.bvar 4)) (.sort (.succ (.max (.param `u) (.param `v)))) .instImplicit) .default) .instImplicit) .instImplicit) .default) .implicit))
  sigs := sigs.insert `Corpus.Axler.LinearMap.toFun (← sig [`u, `v]
    (.forallE `F rc (.forallE `V typeU
      (.forallE `vs (mkApp2 vsU (.bvar 0) (.bvar 1))
        (.forallE `sc (mkApp2 scalarsU (.bvar 1) (.app carrier (.bvar 2)))
          (.forallE `W typeV
            (.forallE `vw (mkApp2 vsV (.bvar 0) (.bvar 4))
              (.forallE `T (mkAppN lmap #[.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1, .bvar 0])
                (.forallE `x (.bvar 5) (.bvar 3) .default) .default) .instImplicit) .default) .instImplicit) .instImplicit) .default) .implicit))
  let fv (k : Nat) : Expr := .fvar ⟨.num .anonymous k⟩
  let loc (name : Name) (type : Expr) : CapturedLocal :=
    { name, type, value := none, info := .default, visible := true, activeClass := none }
  let instLoc (cls : Name) (type : Expr) : CapturedLocal :=
    { name := .anonymous, type, value := none, info := .instImplicit, visible := false, activeClass := some cls }
  let locals : List CapturedLocal := [
    loc `F rc,
    loc `V typeU,
    instLoc `Corpus.Axler.VectorSpace (mkApp2 vsU (fv 1) (fv 0)),
    loc `W typeV,
    instLoc `Corpus.Axler.VectorSpace (mkApp2 vsV (fv 3) (fv 0)),
    loc `T (mkAppN lmap #[fv 0, fv 1, fv 2, mkApp3 (.const `Corpus.Axler.VectorSpace.scalars [.param `u]) (fv 1) (fv 0) (fv 2), fv 3, fv 4]),
    loc `v (fv 1),
    loc `w (fv 3)]
  let ⟨_, c, _⟩ ← Context.fromSnapshot sigs {namespaceName := `Corpus.Axler} `_test locals
  let t ← elaborateFormula c (← parseFormula c.scope _ text) none
  liftM t.toWireExpr

#guard sameProbeResult (linearMapNumeralProbe "T 0 = 0") (linearMapNumeralProbe "T (0 : V) = 0")
#guard sameProbeResult (linearMapNumeralProbe "T(0) = 0") (linearMapNumeralProbe "T (0 : V) = 0")
#guard match linearMapNumeralProbe "T (0 + 0) = 0" with
  | .ok e => hasConst e `Corpus.Axler.LinearMap.toFun && hasConst e `HAdd.hAdd
  | .error _ => false
#guard match linearMapNumeralProbe "T (v + 0) = T v" with
  | .ok e => hasConst e `Corpus.Axler.LinearMap.toFun
  | .error _ => false
#guard match linearMapNumeralProbe "T 1 = 0" with
  | .error (.refused _) => true
  | _ => false
#guard match linearMapNumeralProbe "T w = 0" with
  | .error (.refused why) => why.startsWith "no direct coercion"
  | _ => false
#guard match linearMapNumeralProbe "T (0 : ℕ) = 0" with
  | .error (.refused why) => why.startsWith "no direct coercion"
  | _ => false

-- Formula binders and equalities must not bind or compare proofs as values. Eq, Ne and Exists take
-- α : Sort u, as in Lean, since the elaborator sets u to the level of α's sort.
private def proofProbeContext : Read (Context [{name := `P}, {name := `f}]) := do
  let type0 := Expr.sort (.succ .zero)
  let sortU := Expr.sort (.param `u)
  let prop := Expr.sort .zero
  let sig (ls : List Name) (e : Expr) : Read Signature := return {levels := ls, type := ← closedRoot e}
  let relation := Expr.forallE `α sortU (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) prop .default) .default) .implicit
  let mut sigs : Signatures := {}
  sigs := sigs.insert `Nat (← sig [] type0)
  sigs := sigs.insert `Eq (← sig [`u] relation)
  sigs := sigs.insert `Ne (← sig [`u] relation)
  sigs := sigs.insert `Exists (← sig [`u] (.forallE `α sortU (.forallE `p (.forallE `a (.bvar 0) prop .default) prop .default) .implicit))
  let c ← (Context.empty sigs).bind `f (.forallE {name := `n} (.const `Nat []) (.const `Nat []) .default)
  c.bind `P (.sort .zero)

private def proofBinderProbe (text : String) (expected : Option (Term [{name := `P}, {name := `f}]) := none) :
    Canonical.Check Expr :=
  FormulaRead.result do
    let c ← proofProbeContext
    let t ← elaborateFormula c (← parseFormula c.scope _ text) expected
    liftM t.toWireExpr

#guard proofBinderProbe "∀ h : f = f, h = h" matches .error (.refused "a formula binder requires a data domain")
#guard proofBinderProbe "∀ h : f = f, f = f" matches .error (.refused "a formula binder requires a data domain")
#guard proofBinderProbe "∃ h : f = f, h = h" matches .error (.refused "a formula binder requires a data domain")
#guard proofBinderProbe "fun h : f = f ↦ h" matches .error (.refused "a formula binder requires a data domain")
#guard proofBinderProbe "for all h : f = f, h = h" matches .error (.refused "a formula binder requires a data domain")
#guard proofBinderProbe "∀ h : P, h = h" matches .error (.refused "a formula binder requires a data domain")
#guard proofBinderProbe "fun h ↦ h" (some (.forallE {name := `a} (.var 0) (.var 1) .default)) matches .error (.refused "a formula binder requires a data domain")
#guard (proofBinderProbe "(f = f) → (f = f)").isOk
#guard (proofBinderProbe "∀ x : ℕ, x = x").isOk
#guard (proofBinderProbe "∀ x : ℕ, x = x → x = x").isOk
#guard (proofBinderProbe "P → P").isOk

-- The parser takes only visible data locals as formula variables, and a local is data only when its
-- type is not a proposition. By the reader's boundary contract (`Context.fromSnapshot`), a snapshot's
-- local types are well typed: their producer checks them and the reader trusts them. So no text puts
-- a proof beside `=` or `≠`. This probe builds a context outside that contract, labeling the proof
-- hp : P as data with `underBinder`, and the equality refuses it by the type of its operands.
private def mislabeledProofProbe (text : String) : Canonical.Check Expr :=
  FormulaRead.result do
    let c := (← proofProbeContext).underBinder {name := `hp} (.var 0) .default
    let t ← elaborateFormula c (← parseFormula c.scope _ text) none
    liftM t.toWireExpr

#guard mislabeledProofProbe "hp = hp" matches .error (.refused "equality requires data operands")
#guard mislabeledProofProbe "hp ≠ hp" matches .error (.refused "equality requires data operands")
#guard (mislabeledProofProbe "P = P").isOk
#guard (mislabeledProofProbe "P ≠ P").isOk

-- Lazy Var.split in Term.underM and Telescope.lookup.
private def subDigits (n : Nat) : String :=
  String.ofList <| (toString n).toList.map fun
    | '0' => '₀' | '1' => '₁' | '2' => '₂' | '3' => '₃' | '4' => '₄'
    | '5' => '₅' | '6' => '₆' | '7' => '₇' | '8' => '₈' | '9' => '₉' | c => c

private def lazySplitSigs : Read Signatures := do
  let type0 := Expr.sort (.succ .zero)
  let typeU := Expr.sort (.succ (.param `u))
  let prop := Expr.sort .zero
  let sig (ls : List Name) (e : Expr) : Read Signature := return {levels := ls, type := ← closedRoot e}
  let mut sigs : Signatures := {}
  sigs := sigs.insert `Nat (← sig [] type0)
  sigs := sigs.insert `Eq (← sig [`u] (.forallE `α (.sort (.param `u)) (.forallE `a (.bvar 0) (.forallE `b (.bvar 1) prop .default) .default) .implicit))
  sigs := sigs.insert `Zero (← sig [`u] (.forallE `α typeU typeU .default))
  sigs := sigs.insert `OfNat (← sig [`u] (.forallE `α typeU (.forallE `n (.const `Nat []) typeU .default) .default))
  sigs := sigs.insert `OfNat.ofNat (← sig [`u]
    (.forallE `α typeU (.forallE `n (.const `Nat [])
      (.forallE `inst (mkApp2 (.const `OfNat [.param `u]) (.bvar 1) (.bvar 0)) (.bvar 2) .instImplicit) .default) .implicit))
  sigs := sigs.insert `Zero.toOfNat0 (← sig [`u]
    (.forallE `α typeU (.forallE `z (.app (.const `Zero [.param `u]) (.bvar 0))
      (mkApp2 (.const `OfNat [.param `u]) (.bvar 1) (.lit (.natVal 0))) .instImplicit) .implicit))
  return sigs

private def deepBindersProbe (k : Nat) : Except Canonical.Error Expr :=
  FormulaRead.result do
    let sigs ← lazySplitSigs
    let c := Context.empty sigs
    let vars := " ".intercalate ((List.range k).map fun i => s!"x{subDigits (i + 1)}")
    let t ← elaborateFormula c (← parseFormula c.scope _ s!"∀ {vars} : ℕ, x₁ = x₁") none
    liftM t.toWireExpr

private def deepWeakenProbe (k : Nat) : Except Canonical.Error Expr :=
  FormulaRead.result do
    let sigs ← lazySplitSigs
    let nat := Expr.const `Nat []
    let type0 := Expr.sort (.succ .zero)
    let mut uTy : Expr := .bvar k
    for i in List.range k do
      uTy := .forallE (Name.mkSimple s!"x_{k - i}") nat uTy .default
    uTy := .forallE `A type0 uTy .default
    let locals : List CapturedLocal := [
      {name := `u, type := uTy, value := none, info := .default, visible := true, activeClass := none},
      {name := `v, type := nat, value := none, info := .default, visible := true, activeClass := none}]
    let ⟨_, c, _⟩ ← Context.fromSnapshot sigs {} `_test locals
    let t ← elaborateFormula c (← parseFormula c.scope _ "u = u") none
    liftM t.toWireExpr

private def deepAliasProbe (aliases : Nat) : Except Canonical.Error Expr :=
  FormulaRead.result do
    let sigs ← lazySplitSigs
    let nat := Expr.const `Nat []
    let type0 := Expr.sort (.succ .zero)
    let fv (i : Nat) : Expr := .fvar ⟨.num .anonymous i⟩
    let mkAlias (name : Name) (val : Expr) : CapturedLocal :=
      {name, type := type0, value := some (val, false), info := .default, visible := true, activeClass := none}
    let mut locals : List CapturedLocal := [mkAlias (if aliases == 0 then `T else `alias_0) nat]
    for i in List.range aliases do
      let idx := i + 1
      let name := if idx == aliases then `T else Name.mkSimple s!"alias_{idx}"
      locals := locals ++ [mkAlias name (fv i)]
    locals := locals ++ [{
      name := `instZero, type := .app (.const `Zero [.zero]) (fv aliases), value := none,
      info := .instImplicit, visible := false, activeClass := some `Zero}]
    let ⟨_, c, _⟩ ← Context.fromSnapshot sigs {} `_test locals
    let t ← elaborateFormula c (← parseFormula c.scope _ "(0 : T)") none
    liftM t.toWireExpr

private def deepSubstProbe (k : Nat) : Bool :=
  let rec under : (n : Nat) → (Δ : Binders) → Term (Δ ++ [{name := `a}])
    | 0, Δ => .var ⟨Δ.length, by simp⟩
    | n + 1, Δ =>
      let b : Binder := {name := Name.mkSimple s!"x_{n}"}
      .forallE b (.const `Nat []) (under n (b :: Δ)) .default
  let rec expected : (n : Nat) → (Δ : Binders) → Term Δ
    | 0, _ => .const `Nat []
    | n + 1, Δ =>
      let b : Binder := {name := Name.mkSimple s!"x_{n}"}
      .forallE b (.const `Nat []) (expected n (b :: Δ)) .default
  let body : Term [{name := `a}] := under k []
  (body.instantiate (.const `Nat [])).sameSyntax (expected k [])

#guard (deepBindersProbe 40).isOk
#guard (deepWeakenProbe 40).isOk
#guard (deepAliasProbe 40).isOk
#guard deepSubstProbe 40

-- The bound in `BinderIndex`'s docstring, as a count no timing noise can move.
-- Reading four times the written binders takes at most six times the heartbeats: linear takes four,
-- quadratic sixteen, and 87f91a125's scans of the scope took 14.5 from 80 to 320 binders.
-- `readsBinders` takes the count it is measured from, so the compiler cannot move the read before
-- that count.
@[noinline] private def readsBinders (k : Nat) (_after : Nat) : Bool := (deepBindersProbe k).isOk

private def binderHeartbeats (k : Nat) : IO Nat := do
  let before ← IO.getNumHeartbeats
  unless readsBinders k before do throw <| IO.userError s!"{k} written binders were not read"
  return (← IO.getNumHeartbeats) - before

#eval show IO Unit from do
  discard <| binderHeartbeats 1
  let small ← binderHeartbeats 80
  let large ← binderHeartbeats 320
  unless large ≤ 6 * small do
    throw <| IO.userError s!"320 written binders took {large} heartbeats, more than 6 times {small} at 80"

-- R1-F4: `Context.mapConstants` rebuilds the scope index from the renumbered telescope, where `v` is a
-- range family by its type alone. No request introduces a binder after the renumbering, so this
-- checks the rebuild directly: later binders, plain and list, answer as they do before it. Before it,
-- `v₁` checks that `Context.introduce` indexes `v` as the family its type makes it.
private def bindAfterRemap (remap : Bool) (later : String) (family : Bool) : Read Unit := do
  let type0 := Expr.sort (.succ .zero)
  let nat := Expr.const `Nat []
  let sig (e : Expr) : Read Signature := return {levels := [], type := ← closedRoot e}
  let sigs : Signatures := ({} : Signatures).insert `Nat (← sig type0) |>.insert rangeIndexName
    (← sig (.forallE `a nat (.forallE `b nat type0 .default) .default))
  let c := Context.empty sigs
  let natT ← c.constant `Nat
  let c ← c.bind `n natT
  let index : Term [{name := `n}] := .app (.app (← c.constant rangeIndexName) (.var 0)) (.var 0)
  let c ← c.bind `v (.forallE {name := `i} index ((natT.weaken _).weaken _) .default)
  let c := if remap then c.mapConstants id sigs else c
  let natV := (natT.weaken {name := `n}).weaken {name := `v}
  let laterType := if family then .forallE {name := `j} (index.weaken _) (natV.weaken _) .default else natV
  discard <| c.bind (Name.mkSimple later) laterType family

#guard [false, true].all fun remap =>
  [("v₁", false, some "binder conflicting with a list stem: v₁"), ("w", false, none),
   ("n", true, some "binder conflicting with a list stem: n"), ("u", true, none)].all fun (later, family, refusal) =>
    match bindAfterRemap remap later family, refusal with
    | .ok (), none => true
    | .error e, some r => e == r
    | _, _ => false

-- `sameErasure` compares two sorts by their levels, and a level metavariable by its name, as
-- `Level.beq` does (`sameLevel`'s `.mvar` arm).
private def sortOf (u : Name) : Term [] := .sort (.mvar ⟨u⟩)
#guard Search.evaluate (Term.sameErasure (sortOf `u) (sortOf `u)) matches .ok true
#guard Search.evaluate (Term.sameErasure (sortOf `u) (sortOf `v)) matches .ok false
