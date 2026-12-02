import ArtaCore.Raw

namespace ArtaCore.RawTests
open Lean Meta Elab Term Command

abbrev Alias : Prop := True

def proofData (P : Prop) (_ : P) : Nat := 0

def defaultProofData (_ : True := True.intro) : Nat := 0

class ReadingProp : Prop where
  proof : True

instance readingProp : ReadingProp := ⟨True.intro⟩

def instanceData [ReadingProp] : Nat := 0
def explicitClassData (_ : ReadingProp) : Nat := 0
theorem classFromProof (h : True) : ReadingProp := ⟨h⟩
-- The negative control needs a transparent proof definition: unfolding it
-- would erase the distinction between manual injection and native synthesis.
set_option linter.defProp false in
@[instance_reducible] def classFromProofData (h : True) : ReadingProp := ⟨h⟩

class ReadingData where value : Nat
instance readingData : ReadingData := ⟨0⟩
def instanceDataValue [ReadingData] : Nat := 0
structure InstanceCarrier where
  inst : ReadingData
  extra : True

structure DataBox where
  value : Nat

theorem DataBox.proof (_ : DataBox) : True := True.intro

syntax (name := carriedFactSyntax) "rawCarriedFact" : term
syntax (name := carriedGlobalSyntax) "rawCarriedGlobal" : term
syntax (name := carriedAliasSyntax) "rawCarriedAlias" : term
syntax (name := carriedClassSyntax) "rawCarriedClass" : term
syntax (name := nestedInstanceSyntax) "rawNestedInstance" : term
syntax (name := nestedDataInstanceSyntax) "rawNestedDataInstance" : term
syntax (name := projectedDataInstanceSyntax) "rawProjectedDataInstance" : term

elab_rules : term
  | `(rawCarriedFact) => do
    return mkApp2 (mkConst ``proofData) (← getFVarFromUserName `P)
      (← getFVarFromUserName `q)
  | `(rawCarriedGlobal) =>
    return mkApp2 (mkConst ``proofData) (mkConst ``True) (mkConst ``True.intro)
  | `(rawCarriedAlias) => do
    return mkApp2 (mkConst ``proofData) (mkConst ``True) (← getFVarFromUserName `aliasFact)
  | `(rawCarriedClass) => return mkApp (mkConst ``explicitClassData) (mkConst ``readingProp)
  | `(rawNestedInstance) => do
    return mkApp (mkConst ``instanceData) (mkApp (mkConst ``classFromProof) (mkConst ``True.intro))
  | `(rawNestedDataInstance) => do
    return mkApp (mkConst ``instanceData) (mkApp (mkConst ``classFromProofData) (mkConst ``True.intro))
  | `(rawProjectedDataInstance) =>
    return mkApp (mkConst ``instanceDataValue)
      (mkApp (mkConst ``InstanceCarrier.inst)
        (mkApp2 (mkConst ``InstanceCarrier.mk) (mkConst ``readingData) (mkConst ``True.intro)))

private def require (condition : Bool) (message : String) : CheckM Unit := do
  unless condition do throwError "raw control failed: {message}"

/-- A negative control must reach its intended refusal, not merely throw somewhere. -/
private def rejectsBecause {α : Type} (fragment : String) (action : CheckM α) : CheckM Unit := do
  let refusal ← try
    let _ ← action
    pure none
  catch e => pure (some (← e.toMessageData.toString))
  match refusal with
  | none => throwError "raw control unexpectedly accepted; expected: {fragment}"
  | some reason =>
    require ((reason.splitOn fragment).length > 1)
      s!"wrong refusal; expected {fragment}, got {reason}"

elab "#raw_controls" : command => liftTermElabM do
  let ambient ← getEnv
  -- These two imported notation kinds come from fixed trusted templates. No
  -- tested input contributes a kind to the registry used to judge that input.
  let quoteTemplate ← `(‹True›)
  let existsTemplate ← `(∃ x : True, True)
  let kinds := rootRawKinds.insert quoteTemplate.raw.getKind |>.insert existsTemplate.raw.getKind
    |>.insert ``carriedFactSyntax |>.insert ``carriedGlobalSyntax |>.insert ``carriedAliasSyntax
    |>.insert ``carriedClassSyntax
    |>.insert ``nestedInstanceSyntax
    |>.insert ``nestedDataInstanceSyntax
    |>.insert ``projectedDataInstanceSyntax
  let (_, measurements) ← (do
    let sig ← closed ambient {``True, ``Alias, ``Exists, ``True.rec, ``id, ``Eq, ``Eq.symm,
      ``Nat, ``proofData, ``defaultProofData, ``DataBox.proof,
      ``instanceData, ``explicitClassData, ``readingProp, ``classFromProof, ``classFromProofData,
      ``instanceDataValue, ``readingData, ``InstanceCarrier.inst}
    let i : Interface := {
      ambient, signature := sig, base := sig, results := {}, rawKinds := kinds
      eliminators := #[{ name := ``True.rec, cases := #[], positions := #[] }] }
    -- Keep full kernel support internally; the literal signature guard still
    -- checks every source term and inferred type, independently of this cache.
    modify fun st => { st with environments := #[(sig, ambient)] }
    let equality ← mkEq (Lean.mkConst ``Nat.zero) (Lean.mkConst ``Nat.zero)
    let _ ← readLeanTerm i sig {} "Eq.refl _" (some equality)
    rejectsBecause "carried proof argument is not a telescope fact"
      (readStated i sig {} "defaultProofData" (some (mkConst ``Nat)))
    let before := (← get).readInstances.size
    let _ ← readStated i sig {} "instanceData" (some (mkConst ``Nat))
    let inserted := (← get).readInstances
    let some entry := inserted[before]? | throwError "missing Prop-valued instance record"
    require (inserted.size == before + 1 &&
        (constants entry.argument).contains ``readingProp)
      "Prop-valued instance was not recorded with its constant"
    rejectsBecause "carried proof argument is not a telescope fact"
      (readStated i sig {} "rawCarriedClass" (some (mkConst ``Nat)))
    rejectsBecause "instance argument differs from native instance resolution"
      (readStated i sig {} "rawNestedInstance" (some (mkConst ``Nat)))
    rejectsBecause "instance argument differs from native instance resolution"
      (readStated i sig {} "rawNestedDataInstance" (some (mkConst ``Nat)))
    rejectsBecause "instance argument differs from native instance resolution"
      (readStated i sig {} "rawProjectedDataInstance" (some (mkConst ``Nat)))
    withLocalDeclD `P (.sort .zero) fun p =>
      withLocalDeclD `h p fun h =>
        withLocalDeclD `q p fun q => do
          let original ← getLCtx
          let last ← readLeanTerm i sig original "this" (some p) (some original)
          require (sameTerm last q) "this did not preserve the last fact's identity"
          let quoted ← readLeanTerm i sig original "‹P›" (some p) (some original)
          require (sameTerm quoted q) "quotation did not select the last structural match"
          let marked := ({} : FVarIdSet).insert q.fvarId!
          let unmarked ← readLeanTerm i sig original "this" (some p) (some original) marked
          require (sameTerm unmarked h) "this selected an equation-marked fact"
          let stillQuoted ← readLeanTerm i sig original "‹P›" (some p) (some original) marked
          require (sameTerm stillQuoted q) "equation mark hid a fact from a quotation"
          let _ ← readStated i sig original "P" (some (.sort .zero))
          let carried ← readStated i sig original "rawCarriedFact" (some (mkConst ``Nat))
          require ((freeVars carried).contains q.fvarId!) "carried fact is not free in the reading"
          rejectsBecause "stated: identifier names a fact"
            (readStated i sig original "proofData P q")
          rejectsBecause "stated: identifier names a result"
            (readStated i sig original "True.intro")
          rejectsBecause "stated: references are forbidden"
            (readStated i sig original "this")
          rejectsBecause "stated: references are forbidden"
            (readStated i sig original "‹P›")
          rejectsBecause "carried proof argument is not a telescope fact"
            (readStated i sig original "rawCarriedGlobal")
          let cut := original.erase q.fvarId!
          rejectsBecause "referenced fact q is absent after restriction"
            (readLeanTerm i sig cut "this" (some p) (some original))
          rejectsBecause "referenced fact q is absent after restriction"
            (readLeanTerm i sig cut "‹P›" (some p) (some original))
          rejectsBecause "original local q is absent after restriction"
            (readLeanTerm i sig cut "q" (some p) (some original))
          -- The wrong instrument does silently retarget this to h. This is the
          -- executable counterexample to omitting the original telescope.
          let retargeted ← readLeanTerm i sig cut "this" (some p)
          require (sameTerm retargeted h && !sameTerm retargeted q)
            "missing-original-telescope regression did not reproduce"
          let _ ← readLeanTerm i sig original "∀ x : P, P"
          let _ ← readLeanTerm i sig original "∀ (x : P) (y : P), P"
          let _ ← readLeanTerm i sig original "∃ x : P, P"
          let _ ← readLeanTerm i sig original "fun (x : P) => x"
          let _ ← readLeanTerm i sig original "fun (_ : P) => h"
          let _ ← readLeanTerm i sig original "∀ _ : P, P"
          let _ ← readLeanTerm i sig original "∃ _ : P, P"
          let named ← readLeanTerm i sig original "id (α := P) h" (some p)
          require (← equivalent ambient sig original named h)
            "named argument positive control has wrong value"
          rejectsBecause "unresolved identifier"
            (parseRaw i sig original "id (α := unknownRawControlIdentifier) h")
          rejectsBecause "tactic blocks are forbidden"
            (parseRaw i sig original "id (α := (by exact P)) h")
          let noHole := { i with rawKinds := kinds.erase `Lean.Parser.Term.hole }
          rejectsBecause "syntax kind not declared: Lean.Parser.Term.hole"
            (parseRaw noHole sig original "_")
          let application ← readLeanTerm i sig original "(fun (x : P) => x) h" (some p)
          require (← equivalent ambient sig original application h)
            "binder/application positive control has wrong type or value"
          rejectsBecause "tactic blocks are forbidden"
            (parseRaw i sig original "(fun (x : P) => x) (by exact h)")
          rejectsBecause "generated or internal identifier"
            (parseRaw i sig original "_proof_1")
          rejectsBecause "unresolved identifier"
            (parseRaw i sig original "unknownRawControlIdentifier")
          rejectsBecause "declared eliminator"
            (parseRaw i sig original "True.rec")
          let noFun := { i with rawKinds := kinds.erase `Lean.Parser.Term.fun }
          rejectsBecause "syntax kind not declared: Lean.Parser.Term.fun"
            (parseRaw noFun sig original "fun (x : P) => x")
    withLocalDeclD `aliasFact (mkConst ``Alias) fun _ => do
      let ctx ← getLCtx
      require (← equivalent ambient sig ctx (mkConst ``Alias) (mkConst ``True))
        "alias control is not definitionally equal"
      rejectsBecause "no fact matches the quoted formula structurally"
        (readLeanTerm i sig ctx "‹True›" (some (mkConst ``True)))
      rejectsBecause "carried fact formula is not the argument's exact type"
        (readStated i sig ctx "rawCarriedAlias")
    withLocalDeclD `box (mkConst ``DataBox) fun _ => do
      let ctx ← getLCtx
      let _ ← readLeanTerm i sig ctx "box.proof" (some (mkConst ``True))
      rejectsBecause "stated: resolved term names a result"
        (readStated i sig ctx "box.proof")
    withLocalDeclD `n (mkConst ``Nat) fun n => do
      let ctx ← getLCtx
      let successor ← readStated i sig ctx "n.succ" (some (mkConst ``Nat))
      require (sameTerm successor (mkApp (mkConst ``Nat.succ) n))
        "dotted local identifier did not resolve its method"
      let equality ← mkEq n n
      withLocalDeclD `hEq equality fun hEq => do
        let ctx ← getLCtx
        let projected ← readLeanTerm i sig ctx "(hEq).symm" (some equality)
        let dotted ← readLeanTerm i sig ctx "hEq.symm" (some equality)
        let latest ← readLeanTerm i sig ctx "this.symm" (some equality)
        require (sameTerm projected dotted && sameTerm dotted latest)
          "named projections did not preserve the selected fact"
        require ((freeVars projected).contains hEq.fvarId!) "named projection lost its fact"
        let cut := ctx.erase hEq.fvarId!
        rejectsBecause "original local hEq.symm is absent after restriction"
          (readLeanTerm i sig cut "hEq.symm" (some equality) (some ctx))
        rejectsBecause "referenced fact hEq is absent after restriction"
          (readLeanTerm i sig cut "this.symm" (some equality) (some ctx))
        rejectsBecause "stated: identifier names a fact"
          (readStated i sig ctx "hEq.symm")
    logInfo "raw controls: last fact identity, restriction, alias, recursive rejection, binders and fixed allowlist passed"
    : CheckM Unit).run {}
  logInfo m!"raw controls passed; kernel calls {measurements.kernelCalls}"

#raw_controls
end ArtaCore.RawTests
