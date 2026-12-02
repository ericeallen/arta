import ArtaCore.Host

namespace ArtaCore.Tests
open Lean Meta Elab Term Command

inductive Fork : Prop where
  | left : Fork
  | right : Fork

theorem Fork.unrelated : Fork := Fork.left

structure Packet where
  value : Nat
  law : True

theorem Packet.unrelated : True := True.intro

mutual
inductive First where
  | leaf : First
  | next : Second → First
inductive Second where
  | next : First → Second
end

inductive Tree where
  | node : List Tree → Tree

theorem Tree.unrelated : True := True.intro

def SortAlias : Type 1 := Type
axiom Carrier : SortAlias

def require (condition : Bool) (message : String) : CheckM Unit :=
  unless condition do throwError "{message}"

def refusesOutside {α : Type} (name : Name) (action : CheckM α) : CheckM Unit := do
  let refusal ← try
    let _ ← action
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  let expected := s!"constant outside signature: {name}"
  match refusal with
  | none => throwError "unrelated result was accepted: {name}"
  | some message =>
    require ((message.splitOn expected).length > 1)
      s!"wrong refusal for unrelated result: {message}"

elab "#host_controls" : command => liftTermElabM do
  let ambient ← getEnv
  let (_, measurements) ← (do
    for seed in #[``Quot, ``Quot.mk, ``Quot.ind, ``Quot.lift] do
      let unit ← closed ambient {seed}
      for member in #[``Quot, ``Quot.mk, ``Quot.ind, ``Quot.lift] do
        require (unit.contains member) s!"Quot unit omitted {member}"
      let _ ← kernelEnv ambient unit
    let sig ← closed ambient {``Fork}
    require (sig.contains ``Fork.left && sig.contains ``Fork.right && sig.contains ``Fork.rec)
      "inductive unit closure lost a constructor or native recursor"
    require (!sig.contains ``Fork.unrelated) "unit closure admitted an unrelated theorem"
    let support ← kernelEnv ambient sig
    require ((support.toKernelEnv.find? ``Fork.left).isSome) "inductive replay control did not generate constructor"
    let _ ← infer ambient sig {} (mkConst ``Fork.left)
    refusesOutside ``Fork.unrelated (infer ambient sig {} (mkConst ``Fork.unrelated))
    let constructorSeed ← closed ambient {``Fork.right}
    require (constructorSeed.contains ``Fork.left && constructorSeed.contains ``Fork.rec)
      "constructor seed did not close the entire unit"
    let record ← closed ambient {``Packet}
    for member in #[``Packet, ``Packet.mk, ``Packet.rec, ``Packet.value, ``Packet.law] do
      require (record.contains member) s!"record unit omitted {member}"
    require (!record.contains ``Packet.unrelated) "record unit admitted an unrelated theorem"
    let _ ← infer ambient record {} (mkConst ``Packet.law)
    refusesOutside ``Packet.unrelated (infer ambient record {} (mkConst ``Packet.unrelated))
    let packet := mkFVar ⟨`packet⟩
    let packetCtx := ({} : Telescope).mkLocalDecl packet.fvarId! `packet (mkConst ``Packet)
    let projection := Expr.proj ``Packet 0 packet
    require ((constants projection).contains ``Packet)
      "projection traversal missed embedded structure name"
    require (!(constants projection).contains ``Packet.value)
      "primitive projection invented a projection-function occurrence"
    refusesOutside ``Packet (ensureScoped {} packetCtx projection)
    wellFormed ambient record packetCtx
    typed ambient record packetCtx projection (mkConst ``Nat)
    logInfo "projection: embedded structure name is scoped; projection-function constants are not invented"
    for seed in #[``Packet.mk, ``Packet.value, ``Packet.law, ``Packet.rec] do
      let seeded ← closed ambient {seed}
      for member in #[``Packet, ``Packet.mk, ``Packet.rec, ``Packet.value, ``Packet.law] do
        require (seeded.contains member) s!"seed {seed} omitted unit member {member}"
    let mutualUnit ← closed ambient {``First}
    for member in #[``First, ``First.leaf, ``First.next, ``First.rec, ``Second, ``Second.next, ``Second.rec] do
      require (mutualUnit.contains member) s!"mutual unit omitted {member}"
    let some (.inductInfo treeInfo) := ambient.toKernelEnv.find? ``Tree
      | throwError "nested Tree fixture metadata missing"
    require (treeInfo.numNested > 0) "Tree/List fixture did not generate a nested native recursor"
    let treeUnit ← closed ambient {``Tree}
    let treeSupport ← match closureWith hostDependencies ambient {``Tree} with
      | .ok support => pure support
      | .error message => throwError "{message}"
    for index in [:treeInfo.numNested] do
      let name := (mkRecName ``Tree).appendIndexAfter (index + 1)
      let some (.recInfo recursor) := ambient.toKernelEnv.find? name
        | throwError "nested native recursor missing: {name}"
      require (treeUnit.contains name && treeSupport.contains name)
        s!"nested recursor {name} missing from source or replay-support closure"
      let fromNested ← closed ambient {name}
      require (fromNested.contains ``Tree && fromNested.contains ``Tree.node && fromNested.contains ``Tree.rec)
        "nested recursor seed did not retain the full original unit"
      let _ ← infer ambient treeUnit {} (.const name (recursor.levelParams.map fun _ => .zero))
    require (!treeUnit.contains ``Tree.unrelated) "nested unit admitted an unrelated theorem"
    logInfo m!"nested Tree/List unit: {treeInfo.numNested} auxiliary native recursors are scoped and kernel-checked"
    -- Reuse imported kernel metadata: elaborating a freshly quoted private
    -- inductive itself panics in this Lean release's scoped-name machinery.
    let hygienicFamilies := ambient.constants.fold (init := #[]) fun found name info =>
      match info with
      | .inductInfo _ => if name.hasMacroScopes then found.push name else found
      | _ => found
    require (!hygienicFamilies.isEmpty) "imports contain no hygienic inductive metadata control"
    let hygienicType := (hygienicFamilies.find? isPrivateName).getD hygienicFamilies[0]!
    let nativeRecursor := mkRecName hygienicType
    let scopeMoved := hygienicType ++ `rec
    require (nativeRecursor != scopeMoved && (ambient.toKernelEnv.find? scopeMoved).isNone)
      "macro-scope-moving append did not reproduce the invalid recursor name"
    require ((ambient.toKernelEnv.find? nativeRecursor).isSome)
      "native recursor metadata control has no actual declaration"
    let hygienicUnit ← closed ambient {hygienicType}
    require (hygienicUnit.contains nativeRecursor && !hygienicUnit.contains scopeMoved)
      "unit closure moved the hygienic recursor's macro scope"
    let hygienicSupport ← match closureWith hostDependencies ambient {hygienicType} with
      | .ok support => pure support
      | .error message => throwError "{message}"
    require (hygienicSupport.contains nativeRecursor && !hygienicSupport.contains scopeMoved)
      "replay support moved the hygienic recursor's macro scope"
    logInfo m!"hygiene: native recursor preserves exact macro scopes of {hygienicType}; private={isPrivateName hygienicType}"
    logInfo "signature: constructor, recursor, projection and mutual units close; unrelated theorems are refused"
    let aliasSig ← closed ambient {``Carrier}
    withLocalDeclD `x (mkConst ``Carrier) fun _ => do
      wellFormed ambient aliasSig (← getLCtx)
    logInfo "telescope: a type whose sort is a transparent alias passes"
    let p := mkFVar ⟨`p⟩
    let h := mkFVar ⟨`h⟩
    let d := mkFVar ⟨`D⟩
    let x := mkFVar ⟨`x⟩
    let q := mkFVar ⟨`q⟩
    let ctx := ({} : Telescope).mkLocalDecl p.fvarId! `p (.sort .zero)
    let ctx := ctx.mkLocalDecl h.fvarId! `h p
    let ctx := ctx.mkLocalDecl d.fvarId! `D (.forallE `proof p (.sort (.succ .zero)) .default)
    let ctx := ctx.mkLocalDecl x.fvarId! `x (mkApp d h)
    let ctx := ctx.mkLocalDecl q.fvarId! `q p
    let cut ← restrictFacts ambient {} ctx {} p
    require (cut.contains h.fvarId! && cut.contains x.fvarId! && !cut.contains q.fvarId!)
      "restriction lost a carried proof or retained unrelated q"
    wellFormed ambient {} cut
    logInfo "restriction: D h carries h, unrelated fact q is removed"
    let a := Expr.lam `a (.sort .zero) (.bvar 0) .default
    let b := Expr.lam `b (.sort .zero) (.bvar 0) .default
    require (sameTerm a b) "bound-name renaming changed structural comparison"
    let direct := Lean.mkConst ``Fork.left
    let wrapped := mkApp (.lam `unused (mkConst ``Fork) direct .default) direct
    let forkSig ← closed ambient {``Fork.left}
    require (← equivalent ambient forkSig {} direct wrapped) "kernel conversion control failed"
    require (!sameTerm direct wrapped) "structural comparison reduced a proof"
    logInfo "artifact: kernel-equal beta wrapper remains structurally different"
    : CheckM Unit).run {}
  logInfo m!"host controls passed; kernel calls {measurements.kernelCalls}, replay ms {measurements.replayMillis}"

#host_controls
end ArtaCore.Tests
