import ArtaCore.Input.Grammar

/-! Instance-implicit proofs belong to reading.
Non-instance proof arguments still require an exact telescope fact. -/
namespace ArtaCore.InstanceReadingControls
open Lean Meta Elab Term Command
open Corpus.Axler
open Arta.Almanac.Field

elab "#instance_reading_control" : command => liftTermElabM do
  let info ← getConstInfo ``Corpus.Axler.zero_smul
  forallTelescope info.type fun _ _ => do
    let env ← getEnv
    let sig := env.constants.fold (init := {}) fun names n _ => names.insert n
    let i : Interface := {
      ambient := env, signature := sig, base := sig,
      results := {}, rawKinds := Input.pilotRawKinds }
    let ctx ← getLCtx
    let (_, stats) ← (do
      let source := "0 • v = (0 + 0) • v"
      let reading ← readLeanTerm i sig ctx source (some (.sort .zero))
      typed env sig ctx reading (.sort .zero)
      let stated ← readStated i sig ctx source (some (.sort .zero))
      unless sameTerm reading stated do throwError "Instance reading: changed the ordinary formula reading"
      unless (← get).readInstances.any (fun inserted =>
          (constants inserted.argument).contains ``VectorSpace.scalars) do
        throwError "Instance reading: omitted the VectorSpace.scalars instance record"
      logInfo m!"Instance reading: unchanged formula accepted: {source}"
      : CheckM Unit).run { environments := #[(sig, env)] }
    logInfo m!"Instance reading: host-contract control passed; {stats.kernelCalls} kernel calls"
#instance_reading_control
end ArtaCore.InstanceReadingControls
