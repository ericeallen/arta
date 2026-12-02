import ArtaCore.ControlFuzzer
import Mathlib.Data.Nat.Basic

namespace ArtaCore.SurfaceTests
open Lean Meta Elab Term Command

private def require (condition : Bool) (message : String) : CheckM Unit :=
  unless condition do throwError "{message}"

private def refuses {α : Type} (fragment : String) (action : CheckM α) : CheckM Unit := do
  let message ← try
    let _ ← action
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  match message with
  | none => throwError "surface control unexpectedly passed: {fragment}"
  | some text => require ((text.splitOn fragment).length > 1) s!"expected {fragment}, got {text}"

elab "#surface_controls" : command => liftTermElabM do
  let env ← getEnv
  let roots := ([``Nat, ``instOfNatNat, ``OfNat.ofNat, ``Eq, ``LE.le, ``LT.lt,
    ``GE.ge, ``GT.gt, ``Ne, ``instLENat, ``instLTNat, ``Exists, ``And, ``True,
    ``Not, ``False, ``absurd, ``And.intro, ``Rule.note, ``Rule.suffices, ``Rule.choose,
    ``Rule.take, ``Nat.cast, ``instNatCastInt] : List Name).foldl (·.insert ·) {}
  let sig ← match closure env roots with
    | .ok sig => pure sig
    | .error error => throwError "{error}"
  let kinds := ([`«term_=_», `«term_≤_», `«term_≥_», `«term_<_», `«term_>_»,
    `«term∃_,_», `Lean.«term∃__,_», `Lean.«term∀__,_», `Lean.binderIdent, `Lean.«binderPred>_»,
    `«term_∧_», `«term_≠_», `«term_+_», ``Lean.Parser.Term.prop] : List Name).foldl (·.insert ·) rootRawKinds
  let i : Interface := { ambient := env, signature := sig, base := sig, results := {}, rawKinds := kinds }
  let c : Context := { interface := i, signature := sig, telescope := {}, leaves := #[] }
  let reader := {c with produceUniverses := true}
  let (_, stats) ← (do
    let (locals, n) ← addVariable {} `n (Lean.mkConst ``Nat)
    let cast ← readLeanTerm i sig locals "n" (some (Lean.mkConst ``Int))
    require (cast.isAppOf ``Nat.cast && cast.appArg! == n) "expected Nat-to-Int coercion"
    let existsTerm ← readStated i sig locals "∃ k > 0, k = n" (some (.sort .zero))
    let forallTerm ← readStated i sig locals "∀ k > 0, k = n" (some (.sort .zero))
    require (existsTerm.isAppOf ``Exists && forallTerm.isForall) "bounded quantifier lost its binder"
    let (locals, h) ← addVariable locals `_h (← withLCtx locals #[] <| mkEq n n)
    require (sameTerm (← readLeanTerm i sig locals "_h") h) "a written underscore name lost its identity"
    let grouped ← readLeanTerm i sig locals "fun (a b : Nat) => a"
    let separate ← readLeanTerm i sig locals "fun (a : Nat) (b : Nat) => a"
    require (sameTerm grouped separate) "grouped and separate binders have different readings"
    for (links, expected) in #[
        (#["(2 : Nat) = 2", "≥ 1", "= 1"], "(1 : Nat) ≤ 2"),
        (#["(2 : Nat) ≥ 1", "≥ 0"], "(0 : Nat) ≤ 2"),
        (#["(2 : Nat) > 1", "> 0"], "(0 : Nat) < 2"),
        (#["GE.ge (2 : Nat) 1", "= 0"], "(0 : Nat) ≤ 2"),
        (#["((2 : Nat) ≥ 1 : Prop)", "= 0"], "(0 : Nat) ≤ 2"),
        (#["GT.gt (2 : Nat) 1", "= 0"], "(0 : Nat) < 2"),
        (#["((2 : Nat) > 1 : Prop)", "= 0"], "(0 : Nat) < 2"),
        (#["(0 : Nat) ≤ 1", "≤ 2"], "(0 : Nat) ≤ 2")] do
      IO.eprintln s!"surface chain {links}"
      let actual ← reader.readWritten (.chainFormula links) (some (.sort .zero))
      let wanted ← reader.readWritten expected (some (.sort .zero))
      require (sameTerm actual wanted) "chain endpoints or orientation differ"
      for idx in [:links.size] do
        let _ ← reader.readWritten (.chainEntry links idx) (some (.sort .zero))
    refuses "these chain relations do not compose" <| reader.readWritten
      (.chainFormula #["(0 : Nat) ≤ 1", "≥ 0"]) (some (.sort .zero))
    refuses "these chain relations do not compose" <| reader.readWritten
      (.chainFormula #["(2 : Nat) ≠ 3", "≠ 4"]) (some (.sort .zero))
    refuses "outside the chain relation precedence band" <| reader.readWritten
      (.chainFormula #["(2 : Nat) + 3", "= 5"]) (some (.sort .zero))
    IO.eprintln "surface contradictions"
    let (ctx, p) ← addVariable {} `P (.sort .zero)
    let (ctx, hp) ← addVariable ctx `hp p
    let neg := mkApp (Lean.mkConst ``Not) p
    let (ctx, hn) ← addVariable ctx `hn neg
    let cc := { c with telescope := ctx }
    let falsity := Lean.mkConst ``False
    let _ ← checkProducedObligation cc { facts := .only #[.this] }
      (.contradiction (.label `hp) true #[] #[]) falsity
    refuses "absurd hn hn" <| checkProducedJustification cc
      (.contradiction (.label `hn) false #[] #[]) falsity
    refuses "kernel type mismatch" <| checkProducedJustification cc
      (.supplied (hp.abstract #[p, hp, hn])) falsity
    IO.eprintln "surface contradiction projections"
    let conjunction := mkApp2 (Lean.mkConst ``And) p p
    let (withConjunction, _) ← addVariable ctx `both conjunction
    for right in #[false, true] do
      let _ ← checkProducedJustification {cc with telescope := withConjunction}
        (.contradiction (.label `hn) false #[right] #[]) falsity
    IO.eprintln "surface recorded negator and conjunction order"
    let (ctx, q) ← addVariable ctx `Q (.sort .zero)
    let (ctx, r) ← addVariable ctx `R (.sort .zero)
    let (ctx, _) ← addVariable ctx `hq q
    let (ctx, _) ← addVariable ctx `hr r
    let (ctx, _) ← addVariable ctx `negator (mkNot (mkAnd p (mkAnd q r)))
    let cc := {c with telescope := ctx}
    let partners := #[Reference.label `hp, .label `hq, .label `hr]
    let proof (negator : Nat) := Justification.contradictionList partners negator none
    let _ ← checkProducedJustification cc (proof 0) falsity
    refuses "absurd" <| checkProducedJustification cc (proof 1) falsity
    refuses "invalid recorded contradiction indices" <| checkProducedJustification cc (proof 4) falsity
    refuses "absurd" <| checkProducedJustification cc
      (.contradictionList #[.label `hp, .label `hr, .label `hq] 0 none) falsity
    IO.eprintln "surface existential bridge"
    let (ctx, _) ← addVariable {} `prior (Lean.mkConst ``True)
    let cc := { c with telescope := ctx }
    let goal ← cc.readWritten "∃ n : Nat, True ∧ True" (some (.sort .zero))
    let bridge : Justification := .bridge <| .exists (mkNatLit 0) <|
      .conjunction (.fact (.label `claimFact) #[]) (.fact (.label `prior) #[])
    let proof : Proof := .have false {} `claimFact "True" (.term "prior") <|
      .show { facts := .only #[.label `claimFact] } "∃ n : Nat, True ∧ True" bridge
    let checked ← checkProducedControlProof cc proof goal
    typed env sig ctx checked.term goal
    let bad : Justification := .bridge <| .exists (mkNatLit 0) <|
      .conjunction (.fact (.label `prior) #[]) (.fact (.label `prior) #[])
    refuses "cited fact does not occur" <| checkProducedControlProof cc
      (.have false {} `claimFact "True" (.term "prior") <|
        .show { facts := .only #[.label `claimFact] } "∃ n : Nat, True ∧ True" bad) goal
    : CheckM Unit).run { environments := #[(sig, env)] }
  logInfo m!"surface controls passed; kernel calls {stats.kernelCalls}"
#surface_controls
end ArtaCore.SurfaceTests
