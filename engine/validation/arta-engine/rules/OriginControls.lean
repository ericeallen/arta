module
meta import KernelFixture
import all KernelFixture
import all ArtaEngine.Rules.Reading
import all ArtaEngine.Rules.Signature

open ArtaEngine.Core ArtaEngine.Rules KernelFixture

private def token := Ident.checked
private def nat {s} : Work (Term s) := Tm.global `Nat #[]
private def zero {s} : Work (Term s) := Tm.global `Nat.zero #[]
private def succ {s} (a : Term s) := applyRule `Nat.succ #[] #[a]
private def eqNat {s} (a b : Term s) := do applyRule `Eq #[.succ .zero] #[← nat, a, b]
private def reflNat {s} (a : Term s) := do applyRule `Eq.refl #[.succ .zero] #[← nat, a]
private def trueP {s} : Work (Term s) := Tm.global `True #[]
private def triv {s} : Work (Term s) := Tm.global `True.intro #[]
private def existsNat {s} (id : BinderId) (body : Term (id :: s)) : Work (Term s) := do
  let d ← nat
  applyRule `Exists #[.succ .zero] #[d, ← Tm.build (.bind .lam id {} d body)]

-- The fixture reader supplies a separate written tree for each occurrence. Its term
-- comparison, type checking, and context formation use Lean's kernel.
private def profile (env : Environment) : Profile signature 0 :=
  let r : Reader signature 0 := {reader env with
    Tree := fun s _ => Goal signature 0 s
    fixed := fun {_} ctx {_} goal _ => do
      return ⟨goal, ← KernelFixture.infer env ctx goal.claim, ()⟩}
  ⟨r, language [((binder "d_def").id, (binder "d").id)], { RuleFixtures.data signature 0 with
    constructorOf := fun g => do
      if g.header.name == `And then return some (← signature.resolve `And.intro)
      return none
    eliminator := fun g => pure <| if g.header.name == `RuleBook.casesNat then
      some ⟨#[.parameter, .motive, .minor 0, .target 0, .side, .minor 1], #[⟨`zero, 0⟩, ⟨`succ, 2⟩]⟩ else none }⟩

private def direct (env : Environment) {s} (ctx : Context s) (g : Goal signature 0 s) (term : Term s) :
    Work (Child (profile env) ctx g.claim .obligation) := do
  return ⟨.oJust, ← checkOJust (profile env) ctx g {} fun q => do
    return ⟨.jTerm, ← checkJTerm (profile env) ctx q (.supplied term)⟩⟩

private def takes (env : Environment) {s} (ctx : Context s) (g : Goal signature 0 s)
    (steps : List (Option Ident × Term s)) (last : Term s) : Work (Child (profile env) ctx g.claim .proof) := do
  match steps with
  | [] => return ⟨.showStep, ← checkShow (profile env) ctx g g (fun q => direct env ctx q last)⟩
  | (name, witness) :: rest =>
    return ⟨.takeStep, ← ArtaEngine.Rules.checkTake (profile env) ctx g name (.supplied witness)
      fun next => takes env ctx next rest last⟩

private def triple (env : Environment) (names : List (Option Ident)) : Work (Term []) := do
  let o := FormulaOrigin.open `triple (.existentialBinders (#["w","x","y"].map token) #[])
  let w ← o.binder [] 0
  let x ← o.binder [] 1
  let y ← o.binder [] 2
  let equation ← eqNat (← Assignment.locals (s := [y,x,w]) x) (← succ (← Assignment.locals y))
  let g ← Goal.written o (← existsNat w (← existsNat x (← existsNat y equation)))
  let ctx ← Ctx.empty
  let z ← zero
  let one ← succ z
  let d ← takes env ctx g (names.zip [z,one,z]) (← reflNat one)
  KernelFixture.checkType env ctx d.2.value g.claim
  return d.2.value

private def exNode (name : String) := AuthorNode.existentialBinders #[token name] #[]
private def exTrue {s} (o : FormulaOrigin) (path : List Nat) : Work (Term s) := do
  existsNat (← o.binder path 0) (← trueP)

private def written {s} (name : String) : Work (Goal signature 0 s) := do
  let o := FormulaOrigin.open (.mkSimple name) (exNode name)
  Goal.written o (← exTrue o [])

private def oneTake (env : Environment) {s} (ctx : Context s) (g : Goal signature 0 s)
    (name : String) : Work (Child (profile env) ctx g.claim .proof) := do
  takes env ctx g [(some (token name), ← zero)] (← triv)

private def block (env : Environment) {s} (ctx : Context s) (g : Goal signature 0 s)
    (name : String) : Work (Child (profile env) ctx g.claim .obligation) := do
  return ⟨.oBlock, ← checkOBlock (profile env) ctx g {} (oneTake env ctx · name)⟩

private def transitions (env : Environment) : Work Unit := do
  let ctx ← Ctx.empty
  let p := profile env
  let g ← written "original"
  let f ← written "restated"
  let h := binder "h"
  discard <| checkShow p ctx g f (block env ctx · "restated")
  discard <| checkHave p ctx g .remark h f (block env ctx · "restated")
    (fun inner next => oneTake env inner next "original")
  discard <| checkSuffices p ctx g h.id f (fun arrow => do
    return ⟨.oBlock, ← checkOBlock p ctx arrow {} fun bridge => do
      return ⟨.supposeStep, ← checkSuppose p ctx bridge h f
        (fun inner next => oneTake env inner next "original")⟩⟩)
    (oneTake env ctx · "restated")
  let allOrigin := FormulaOrigin.open `all (.binders #[token "t"] #[exNode "nested"])
  let pi ← Tm.build (.bind .pi (← allOrigin.binder [] 0) {} (← nat) (← exTrue allOrigin [0]))
  discard <| checkLet p ctx (← Goal.written allOrigin pi) h.id h.name (.supplied (← nat))
    (fun inner next => oneTake env inner next "nested")
  discard <| checkLetDef p ctx g (binder "d") (binder "d_def") (.supplied (← zero))
    (fun inner next => oneTake env inner next "original")
  let choice := FormulaOrigin.open `choice (.binders #[token "chosen"] #[])
  let x : Binder := ⟨← choice.binder [] 0, some (token "chosen")⟩
  discard <| checkChoose p ctx g x h (.supplied (← nat)) (← written "property")
    (fun existence => do
      return ⟨.oBlock, ← checkOBlock p ctx existence {} fun next => do
        takes env ctx next [(some (token "chosen"), ← zero), (some (token "property"), ← zero)] (← triv)⟩)
    (fun inner next => do
      takes env inner next [(some (token "original"), ← Assignment.locals x.id)] (← triv))
  let pair := FormulaOrigin.open `both (.node #[exNode "first", exNode "second"])
  let both ← applyRule `And #[] #[← exTrue pair [0], ← exTrue pair [1]]
  discard <| checkSplit p ctx (← Goal.written pair both) #[binder "left", binder "right"]
    #[fun {_} inner next => oneTake env inner next "first", fun {_} inner next => oneTake env inner next "second"]

/-- FR38-1. The heading writes `∃ fresh : ℕ, fresh = 0` and the restated part `∃ zzz : ℕ, zzz = 0`.
The part's goal carries its own written binder. -/
private def restated (env : Environment) (name : String) : Work Unit := do
  let target := fun (spelling : String) => do
    let o := FormulaOrigin.open (.mkSimple spelling) (exNode spelling)
    let id ← o.binder [] 0
    Goal.written o (← existsNat id (← eqNat (← Assignment.locals (s := [id]) id) (← zero)))
  let ctx ← Ctx.empty
  let z ← zero
  let proof ← reflNat z
  let d ← checkShow (profile env) ctx (← target "fresh") (← target "zzz") fun q => do
    return ⟨.oBlock, ← checkOBlock (profile env) ctx q {} fun g =>
      takes env ctx g [(some (token name), z)] proof⟩
  KernelFixture.checkType env ctx d.value (← target "fresh").claim

private def arms (env : Environment) : Work Unit := do
  let p := profile env
  let empty ← Ctx.empty
  let n := binder "n"
  let ctx ← empty.assume (p.reader.formation empty) n.id {} (← nat) (.data (.succ .zero))
  let original := FormulaOrigin.open `arms (exNode "x")
  let x ← original.binder [] 0
  let t ← Assignment.locals (s := [x, n.id]) n.id
  let g ← Goal.written original (← existsNat x (← eqNat t t))
  let elim ← signature.resolve `RuleBook.casesNat
  if h : elim.header.arity = 0 then
    let k := binder "k"
    let input : CasesInput p _ := ⟨n.id, elim, ⟨#[], h.symm⟩, #[← written "side"], #[⟨n.id, .here⟩], #[],
      #[⟨`succ, #[k,binder "ih"]⟩, ⟨`zero, #[]⟩]⟩
    let d ← checkCases p ctx g input (some (block env ctx · "side")) #[
      fun {_} inner next => do takes env inner next [(some (token "x"), ← zero)] (← reflNat (← succ (← Assignment.locals k.id))),
      fun {_} inner next => do takes env inner next [(some (token "x"), ← zero)] (← reflNat (← zero))]
    KernelFixture.checkType env ctx d.value g.claim
  else refuse "unexpected fixture arity"

run_meta do
  let env ← Environment.load
  let n := fun s => some (token s)
  refused "TAKE-WITNESS-ORDER second Take" "Take name differs from the written witness binder x" (triple env [n "w", n "y", n "x"])
  refused "wrong final Take" "Take name differs from the written witness binder y" (triple env [n "w", none, n "x"])
  refused "wrong first Take" "Take name differs from the written witness binder w" (triple env [n "x", none, none])
  let bare ← checked "bare Takes" (triple env [none, none, none])
  for names in [[n "w", n "x", n "y"], [none, n "x", none], [none, none, n "y"]] do
    let named ← checked "later named Takes" (triple env names)
    unless ← checked "compare Take assemblies" (bare.same .exact named) do
      Lean.throwError "named and bare Takes assembled different terms"
  Lean.logInfo "PASS TAKE-WITNESS-ORDER refused the swapped second Take; the named, bare and mixed sequences give the same kernel-typed proof"
  checked "FR38-1 Take zzz at the restated part" (restated env "zzz")
  refused "FR38-1 Take fresh at the restated part" "Take name differs from the written witness binder zzz"
    (restated env "fresh")
  Lean.logInfo "PASS FR38-1 the restated part accepted Take zzz and refused Take fresh, naming zzz"
  checked "origin in each child frame" (transitions env)
  checked "written side and both specialized arms" (arms env)
  Lean.logInfo "PASS written origins in Have, Show, Suffices, Let, Suppose, Choose, LetDef, Split and Cases"
