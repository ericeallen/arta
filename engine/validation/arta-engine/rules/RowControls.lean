module
meta import KernelFixture
import all KernelFixture
import all ArtaEngine.Rules.Signature
import all ArtaEngine.Rules.Reading

open ArtaEngine.Rules KernelFixture
open ArtaEngine.Core
open Lean (Name)

private def one : Level 0 := .succ .zero
private def atName {s} (name : Name) : Work (Term s) := Tm.global name #[]
private def zero {s} : Work (Term s) := Tm.build (.lit (.nat 0))
private def localTerm {s} (id : BinderId) : Work (Term s) := Assignment.locals id
private def eqNat {s} (a : Term s) := do applyRule `Eq #[one] #[← atName `Nat, a, a]
private def reflNat {s} (a : Term s) := do applyRule `Eq.refl #[one] #[← atName `Nat, a]

private inductive Variant where
  | valid | termSlot | changedTerm | otherSlot | wrongVisibility | wrongFiller | badResult | missingUse | badOwner | missingResult | ignoresLatest | duplicateMotive | badMinor
  | transparent
  deriving BEq

private def x := binder "x"
private def h := binder "h"
private def n := binder "n"
private def hn := binder "hn"
private def site := (binder "testSite").id

/-- In each successful application, preparation and checking supply different
name hints for the same let. The changed-term control compares 0 with Nat.zero. -/
private def appZero {s} (variant : Variant) (hint : Name) : Work (Term s) := do
  if variant == .termSlot || variant == .valid then
    let id := (binder "operand").id
    return ← Tm.build (.letE id {name := hint} false (← atName `Nat) (← zero) (← Tm.build (.var .here)))
  zero

private def setup (env : Environment) (variant := Variant.valid) : Profile signature 0 :=
  ⟨{reader env with reduction := fun ctx => if variant == .transparent then unfolding env else (reader env).reduction ctx},
    language (if variant == .badOwner then [] else [(h.id, x.id)]),
    {RuleFixtures.data signature 0 (some x) with
      declarations := headers.toArray.mapM fun header => signature.resolve header.name
      constructorOf := fun g => do
        if g.header.fields.isSome then return some (← signature.resolve (g.header.name ++ `mk))
        return none
      eliminator := fun g => do
        if g.header.name != `RuleBook.casesNat then return none
        let last := if variant == .duplicateMotive then CaseRole.motive else .minor 1
        return some ⟨#[.parameter, .motive, .minor 0, .target 0, .side, last],
          #[⟨`zero, 0⟩, ⟨`succ, if variant == .badMinor then 1 else 2⟩]⟩
      visibility := fun _ _ => pure #[if variant == .wrongVisibility then .explicit else .implicit, .explicit, .explicit]
      application := fun _ _ atSite => do
        let g ← signature.resolve `RuleBook.indexed
        let nat ← atName `Nat
        let z ← zero
        let us : Vector (Level 0) g.header.arity ← if ok : g.header.arity = 0 then pure ⟨#[], ok.symm⟩
          else refuse "unexpected application universes"
        let prepared ← appZero variant `prepared
        let operand := if variant == .termSlot || variant == .changedTerm then .term prepared else .hole prepared
        return ⟨.result g us, #[.implicitArg nat, .written operand nat, .written (.closer atSite) (← eqNat z)]⟩
      filler := fun _ _ _ => if variant == .wrongFiller then Tm.build (.lit (.nat 1)) else appZero variant `checked
      theory := fun name => if [`exact, `evident].contains name then pure #[] else refuse "unregistered closer"
      returned := fun frame => do
        let locals ← positions frame.scope
        if ← frame.claim.same .kernel (← atName (s := []) `False) then
          let ids := locals.map (·.id)
          unless ids == #[(binder "standing").id, (binder "kept").id, h.id] do refuse "incorrect restriction"
          let actual ← localPosition frame.scope (binder "kept").id
          let .definition .proposition _ value ← frame.inner.lookup actual.pos | refuse "definition was discarded"
          let .var (b := owner) _ ← value.view | refuse "definition value changed"
          unless owner == (binder "standing").id do refuse "definition value changed"
          let use := if variant == .ignoresLatest then (binder "standing").id else h.id
          return ← localTerm use
        if ← frame.claim.same .kernel (← atName (s := []) `RuleBook.Q) then
          if variant == .badResult then return ← atName `RuleBook.q
          if variant == .missingUse then return ← applyRule `RuleBook.fromP #[] #[← atName `RuleBook.p]
          let some fact := locals.back? | refuse "expected a retained fact"
          return ← applyRule `RuleBook.fromP #[] #[← Tm.build (.var fact.pos)]
        let (head, args) ← (RuleFixtures.data signature 0).spine frame.claim
        if let .const g _ ← head.view then
          if g.header.name == `Eq then
            let some a := args[1]? | refuse "missing equality operand"
            return ← reflNat a
        refuse "fixture has no witness at this goal"}⟩

private def obligation (env : Environment) (v : Variant) {s} (ctx : Context s) (goal : Goal signature 0 s) (term : Term s) :
    Work (Child (setup env v) ctx goal.claim .obligation) := do
  let p := setup env v
  return ⟨.oJust, ← checkOJust p ctx goal {} fun g => do
    return ⟨.jTerm, ← checkJTerm p ctx g term⟩⟩

private def showTerm (env : Environment) (v : Variant) {s} (ctx : Context s) (goal : Goal signature 0 s) (term : Term s) :
    Work (Child (setup env v) ctx goal.claim .proof) := do
  let p := setup env v
  return ⟨.showStep, ← checkShow p ctx goal goal.claim fun claim => obligation env v ctx claim term⟩

private def same {s} (a b : Term s) : Work Unit := do
  unless ← a.same .kernel b do refuse "unexpected assembly or child target"

private def letHave (env : Environment) (mode : HaveMode) (useFact : Bool) : Work Unit := do
  let p := setup env
  let ctx ← Ctx.empty
  let claim ← atName `RuleBook.P
  let proof ← atName `RuleBook.p
  let checked ← checkHave p ctx (.supplied claim) mode h claim (fun f => obligation env .valid ctx f proof) fun inner g => do
    showTerm env .valid inner g (← if useFact then localTerm h.id else atName `RuleBook.p)
  let body ← if useFact then localTerm h.id else atName `RuleBook.p
  same checked.value (← note h claim claim proof body)

private def reduction (env : Environment) (reason : Reason signature [] := {}) : Work Unit := do
  let ctx ← Ctx.empty
  let p := setup env
  let claim ← atName `RuleBook.P
  let goal ← atName `RuleBook.Q
  let reduce ← atName `RuleBook.fromP
  let proof ← atName `RuleBook.p
  let suffice := fun target => checkSuffices p ctx target site claim (fun arrow => obligation env .valid ctx arrow reduce)
    fun f => showTerm env .valid ctx f proof
  let checked ← suffice (.supplied goal)
  same checked.value (← applyRule `Arta.Rule.suffices #[] #[claim, goal, reduce, proof])
  let block ← checkOBlock p ctx (.supplied goal) reason (fun g => do return ⟨.sufficesStep, ← suffice g⟩)
  same block.value checked.value

private def supposeP (env : Environment) (wrong : Bool) : Work Unit := do
  let ctx ← Ctx.empty
  let p := setup env
  let claim ← atName `RuleBook.P
  let domain ← atName (if wrong then `RuleBook.Q else `RuleBook.P)
  let target ← Tm.build (.bind .pi x.id {} domain (← claim.weaken x.id))
  let checked ← checkSuppose p ctx (.supplied target) h claim fun inner g => do showTerm env .valid inner g (← localTerm h.id)
  same checked.value (← Tm.build (.bind .lam h.id {name := `h} claim (← localTerm h.id)))

private def existsNat {s} : Work (Term s × Term s) := do
  let domain ← atName `Nat
  let prop ← eqNat (← localTerm (s := x.id :: s) x.id)
  let predicate ← Tm.build (.bind .lam x.id {name := `x} domain prop)
  return (← applyRule `Exists #[one] #[domain, predicate], predicate)

private def takeZero (env : Environment) (bare : Bool) : Work Unit := do
  let ctx ← Ctx.empty
  let p := setup env
  let (existsGoal, predicate) ← existsNat
  let z ← zero
  let pred ← if bare then applyRule `Eq #[one] #[← atName `Nat, z] else pure predicate
  let goal ← applyRule `Exists #[one] #[← atName `Nat, pred]
  let checked ← checkTake p ctx (.supplied goal) none z fun g => do
    same g.claim (← eqNat z)
    showTerm env .valid ctx g (← reflNat z)
  same existsGoal goal
  same checked.value (← applyRule `Arta.Rule.take #[one] #[← atName `Nat, pred, z, ← reflNat z])

/-- G6-3 and FA-33. Take exposes the whole goal in weak head normal form; the predicate
found there must already be a lambda. A transparent constant in that position stays a constant. -/
private inductive TakeGoal where
  | isZero | hidden | explicit

private def takeAt (env : Environment) (v : Variant) (target : TakeGoal) : Work Unit := do
  let ctx ← Ctx.empty
  let nat ← atName `Nat
  let z ← atName `Nat.zero
  let goal ← match target with
    | .isZero => applyRule `Exists #[one] #[nat, ← atName `RuleBook.isZero]
    | .hidden => atName `RuleBook.hidden
    | .explicit => do
      let body ← applyRule `Eq #[one] #[← atName `Nat, ← localTerm (s := [x.id]) x.id, ← atName `Nat.zero]
      applyRule `Exists #[one] #[nat, ← Tm.build (.bind .lam x.id {name := `x} nat body)]
  let proof ← reflNat z
  discard <| checkTake (setup env v) ctx (.supplied goal) none z fun g => showTerm env v ctx g proof

private def chooseNat (env : Environment) (useFact : Bool) : Work Unit := do
  let ctx ← Ctx.empty
  let p := setup env
  let nat ← atName `Nat
  let property ← eqNat (← localTerm (s := [x.id]) x.id)
  let (goal, pred) ← existsNat
  let proof ← applyRule `Exists.intro #[one] #[nat, pred, ← zero, ← reflNat (← zero)]
  discard <| checkChoose p ctx (.supplied goal) x h nat property (fun g => do
    same g.claim goal
    obligation env .valid ctx g proof) fun inner g => do
      let witness ← if useFact then localTerm x.id else zero
      let evidence ← if useFact then localTerm h.id else reflNat witness
      let term ← applyRule `Exists.intro #[one] #[← atName `Nat, ← transport .locals pred, witness, evidence]
      showTerm env .valid inner g term

private def define (env : Environment) (v : Variant) : Work Unit := do
  let ctx ← Ctx.empty
  let p := setup env v
  let z ← zero
  let goal ← eqNat z
  let checked ← checkLetDef p ctx (.supplied goal) x h z fun inner g => do
    let .definition (.data (.succ .zero)) ty value ← inner.lookup (.there .here) | refuse "missing definition"
    same ty (← atName `Nat)
    same value (← zero)
    let .assumption .proposition eqn ← inner.lookup .here | refuse "missing equation"
    let var ← localTerm x.id
    same eqn (← applyRule `Eq #[one] #[← atName `Nat, var, ← zero])
    showTerm env v inner g (← localTerm h.id)
  let .letE _ _ false _ assigned _ ← checked.value.view | refuse "missing assembled definition"
  same assigned z

-- FR5-3 introduces a new binder at the second Let while the defined x is still visible.
private def letAfterDefinition (env : Environment) (name : Option Ident) : Work Unit := do
  let p := setup env
  let ctx ← Ctx.empty
  let nat ← atName `Nat
  let goal ← Tm.build (.bind .pi n.id {} nat (← atName `RuleBook.P))
  discard <| checkLetDef p ctx (.supplied goal) x h (← Tm.build (.lit (.nat 3))) fun inner target => do
    let step ← checkLet p inner target (binder "x" 1).id name (← atName `Nat) fun body g => do
      showTerm env .valid body g (← atName `RuleBook.p)
    return ⟨.letVar, step⟩

private def app (env : Environment) (v : Variant) : Work Unit := do
  let p := setup env v
  let ctx ← Ctx.empty
  let goal ← atName `RuleBook.P
  let checked ← checkJApp p ctx (.supplied goal) site #[fun a => do
    if v == .termSlot || v == .changedTerm then
      let operand ← if v == .changedTerm then atName `Nat.zero else appZero v `checked
      return ⟨.aTerm, ← checkATerm p ctx a operand⟩
    return ⟨.aHole, ← checkAHole p ctx a site⟩,
    fun a => do
      let whereFrom := if v == .otherSlot then (binder "otherSite").id else site
      return ⟨.aCloser, ← checkACloser p ctx a (fun g => checkJCloser p ctx g whereFrom (.written `exact #[]))⟩]
  -- The closer proves the declared domain x = x at the checked operand, not the reader's saved 0 = 0:
  -- the closer's goal is the substituted domain.
  let operand ← appZero v `checked
  same checked.value (← applyRule `RuleBook.indexed #[] #[← atName `Nat, operand, ← reflNat operand])

private def tuple (env : Environment) (complete := true) : Work Unit := do
  let ctx ← Ctx.empty
  let p := setup env
  let nat ← atName `Nat
  let family ← Tm.build (.bind .lam x.id {} nat (← atName `Nat))
  let goal ← applyRule `RuleBook.Pair #[] #[nat, family]
  let z ← zero
  let field := fun (ty : Goal signature 0 []) => do
    let child ← checkAComponentTerm p ctx ty z
    return (⟨.aComponentTerm, child⟩ : Child p ctx ty.claim .aComponent)
  let components := #[field, fun ty => do
    same ty.claim (← Tm.build (.app family z))
    field ty]
  let checked ← checkJTuple p ctx (.supplied goal) (if complete then components else #[field])
  same checked.value (← applyRule `RuleBook.Pair.mk #[] #[nat, family, z, z])

private def splits (env : Environment) (second : Binder) : Work Unit := do
  let ctx ← Ctx.empty
  let p := setup env
  let claim ← atName `RuleBook.P
  let q ← atName `RuleBook.Q
  let property ← Tm.build (.bind .lam x.id {} claim (← q.weaken x.id))
  let goal ← applyRule `RuleBook.Facts #[] #[claim, property]
  discard <| checkSplit p ctx (.supplied goal) #[h, second] #[fun {_} inner g => do showTerm env .valid inner g (← atName `RuleBook.p),
    fun {_} inner g => do
      let f ← localTerm h.id
      let shape ← Tm.build (.app (← transport .locals property) f)
      same g.claim shape
      showTerm env .valid inner g (← applyRule `RuleBook.fromP #[] #[f])]

private def closure (env : Environment) (v : Variant) : Work Unit := do
  let p := setup env v
  let empty ← Ctx.empty
  let ctx ← assumeFact p empty h (← atName `RuleBook.P)
  let goal ← atName `RuleBook.Q
  let fact ← localTerm h.id
  let result ← atName `RuleBook.fromP
  let extra ← atName `RuleBook.p
  let brackets := if v == .missingUse || v == .missingResult then #[fact, result, extra] else #[fact, result]
  let wrapped ← checkAJust p ctx (.supplied goal) fun g => do
    return ⟨.jCloser, ← checkJCloser p ctx g site (.written `exact brackets)⟩
  same wrapped.value (← Tm.build (.app result fact))

/-- The declared type of Facts.mk, ∀ (F : Prop) (G : F → Prop) (first : F) (next : G first),
Facts F G, at the given binder identities. -/
private def factsConstructor (a b c d : BinderId) : Work (Term []) := do
  let prop ← Tm.build (s := []) (.sort .zero)
  let family ← Tm.build (s := [a]) (.bind .pi (binder "member").id {} (← Tm.build (.var .here)) (← Tm.build (.sort .zero)))
  let first ← Tm.build (s := [b, a]) (.var (.there .here))
  let next ← Tm.build (s := [c, b, a]) (.app (← Tm.build (.var (.there .here))) (← Tm.build (.var .here)))
  let result ← applyRule (s := [d, c, b, a]) `RuleBook.Facts #[]
    #[← Tm.build (.var (.there (.there (.there .here)))), ← Tm.build (.var (.there (.there .here)))]
  let overNext ← Tm.build (.bind .pi d {} next result)
  let overFirst ← Tm.build (.bind .pi c {} first overNext)
  Tm.build (.bind .pi a {} prop (← Tm.build (.bind .pi b {} family overFirst)))

/-- The same type with a let z : Prop := F after F, among the parameters, or after G, before the
fields. The kernel reads both as the declared type. -/
private def factsConstructorWithLet (beforeFields : Bool) : Work (Term []) := do
  let (a, b, c, d, z) := ((binder "F").id, (binder "G").id, (binder "first").id, (binder "next").id, (binder "z").id)
  let prop ← Tm.build (s := []) (.sort .zero)
  if beforeFields then
    let family ← Tm.build (s := [a]) (.bind .pi (binder "member").id {} (← Tm.build (.var .here)) (← Tm.build (.sort .zero)))
    let first ← Tm.build (s := [z, b, a]) (.var (.there (.there .here)))
    let next ← Tm.build (s := [c, z, b, a]) (.app (← Tm.build (.var (.there (.there .here)))) (← Tm.build (.var .here)))
    let result ← applyRule (s := [d, c, z, b, a]) `RuleBook.Facts #[]
      #[← Tm.build (.var (.there (.there (.there (.there .here))))), ← Tm.build (.var (.there (.there (.there .here))))]
    let overFirst ← Tm.build (.bind .pi c {} first (← Tm.build (.bind .pi d {} next result)))
    let overLet ← Tm.build (s := [b, a]) (.letE z {} false (← Tm.build (.sort .zero)) (← Tm.build (.var (.there .here))) overFirst)
    Tm.build (.bind .pi a {} prop (← Tm.build (.bind .pi b {} family overLet)))
  else
    let family ← Tm.build (s := [z, a]) (.bind .pi (binder "member").id {} (← Tm.build (.var (.there .here))) (← Tm.build (.sort .zero)))
    let first ← Tm.build (s := [b, z, a]) (.var (.there (.there .here)))
    let next ← Tm.build (s := [c, b, z, a]) (.app (← Tm.build (.var (.there .here))) (← Tm.build (.var .here)))
    let result ← applyRule (s := [d, c, b, z, a]) `RuleBook.Facts #[]
      #[← Tm.build (.var (.there (.there (.there (.there .here))))), ← Tm.build (.var (.there (.there .here)))]
    let overG ← Tm.build (.bind .pi b {} family (← Tm.build (.bind .pi c {} first (← Tm.build (.bind .pi d {} next result)))))
    let overLet ← Tm.build (s := [a]) (.letE z {} false (← Tm.build (.sort .zero)) (← Tm.build (.var .here)) overG)
    Tm.build (.bind .pi a {} prop overLet)

/-- What the reader reports as the declared telescope of Facts.mk. -/
private inductive Telescope where
  | written | repeatedParameters | repeatedFields | repeatedAcross | letInParameters | letInFields

private def Telescope.type (telescope : Telescope) : Work (Term []) :=
  let (a, b, c, d) := ((binder "F").id, (binder "G").id, (binder "first").id, (binder "next").id)
  match telescope with
  | .written => factsConstructor a b c d
  | .repeatedParameters => factsConstructor a a c d
  | .repeatedFields => factsConstructor a b c c
  | .repeatedAcross => factsConstructor a b a d
  | .letInParameters => factsConstructorWithLet false
  | .letInFields => factsConstructorWithLet true

/-- The fixture's reader, except that it infers the given type for Facts.mk. Its typing premise
still compares with the kernel's type, which ignores binder identities and reduces lets. -/
private def readingFacts (env : Environment) (telescope : Telescope) : Profile signature 0 :=
  let base := setup env
  {base with reader := {base.reader with infer := fun ctx e => do
    if let .const g _ ← e.view then
      if g.header.name == `RuleBook.Facts.mk then
        return ← (← telescope.type).thin (fun {_} (i : At _ []) => nomatch i)
    KernelFixture.infer env ctx e}}

private def shows (env : Environment) (telescope : Telescope) {s} (ctx : Context s)
    (goal : Goal signature 0 s) (term : Term s) :
    Work (Child (readingFacts env telescope) ctx goal.claim .proof) := do
  let p := readingFacts env telescope
  return ⟨.showStep, ← checkShow p ctx goal goal.claim fun claim => do
    return ⟨.oJust, ← checkOJust p ctx claim {} fun g => do return ⟨.jTerm, ← checkJTerm p ctx g term⟩⟩⟩

private def factsGoal : Work (Term []) := do
  let claim ← atName `RuleBook.P
  applyRule `RuleBook.Facts #[] #[claim, ← Tm.build (.bind .lam x.id {} claim (← atName `RuleBook.Q))]

private def factsTuple (env : Environment) (telescope : Telescope) : Work Unit := do
  let p := readingFacts env telescope
  let ctx ← Ctx.empty
  let component (name : Name) : CheckChild p ctx .aComponent := fun ty => do
    return ⟨.aComponentTerm, ← checkAComponentTerm p ctx ty (← atName name)⟩
  discard <| checkJTuple p ctx (.supplied (← factsGoal)) #[component `RuleBook.p, component `RuleBook.q]

private def factsSplit (env : Environment) (telescope : Telescope) : Work Unit := do
  let p := readingFacts env telescope
  let ctx ← Ctx.empty
  discard <| checkSplit p ctx (.supplied (← factsGoal)) #[h, binder "second"] #[
    fun {_} inner g => do shows env telescope inner g (← atName `RuleBook.p),
    fun {_} inner g => do shows env telescope inner g (← applyRule `RuleBook.fromP #[] #[← localTerm h.id])]

private def boxRegistration (env : Environment) (candidate : Name) : Work Unit := do
  let base := setup env
  let profile := {base with data := {base.data with constructorOf := fun _ => some <$> signature.resolve candidate}}
  let goal ← applyRule `RuleBook.Box #[.zero] #[← zero, ← zero]
  discard <| tupleAt profile (← Ctx.empty) (.supplied goal)

/-- Weakening into a nonempty scope carries the constructor's checked declaration type. -/
private def weakenedConstructor (env : Environment) : Work Unit := do
  let base := setup env
  let profile := {base with reader := {base.reader with infer := fun {s} ctx term => do
    if !s.isEmpty then
      if let .const g _ ← term.view then
        if g.header.name == `RuleBook.Scales.mk then refuse "constructor inferred again after weakening"
    base.reader.infer ctx term}}
  let ctx ← assumeFact profile (← Ctx.empty) h (← atName `RuleBook.P)
  discard <| tupleAt profile ctx (.supplied (← atName `RuleBook.Scales))

/-- A structure without a field is its constructor, which must still lie in the base. -/
private def nullary (env : Environment) (inBase : Bool) : Work Unit := do
  let base := setup env
  let p := if inBase then base else {base with language := language [(h.id, x.id)] [`RuleBook.Scales.mk]}
  let checked ← checkJTuple p (← Ctx.empty) (.supplied (← atName `RuleBook.Scales)) #[]
  same checked.value (← atName `RuleBook.Scales.mk)

/-- Split's own premises on the checked constructor: Pair is data, and Holds is a proposition
whose only part is data. -/
private def splitAtData (env : Environment) (holds : Bool) : Work Unit := do
  let nat ← atName `Nat
  let goal ← if holds then applyRule `RuleBook.Holds #[] #[nat]
    else applyRule `RuleBook.Pair #[] #[nat, ← Tm.build (.bind .lam x.id {} nat (← atName `Nat))]
  discard <| checkSplit (setup env) (← Ctx.empty) (.supplied goal) (if holds then #[h] else #[h, binder "second"]) #[]

/-- The elaborator can save a convertible annotation on a rigid slot. Here it is a dead let over
the local fact hn and the result p. The closer's bounds come from the declared domain P and the
written bracket alone, so the annotation confers neither hn nor p. -/
private def annotatedCloser (env : Environment) (annotated : Bool) : Work Unit := do
  let base := setup env
  let p : Profile signature 0 := {base with data := {base.data with
    visibility := fun _ _ => pure #[.explicit]
    application := fun _ _ slot => do
      let g ← signature.resolve `RuleBook.fromP
      let us : Vector (Level 0) g.header.arity ← if ok : g.header.arity = 0 then pure ⟨#[], ok.symm⟩
        else refuse "unexpected arity"
      let domain ← atName `RuleBook.P
      let saved ← if annotated then do
        let body ← Tm.build (.letE n.id {} false (← atName `RuleBook.P) (← atName `RuleBook.p)
          (← atName `RuleBook.P))
        Tm.build (.letE x.id {} false domain (← localTerm hn.id) body)
        else pure domain
      return ⟨.result g us, #[.written (.closer slot) saved]⟩
    returned := fun frame => do
      unless (← positions frame.scope).map (·.id) == #[h.id] do refuse "annotation changed the closer's local scope"
      if frame.globals.any (·.header.name == `RuleBook.p) then refuse "annotation changed the closer's signature"
      localTerm h.id}}
  let first ← assumeFact p (← Ctx.empty) h (← atName `RuleBook.P)
  let ctx ← assumeFact p first hn (← atName `RuleBook.P)
  let result ← checkJApp p ctx (.supplied (← atName `RuleBook.Q)) site #[fun argGoal => do
    let fact ← localTerm h.id
    return ⟨.aCloser, ← checkACloser p ctx argGoal fun g => checkJCloser p ctx g site (.written `exact #[fact])⟩]
  same result.value (← applyRule `RuleBook.fromP #[] #[← localTerm h.id])

/-- The ambient signature without the result p. -/
private def withoutP (base : Profile signature 0) (dependencies : Global signature → Work (Array (Global signature)))
    (returned : {w : Scope} → {ctx : Context w} → {goal : Term w} → {site : BinderId} →
      (frame : CloserFrame signature 0 ctx goal site) → Work (Term frame.scope)) : Profile signature 0 :=
  {base with data := {base.data with
    declarations := (headers.filter (·.name != `RuleBook.p)).toArray.mapM fun header => signature.resolve header.name
    dependencies := dependencies, returned := @returned}}

/-- The bracket cites the result p, which the ambient signature omits. No Σ″ can hold it, so the
citation is refused where the bounds are fixed, before any proof is requested. -/
private def offSignatureCitation (env : Environment) : Work Unit := do
  let p := withoutP (setup env) (fun _ => pure #[]) fun _ => refuse "a proof was requested for an off-signature citation"
  let ctx ← assumeFact p (← Ctx.empty) h (← atName `RuleBook.Q)
  discard <| checkJCloser p ctx (.supplied (← atName `RuleBook.Q)) site
    (.written `exact #[← localTerm h.id, ← atName `RuleBook.p])

/-- Q's dependencies reach the result p, which the ambient signature omits. Σ″ is a part of that
signature: the helper is not offered p, and a proof that uses p is refused. -/
private def omittedFromSignature (env : Environment) : Work Unit := do
  let reachP : Global signature → Work (Array (Global signature)) := fun g => do
    if g.header.name == `RuleBook.Q then return #[← signature.resolve `RuleBook.p]
    return #[]
  let p := withoutP (setup env) reachP fun frame => do
    if frame.globals.any (·.header.name == `RuleBook.p) then refuse "Σ″ offers a constant outside the ambient signature"
    applyRule `RuleBook.fromP #[] #[← atName `RuleBook.p]
  discard <| checkJCloser p (← Ctx.empty) (.supplied (← atName `RuleBook.Q)) site (.written `exact #[← atName `RuleBook.fromP])

/-- Definition Section 4, rule J-Closer: an authored definition travels with its value and
with the facts that value needs, even when no bracket cites them. Here d := indexed 0 e needs the
fact e. -/
private def defineWithFact (env : Environment) : Work Unit := do
  let base := setup env
  let e := binder "e"
  let d := binder "d"
  let p := {base with data := {base.data with returned := fun frame => do
    unless (← positions frame.scope).map (·.id) == #[e.id, d.id] do refuse "the definition lost its value's fact"
    applyRule `RuleBook.fromP #[] #[← localTerm d.id]}}
  let first ← assumeFact p (← Ctx.empty) e (← eqNat (← zero))
  let value ← applyRule `RuleBook.indexed #[] #[← atName `Nat, ← zero, ← localTerm e.id]
  let ctx ← first.define (p.reader.formation first) d.id `d false (← atName `RuleBook.P) value .proposition
  let call ← checkJCloser p ctx (.supplied (← atName `RuleBook.Q)) site (.written `exact #[← atName `RuleBook.fromP])
  same call.value (← applyRule `RuleBook.fromP #[] #[← localTerm d.id])

private def fallback (env : Environment) (v : Variant) : Work Unit := do
  let p := setup env v
  let empty ← Ctx.empty
  let old := binder "standing"
  let excluded := binder "unrelated"
  let kept := binder "kept"
  let base ← assumeFact p empty old (← atName `False)
  let before ← assumeFact p base excluded (← atName `True)
  let extended ← before.define (p.reader.formation before) kept.id `kept false
    (← atName `False) (← localTerm old.id) .proposition
  let ctx ← assumeFact p extended h (← atName `False)
  let latest ← Supplied.fact ctx site .here
  let goal ← atName `RuleBook.Q
  let call ← checkJCloser p ctx (.supplied goal) site (.evident latest #[] (.empty #[]))
  same call.value (← applyRule `False.elim #[.zero] #[goal, ← localTerm h.id])

/-- Definition Section 4 credits the occurrences in the elaborated brackets
(`CloserInstance.factsExact` and `resultsExact`). The reading `fromP h` cites the fact `h` and the
result `fromP`, and neither the other fact nor `q`. -/
private def readingBounds (env : Environment) : Work Bool := do
  let p := setup env
  let first ← assumeFact p (← Ctx.empty) h (← atName `RuleBook.P)
  let ctx ← assumeFact p first hn (← atName `RuleBook.Q)
  let read ← readWritten (m := .raw) p.reader ctx (← applyRule `RuleBook.fromP #[] #[← localTerm h.id]) none
  let bounds ← Citations.occurring p.language p.reader ctx read.term
  return bounds.containsLocal (.there .here) && !bounds.containsLocal .here &&
    bounds.containsGlobal (← signature.resolve `RuleBook.fromP) && !bounds.containsGlobal (← signature.resolve `RuleBook.q)

/-- The third reading `q : Q`, which the answer `fromP h` does not use, is refused, whether the
source wrote `q` or elaboration inserted it. -/
private def unusedReading (env : Environment) : Work Unit := do
  let p := setup env
  let ctx ← assumeFact p (← Ctx.empty) h (← atName `RuleBook.P)
  let brackets := #[← localTerm h.id, ← atName `RuleBook.fromP, ← atName `RuleBook.q]
  discard <| checkJCloser p ctx (.supplied (← atName `RuleBook.Q)) site (.written `exact brackets)

/-- The let alias `d` of the fact `h` reads as `d`, a definition. `K` holds only undefined facts
(`CloserInstance.factsExact` with `Language.isFact`), so the bracket `[d]` requires nothing. -/
private def letAlias (env : Environment) : Work Unit := do
  let base := setup env
  let p := {base with data := {base.data with returned := fun _ => atName `True.intro}}
  let first ← assumeFact p (← Ctx.empty) h (← atName `RuleBook.P)
  let d := binder "d"
  let ctx ← first.define (p.reader.formation first) d.id `d false (← atName `RuleBook.P) (← localTerm h.id) .proposition
  let call ← checkJCloser p ctx (.supplied (← atName `True)) site (.written `exact #[← localTerm d.id])
  same call.value (← atName `True.intro)

/-- The fact `h` fills the implicit argument of `given`, a place elaboration infers, so the bracket
cites nothing. A proof of `True` need not use `h`, and the restriction, which keeps only the cited
facts, drops it. -/
private def implicitFact (env : Environment) (usesFact : Bool) : Work Unit := do
  let base := setup env
  let p := {base with data := {base.data with returned := fun _ => do
    if !usesFact then return ← atName `True.intro
    let ignore ← Tm.build (.bind .lam (binder "ignored").id {} (← atName `RuleBook.P) (← atName `True.intro))
    applyRule `Arta.Rule.note #[] #[← atName `RuleBook.P, ← atName `True, ← localTerm h.id, ignore]}}
  let ctx ← assumeFact p (← Ctx.empty) h (← atName `RuleBook.P)
  let bracket ← applyRule `RuleBook.given #[] #[← localTerm h.id]
  discard <| checkJCloser p ctx (.supplied (← atName `True)) site (.written `exact #[bracket])

/-- At an instance argument, the result `scales` fills `scaled`'s instance parameter, so the
bracket `scaled` cites `scaled` and not `scales`. -/
private def instanceBounds (env : Environment) : Work Bool := do
  let p := setup env
  let ctx ← Ctx.empty
  let bracket ← applyRule `RuleBook.scaled #[] #[← atName `RuleBook.scales]
  let read ← readWritten (m := .raw) p.reader ctx bracket none
  let bounds ← Citations.occurring p.language p.reader ctx read.term
  return bounds.containsGlobal (← signature.resolve `RuleBook.scaled) &&
    !bounds.containsGlobal (← signature.resolve `RuleBook.scales)

/-- The same reading credits the returned proof. The brackets cite scales and scaled, and the proof
scaled uses scales only as its instance argument. -/
private def instanceUse (env : Environment) : Work Unit := do
  let base := setup env
  let p := {base with data := {base.data with returned := fun _ => do
    applyRule `RuleBook.scaled #[] #[← atName `RuleBook.scales]}}
  let brackets := #[← atName `RuleBook.scales, ← atName `RuleBook.scaled]
  discard <| checkJCloser p (← Ctx.empty) (.supplied (← atName `RuleBook.Q)) site (.written `exact brackets)

/-- Implicit binders behind a transparent definition: `Unfolds` is `∀ {_ : P}, Q → True`. With δ
the bracket `unfolds h q` puts `h` at an implicit argument and `q` at an explicit one, so it cites
`q` and not `h`. Without δ the head's type shows no binders, and both arguments are read where the
application stands. -/
private def unfoldedBounds (env : Environment) (v : Variant) : Work Bool := do
  let p := setup env v
  let ctx ← assumeFact p (← Ctx.empty) h (← atName `RuleBook.P)
  let bracket ← applyRule `RuleBook.unfolds #[] #[← localTerm h.id, ← atName `RuleBook.q]
  let read ← readWritten (m := .raw) p.reader ctx bracket none
  let bounds ← Citations.occurring p.language p.reader ctx read.term
  return bounds.containsGlobal (← signature.resolve `RuleBook.q) &&
    bounds.containsLocal .here == (v != .transparent)

/-- ∀ {_ : P}, Q, with the binder's visibility as given. -/
private def hidden {s} (visibility : Visibility := .implicit) : Work (Term s) := do
  Tm.build (.bind .pi (binder "e").id {visibility} (← atName `RuleBook.P) (← atName `RuleBook.Q))

/-- A binder that only instantiation exposes is not part of a calling convention. In
`@id (∀ {_ : P}, Q) k h`, `id`'s convention ends at `k`, so `h` is read where the application
stands. -/
private def instantiatedBounds (env : Environment) : Work Bool := do
  let p := setup env
  let k := binder "k"
  let ctx ← assumeFact p (← assumeFact p (← Ctx.empty) h (← atName `RuleBook.P)) k (← hidden)
  let bracket ← applyRule `id #[.zero] #[← hidden, ← localTerm k.id, ← localTerm h.id]
  let read ← readWritten (m := .raw) p.reader ctx bracket none
  let bounds ← Citations.occurring p.language p.reader ctx read.term
  return bounds.containsLocal .here && bounds.containsLocal (.there .here)

/-- Kernel-equal brackets receive one credit. `(fun (k : ∀ {_ : P}, Q) => k h) given` and the same
bracket with an explicit binder in `k`'s type differ only in that hint, and both cite `h`. -/
private def hintBounds (env : Environment) (visibility : Visibility) : Work Bool := do
  let p := setup env
  let k := binder "k"
  let ctx ← assumeFact p (← Ctx.empty) h (← atName `RuleBook.P)
  let body ← Tm.build (.app (← localTerm (s := [k.id, h.id]) k.id) (← localTerm h.id))
  let lam ← Tm.build (.bind .lam k.id {name := `k} (← hidden visibility) body)
  let read ← readWritten (m := .raw) p.reader ctx (← Tm.build (.app lam (← atName `RuleBook.given))) none
  let bounds ← Citations.occurring p.language p.reader ctx read.term
  return bounds.containsLocal .here

/-- Known defect on a shared DAG witness, pinned at its current output. The returned proof is 16
levels of `pairTrue x x` over the fact `h : True`, built here cell by cell as the decoder
materializes its 35 cells, so its tree weight is `4 * 2^16 - 3 = 262,141`. The walk is a `Tm.fold`,
which visits every path without sharing, so it exhausts a quarter slot (262,144) on a term of 35
cells. -/
private def sharedWitness (env : Environment) : String :=
  let p := setup env
  let built : Work (Work (Occurrences signature [h.id])) := do
    let ctx ← assumeFact p (← Ctx.empty) h (← atName `True)
    let pair ← atName `RuleBook.pairTrue
    let mut leaf : Term [h.id] ← localTerm h.id
    for _ in [:16] do
      leaf ← Tm.build (.app (← Tm.build (.app pair leaf)) leaf)
    return p.language.occurrencesIn p.reader ctx leaf
  match Work.run 500000 built with
  | .ok (walk, _) =>
    match Work.run 262144 walk with
    | .ok (uses, _) => s!"answered with {uses.locals.size} local uses"
    | .refused r => s!"refused: {r.message}"
    | .unavailable why => s!"no verdict: {repr why}"
  | .refused r => s!"setup refused: {r.message}"
  | .unavailable why => s!"setup gave no verdict: {repr why}"

private def dataDef := binder "d"
private def goalFact := binder "h2"

/-- Scope for the evident-goal controls: `d : ℕ := 0`, then `h2 : P`, then the latest fact `h : False`. -/
private abbrev EvidentScope := [h.id, goalFact.id, dataDef.id]

/-- The evident fallback's witness is the latest fact h itself, which mentions nothing a reason
cites. -/
private def evidentProfile (env : Environment) : Profile signature 0 :=
  let base := setup env
  {base with language := language [], data := {base.data with returned := fun frame => do
    unless ← frame.claim.same .kernel (← atName (s := []) `False) do refuse "unexpected closer goal"
    localTerm h.id}}

private def evidentContext (p : Profile signature 0) : Work (Context EvidentScope) := do
  let empty ← Ctx.empty
  let withData ← empty.define (p.reader.formation empty) dataDef.id `d false (← atName `Nat) (← zero) (.data one)
  let withFact ← assumeFact p withData goalFact (← atName `RuleBook.P)
  assumeFact p withFact h (← atName `False)

private inductive Cited where | definition | fact | result

/-- A goal that mentions the cited item (d = d, h2 = h2 or p = p), or 0 = 0, which does not. -/
private def evidentGoal (cited : Cited) (mentions : Bool) : Work (Term EvidentScope) := do
  if !mentions then return ← eqNat (← zero)
  match cited with
  | .definition => eqNat (← localTerm dataDef.id)
  | .fact =>
    let fact ← localTerm goalFact.id
    applyRule `Eq #[.zero] #[← atName `RuleBook.P, fact, fact]
  | .result =>
    let result ← atName `RuleBook.p
    applyRule `Eq #[.zero] #[← atName `RuleBook.P, result, result]

private def citing : Cited → Work (Reason signature EvidentScope)
  | .definition => do return {citations := #[.definition (← localPosition _ dataDef.id)]}
  | .fact => do return {facts := #[← localPosition _ goalFact.id]}
  | .result => do return {citations := #[.result (← signature.resolve `RuleBook.p)]}

/-- The evident closer returns `@False.elim G h`, and `G` fills `False.elim`'s goal argument, whose
parameter forms a type, so nothing in `G` is a use. A reason that cites an item only `G` mentions
is unmet, at `O-Just` over the closer and at an `O-Block` around it. Without a reason, the step's
value is exactly `@False.elim G h`. -/
private def evidentReason (env : Environment) (block : Bool) (cited : Cited) (mentions : Bool)
    (cites := true) : Work Unit := do
  let p := evidentProfile env
  let ctx ← evidentContext p
  let latest ← Supplied.fact ctx site .here
  let goal ← evidentGoal cited mentions
  let reason ← if cites then citing cited else pure {}
  let closer : CheckChild p ctx .justification := fun g => do
    return ⟨.jCloser, ← checkJCloser p ctx g site (.evident latest #[] (.empty #[]))⟩
  let value ← if block then
      (·.value) <$> checkOBlock p ctx (.supplied goal) reason fun g => do
        return ⟨.showStep, ← checkShow p ctx g g.claim fun claim => do
          return ⟨.oJust, ← checkOJust p ctx claim {} closer⟩⟩
    else (·.value) <$> checkOJust p ctx (.supplied goal) reason closer
  same value (← applyRule `False.elim #[.zero] #[goal, ← localTerm h.id])

private def casesNat (env : Environment) (v : Variant) (withSide : Bool) (ih := binder "ih") : Work Unit := do
  let p := setup env v
  let empty ← Ctx.empty
  let base ← empty.assume (p.reader.formation empty) n.id {name := `n} (← atName `Nat) (.data one)
  let ctx ← assumeFact p base hn (← eqNat (← localTerm n.id))
  let goal ← eqNat (← localTerm n.id)
  let k := binder "k"
  let g ← signature.resolve `RuleBook.casesNat
  if hu : g.header.arity = 0 then
    let input : CasesInput p _ := ⟨site, g, ⟨#[], hu.symm⟩, #[← atName `RuleBook.P], #[⟨n.id, .there .here⟩], #[],
      #[⟨`succ, if v == .badMinor then #[k] else #[k, ih]⟩, ⟨`zero, #[]⟩]⟩
    let side := if withSide then some (fun s => do obligation env v ctx s (← atName `RuleBook.p)) else none
    let checked ← checkCases p ctx (.supplied goal) input side #[fun {_} inner target => do
        let arg ← applyRule `Nat.succ #[] #[← localTerm k.id]
        same target.claim (← eqNat arg)
        showTerm env v inner target (← reflNat arg),
      fun {_} inner target => do
        let z ← atName `Nat.zero
        same target.claim (← eqNat z)
        showTerm env v inner target (← reflNat z)]
    let (head, args) ← p.data.spine checked.value
    same head (← atName `RuleBook.casesNat)
    let #[_, _, _, actualTarget, actualSide, _, actualGeneralized] := args | refuse "missing generalized argument"
    same actualTarget (← localTerm (s := [hn.id, n.id]) n.id)
    same actualSide (← atName `RuleBook.p)
    same actualGeneralized (← localTerm (s := [hn.id, n.id]) hn.id)
  else refuse "unexpected fixture arity"

private def propHole (env : Environment) : Work Unit := do
  let ctx ← Ctx.empty
  discard <| checkAHole (setup env) ctx (.supplied (← atName `RuleBook.P)) site

private def dataProof (env : Environment) (isComponent : Bool) : Work Unit := do
  let p := setup env
  let ctx ← Ctx.empty
  let nat ← atName `Nat
  if isComponent then
    discard <| checkAJust p ctx (.supplied nat) fun g => do
      return ⟨.jTerm, ← checkJTerm p ctx g (← zero)⟩
  else
    discard <| checkACloser p ctx (.supplied nat) (fun _ => refuse "unexpected closer in a data slot")

-- Assembly takes one proof for each planned arm, and a side term exactly when the plan has a
-- side condition. A caller cannot leave either out, so assembly has nothing to ask again.
#check_failure fun {s : Scope} {p : Profile signature 0} {ctx : Context s} (plan : CasesPlan p ctx) =>
  plan.assemble #[] none

run_meta do
  checked "weaken the constructor telescope once" (weakenedConstructor (← Environment.load))

run_meta do
  let env ← Environment.load
  checked "argument Have" (letHave env .argument true)
  checked "unused Remark" (letHave env .remark false)
  refused "unused argument Have" "the continuation omits the claim" (letHave env .argument false)
  checked "Suffices and O-Block" (reduction env)
  refused "outer reason of a block" "Hence requires a fact in the proof" (reduction env {hence := true})
  checked "Suppose" (supposeP env false)
  refused "Suppose domain" "the stated operands do not convert" (supposeP env true)
  checked "Take" (takeZero env false)
  refused "bare existential predicate" "expected an existential predicate" (takeZero env true)
  refused "G6-3 FA-33 bare Take at opaque IsZero" "expected an existential predicate" (takeAt env .valid .isZero)
  refused "G6-3 FA-33 bare Take at transparent IsZero" "expected an existential predicate"
    (takeAt env .transparent .isZero)
  checked "G6-3 bare Take at the transparent existential" (takeAt env .transparent .hidden)
  refused "G6-3 the same existential, opaque" "Take requires an existential" (takeAt env .valid .hidden)
  checked "G6-3 FA-33 explicit lambda twin" (takeAt env .transparent .explicit)
  Lean.logInfo "PASS G6-3 FA-33 Take refused IsZero at the lambda premise, opaque and transparent; the unfolded existential and the explicit lambda passed"
  checked "Choose" (chooseNat env true)
  refused "unused Choose" "the continuation omits the witness and its fact" (chooseNat env false)
  checked "LetDef" (define env .valid)
  refused "unmarked LetDef" "definition equation has the wrong owner" (define env .badOwner)
  checked "hidden Let after a definition" (letAfterDefinition env none)
  refused "FR5-3 Let after a definition of x" "binder already in scope: x" (letAfterDefinition env x.name)
  checked "J-App, A-Hole and A-Closer" (app env .valid)
  checked "canonical J-App domain and used bracket" (annotatedCloser env false)
  checked "convertible J-App annotation preserves both closer bounds" (annotatedCloser env true)
  checked "saved written argument" (app env .termSlot)
  refused "changed written argument" "written argument changed after preparation" (app env .changedTerm)
  refused "other application slot" "closer belongs to a different application slot" (app env .otherSlot)
  refused "visibility" "application argument has the wrong visibility" (app env .wrongVisibility)
  refused "changed data filler" "data filler changed after preparation" (app env .wrongFiller)
  refused "hole at Prop" "a data hole cannot fill a proposition" (propHole env)
  refused "proof-valued application slot at data" "wrong kernel fixture type" (dataProof env false)
  refused "proof-valued tuple slot at data" "wrong kernel fixture type" (dataProof env true)
  checked "J-Tuple" (tuple env)
  refused "tuple field count" "wrong number of tuple components" (tuple env false)
  checked "Split" (splits env (binder "second"))
  refused "repeated label" "duplicate binder identity" (splits env h)
  refused "distinct Split labels both named h" "binder already in scope: h" (splits env (binder "h" 1))
  checked "J-Tuple at the reader's own telescope" (factsTuple env .written)
  checked "Split at the reader's own telescope" (factsSplit env .written)
  for (telescope, what, why) in [(Telescope.repeatedParameters, "one identity for two parameters", "duplicate binder identity"),
      (.repeatedFields, "one identity for two fields", "duplicate binder identity"),
      (.repeatedAcross, "one identity for a parameter and a field", "duplicate binder identity"),
      (.letInParameters, "a let among the parameters", "missing structure parameter"),
      (.letInFields, "a let among the fields", "missing structure field")] do
    refused s!"J-Tuple: {what}" why (factsTuple env telescope)
    refused s!"Split: {what}" why (factsSplit env telescope)
  refused "constructor at a different owner universe" "constructor does not return its owner at its parameters"
    (boxRegistration env `RuleBook.Box.shifted)
  refused "constructor swaps equal actual parameters" "constructor does not return its owner at its parameters"
    (boxRegistration env `RuleBook.Box.swapped)
  refused "constructor fixes a parameter to the supplied value" "constructor does not return its owner at its parameters"
    (boxRegistration env `RuleBook.Box.fixed)
  refused "constructor with a different result" "constructor does not return its owner at its parameters"
    (boxRegistration env `RuleBook.Box.other)
  refused "field count disagrees with the registered type" "wrong constructor field count"
    (boxRegistration env `RuleBook.Box.extra)
  checked "nullary constructor in the base" (nullary env true)
  refused "nullary constructor outside the base" "constructor outside the base signature" (nullary env false)
  refused "Split at a data tuple" "Split requires a proposition" (splitAtData env false)
  refused "Split with a data part" "Split requires propositional parts" (splitAtData env true)
  Lean.logInfo "PASS the registered constructor is checked once for J-Tuple and Split: a repeated identity or a let in either section of its telescope is refused, a nullary constructor needs the base, and Split requires propositions"
  checked "J-Closer and A-Just" (closure env .valid)
  refused "closer global upper bound" "closer used out-of-scope constant RuleBook.q" (closure env .badResult)
  refused "closer local lower bound" "a bracketed fact is absent from the proof" (closure env .missingUse)
  refused "closer global lower bound" "bracketed result RuleBook.p is absent from the proof" (closure env .missingResult)
  refused "bracketed result outside the signature" "bracketed result RuleBook.p is outside the signature"
    (offSignatureCitation env)
  refused "reachable constant outside the signature" "closer used out-of-scope constant RuleBook.p"
    (omittedFromSignature env)
  checked "authored definition with the fact its value needs" (defineWithFact env)
  checked "evident checks False in the restricted context" (fallback env .valid)
  refused "unused latest contradiction fact" "the latest fact is absent from the contradiction witness" (fallback env .ignoresLatest)
  unless ← checked "bracket bounds" (readingBounds env) do
    Lean.throwError "a bracket's citations differ from the occurrences in its reading"
  refused "unused third reading" "bracketed result RuleBook.q is absent from the proof"
    (unusedReading env)
  checked "let alias" (letAlias env)
  checked "implicit fact not cited" (implicitFact env false)
  refused "the restriction drops an uncited implicit fact" "binder is absent from the selected context"
    (implicitFact env true)
  unless ← checked "instance argument" (instanceBounds env) do
    Lean.throwError "a result at an instance argument was cited"
  refused "a cited result used only as an instance" "bracketed result RuleBook.scales is absent from the proof"
    (instanceUse env)
  unless ← checked "implicit binder behind δ" (unfoldedBounds env .transparent) do
    Lean.throwError "the unfolded telescope's implicit fact was cited, or its explicit result was not"
  unless ← checked "the same bracket without δ" (unfoldedBounds env .valid) do
    Lean.throwError "without δ, an argument past the visible telescope was not cited"
  unless ← checked "a binder exposed by instantiation" (instantiatedBounds env) do
    Lean.throwError "an argument past id's calling convention was not cited"
  unless ← checked "local binder hints" (do return (← hintBounds env .implicit) && (← hintBounds env .explicit)) do
    Lean.throwError "two brackets that differ only in a local binder's hint received different credit"
  for block in [false, true] do
    let rule := if block then "O-Block" else "O-Just"
    for (cited, item, why) in [(Cited.definition, "definition", "the cited definition and its marked equations are absent"),
        (.fact, "fact", "the cited fact does not occur in the proof"),
        (.result, "result", "the cited result RuleBook.p does not occur in the proof as a result")] do
      checked s!"{rule} value at a goal mentioning the {item}" (evidentReason env block cited true (cites := false))
      refused s!"{rule} {item} only in the evident goal" why (evidentReason env block cited true)
      refused s!"{rule} {item} absent" why (evidentReason env block cited false)
  let shared := sharedWitness env
  unless shared == s!"no verdict: {repr Limit.exhausted}" do
    Lean.throwError m!"shared-witness pin moved: the walk on the 35-cell witness {shared}. Flip this pin once Tm traversals preserve sharing."
  Lean.logInfo "PINNED shared witness: the walk exhausts a quarter slot on the 35-cell shared witness (tree weight 262,141)"
  Lean.logInfo "PASS bracket credit reads uses: fromP h cites h and fromP, an unused reading is refused, a let alias cites no fact, a fact at an implicit or instance argument of a constant is not a use, with or without δ, local binder hints and instantiation move no credit, and nothing in an evident closer's goal argument meets a reason"
  checked "Cases" (casesNat env .valid true)
  refused "missing side proof" "wrong presence of the side obligation" (casesNat env .valid false)
  refused "duplicate motive" "multiple motives" (casesNat env .duplicateMotive true)
  refused "wrong binder count" "minor does not conclude with the motive" (casesNat env .badMinor true)
  refused "distinct Cases binders both named k" "binder already in scope: k"
    (casesNat env .valid true (binder "k" 1))
  Lean.logInfo "PASS all 15 new rule rows, their kernel-typed assemblies and their refusal controls"
