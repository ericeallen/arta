import Lean.Elab.Command
import ArtaReader.Input
import ArtaReader.Template

set_option autoImplicit false

/-! Controls for `Context.apply`'s argument check and for the dictionary sources.

The signatures are this file's own declarations and the core ones they mention, with the kinds an
export records, so `Signature.neverUnfolds` is real: `C` and `D` are classes, `g` and the instances
are axioms, and `E` is a definition of `C`. The context holds a local type `α`, `b : Bool`,
`τ : Sort (max (u+1) (v+1))`, `σ : Sort u`, and local instances of `C Nat`, `D Nat`, `E Nat`,
and `Inhabited Nat`. The wire refers to each local by its position, oldest first.
Tests are outside the construction census, so they make their own fixed paths. Every control runs,
and the command fails naming each one that did not hold. -/
open Lean ArtaReader

namespace ApplicationTests

universe u v

class C (α : Type) : Type
class D (α : Type) : Type
def E : Type → Type := C
axiom g : {α : Type} → [C α] → α → α
axiom cInst : C Nat
axiom dInst : D Nat
axiom eInst : E Nat
axiom sortFn : Sort v → Nat
def Set' (α : Type u) : Type u := α → Prop

structure Tags (_ : C Nat) (_ : D Nat) (_ : Inhabited Nat) where
def tagged [c : C Nat] [d : D Nat] [h : Inhabited Nat] : Tags c d h := ⟨⟩

private def kindOf : ConstantInfo → SignatureKind
  | .axiomInfo _ | .opaqueInfo _ => .opaqueConstant
  | .defnInfo d => .definition (d.safety == .safe)
  | .inductInfo i => .inductiveType !i.isUnsafe
  | _ => .other

/-- The declarations named here and every constant their types and values mention. -/
private def signatures (env : Environment) : Except String Signatures := do
  let mut todo := [``C, ``D, ``E, ``g, ``cInst, ``dInst, ``eInst, ``sortFn, ``Set', ``Nat, ``Bool,
    ``List, ``Option, ``Prod, ``Eq, ``tagged]
  let mut seen : NameSet := {}
  let mut records := #[]
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some d := env.find? n | throw s!"missing {n}"
    let value := match d with | .defnInfo x => some x.value | _ => none
    records := records.push ({name := n, levels := d.levelParams, type := d.type, kind := kindOf d, value} :
      SignatureSource)
    todo := d.type.getUsedConstants.toList ++ (value.map (·.getUsedConstants.toList)).getD [] ++ todo
  (Search.evaluate (extendSignatures (m := Search) {} records fun e => pure e.getUsedConstants.toList)).mapError toString

private def nat : Expr := .const ``Nat []
private def max1 : Level := .max (.succ (.param `u)) (.succ (.param `v))

/-- The locals, oldest first. -/
private def locals : List CapturedLocal := [
  ⟨`α, .sort (.succ .zero), none, .default, true, none⟩,
  ⟨`b, .const ``Bool [], none, .default, true, none⟩,
  ⟨`c, mkApp (.const ``C []) nat, none, .instImplicit, true, some ``C⟩,
  ⟨`d, mkApp (.const ``D []) nat, none, .instImplicit, true, some ``D⟩,
  ⟨`e, mkApp (.const ``E []) nat, none, .instImplicit, true, some ``E⟩,
  ⟨`τ, .sort max1, none, .default, true, none⟩,
  ⟨`σ, .sort (.param `u), none, .default, true, none⟩,
  ⟨`h, mkApp (.const ``Inhabited [.succ .zero]) nat, none, .instImplicit, true, some ``Inhabited⟩]

/-- The local at position `i` of `locals`, as the wire refers to it. -/
private def localAt (i : Nat) : Expr := .fvar ⟨.num .anonymous i⟩
private def α' := localAt 0
private def b' := localAt 1
private def c' := localAt 2
private def τ' := localAt 5
private def σ' := localAt 6

/-- An argument, as an expression over the locals or a dictionary made from one. -/
private inductive Arg where
  | term (e : Expr)
  | localInstance (cls : Name) (input : Expr)
  | path (p : FixedPath) (e : Expr)

/-- `k` in the test context, with its refusal if it refuses. -/
private def inContext (sigs : Signatures) (k : (Γ : Binders) → Context Γ → Search Unit) : Except String Unit :=
  match Search.evaluate (do let ⟨Γ, c, _⟩ ← Context.fromSnapshot sigs {} `fresh locals; k Γ c) 100000 with
  | .ok _ => .ok ()
  | .error (.grammar why) => .error why
  | .error .exhausted => .error "exhausted"

/-- `f` applied to `args` by `Context.apply` in the test context. -/
private def applyIn (sigs : Signatures) (f : Expr) (args : List Arg) : Except String Unit :=
  inContext sigs fun Γ c => do
    let args ← args.toArray.mapM fun
      | .term e => return Argument.term (← Term.fromWire Γ e)
      | .localInstance cls input => do
        let some d ← c.localInstance cls #[← Term.fromWire Γ input] | throw s!"no local {cls}"
        return .dictionary d
      | .path p e => return .dictionary (← FixedPath.dictionary p (← Term.fromWire Γ e))
    discard <| c.apply (← Term.fromWire Γ f) args

/-- `FixedPath.dictionary p e` in the test context. -/
private def mint (sigs : Signatures) (p : FixedPath) (e : Expr) : Except String Unit :=
  inContext sigs fun Γ _ => do discard <| FixedPath.dictionary p (← Term.fromWire Γ e)

/-- The expected result binds all three instance slots as terms. The resolver supplies their
local dictionaries in reverse telescope order, so each pass can source exactly one slot. -/
private def templateProgress (sigs : Signatures) : Except String Unit :=
  inContext sigs fun Γ c => do
    let some sig := sigs[``tagged]? | throw "missing tagged signature"
    let t : Template 0 ← Template.ofHead sigs ``tagged sig.type [.instanceArg, .instanceArg, .instanceArg]
    let want ← Term.fromWire Γ (mkApp3 (.const ``Tags []) c' (localAt 3) (localAt 7))
    let resolve : Context Γ → Template.TemplateInstance Γ (StateT (List Name) Search) := fun ctx cls _ args => do
      let next :: rest ← get | return none
      unless cls == next do return none
      let some inputs := args.mapM id | return none
      let some d ← ctx.localInstance cls inputs.toArray | throw s!"no local {cls}"
      set rest
      return some d
    discard <| (Template.apply (pure c) t (some want) Fin.elim0 Fin.elim0 (some resolve)).run' [``Inhabited, ``D, ``C]

/-- Why a control that expects acceptance failed, or `none` if it held. -/
private def accepted : Except String Unit → Option String
  | .ok _ => none
  | .error why => some s!"refused: {why}"

/-- Why a control that expects a refusal starting with `prefix_` failed, or `none` if it held. -/
private def refused (prefix_ : String) : Except String Unit → Option String
  | .error why => if why.startsWith prefix_ then none else some s!"refused otherwise: {why}"
  | .ok _ => some "accepted"

/-- A type in `Type` over the test's constants and the local type `α`, at most `depth` deep. -/
private def typeArg : Nat → StdGen → Expr × StdGen
  | 0, gen =>
    let (k, gen) := randNat gen 0 3
    (#[nat, .const ``Bool [], α', .sort .zero][k]!, gen)
  | depth + 1, gen =>
    let (k, gen) := randNat gen 0 10
    let (a, gen) := typeArg depth gen
    let (b, gen) := typeArg depth gen
    let result := match k with
      | 0 => nat
      | 1 => α'
      | 2 => mkApp (.const ``List [.zero]) a
      | 3 => mkApp (.const ``Option [.zero]) a
      | 4 => mkApp2 (.const ``Prod [.zero, .zero]) a b
      | 5 => mkApp (.const ``C []) a
      | 6 => mkApp (.const ``D []) a
      | 7 => mkApp (.const ``E []) a
      | 8 => .forallE `x a b .default
      | 9 => .sort .zero
      | _ => .const ``Bool []
    (result, gen)

/-- A pair of types: two independent ones, or `C t` and `E t` under one wrapper, which Lean's kernel
identifies by unfolding `E`. -/
private def pair (gen : StdGen) : (Expr × Expr) × StdGen :=
  let (k, gen) := randNat gen 0 3
  if k == 3 then
    let (a, gen) := typeArg 2 gen
    let (b, gen) := typeArg 2 gen
    ((a, b), gen)
  else
    let (t, gen) := typeArg 2 gen
    let wrap (x : Expr) : Expr := #[x, mkApp (.const ``List [.zero]) x, .forallE `y nat x .default][k]!
    ((wrap (mkApp (.const ``C []) t), wrap (mkApp (.const ``E []) t)), gen)

/-- P-1 over `n` seeded pairs: if `apart a b`, Lean's kernel does not identify `a` and `b`. The counts
of apart pairs and of pairs the kernel identifies though they differ. -/
private def property (sigs : Signatures) (env : Environment) (n : Nat) : Except String (Nat × Nat) := do
  let .fvar alpha := α' | throw "α is not a local"
  let lctx := ({} : LocalContext).mkLocalDecl alpha `α (.sort (.succ .zero))
  let mut gen := mkStdGen 443
  let mut apart := 0
  let mut identified := 0
  for _ in [:n] do
    let ((a, b), next) := pair gen
    gen := next
    let isApart ← match Search.evaluate (do
        let ⟨Γ, c, _⟩ ← Context.fromSnapshot sigs {} `fresh locals
        return c.apart (← Term.fromWire Γ a) (← Term.fromWire Γ b)) 100000 with
      | .ok r => pure r
      | .error _ => throw s!"cannot decode {a} or {b}"
    let defeq ← (Kernel.isDefEq env lctx a b).mapError fun _ => s!"no kernel verdict on {a} and {b}"
    if isApart && defeq then throw s!"apart, yet the kernel identifies {a} and {b}"
    if isApart then apart := apart + 1
    if defeq && a != b then identified := identified + 1
  return (apart, identified)

/-- Build (fun x : Sort a => fun f : Sort b → Prop => f x) directly. Source elaboration
would simplify imax v (u+1) before either comparison could see it. -/
private def kernelApplication (env : Environment) (a b : Level) : Except String Bool := do
  let fty := Expr.forallE `a (.sort b) (.sort .zero) .default
  let value := Expr.lam `x (.sort a) (.lam `f fty (.app (.bvar 0) (.bvar 1)) .default) .default
  let type := Expr.forallE `x (.sort a) (.forallE `f fty (.sort .zero) .default) .default
  let decl := Declaration.defnDecl {
    name := `ApplicationTests.rawApplication, levelParams := [`u, `v],
    type, value, hints := .abbrev, safety := .safe }
  match env.addDeclCore 0 10000 decl none with
  | .ok _ => return true
  | .error (.appTypeMismatch ..) => return false
  | .error _ => throw "unexpected kernel error"

private def readerApplication (a b : Level) : Except Search.Failure Unit :=
  Search.evaluate do
    let c := (Context.empty {}).underBinder {name := `x} (.sort a) .default
    let c := c.underBinder {name := `f} (.forallE {name := `a} (.sort b) (.sort .zero) .default) .default
    discard <| c.apply (.var 0) #[Argument.term (.var 1)]

run_cmd do
  let u := Level.param `u
  let v := Level.param `v
  let i := Level.imax v (.succ u)
  for (a, b, expected) in [(i, Level.max v (.succ u), false), (u, .max u u, true),
      (.imax v u, .max v u, false), (i, i, true)] do
    let .ok verdict := kernelApplication (← getEnv) a b | throwError "kernel failed on {a} at {b}"
    unless verdict == expected do throwError "unexpected kernel verdict on {a} at {b}"
    let result := readerApplication a b
    logInfo m!"{a} at {b}: kernel {verdict}, reader {repr result}"
    match result with
    | .ok _ => unless verdict do logError "reader accepted an invalid application"
    | .error (.grammar why) =>
      unless !verdict && why.startsWith "argument 1 of " do logError "unexpected refusal: {why}"
    | .error .exhausted => logError "raw application exhausted"

private def zero : Expr := .lit (.natVal 0)
private def gApp : Expr := .const ``g []

run_cmd do
  let sigs ← match signatures (← getEnv) with
    | .ok s => pure s
    | .error why => throwError why
  let run := applyIn sigs
  let controls : List (String × Option String) := [
    ("template dictionary progress", accepted (templateProgress sigs)),
    -- C-3: classes apart are refused; a definition's head unfolds, so it is not apart.
    ("C-3 g Nat c 0", accepted (run gApp [.term nat, .localInstance ``C nat, .term zero])),
    ("C-3 g Nat d 0", refused "instance argument 2 of ApplicationTests.g has class"
      (run gApp [.term nat, .localInstance ``D nat, .term zero])),
    ("C-3 g Nat ⟨eInst, C⟩ 0", accepted (run gApp [.term nat, .path ⟨``eInst, ``C⟩ (.const ``eInst []), .term zero])),
    ("C-3 g Nat e 0", refused "instance argument 2 of ApplicationTests.g is a ApplicationTests.E dictionary"
      (run gApp [.term nat, .localInstance ``E nat, .term zero])),
    ("C-3 g Nat c b", refused "argument 3 of ApplicationTests.g has type"
      (run gApp [.term nat, .localInstance ``C nat, .term b'])),
    -- C-5: compare levels as the kernel does.
    ("C-5 Eq", accepted (run (.const ``Eq [.succ (.max (.param `u) (.param `v))]) [.term τ'])),
    ("C-5 Set'", accepted (run (.const ``Set' [.max (.param `u) (.param `v)]) [.term τ'])),
    ("C-5 Sort u at Sort v", refused "argument 1 of ApplicationTests.sortFn has type"
      (run (.const ``sortFn [.param `v]) [.term σ'])),
    -- C-6: a plain term at an instance position.
    ("C-6", refused "instance argument 2 of ApplicationTests.g is not a dictionary"
      (run gApp [.term nat, .term c', .term zero])),
    -- C-7: a path stated `E` at a domain of class `C`; `E Nat` and `C Nat` are not apart.
    ("C-7", refused "instance argument 2 of ApplicationTests.g is a ApplicationTests.E dictionary"
      (run gApp [.term nat, .path ⟨``eInst, ``E⟩ (.const ``eInst []), .term zero])),
    -- C-8: a path given another constant's term.
    ("C-8", refused "fixed path ApplicationTests.cInst given a term headed ApplicationTests.dInst"
      (run gApp [.term nat, .path ⟨``cInst, ``C⟩ (.const ``dInst []), .term zero])),
    -- R4-F5: a family of dictionaries is made from the path's constant under its λs.
    ("R4-F5 family", accepted (mint sigs ⟨``cInst, ``C⟩ (.lam `x nat (.const ``cInst []) .default))),
    ("R4-F5 family of another constant", refused "fixed path ApplicationTests.cInst given a term headed ApplicationTests.dInst"
      (mint sigs ⟨``cInst, ``C⟩ (.lam `x nat (.const ``dInst []) .default))),
    -- C-9: a parameter read at a binder that is not instance-implicit.
    ("C-9", refused "parameter 0 of ApplicationTests.C is not an instance binder"
      (inContext sigs fun Γ c => do
        discard <| FixedPath.parameter c ⟨``cInst, ``C⟩ (← Term.fromWire Γ (mkApp (.const ``C []) nat)) 0))]
  -- P-1: `apart` is sound against Lean's kernel on seeded random pairs of types.
  let (p1, summary) := match property sigs (← getEnv) 500 with
    | .ok (apart, identified) =>
      let drawn := s!"{apart} apart and {identified} identified by unfolding"
      (if apart > 0 && identified > 0 then none else some s!"P-1 drew {drawn}", drawn)
    | .error why => (some s!"P-1: {why}", "")
  let failed := controls.filterMap (fun (label, failure) => failure.map (s!"{label}, {·}")) ++ p1.toList
  unless failed.isEmpty do throwError "controls that did not hold: {"; ".intercalate failed}"
  logInfo m!"{controls.length} controls hold; P-1 holds on 500 pairs, {summary}."

end ApplicationTests
