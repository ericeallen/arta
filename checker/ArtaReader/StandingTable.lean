import Lean

/-!
# Standing assumptions: the tables

What `Throughout` (`ArtaReader/Standing.lean`) records and reads, kept in a module of its own because
Lean cannot run a parser in the module that declares the extensions the parser reads, and the
reader of a fixed name is a parser:

- **Fixed names** (`fixedExtension`). A definition made under standing variables takes them as
  arguments; inside the file the text writes it without them, `U ℓ` for `Useq ε L ℓ`.
  Each fixed name records the constant and the section variables it applies, by their unique ids, so
  that it applies the same variables wherever it is read, as hygiene makes `local notation` do.
- **Numerals as scalars**. `Scalars V F` says that the scalars acting on `V` by `•` are
  elements of `F`, `F` an output, and a default instance makes a numeral acting by `•` on such a
  `V` an element of `F` rather than a natural number.
- **Instances that a structure determines** (`registerStructureInstance`). An instance whose
  arguments include a field `F` that its result does not mention, as `[VectorSpace F V] :
  Scalars V F` or a Mathlib adaptor `[VectorSpace F V] : AddCommGroup V`, is one Lean refuses
  ("cannot find synthesization order"): nothing in the goal gives `F`. Here it is registered with
  its structure argument synthesized first, so that the structure instance in context gives `F`.
- **Adaptors** (`adaptorExtension`): the Almanac's definitions that read a structure as a
  Mathlib class, registered for the structure. A `Throughout` that makes a variable such a
  structure installs them as local instances (R10: they cannot be global).
-/

namespace Arta.Standing

open Lean Meta

/-! ## Fixed names -/

/-- A section variable a fixed name applies: its unique id (`Command.Scope.varUIds`), the name the
text gives it, and whether the definition takes it explicitly. -/
structure FixedArgument where
  uid : Name
  userName : Name
  explicit : Bool
  deriving Inhabited, BEq, Repr

/-- A fixed name: the name the text writes, the constant it stands for, and the section variables
it applies, in order, which are the constant's leading parameters. -/
structure Fixed where
  name : Name
  constant : Name
  arguments : Array FixedArgument
  deriving Inhabited, BEq, Repr

/-- How the text would write what a fixed name stands for, `Useq ε L`, its constant's name read in
the namespace `current`. -/
def Fixed.meaning (fixed : Fixed) (current : Name) : String :=
  let constant := fixed.constant.replacePrefix current .anonymous
  let shown := fixed.arguments.filter (·.explicit) |>.map (·.userName.eraseMacroScopes.toString)
  " ".intercalate (constant.toString :: shown.toList)

/-- The fixed names in force, local to their section, as `local notation` is. -/
initialize fixedExtension : SimpleScopedEnvExtension Fixed (NameMap Fixed) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun table fixed => table.insert fixed.name fixed
    initial := {}
  }

/-- The fixed names in force in `env`. -/
def fixedIn (env : Environment) : NameMap Fixed :=
  fixedExtension.getState env

/-! ## Standing variables -/

/-- A section variable that a `Throughout` introduced, one of its variables or suppositions: its unique id
(`Command.Scope.varUIds`), its name, how a text states it, `x ∈ ℝ`, if a message can say that, and whether it is
a supposition, a fact that has no value. -/
structure Introduced where
  uid : Name
  name : Name
  words? : Option String
  isFact : Bool
  deriving Inhabited

/-- What the `Throughout`s in force introduced, local to their section, as `variable` is. It is text the reader
sees, so a theorem may take it as a premise; a variable of the Lean setup it may take only if it
is plumbing (`ArtaReader.Plumbing`, `ArtaReader.StatementCheck`). -/
initialize introducedExtension : SimpleScopedEnvExtension Introduced (Array Introduced) ←
  registerSimpleScopedEnvExtension {
    addEntry := Array.push
    initial := {}
  }

/-- What the `Throughout`s in force in `env` introduced. -/
def introducedIn (env : Environment) : Array Introduced :=
  introducedExtension.getState env

/-- Whether the section variable with the unique id `uid` was introduced by a `Throughout`. -/
def isStandingVariable (env : Environment) (uid : Name) : Bool :=
  (introducedIn env).any (·.uid == uid)

/-! ## Numerals as scalars -/

universe u v

/-- `Scalars V F`: the scalars acting on `V` by `•` are elements of `F`, which `V` determines.
A library declares it next to a structure, as an instance the structure determines
(`@[structure_instance]`):

```
@[structure_instance] theorem VectorSpace.scalars [Field F] [VectorSpace F V] :
    Arta.Standing.Scalars V F := ⟨⟩
```
-/
class Scalars (V : Sort v) (F : outParam (Sort u)) : Prop

/-- A numeral acting by `•` on `V` is an element of `V`'s scalars `F` (`Scalars`), not a natural
number: `2 • v` is `(2 : F) • v`. A default instance, so that it decides only what nothing else
decides, tried before Lean's `instHSMul` and its fallback of numerals to `ℕ`; with no `Scalars`
instance it fails and Lean's own defaults apply, as on every additive group. -/
@[default_instance high]
instance numeralScalars {V : Type v} {F : Type u} [Scalars V F] [SMul F V] : HSMul F V V :=
  instHSMul

/-! ## Instances a structure determines -/

/-- The variables of the instance `type`'s arguments `xs` that its result's inputs (its arguments
that are not outputs) mention: what the goal gives. -/
def givenBy (xs : Array Expr) (result : Expr) : MetaM (Array Expr) := do
  let result ← whnf result
  let env ← getEnv
  let outputs := match result.getAppFn.constName? with
    | some c => (getOutParamPositions? env c).getD #[]
    | none => #[]
  let inputs := result.getAppArgs.toList.zipIdx.filterMap fun (arg, i) =>
    if outputs.contains i then none else some arg
  return xs.filter fun x => inputs.any (·.containsFVar x.fvarId!)

/-- The structure arguments among the instance arguments `xs`, by position: those whose type
mentions a variable in `given`, less the class parameters of another of them. A module adaptor
`[Field F] [VectorSpace V F] : Module F V` is about `F` as well as `V`, but `[Field F]` is an
argument of `VectorSpace V F`, so the structure is the vector space alone, and the field is
determined by it. -/
def structurePositions (xs «given» : Array Expr) : MetaM (Array Nat) := do
  let mut found := #[]
  for x in xs, i in [0:xs.size] do
    unless (← x.fvarId!.getBinderInfo) == .instImplicit do continue
    let argType ← inferType x
    if given.any (argType.containsFVar ·.fvarId!) then found := found.push i
  let types ← found.mapM fun i => do instantiateMVars (← inferType xs[i]!)
  return found.zipIdx.filterMap fun (i, k) =>
    if types.zipIdx.any (fun (t, j) => j != k && t.containsFVar xs[i]!.fvarId!) then none
    else some i

/-- The order in which the instance arguments of the instance `type` are synthesized: first its
structure arguments, those that mention a variable its result's inputs (its non-output
arguments) mention, which then determine the rest, as a field `F` that the result does not
mention; then the others, in order. With the structure first, `[Field F] [VectorSpace F V] :
AddCommGroup V` finds `VectorSpace ?F V` in context, which gives `F`, and then `Field F`. -/
def structureFirstOrder (type : Expr) : MetaM (Array Nat) :=
  forallTelescopeReducing type fun xs result => do
    let first ← structurePositions xs (← givenBy xs result)
    let mut rest := #[]
    for x in xs, i in [0:xs.size] do
      if (← x.fvarId!.getBinderInfo) == .instImplicit && !first.contains i then
        rest := rest.push i
    return first ++ rest

/-- The classes of the structure arguments of the instance `type` (`structureFirstOrder`). -/
def structureClasses (type : Expr) : MetaM (Array Name) :=
  forallTelescopeReducing type fun xs result => do
    let mut found := #[]
    for i in ← structurePositions xs (← givenBy xs result) do
      let argType ← whnf (← inferType xs[i]!)
      if let some c := argType.getAppFn.constName? then
        unless found.contains c do found := found.push c
    return found

/-- The instances registered with `@[structure_instance]`, as `VectorSpace.scalars : Scalars V F`:
declarations that read which out-parameter a structure in context determines
(`Standing.determinedParameters`). -/
initialize structureInstanceExtension : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[] }

/-- The instances registered with `@[structure_instance]`. -/
def structureInstances (env : Environment) : Array Name :=
  structureInstanceExtension.getState env

/-- Register `declName` as an instance of the scope `kind`, its structure arguments synthesized
first (`structureFirstOrder`), where Lean's own `instance` would refuse it for want of an order.
-/
def registerStructureInstance (declName : Name) (kind : AttributeKind)
    (priority : Nat := eval_prio default) : MetaM Unit := do
  let c ← mkConstWithLevelParams declName
  let type ← inferType c
  unless (← isClass? (← forallTelescopeReducing type fun _ r => pure r)).isSome do
    throwError "{declName} is not an instance: its type is not a class"
  if (← structureClasses type).isEmpty then
    throwError "{declName} has no structure argument, an instance argument about what its result \
      is about, so Lean's own `instance` declares it"
  let keys ← withNewMCtxDepth do
    let (_, _, result) ← forallMetaTelescopeReducing type
    DiscrTree.mkPath result
  let synthOrder ← structureFirstOrder type
  let entry : InstanceEntry :=
    { keys := keys, val := c, priority := priority, globalName? := some declName, attrKind := kind, synthOrder := synthOrder }
  instanceExtension.add entry kind

/-- `@[structure_instance]`: the declaration is an instance whose structure argument is
synthesized first (`registerStructureInstance`), global, `scoped` or `local`. -/
initialize registerBuiltinAttribute {
  name := `structure_instance
  descr := "an instance whose structure argument determines its other arguments, as a field the \
    result does not mention"
  add := fun declName _ kind => do
    (registerStructureInstance declName kind).run'
    modifyEnv (structureInstanceExtension.addEntry · declName)
}

/-! ## Adaptors -/

/-- The adaptors registered for each structure: definitions that read the structure as another
class, as a vector space as Mathlib's `AddCommGroup`. -/
initialize adaptorExtension :
    SimplePersistentEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun table (structure_, adaptor) =>
      table.insert structure_ ((table.getD structure_ #[]).push adaptor)
    addImportedFn := fun entries => entries.foldl (init := {}) fun table entries =>
      entries.foldl (init := table) fun table (structure_, adaptor) =>
        table.insert structure_ ((table.getD structure_ #[]).push adaptor)
  }

/-- The adaptors registered for the structure `structure_`. -/
def adaptorsOf (env : Environment) (structure_ : Name) : Array Name :=
  (adaptorExtension.getState env).getD structure_ #[]

/-- Whether `name` is registered as an adaptor, of whichever structure. -/
def isAdaptor (env : Environment) (name : Name) : Bool :=
  (adaptorExtension.getState env).any fun _ adaptors => adaptors.contains name

/-- Register `adaptor` for the structure its structure argument is (`structureClasses`): one
class, which a `Throughout` installs it for. -/
def registerAdaptor (adaptor : Name) : MetaM Unit := do
  let type ← inferType (← mkConstWithLevelParams adaptor)
  unless (← isClass? (← forallTelescopeReducing type fun _ r => pure r)).isSome do
    throwError "the adaptor {adaptor} gives no class: an adaptor reads a structure as a class"
  match ← structureClasses type with
  | #[structure_] => modifyEnv (adaptorExtension.addEntry · (structure_, adaptor))
  | found => throwError "the adaptor {adaptor} must read exactly one structure, an instance \
      argument about what its result is about; it reads {found.toList}"

/-- `@[standing_adaptor]`: the definition is an adaptor of the structure it reads
(`registerAdaptor`), installed as a local instance wherever a `Throughout` makes a variable that
structure. -/
initialize registerBuiltinAttribute {
  name := `standing_adaptor
  descr := "an adaptor that reads a structure as a class, installed locally by `Throughout`"
  add := fun declName _ kind => do
    unless kind == .global do throwError "an adaptor is registered globally; `Throughout` \
      installs it locally"
    (registerAdaptor declName).run'
}

end Arta.Standing
