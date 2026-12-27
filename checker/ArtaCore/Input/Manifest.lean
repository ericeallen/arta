import ArtaCore.Input.Run
import ArtaCore.Input.Parser
import ArtaCore.RecordFuzzer

/-! The release drivers obtain all checking authority here. The theorem index chooses
an entry before any manuscript is read. A parsed proof can select a permission but
cannot construct an interface or install a replacement in the independent checker. -/
namespace ArtaCore.Input
open Lean Meta Elab Term
open ArtaCore.Input.Parser

-- Read the book's declarations at build time, without importing its audit module
-- or registering a new term in the manuscript grammar.
run_cmd do
  let source := include_str "../../Corpus/Axler/Counterparts.lean"
  let tree ← Lean.Parser.testParseModule (← getEnv) "Corpus/Axler/Counterparts.lean" source
  let mut rows := #[]
  for cmd in tree[1].getArgs do
    if cmd.isOfKind ``Arta.Counterparts.artaCounterparts then
      let some number := cmd[1].isLit? scientificLitKind | throwError "invalid counterpart number"
      rows := rows.push (number, cmd[2].getArgs.map (fun id => id.getId.replacePrefix `_root_ .anonymous))
  if rows.isEmpty then throwError "missing Axler counterpart declarations"
  let entries := quote rows
  Command.elabCommand (← `(private def $(mkIdent `counterpartRows) : Array (String × Array Name) := $entries))

def forbiddenForTarget (env : Environment) (target : Name) : Signature := Id.run do
  let mut excluded : Signature := {target}
  if let some (book, number) := (Arta.Counterparts.numbered env).find? target then
    if book == `Corpus.Axler then
      for (row, names) in counterpartRows do
        if row == number then excluded := names.foldl (·.insert ·) excluded
  return excluded

/-- Reviewed roots of the additional examples and the original set-aside study.
The statement of each of these theorems also contributes its type's dependencies. -/
private def additionalRoots : Name → Option (Array Name)
  | ``Corpus.Axler.orthonormal_linIndep => some #[``Corpus.Axler.norm_sq_orthonormal_combination, ``Corpus.Axler.norm_basic,
      ``Arta.Almanac.RealOrComplex.scalar_norm_zero,
      ``Arta.Almanac.FiniteSums.sum_zero_iff_real, ``pow_two, ``mul_zero,
      ``sq_nonneg, ``sq_eq_zero_iff,
      -- Canonical scalar-instance declarations for the pinned library's
      -- square-zero lemma. These do not extend any closer theory.
      ``NormedCommRing.toNormedRing, ``Real.instMonoidWithZero,
      ``NormedDivisionRing.toNormMulClass, ``NormedField.toNormedDivisionRing,
      ``Real.normedCommRing, ``NormMulClass.toNoZeroDivisors,
      ``Real.normedField, ``isReduced_of_noZeroDivisors]
  | ``Corpus.Axler.parallelogram => some #[``Corpus.Axler.norm_sq_eq_inner, ``Corpus.Axler.inner_add_first,
      ``Corpus.Axler.inner_basic, ``Corpus.Axler.inner_sub_first, ``Corpus.Axler.inner_sub_second,
      ``Arta.Almanac.RealOrComplex.real_cast_injective, ``Arta.Almanac.RealOrComplex.real_cast_sum,
      ``Arta.Almanac.RealOrComplex.real_cast_power, ``Arta.Almanac.RealOrComplex.real_cast_product,
      ``Arta.Almanac.RealOrComplex.real_cast_two, ``sub_eq_add_neg, ``add_add_add_comm,
      ``add_add_sub_cancel, ``add_sub_sub_cancel, ``two_mul]
  | ``Corpus.Axler.inner_basic => some #[``Corpus.Axler.inner_add_first, ``Corpus.Axler.inner_smul_first,
        ``Corpus.Axler.inner_conjugate_symmetry, ``Corpus.Axler.linear_map_zero,
        ``Arta.Almanac.RealOrComplex.conjugate_zero,
        ``Arta.Almanac.RealOrComplex.conjugate_add, ``Arta.Almanac.RealOrComplex.conjugate_mul]
  | ``Corpus.Axler.norm_basic => some #[``Corpus.Axler.inner_basic, ``Corpus.Axler.inner_smul_first,
        ``Corpus.Axler.inner_self_nonnegative,
        ``Corpus.Axler.inner_definite, ``Corpus.Axler.norm_sq_eq_inner,
        ``Arta.Almanac.RealOrComplex.real_cast_eq_zero,
        ``Arta.Almanac.Reals.square_root_zero, ``Arta.Almanac.Reals.nonnegative_square_equality,
        ``Arta.Almanac.RealOrComplex.cast_real_part,
        ``Arta.Almanac.RealOrComplex.multiply_conjugate,
        ``Arta.Almanac.RealOrComplex.real_cast_injective,
        ``Arta.Almanac.RealOrComplex.real_cast_product,
        ``Arta.Almanac.RealOrComplex.real_cast_power,
        ``Arta.Almanac.RealOrComplex.scalar_norm_nonnegative,
        ``Corpus.Axler.norm_nonnegative, ``Iff.trans, ``Iff.symm, ``mul_assoc, ``mul_nonneg, ``mul_pow]
  | ``Corpus.Axler.orthogonality_zero => some #[``Corpus.Axler.inner_basic, ``Corpus.Axler.inner_definite]
  | ``Corpus.Axler.orthogonal_decomposition => some #[``Corpus.Axler.norm_basic, ``Corpus.Axler.inner_sub_first,
        ``Corpus.Axler.inner_smul_first, ``Corpus.Axler.norm_sq_eq_inner,
        ``Arta.Almanac.RealOrComplex.real_cast_ne_zero,
        ``Arta.Almanac.RealOrComplex.quotient_multiply_square,
        ``Arta.Almanac.FiniteSums.add_difference, ``sub_self, ``mt]
  | ``Corpus.Axler.cauchy_schwarz => some #[``Corpus.Axler.norm_basic, ``Corpus.Axler.inner_basic,
        ``Corpus.Axler.orthogonal_decomposition, ``Corpus.Axler.pythagoras,
        ``Corpus.Axler.inner_multiple_norm, ``Corpus.Axler.inner_norm_symmetry,
        ``Corpus.Axler.norm_nonnegative, ``Corpus.Axler.inner_smul_first,
        ``Corpus.Axler.inner_conjugate_symmetry, ``Corpus.Axler.zero_smul,
        ``Arta.Almanac.RealOrComplex.scalar_norm_zero,
        ``Arta.Almanac.RealOrComplex.real_cast_ne_zero,
        ``Arta.Almanac.RealOrComplex.nonzero_power,
        ``Arta.Almanac.RealOrComplex.conjugate_zero,
        ``Arta.Almanac.RealOrComplex.scalar_norm_quotient,
        ``Arta.Almanac.RealOrComplex.scalar_norm_power,
        ``Arta.Almanac.RealOrComplex.scalar_norm_real,
        ``Arta.Almanac.RealOrComplex.scalar_norm_nonnegative,
        ``Arta.Almanac.Reals.divide_square_twice,
        ``Arta.Almanac.Reals.nonnegative_square_comparison,
        ``Arta.Almanac.Reals.square_product_zero,
        ``Corpus.Axler.VectorSpace.additive_identity, ``Or.resolve_left,
        ``mt, ``mul_zero, ``mul_comm, ``mul_nonneg, ``sq_nonneg]
  | ``Corpus.Axler.triangle_inequality => some #[``Corpus.Axler.inner_basic, ``Corpus.Axler.norm_sq_real,
        ``Corpus.Axler.cauchy_schwarz, ``Corpus.Axler.real_multiple_of_real_inner,
        ``Corpus.Axler.norm_add_real_multiple, ``Corpus.Axler.norm_nonnegative,
        ``Corpus.Axler.inner_add_first, ``Corpus.Axler.inner_conjugate_symmetry,
        ``Corpus.Axler.VectorSpace.commutativity,
        ``Arta.Almanac.RealOrComplex.real_part_add,
        ``Arta.Almanac.RealOrComplex.real_part_conjugate,
        ``Arta.Almanac.RealOrComplex.real_part_le_norm,
        ``Arta.Almanac.Reals.nonnegative_square_comparison,
        ``Or.resolve_left, ``mul_comm, ``add_comm]
  | ``Corpus.Axler.norm_sq_orthonormal_combination => some #[``Corpus.Axler.norm_basic, ``Corpus.Axler.inner_basic,
        ``Corpus.Axler.pythagoras, ``Corpus.Axler.orthonormal_norm,
        ``Corpus.Axler.inner_sum_first, ``Arta.Almanac.FiniteSums.sum_fin_zero,
        ``Arta.Almanac.FiniteSums.sum_equal, ``Arta.Almanac.FiniteSums.sum_zero,
        ``Arta.Almanac.FiniteSums.sum_initial_last, ``Fin.castSucc_inj,
        ``if_neg, ``mul_zero, ``mul_one, ``pow_two]
  | ``Corpus.Axler.orthonormal_length_dim => some #[``Corpus.Axler.orthonormal_linIndep, ``Corpus.Axler.isBasis_of_linIndep]
  | ``Corpus.Axler.orthonormal_expansion => some #[``Corpus.Axler.inner_basic, ``Corpus.Axler.inner_orthonormal_combination,
        ``Corpus.Axler.norm_sq_orthonormal_combination, ``Corpus.Axler.inner_sum_second,
        ``Arta.Almanac.FiniteSums.sum_equal, ``mul_comm]
  | _ => none

private def reviewedEntry (target : Name) (includeStudy : Bool) : TermElabM (Array Name × Signature × Array Eliminator) := do
  let index := include_str "../Examples/release-theorems.tsv"
  let row := index.splitOn "\n" |>.findSome? fun line => match line.splitOn "\t" with
    | [name, mod, key] => if name == target.toString then some (mod.toName, key) else none
    | _ => none
  let casesRules : Array Eliminator := #[
    { name := ``Arta.Rule.cases, cases := #[(`positive, 1), (`negative, 1)],
      positions := #[0, 1, 3, 2], hasMajor := false },
    { name := ``Or.elim, cases := #[(`inl, 1), (`inr, 1)], positions := #[0, 1, 2, 5, 3, 4] }]
  if let some (mod, key) := row then
    let env ← getEnv
    unless (env.getModuleIdxFor? target).bind (fun i => env.header.moduleNames[i.toNat]?) == some mod do
      throwError "reviewed theorem {target} belongs to a different module"
    if let some roots := frozenInput key then return (roots, {}, casesRules)
  else unless includeStudy do
    throwError "outside this release's checked corpus: no reviewed theorem entry for {target}"
  let some roots := additionalRoots target | throwError "no reviewed interface for {target}"
  return (roots, constants (← getConstInfo target).type, casesRules ++ inductionEliminators)

structure FrozenInterface where
  private mk ::
  private permissions : Interface
  private forbidden : Signature
  private seeds : Array Name

/-- The only constructor takes a theorem name, never source text or caller-supplied roots. -/
def FrozenInterface.forTarget (target : Name) (includeStudy : Bool := false) : TermElabM FrozenInterface := do
  let env ← getEnv
  let (seeds, statement, rules) ← reviewedEntry target includeStudy
  let roots := (seeds ++ generalInterfaceSeeds).foldl (·.insert ·) statement
  let interface ← freezeInductionInterface (← interfaceFromRoots env roots generalClosers rules)
  return ⟨interface, forbiddenForTarget env target, seeds⟩

def FrozenInterface.results (i : FrozenInterface) : Signature := i.permissions.results

def FrozenInterface.rootNames (i : FrozenInterface) : Array Name := i.seeds
/-- Certificate production may use the ambient environment. Its result goes through
the kernel and a fresh checking context under the manifest's permissions. -/
def FrozenInterface.productionContext (i : FrozenInterface) (env : Environment)
    (ctx : Telescope) (levels : List Name) : Context := Id.run do
  let all := env.constants.fold (init := {}) fun names name _ => names.insert name
  let library : Interface := {
    ambient := env, signature := all, base := all, results := all, rawKinds := pilotRawKinds
    closers := generalClosers, eliminators := i.permissions.eliminators,
    inductionSchemas := i.permissions.inductionSchemas }
  return { interface := library, signature := all, telescope := ctx, leaves := #[]
           universeParams := levels, producer := some (produceGeneral env), recordDerivation := true }

def FrozenInterface.contains (i : FrozenInterface) (name : Name) : Bool := i.permissions.signature.contains name
def FrozenInterface.excludes (i : FrozenInterface) (name : Name) : Bool := i.forbidden.contains name

def FrozenInterface.headingTelescope (i : FrozenInterface) (statement : Syntax) (ctx : Telescope)
    (scope : HeadingScope) : TermElabM Telescope := Parser.headingTelescope i.permissions statement ctx scope.standing scope.closure

def FrozenInterface.verifyHeading (i : FrozenInterface) (statement : Syntax) (ctx : Telescope)
    (goal : Expr) (scope : HeadingScope) : TermElabM Unit := Parser.verifyHeading i.permissions statement ctx goal scope

def FrozenInterface.parseProof (i : FrozenInterface) (source : String) (goal : Expr)
    (scope : HeadingScope) : TermElabM ParsedProof := Parser.parseManuscript i.permissions source goal scope

/-- The proposition that the formula `text` states in `context`, under the manifest's permissions. -/
def FrozenInterface.readFormula (i : FrozenInterface) (context : Telescope) (text : String) :
    TermElabM Expr := Parser.readFormula (readingContext i.permissions context) text

def FrozenInterface.checkInductions (i : FrozenInterface) (selections : Array ParsedInduction) :
    TermElabM FrozenInterface := do
  checkInductionPermissions i.permissions selections i.forbidden
  return i

def FrozenInterface.assertSubsetOf (checked manifest : FrozenInterface) : TermElabM Unit :=
  checkFrozenSubset manifest.permissions checked.permissions manifest.forbidden

def FrozenInterface.checkedProof (i : FrozenInterface) (ctx : Telescope) (parsed : ParsedProof)
    (judgments : Array CheckedJudgment) (scope : HeadingScope) : TermElabM Proof :=
  Parser.checkedParsedProof i.permissions ctx parsed judgments i.forbidden scope

def FrozenInterface.exportRecord (i : FrozenInterface) (name commit digest : String) (bytes : Nat)
    (proof : Proof) (ctx : Telescope) (goal : Expr) (measurements : HostCache) (leaves : Array Leaf) : TermElabM Unit :=
  exportParsedRecord name commit digest bytes proof ctx goal i.permissions measurements leaves

def FrozenInterface.exportExample (i : FrozenInterface) (name commit : String) (proof : Proof)
    (ctx : Telescope) (goal : Expr) (levels : List Name) (type value : Expr) (state : HostCache)
    (locations : Array (Array Nat × Nat)) : TermElabM Unit :=
  Input.exportExample name commit proof ctx goal levels type value i.permissions state locations

/-- The checker context and its cached closures are rebuilt under the reviewed
interface. The producer's ambient context and caches are never carried over. -/
structure FrozenContext where
  private mk ::
  private checked : Context

def _root_.ArtaCore.Context.withInterface (producer : Context) (i : FrozenInterface)
    (leaves : Array Leaf) (measurements : HostCache) (proof : ProofInput) (goal : Expr) :
    TermElabM FrozenContext := do
  let c : Context := {
    interface := i.permissions, signature := i.permissions.signature, telescope := producer.telescope
    universeParams := producer.universeParams, recordDerivation := true, leaves }
  let c ← (c.withUniverseRecords measurements).run' {}
  return ⟨← (produceContext c (fun c => checkProof c proof goal)).run' {}⟩

def FrozenContext.check (c : FrozenContext) (proof : ProofInput) (goal type value : Expr) :
    TermElabM (Result × HostCache) :=
  (checkArtifact c.checked proof goal type value).run {}

def FrozenContext.checkCandidate (c : FrozenContext) (proof : ProofInput) (goal type value : Expr) :
    TermElabM (Result × HostCache) := do
  let candidate ← (recordCandidateUniverses c.checked proof goal).run' {}
  (checkArtifact candidate proof goal type value).run {}

def FrozenContext.fuzz (c : FrozenContext) (i : FrozenInterface) (name : String) (proof : Proof)
    (goal type value : Expr) (parsed : ParsedProof) (scope : HeadingScope) : TermElabM Unit :=
  fuzzRecords name c.checked proof goal type value (sourceBinderOracle i.permissions parsed scope)

end ArtaCore.Input
