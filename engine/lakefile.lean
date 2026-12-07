import Lake
open Lake DSL

package arta where
  -- Books and their elaborators use Lean's legacy import semantics with Mathlib's modules.
  allowNonModules := true
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, false⟩
  ]

-- Two options a build of the texts may set from the command line, among the options each
-- module's build records, so that a build with them is never taken for one without, and only
-- the texts rebuild: `lake build -K collectFailures` reports every failed check of a text as a
-- warning, so that one build finds them all. The option `-K draftLog=DIR`
-- records each draft’s outcome in DIR. Lake reads `-K` only when it
-- reconfigures, `lake build -R -K collectFailures`, and then keeps the configuration for the
-- builds after, so a verification reconfigures without them (`lake build -R`). A build with
-- them belongs in a worktree of its own, or the next ordinary build rebuilds the texts again.
def textOptions : Array LeanOption :=
  (if (get_config? collectFailures).isSome then #[⟨`weak.compass.collectFailures, true⟩]
    else #[]) ++
  (match get_config? draftLog with
    | some dir => #[⟨`weak.compass.draftLog, dir⟩]
    | none => #[])

require "leanprover-community" / "mathlib" @ git "v4.36.0-rc1"

-- The formal semantics of correspondence, and the checker proved sound against it
-- (design/formal-semantics.md), in `semantics/`: a package of its own, which requires nothing of
-- the main Arta package, so that its proofs are independent of the elaborator.
-- The two packages share a repository.
require artaSemantics from "semantics"

require artaRuntime from "engine/runtime"

-- Admission inspects a host olean offline to produce the reviewed Almanac table.
lean_lib ArtaAdmission where
  roots := #[`ArtaOffline.Admission, `ArtaOffline.CallingConvention, `ArtaOffline.Structural]

lean_lib ArtaHelper where
  roots := #[`ArtaHelper.Search]
  -- As for ArtaEngine: Search imports ArtaHelper.View, which roots alone would leave unbuilt.
  globs := #[.submodules `ArtaHelper]

-- Main is linked in the Linux worker. The same producer oleans also run in the native comparison.
lean_lib ArtaWorker where
  roots := #[`ArtaWorker.Main, `ArtaWorker.Producers]
  globs := #[.submodules `ArtaWorker]

-- The chapter fixtures compare the source's original binder names and visibility.
target exactFixtureSource pkg : System.FilePath := do
  let upstream ← inputTextFile ((← getLeanSrcDir) / "LeanExport" / "Basic.lean")
  let generator ← inputTextFile (pkg.dir / "validation/arta-engine/closer-launcher/exact_exporter.py")
  let dst := pkg.dir / ".lake" / "fixture-source" / "FrozenBookExport.lean"
  buildFileAfterDep dst (upstream.zipWith Prod.mk generator) (text := true) fun (source, generatorFile) =>
    proc {cmd := "python3", args := #[generatorFile.toString, source.toString, dst.toString]}

lean_lib FrozenBookExport where
  srcDir := ".lake/fixture-source"
  -- The pinned Lean exporter declares its type parameters implicitly.
  leanOptions := #[⟨`autoImplicit, true⟩, ⟨`relaxedAutoImplicit, true⟩]
  needs := #[exactFixtureSource]

-- The joined closer's complete chapter needs native Core traversal. Its tactic worker
-- still loads the pinned producers through Lean's interpreter at the validation edge.
lean_lib ArtaCloserFixtures where
  needs := #[exactFixtureSource]
  srcDir := "validation/arta-engine/closer-launcher"
  roots := #[`FixtureView, `HistoricalHeader, `FrozenCall, `CloserFixture, `WitnessDifferential, `ControlSlot, `NamedRecords, `FrozenSites, `JoinedProvenance]

lean_exe artaCloserSites where
  needs := #[exactFixtureSource]
  srcDir := "validation/arta-engine/closer-launcher"
  root := `Sites
  supportInterpreter := true
  moreLinkArgs := #["-lLeanExport"]

lean_exe artaRequestHash where
  srcDir := "validation/arta-engine/integration/core3-records"
  root := `Hash

lean_exe artaCloserVerifier where
  srcDir := "validation/arta-engine/closer-launcher"
  root := `VerifyControls
  supportInterpreter := true
  moreLinkArgs := #["-lLeanExport"]

lean_exe artaCloserRow10 where
  srcDir := "validation/arta-engine/closer-launcher/row10"
  root := `Row10
  supportInterpreter := true
  moreLinkArgs := #["-lLeanExport"]

@[default_target]
lean_lib Compass where
  -- The export pilot needs oleans. Precompiling these imports also links all of Mathlib.
  precompileModules := (get_config? oleanOnly).isNone

@[default_target]
lean_lib CompassTest where
  leanOptions := textOptions

-- Reusable CLI frontend, shared with its native integration regression.
lean_lib CompassCliLib where
  roots := #[`CompassCli]

-- Heading tests replay these modules from the same Lake inputs as a book's library.
lean_lib ArtaHeadingFixtures where
  roots := #[`CompassCore.Pilot.HeadingScopeBase, `CompassCore.Pilot.HeadingScopeDeclarative,
    `CompassCore.Pilot.HeadingScopeLater,
    `CompassCore.Pilot.HeadingLocalScope, `CompassCore.Pilot.HeadingScopeLaterDeclarative,
    `CompassCore.Pilot.HeadingLocalScopeDeclarative, `Adv10Scope.Same, `Adv10Scope.Declarative,
    `Adv10Scope.Full, `Adv10Scope.FullDeclarative]

-- The frozen prototype command and its entry module.
@[default_target]
lean_exe compass where
  root := `CompassMain
  supportInterpreter := true

-- Baselines of what the oracle can and cannot close, pinned to this toolchain.
-- Not in the default build: a stronger oracle is progress, not a regression.
--   lake build Experiments
lean_lib Experiments where
  leanOptions := textOptions

-- The books transcribed for the prototype (Corpus/README.md). Outside the default
-- build.
--   lake build Corpus
lean_lib Corpus where
  -- Every text has a strict library of its own, below; this one owns only the import-only roots
  -- `Corpus` and `Corpus.Semantics`. It holds the release rules too, so that a module added to no
  -- library is never read under weaker rules (scripts/qualify.py also refuses such a module).
  leanOptions := textOptions ++ #[⟨`compass.justification.structural, "error"⟩,
    ⟨`compass.formula.proofs, true⟩]

-- These excerpts use the strict prototype rules independently of the legacy corpus.
lean_lib Corpus.Pilot where
  globs := #[.submodules `Corpus.Pilot]
  leanOptions := textOptions ++ #[⟨`compass.justification.structural, "error"⟩,
    ⟨`compass.formula.proofs, true⟩]

-- Phase 6 migrates the companion in units; only these rewritten modules are strict so far.
lean_lib Corpus.Semantics.SE1 where
  roots := #[`Corpus.Semantics.Realized, `Corpus.Semantics.Corr, `Corpus.Semantics.Erasure]
  globs := #[.one `Corpus.Semantics.Realized, .one `Corpus.Semantics.Corr,
    .one `Corpus.Semantics.Erasure]
  leanOptions := textOptions ++ #[⟨`compass.justification.structural, "error"⟩,
    ⟨`compass.formula.proofs, true⟩]

-- Phase 6 wave 2: exact roots keep the migrated modules under the strict rules.
lean_lib Corpus.Semantics.SE2 where
  roots := #[`Corpus.Semantics.Renaming, `Corpus.Semantics.ErasureDrafts,
    `Corpus.Semantics.DeferredAbstraction, `Corpus.Semantics.DeferredConstruction,
    `Corpus.Semantics.DeferredEmbedding, `Corpus.Semantics.Shared, `Corpus.Semantics.Sentences]
  globs := #[.one `Corpus.Semantics.Renaming, .one `Corpus.Semantics.ErasureDrafts,
    .one `Corpus.Semantics.DeferredAbstraction, .one `Corpus.Semantics.DeferredConstruction,
    .one `Corpus.Semantics.DeferredEmbedding, .one `Corpus.Semantics.Shared,
    .one `Corpus.Semantics.Sentences]
  leanOptions := textOptions ++ #[⟨`compass.justification.structural, "error"⟩,
    ⟨`compass.formula.proofs, true⟩]

lean_lib Corpus.Semantics.SE5 where
  roots := #[`Corpus.Semantics.PrinterInjective,
    `Corpus.Semantics.PrinterInjective.Front, `Corpus.Semantics.PrinterInjective.Lists,
    `Corpus.Semantics.PrinterInjective.Slots, `Corpus.Semantics.PrinterInjective.Heads,
    `Corpus.Semantics.PrinterInjective.Decoding, `Corpus.Semantics.PrinterInjective.Result]
  globs := #[.one `Corpus.Semantics.PrinterInjective,
    .one `Corpus.Semantics.PrinterInjective.Front, .one `Corpus.Semantics.PrinterInjective.Lists,
    .one `Corpus.Semantics.PrinterInjective.Slots, .one `Corpus.Semantics.PrinterInjective.Heads,
    .one `Corpus.Semantics.PrinterInjective.Decoding, .one `Corpus.Semantics.PrinterInjective.Result]
  leanOptions := textOptions ++ #[⟨`compass.justification.structural, "error"⟩,
    ⟨`compass.formula.proofs, true⟩]

lean_lib Corpus.Semantics.SE6 where
  roots := #[`Corpus.Semantics.Justifications,
    `Corpus.Semantics.Justifications.Front, `Corpus.Semantics.Justifications.NoAssign,
    `Corpus.Semantics.Justifications.Obligations, `Corpus.Semantics.Justifications.Masking,
    `Corpus.Semantics.Justifications.Agreement]
  globs := #[.one `Corpus.Semantics.Justifications,
    .one `Corpus.Semantics.Justifications.Front, .one `Corpus.Semantics.Justifications.NoAssign,
    .one `Corpus.Semantics.Justifications.Obligations, .one `Corpus.Semantics.Justifications.Masking,
    .one `Corpus.Semantics.Justifications.Agreement]
  leanOptions := textOptions ++ #[⟨`compass.justification.structural, "error"⟩,
    ⟨`compass.formula.proofs, true⟩]

-- Phase 6 wave 3: the checker soundness proof, migrated by source section.
lean_lib Corpus.Semantics.SE3 where
  roots := #[
    `Corpus.Semantics.Soundness,
    `Corpus.Semantics.Soundness.AimRows,
    `Corpus.Semantics.Soundness.BindingRows,
    `Corpus.Semantics.Soundness.Bindings,
    `Corpus.Semantics.Soundness.BlockRows,
    `Corpus.Semantics.Soundness.CaseAssignment,
    `Corpus.Semantics.Soundness.CaseChanges,
    `Corpus.Semantics.Soundness.CaseValues,
    `Corpus.Semantics.Soundness.Certificate,
    `Corpus.Semantics.Soundness.Checker,
    `Corpus.Semantics.Soundness.Checks,
    `Corpus.Semantics.Soundness.ClaimRows,
    `Corpus.Semantics.Soundness.CompletionRows,
    `Corpus.Semantics.Soundness.ConjunctionRows,
    `Corpus.Semantics.Soundness.ContextRows,
    `Corpus.Semantics.Soundness.DefinitionRows,
    `Corpus.Semantics.Soundness.Discharge,
    `Corpus.Semantics.Soundness.DisjunctItems,
    `Corpus.Semantics.Soundness.DisjunctionRows,
    `Corpus.Semantics.Soundness.EachCases,
    `Corpus.Semantics.Soundness.EquivalenceRows,
    `Corpus.Semantics.Soundness.GeneralizedBinders,
    `Corpus.Semantics.Soundness.ImplicationRows,
    `Corpus.Semantics.Soundness.InductionClauses,
    `Corpus.Semantics.Soundness.InductionLists,
    `Corpus.Semantics.Soundness.IntroductionRows,
    `Corpus.Semantics.Soundness.KnownEquations,
    `Corpus.Semantics.Soundness.Layers,
    `Corpus.Semantics.Soundness.ListSplits,
    `Corpus.Semantics.Soundness.NamedCases,
    `Corpus.Semantics.Soundness.Omitted,
    `Corpus.Semantics.Soundness.Operations,
    `Corpus.Semantics.Soundness.OtherDirection,
    `Corpus.Semantics.Soundness.PartAimRows,
    `Corpus.Semantics.Soundness.Parts,
    `Corpus.Semantics.Soundness.Places,
    `Corpus.Semantics.Soundness.Premises,
    `Corpus.Semantics.Soundness.PresentationRows,
    `Corpus.Semantics.Soundness.StatedMotiveRows,
    `Corpus.Semantics.Soundness.ProofReasons,
    `Corpus.Semantics.Soundness.ReasonLists,
    `Corpus.Semantics.Soundness.Reasons,
    `Corpus.Semantics.Soundness.References,
    `Corpus.Semantics.Soundness.RowWrappers,
    `Corpus.Semantics.Soundness.Rows,
    `Corpus.Semantics.Soundness.SplitRows,
    `Corpus.Semantics.Soundness.StepLists,
    `Corpus.Semantics.Soundness.SubstitutionRows,
    `Corpus.Semantics.Soundness.SuppositionRows,
    `Corpus.Semantics.Soundness.Unfolding,
    `Corpus.Semantics.Soundness.UnfoldsBefore,
    `Corpus.Semantics.Soundness.ViewedCaseRows,
    `Corpus.Semantics.Soundness.Views]
  globs := #[
    .one `Corpus.Semantics.Soundness,
    .one `Corpus.Semantics.Soundness.AimRows,
    .one `Corpus.Semantics.Soundness.BindingRows,
    .one `Corpus.Semantics.Soundness.Bindings,
    .one `Corpus.Semantics.Soundness.BlockRows,
    .one `Corpus.Semantics.Soundness.CaseAssignment,
    .one `Corpus.Semantics.Soundness.CaseChanges,
    .one `Corpus.Semantics.Soundness.CaseValues,
    .one `Corpus.Semantics.Soundness.Certificate,
    .one `Corpus.Semantics.Soundness.Checker,
    .one `Corpus.Semantics.Soundness.Checks,
    .one `Corpus.Semantics.Soundness.ClaimRows,
    .one `Corpus.Semantics.Soundness.CompletionRows,
    .one `Corpus.Semantics.Soundness.ConjunctionRows,
    .one `Corpus.Semantics.Soundness.ContextRows,
    .one `Corpus.Semantics.Soundness.DefinitionRows,
    .one `Corpus.Semantics.Soundness.Discharge,
    .one `Corpus.Semantics.Soundness.DisjunctItems,
    .one `Corpus.Semantics.Soundness.DisjunctionRows,
    .one `Corpus.Semantics.Soundness.EachCases,
    .one `Corpus.Semantics.Soundness.EquivalenceRows,
    .one `Corpus.Semantics.Soundness.GeneralizedBinders,
    .one `Corpus.Semantics.Soundness.ImplicationRows,
    .one `Corpus.Semantics.Soundness.InductionClauses,
    .one `Corpus.Semantics.Soundness.InductionLists,
    .one `Corpus.Semantics.Soundness.IntroductionRows,
    .one `Corpus.Semantics.Soundness.KnownEquations,
    .one `Corpus.Semantics.Soundness.Layers,
    .one `Corpus.Semantics.Soundness.ListSplits,
    .one `Corpus.Semantics.Soundness.NamedCases,
    .one `Corpus.Semantics.Soundness.Omitted,
    .one `Corpus.Semantics.Soundness.Operations,
    .one `Corpus.Semantics.Soundness.OtherDirection,
    .one `Corpus.Semantics.Soundness.PartAimRows,
    .one `Corpus.Semantics.Soundness.Parts,
    .one `Corpus.Semantics.Soundness.Places,
    .one `Corpus.Semantics.Soundness.Premises,
    .one `Corpus.Semantics.Soundness.PresentationRows,
    .one `Corpus.Semantics.Soundness.StatedMotiveRows,
    .one `Corpus.Semantics.Soundness.ProofReasons,
    .one `Corpus.Semantics.Soundness.ReasonLists,
    .one `Corpus.Semantics.Soundness.Reasons,
    .one `Corpus.Semantics.Soundness.References,
    .one `Corpus.Semantics.Soundness.RowWrappers,
    .one `Corpus.Semantics.Soundness.Rows,
    .one `Corpus.Semantics.Soundness.SplitRows,
    .one `Corpus.Semantics.Soundness.StepLists,
    .one `Corpus.Semantics.Soundness.SubstitutionRows,
    .one `Corpus.Semantics.Soundness.SuppositionRows,
    .one `Corpus.Semantics.Soundness.Unfolding,
    .one `Corpus.Semantics.Soundness.UnfoldsBefore,
    .one `Corpus.Semantics.Soundness.ViewedCaseRows,
    .one `Corpus.Semantics.Soundness.Views]
  leanOptions := textOptions ++ #[⟨`compass.justification.structural, "error"⟩,
    ⟨`compass.formula.proofs, true⟩]

-- Phase 6 wave 4: the companion's completeness proofs, migrated by source section.
lean_lib Corpus.Semantics.SE4 where
  roots := #[
    `Corpus.Semantics.Complete,
    `Corpus.Semantics.Complete.Certificate,
    `Corpus.Semantics.Complete.Checks,
    `Corpus.Semantics.Complete.Discharge,
    `Corpus.Semantics.Completeness,
    `Corpus.Semantics.Completeness.Bindings,
    `Corpus.Semantics.Completeness.CaseChanges,
    `Corpus.Semantics.Completeness.Cases,
    `Corpus.Semantics.Completeness.Certificate,
    `Corpus.Semantics.Completeness.Checks,
    `Corpus.Semantics.Completeness.Correspondence,
    `Corpus.Semantics.Completeness.Parts,
    `Corpus.Semantics.Completeness.ProofReasons,
    `Corpus.Semantics.Completeness.Reasons,
    `Corpus.Semantics.Completeness.References,
    `Corpus.Semantics.Completeness.RowPremises,
    `Corpus.Semantics.Completeness.Rows,
    `Corpus.Semantics.Completeness.Steps,
    `Corpus.Semantics.Completeness.Unfolding,
    `Corpus.Semantics.Completeness.Views,
    `Corpus.Semantics.Completeness.Written,
    `Corpus.Semantics.Completeness.WrittenChecks,
    `Corpus.Semantics.Completeness.WrittenJudgments]
  globs := #[
    .one `Corpus.Semantics.Complete,
    .one `Corpus.Semantics.Complete.Certificate,
    .one `Corpus.Semantics.Complete.Checks,
    .one `Corpus.Semantics.Complete.Discharge,
    .one `Corpus.Semantics.Completeness,
    .one `Corpus.Semantics.Completeness.Bindings,
    .one `Corpus.Semantics.Completeness.CaseChanges,
    .one `Corpus.Semantics.Completeness.Cases,
    .one `Corpus.Semantics.Completeness.Certificate,
    .one `Corpus.Semantics.Completeness.Checks,
    .one `Corpus.Semantics.Completeness.Correspondence,
    .one `Corpus.Semantics.Completeness.Parts,
    .one `Corpus.Semantics.Completeness.ProofReasons,
    .one `Corpus.Semantics.Completeness.Reasons,
    .one `Corpus.Semantics.Completeness.References,
    .one `Corpus.Semantics.Completeness.RowPremises,
    .one `Corpus.Semantics.Completeness.Rows,
    .one `Corpus.Semantics.Completeness.Steps,
    .one `Corpus.Semantics.Completeness.Unfolding,
    .one `Corpus.Semantics.Completeness.Views,
    .one `Corpus.Semantics.Completeness.Written,
    .one `Corpus.Semantics.Completeness.WrittenChecks,
    .one `Corpus.Semantics.Completeness.WrittenJudgments]
  leanOptions := textOptions ++ #[⟨`compass.justification.structural, "error"⟩,
    ⟨`compass.formula.proofs, true⟩]

-- Phase 6 wave 4: readings of the derivation, migrated by source section.
lean_lib Corpus.Semantics.SE7 where
  roots := #[
    `Corpus.Semantics.Readings,
    `Corpus.Semantics.Readings.Correspondence,
    `Corpus.Semantics.Readings.Membership,
    `Corpus.Semantics.Readings.Steps,
    `Corpus.Semantics.Readings.ObligationReports,
    `Corpus.Semantics.Readings.DischargeReports,
    `Corpus.Semantics.Readings.ContinuationReports,
    `Corpus.Semantics.Readings.Checker,
    `Corpus.Semantics.Readings.CasePlacement,
    `Corpus.Semantics.Readings.Slots,
    `Corpus.Semantics.Readings.Windows,
    `Corpus.Semantics.Readings.ChainPlacement,
    `Corpus.Semantics.Readings.ChainLinks,
    `Corpus.Semantics.Readings.PlacementTransport,
    `Corpus.Semantics.Readings.ClaimBodies,
    `Corpus.Semantics.Readings.Alignment,
    `Corpus.Semantics.Readings.AlignmentBasics,
    `Corpus.Semantics.Readings.Assignments,
    `Corpus.Semantics.Readings.Matches,
    `Corpus.Semantics.Readings.Located,
    `Corpus.Semantics.Readings.Result]
  globs := #[
    .one `Corpus.Semantics.Readings,
    .one `Corpus.Semantics.Readings.Correspondence,
    .one `Corpus.Semantics.Readings.Membership,
    .one `Corpus.Semantics.Readings.Steps,
    .one `Corpus.Semantics.Readings.ObligationReports,
    .one `Corpus.Semantics.Readings.DischargeReports,
    .one `Corpus.Semantics.Readings.ContinuationReports,
    .one `Corpus.Semantics.Readings.Checker,
    .one `Corpus.Semantics.Readings.CasePlacement,
    .one `Corpus.Semantics.Readings.Slots,
    .one `Corpus.Semantics.Readings.Windows,
    .one `Corpus.Semantics.Readings.ChainPlacement,
    .one `Corpus.Semantics.Readings.ChainLinks,
    .one `Corpus.Semantics.Readings.PlacementTransport,
    .one `Corpus.Semantics.Readings.ClaimBodies,
    .one `Corpus.Semantics.Readings.Alignment,
    .one `Corpus.Semantics.Readings.AlignmentBasics,
    .one `Corpus.Semantics.Readings.Assignments,
    .one `Corpus.Semantics.Readings.Matches,
    .one `Corpus.Semantics.Readings.Located,
    .one `Corpus.Semantics.Readings.Result]
  leanOptions := textOptions ++ #[⟨`compass.justification.structural, "error"⟩,
    ⟨`compass.formula.proofs, true⟩]

-- Phase 6 wave 4: draft preservation and checked case-text transport, and the book's closing
-- module, which checks that every result of the formal semantics is transcribed.
lean_lib Corpus.Semantics.SE8 where
  roots := #[
    `Corpus.Semantics.CaseTexts,
    `Corpus.Semantics.Drafts.Steps,
    `Corpus.Semantics.Drafts.Renaming,
    `Corpus.Semantics.Drafts.Text,
    `Corpus.Semantics.Drafts.Links,
    `Corpus.Semantics.Drafts.Bounds,
    `Corpus.Semantics.Drafts.CaseTexts,
    `Corpus.Semantics.Drafts.CaseContinuations,
    `Corpus.Semantics.Drafts.Assignments,
    `Corpus.Semantics.Drafts.Syntax,
    `Corpus.Semantics.Drafts.Replay,
    `Corpus.Semantics.Drafts.ClaimBodies,
    `Corpus.Semantics.Drafts.Undrafted,
    `Corpus.Semantics.Drafts.Covered,
    `Corpus.Semantics.Drafts.Correspondence,
    `Corpus.Semantics.Drafts.Result,
    `Corpus.Semantics.Drafts,
    `Corpus.Semantics.Transcriptions]
  globs := #[
    .one `Corpus.Semantics.CaseTexts,
    .one `Corpus.Semantics.Drafts.Steps,
    .one `Corpus.Semantics.Drafts.Renaming,
    .one `Corpus.Semantics.Drafts.Text,
    .one `Corpus.Semantics.Drafts.Links,
    .one `Corpus.Semantics.Drafts.Bounds,
    .one `Corpus.Semantics.Drafts.CaseTexts,
    .one `Corpus.Semantics.Drafts.CaseContinuations,
    .one `Corpus.Semantics.Drafts.Assignments,
    .one `Corpus.Semantics.Drafts.Syntax,
    .one `Corpus.Semantics.Drafts.Replay,
    .one `Corpus.Semantics.Drafts.ClaimBodies,
    .one `Corpus.Semantics.Drafts.Undrafted,
    .one `Corpus.Semantics.Drafts.Covered,
    .one `Corpus.Semantics.Drafts.Correspondence,
    .one `Corpus.Semantics.Drafts.Result,
    .one `Corpus.Semantics.Drafts,
    .one `Corpus.Semantics.Transcriptions]
  leanOptions := textOptions ++ #[⟨`compass.justification.structural, "error"⟩,
    ⟨`compass.formula.proofs, true⟩]

-- Rewritten Axler chapters use the strict prototype rules. Extend this explicit
-- module list as later units replace the remaining legacy chapters.
lean_lib Corpus.Axler where
  roots := #[`Corpus.Axler.Scalars, `Corpus.Axler.Identifications,
    `Corpus.Axler.Ch1A, `Corpus.Axler.Ch1B, `Corpus.Axler.Ch1C,
    `Corpus.Axler.Operations, `Corpus.Axler.Spaces, `Corpus.Axler.Subspaces,
    `Corpus.Axler.Ch2A, `Corpus.Axler.Ch2B, `Corpus.Axler.Ch2C,
    `Corpus.Axler.Lists, `Corpus.Axler.Ch3A, `Corpus.Axler.Ch3B,
    `Corpus.Axler.QuotientCarriers, `Corpus.Axler.QuotientSpaces,
    `Corpus.Axler.Ch3C, `Corpus.Axler.Ch3D, `Corpus.Axler.Ch3E,
    `Corpus.Axler.Ch3F, `Corpus.Axler.Maps, `Corpus.Axler.Ch4,
    `Corpus.Axler.Ch5A, `Corpus.Axler.Ch5B, `Corpus.Axler.Ch5C,
    `Corpus.Axler.Ch5D, `Corpus.Axler.Ch5E,
    `Corpus.Axler.InnerCarriers, `Corpus.Axler.Ch6A, `Corpus.Axler.Ch6B,
    `Corpus.Axler.Ch6C, `Corpus.Axler.Ch7A, `Corpus.Axler.Ch7B,
    `Corpus.Axler.Ch7C, `Corpus.Axler.Ch7D, `Corpus.Axler.Ch7E,
    `Corpus.Axler.Ch7F, `Corpus.Axler.PolynomialFactors, `Corpus.Axler.TriangularMatrices,
    `Corpus.Axler.Ch8A, `Corpus.Axler.Ch8B,
    `Corpus.Axler.Ch8C, `Corpus.Axler.Ch8D, `Corpus.Axler.Ch9A,
    `Corpus.Axler.Ch9B, `Corpus.Axler.Ch9C, `Corpus.Axler.Ch9D, `Corpus.Axler.Counterparts]
  globs := #[.one `Corpus.Axler, .one `Corpus.Axler.Scalars, .one `Corpus.Axler.Identifications,
    .one `Corpus.Axler.Ch1A, .one `Corpus.Axler.Ch1B, .one `Corpus.Axler.Ch1C,
    .one `Corpus.Axler.Operations, .one `Corpus.Axler.Spaces, .one `Corpus.Axler.Subspaces,
    .one `Corpus.Axler.Ch2A, .one `Corpus.Axler.Ch2B, .one `Corpus.Axler.Ch2C,
    .one `Corpus.Axler.Lists, .one `Corpus.Axler.Ch3A, .one `Corpus.Axler.Ch3B,
    .one `Corpus.Axler.QuotientCarriers, .one `Corpus.Axler.QuotientSpaces,
    .one `Corpus.Axler.Ch3C, .one `Corpus.Axler.Ch3D, .one `Corpus.Axler.Ch3E,
    .one `Corpus.Axler.Ch3F, .one `Corpus.Axler.Maps, .one `Corpus.Axler.Ch4,
    .one `Corpus.Axler.Ch5A, .one `Corpus.Axler.Ch5B, .one `Corpus.Axler.Ch5C,
    .one `Corpus.Axler.Ch5D, .one `Corpus.Axler.Ch5E,
    .one `Corpus.Axler.InnerCarriers, .one `Corpus.Axler.Ch6A, .one `Corpus.Axler.Ch6B,
    .one `Corpus.Axler.Ch6C, .one `Corpus.Axler.Ch7A, .one `Corpus.Axler.Ch7B,
    .one `Corpus.Axler.Ch7C, .one `Corpus.Axler.Ch7D, .one `Corpus.Axler.Ch7E,
    .one `Corpus.Axler.Ch7F, .one `Corpus.Axler.PolynomialFactors,
    .one `Corpus.Axler.TriangularMatrices, .one `Corpus.Axler.Ch8A, .one `Corpus.Axler.Ch8B,
    .one `Corpus.Axler.Ch8C, .one `Corpus.Axler.Ch8D, .one `Corpus.Axler.Ch9A,
    .one `Corpus.Axler.Ch9B, .one `Corpus.Axler.Ch9C, .one `Corpus.Axler.Ch9D,
    .one `Corpus.Axler.Counterparts]
  -- Axler oleans are replayed byte for byte. A cached inspection winner can
  -- change a proof helper's name, and an rwa suggestion records the source path.
  leanOptions := textOptions ++ #[⟨`compass.justification.structural, "error"⟩,
    ⟨`compass.formula.proofs, true⟩, ⟨`compass.cache, ""⟩,
    ⟨`weak.linter.tacticAnalysis.rwaSuggestion, false⟩]

-- The complete F049 book builds with the release rules enabled.
lean_lib Corpus.F049 where
  roots := #[`Corpus.OpenAIMath.F049]
  globs := #[.one `Corpus.OpenAIMath.F049, .one `Corpus.OpenAIMath.F049Lemma21, .one `Corpus.OpenAIMath.F049Theorem11, .one `Corpus.OpenAIMath.F049Corollary12, .one `Corpus.OpenAIMath.F049AppendixA]
  leanOptions := textOptions ++ #[⟨`compass.justification.structural, "error"⟩,
    ⟨`compass.formula.proofs, true⟩]

-- Native frontend integration tests import the CLI implementation without its dispatch main.
-- Not a default target; tests/cli.sh builds and runs it.
lean_exe readerFrontendTest where
  root := `tests.ReaderFrontend
  supportInterpreter := true

-- Source ranges and actual proof inventory for scripts/certify_companion_pilot.py.
lean_exe certificateSource where
  root := `scripts.CertifyCompanion
  supportInterpreter := true

-- Exact certificate and elaborated-term comparison for annotation minimization.
lean_exe annotationOracle where
  root := `scripts.AnnotationOracle
  supportInterpreter := true

-- Paired CPU measurements of the production reader; no native-only public CLI switch.
lean_exe readerCpu where
  root := `scripts.ReaderCpu
  supportInterpreter := true

lean_lib Corpus.OpenAIMath.F132 where
  roots := #[`Corpus.OpenAIMath.F132]
  globs := #[.one `Corpus.OpenAIMath.F132,
    .one `Corpus.OpenAIMath.F132Introduction,
    .one `Corpus.OpenAIMath.F132Construction,
    .one `Corpus.OpenAIMath.F132Recurrences,
    .one `Corpus.OpenAIMath.F132Separation,
    .one `Corpus.OpenAIMath.F132Composition,
    .one `Corpus.OpenAIMath.F132Main,
    .one `Corpus.OpenAIMath.F132Support.Basic,
    .one `Corpus.OpenAIMath.F132Support.ComparisonSequences,
    .one `Corpus.OpenAIMath.F132Support.Composition,
    .one `Corpus.OpenAIMath.F132Support.Construction,
    .one `Corpus.OpenAIMath.F132Support.FiniteDepthError,
    .one `Corpus.OpenAIMath.F132Support.FixedCoordinates,
    .one `Corpus.OpenAIMath.F132Support.HammingBase,
    .one `Corpus.OpenAIMath.F132Support.InitialPredicates,
    .one `Corpus.OpenAIMath.F132Support.Iterates,
    .one `Corpus.OpenAIMath.F132Support.Labeling,
    .one `Corpus.OpenAIMath.F132Support.LabelingBounds,
    .one `Corpus.OpenAIMath.F132Support.LabelingConstraints,
    .one `Corpus.OpenAIMath.F132Support.LabelingEstimate,
    .one `Corpus.OpenAIMath.F132Support.LabelingEvents,
    .one `Corpus.OpenAIMath.F132Support.Model,
    .one `Corpus.OpenAIMath.F132Support.Or,
    .one `Corpus.OpenAIMath.F132Support.ParameterBounds,
    .one `Corpus.OpenAIMath.F132Support.PowerAmplification,
    .one `Corpus.OpenAIMath.F132Support.ProfileArithmetic,
    .one `Corpus.OpenAIMath.F132Support.QuantitativeProfiles,
    .one `Corpus.OpenAIMath.F132Support.Recursive,
    .one `Corpus.OpenAIMath.F132Support.RecursiveBlocks,
    .one `Corpus.OpenAIMath.F132Support.RecursiveCandidates,
    .one `Corpus.OpenAIMath.F132Support.RecursiveChildren,
    .one `Corpus.OpenAIMath.F132Support.RecursiveDefinitions,
    .one `Corpus.OpenAIMath.F132Support.RecursiveFailures,
    .one `Corpus.OpenAIMath.F132Support.RecursiveFlips,
    .one `Corpus.OpenAIMath.F132Support.RecursiveJointZero,
    .one `Corpus.OpenAIMath.F132Support.RecursiveOne,
    .one `Corpus.OpenAIMath.F132Support.RecursiveProfiles,
    .one `Corpus.OpenAIMath.F132Support.RecursiveRepair,
    .one `Corpus.OpenAIMath.F132Support.RecursiveSets,
    .one `Corpus.OpenAIMath.F132Support.RecursiveZero,
    .one `Corpus.OpenAIMath.F132Support.Reindex,
    .one `Corpus.OpenAIMath.F132Support.ScalarBounds,
    .one `Corpus.OpenAIMath.F132Support.SeparationArithmetic,
    .one `Corpus.OpenAIMath.F132Support.Tournament,
    .one `Corpus.OpenAIMath.F132Support.TournamentCounts,
    .one `Corpus.OpenAIMath.F132Support.TournamentCyclic,
    .one `Corpus.OpenAIMath.F132Support.Tower,
    .one `Corpus.OpenAIMath.F132Support.TowerProfiles]
  leanOptions := textOptions ++ #[⟨`compass.justification.structural, "error"⟩,
    ⟨`compass.formula.proofs, true⟩]
