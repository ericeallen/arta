import Lake
open Lake DSL

package arta where
  -- Books and reader extensions rely on Lean's full, transitive import visibility.
  allowNonModules := true
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, false⟩
  ]

require "leanprover-community" / "mathlib" @ git "v4.36.0"
require artaSemantics from "correspondence"

@[default_target]
lean_lib ArtaRender where
  roots := #[`ArtaRender.Document]

lean_lib ArtaEngineDigest where
  srcDir := "../engine"
  roots := #[`ArtaEngine.Modules.Digest]

@[default_target]
lean_lib ArtaReader where
  precompileModules := true

lean_lib ArtaCliLib where
  roots := #[`ArtaCli, `ArtaCli.RenderDocument]

-- What Lean's library cannot do: give a report standard output to itself.
target reportChannel (pkg : NPackage __name__) : System.FilePath := do
  buildLeanO (pkg.buildDir / "report_channel.o") (← inputTextFile <| pkg.dir / "report_channel.c")
    (traceArgs := #["-O3", "-DNDEBUG"])

@[default_target]
lean_exe «arta-lean» where
  root := `ArtaMain
  supportInterpreter := true
  moreLinkObjs := #[reportChannel]

-- The indexed reader selects its heading inputs separately in release-corpus.tsv.
def bookOptions : Array LeanOption :=
  #[⟨`arta.justification.structural, "error"⟩, ⟨`arta.formula.proofs, true⟩]

@[default_target]
lean_lib Corpus.Axler.Chapters1To6 where
  leanOptions := bookOptions

lean_lib Corpus.Axler where
  globs := #[.andSubmodules `Corpus.Axler]
  leanOptions := bookOptions

lean_lib Corpus.LinearAlgebraAndSequences where
  globs := #[.submodules `Corpus.LinearAlgebraAndSequences]
  leanOptions := bookOptions

lean_lib Corpus.OpenAIMath where
  globs := #[.submodules `Corpus.OpenAIMath]
  leanOptions := bookOptions

-- Lake cannot infer these dependencies from the proof driver's include_str expressions.
input_file releaseCorpus where
  path := "ArtaCore/Input/release-corpus.tsv"

input_file corpusVerifier where
  path := "ArtaCore/Input/check_corpus.py"

input_file releaseDependencyPins where
  path := "lake-manifest.json"

input_file headingReplaySource where
  path := "ArtaCore/Input/CheckHeadingBuild.lean"

input_file releaseTheorems where
  path := "ArtaCore/Examples/release-theorems.tsv"

input_file corpusCounterparts where
  path := "Corpus/Axler/Counterparts.lean"

-- The checker's proof driver and the fresh processes used to read a heading.
@[default_target]
lean_lib ArtaCore where
  needs := #[releaseCorpus, corpusVerifier, releaseDependencyPins, headingReplaySource,
    releaseTheorems, corpusCounterparts]
  leanOptions := #[⟨`maxHeartbeats, 1000000⟩]

lean_lib ArtaHeadingFixtures where
  roots := #[`ArtaCore.Input.HeadingScopeBase, `ArtaCore.Input.HeadingScopeDeclarative,
    `ArtaCore.Input.HeadingScopeLater,
    `ArtaCore.Input.HeadingLocalScope, `ArtaCore.Input.HeadingScopeLaterDeclarative,
    `ArtaCore.Input.HeadingLocalScopeDeclarative, `HeadingScopeFixtures.Same, `HeadingScopeFixtures.Declarative,
    `HeadingScopeFixtures.Full, `HeadingScopeFixtures.FullDeclarative]
