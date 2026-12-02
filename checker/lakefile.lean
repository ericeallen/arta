import Lake
open Lake DSL

package arta where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, false⟩
  ]

require "leanprover-community" / "mathlib" @ git "v4.33.0"
require artaSemantics from "correspondence"

@[default_target]
lean_lib ArtaReader where
  precompileModules := true

lean_lib ArtaCliLib where
  roots := #[`ArtaCli]

@[default_target]
lean_exe arta where
  root := `ArtaMain
  supportInterpreter := true

-- Only the chapters in the checked corpus may supply theorem headings.
lean_lib Corpus.Axler where
  globs := #[
    .one `Corpus.Axler.Counterparts,
    .one `Corpus.Axler.Ch1B,
    .one `Corpus.Axler.Ch1C,
    .one `Corpus.Axler.Ch2A,
    .one `Corpus.Axler.Ch2B,
    .one `Corpus.Axler.Ch2C,
    .one `Corpus.Axler.Ch3A,
    .one `Corpus.Axler.Ch3B,
    .one `Corpus.Axler.Ch3C,
    .one `Corpus.Axler.Ch3D,
    .one `Corpus.Axler.Ch3E,
    .one `Corpus.Axler.Ch3F,
    .one `Corpus.Axler.Ch4,
    .one `Corpus.Axler.Ch5A,
    .one `Corpus.Axler.Ch5B,
    .one `Corpus.Axler.Ch5C,
    .one `Corpus.Axler.Ch6A,
    .one `Corpus.Axler.Ch6B,
    .one `Corpus.Axler.Identifications,
    .one `Corpus.Axler.InnerCarriers,
    .one `Corpus.Axler.Lists,
    .one `Corpus.Axler.Operations,
    .one `Corpus.Axler.QuotientCarriers,
    .one `Corpus.Axler.Scalars,
    .one `Corpus.Axler.Spaces,
    .one `Corpus.Axler.Subspaces]
  leanOptions := #[⟨`arta.justification.structural, "error"⟩, ⟨`arta.formula.proofs, true⟩]

-- The checker's proof driver and the fresh processes used to read a heading.
@[default_target]
lean_lib ArtaCore where
  leanOptions := #[⟨`maxHeartbeats, 1000000⟩]

lean_lib ArtaHeadingFixtures where
  roots := #[`ArtaCore.Input.HeadingScopeBase, `ArtaCore.Input.HeadingScopeDeclarative,
    `ArtaCore.Input.HeadingScopeLater,
    `ArtaCore.Input.HeadingLocalScope, `ArtaCore.Input.HeadingScopeLaterDeclarative,
    `ArtaCore.Input.HeadingLocalScopeDeclarative, `HeadingScopeFixtures.Same, `HeadingScopeFixtures.Declarative,
    `HeadingScopeFixtures.Full, `HeadingScopeFixtures.FullDeclarative]
