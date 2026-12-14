import Lake
open Lake DSL

/-! # Trusted runtime Lake package (`artaRuntime`)

Define the Lake targets for `ArtaEngine` and `ArtaReader` and gate both libraries behind
`trustedRuntime`, which invokes `python3 -m engine.runtime.build` over the exact module list Lake
resolves. Because `trustedRuntime` is a `needs` prerequisite of both libraries, building even one
module runs the full source, ownership, choice, traversal, and native link audits first.
-/

package artaRuntime where
  allowNonModules := true
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

-- Gate the exact set of modules Lake assigns to the trusted library, even when a
-- consumer builds a single olean. The native link uses an isolated import path.
target trustedRuntime pkg : Unit := do
  let some lib := pkg.findLeanLib? `ArtaEngine | error "missing ArtaEngine library"
  let some reader := pkg.findLeanLib? `ArtaReader | error "missing ArtaReader library"
  let mods := (← lib.getModuleArray) ++ (← reader.getModuleArray)
  Job.async do
    proc {cmd := "python3", args := #["-m", "engine.runtime.build"] ++ mods.map (·.name.toString),
          cwd := some (pkg.dir / "../..")}

@[default_target]
lean_lib ArtaEngine where
  srcDir := "../.."
  needs := #[trustedRuntime]
  globs := #[.submodules `ArtaEngine]

-- The fixed reader uses implicit telescope indices. Its pure library and native
-- executable compile the same files with the reader's existing settings.
lean_lib ArtaReader where
  srcDir := "../reader"
  needs := #[trustedRuntime]
  roots := #[`ArtaReader.Scoped, `ArtaReader.Unicode, `ArtaReader.Lexicon, `ArtaReader.SourceText,
             `ArtaReader.Tokens, `ArtaReader.Term, `ArtaReader.Key, `ArtaReader.Canonical,
             `ArtaReader.Meet, `ArtaReader.Export, `ArtaReader.World, `ArtaReader.RangeFormation,
             `ArtaReader.Precedence, `ArtaReader.Template, `ArtaReader.BookPattern, `ArtaReader.Notation, `ArtaReader.Insertion,
             `ArtaReader.Grammar, `ArtaReader.Admission,
             `ArtaReader.Parser, `ArtaReader.Ranges, `ArtaReader.Patterns,
             `ArtaReader.RangeObligations, `ArtaReader.RangeReading, `ArtaReader.Elaborate, `ArtaReader.Grouped, `ArtaReader.Input,
             `ArtaReader.BookInput, `ArtaReader.InstancePaths,
             `ArtaReader.RowAdmission, `ArtaReader.MatchRow, `ArtaReader.Resolve, `ArtaReader.RowShape,
             `ArtaReader.RowSource, `ArtaReader.RowOverlap, `ArtaReader.RegisterRows]
  leanOptions := #[⟨`autoImplicit, true⟩, ⟨`relaxedAutoImplicit, true⟩]
