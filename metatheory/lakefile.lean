import Lake
open Lake DSL

package «arta-metatheory» where
  version := v!"0.1.0"
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib Arta where
  globs := #[.one `Arta, .submodules `Arta]

/-- The contract has a model and forbids the former contradiction. -/
@[default_target]
lean_lib ArtaHostTest where
  globs := #[.submodules `ArtaHostTest]

/-- Compare the two elaborated packages, including each rule and theorem statement. -/
@[default_target]
target compareCalculus pkg : Unit := do
  let some lib := pkg.findLeanLib? `Arta | error "missing Arta library"
  (← lib.fetch).mapM fun _ =>
    proc {cmd := "sh", args := #["comparison/check.sh"], cwd := pkg.dir}

/-- Both targets use the same printer. The check writes its fresh output to a temporary directory. -/
private def renderRules (pkg : Package) (check : Bool) : FetchM (Job Unit) := do
  let some lib := pkg.findLeanLib? `Arta | error "missing Arta library"
  (← lib.fetch).mapM fun _ => do
    proc {cmd := "lake", args := #["env", "lean", "-DwarningAsError=true", "scripts/Print.lean"],
          env := #[("ARTA_CHECK_GENERATED", if check then "1" else "0")], cwd := pkg.dir}
    proc {cmd := "python3", args := #["scripts/check_release_paths.py"], cwd := pkg.dir}

target printRules pkg : Unit := renderRules pkg false

@[default_target]
target checkGenerated pkg : Unit := renderRules pkg true
