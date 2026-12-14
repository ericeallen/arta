import Lean.Elab.ParseImportsFast

open Lean

/-- List the local oleans in the counter's import closure. The toolchain supplies the others. -/
def main (args : List String) : IO Unit := do
  let [source, objDir, output] := args
    | throw (IO.userError "expected a Lean source file, kernel object directory and output file")
  let sysroot ← findSysroot
  initSearchPath sysroot
  let libDir ← getLibDir sysroot
  let toolchainOLean (name : Name) := modToFilePath libDir name "olean"
  let header ← parseImports' (← IO.FS.readFile source) source
  -- Native initializers also reference private imports.
  let env ← importModules header.imports {} (level := .private)
  let mut oleans := #[]
  for name in env.header.moduleNames do
    let olean ← findOLean name
    if olean == modToFilePath objDir name "olean" then
      oleans := oleans.push olean
    else if olean != toolchainOLean name then
      throw (IO.userError s!"{source}: {name} resolved outside {objDir} and {libDir}: {olean}")
  for imp in header.imports do
    let olean ← findOLean imp.module
    unless olean == toolchainOLean imp.module || oleans.contains olean do
      throw (IO.userError s!"{source}: missing direct import {imp.module} in the local link set")
  if oleans.isEmpty then
    throw (IO.userError s!"{source}: empty local link set in {objDir}")
  IO.FS.withFile output .write fun out => do
    for olean in oleans do
      out.write (olean.toString.toUTF8.push 0)
