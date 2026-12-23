-- SPDX-FileCopyrightText: 2026 Eric Allen
-- SPDX-License-Identifier: Apache-2.0
import Lake

open Lake Lean System

private def checkArtifact (path : FilePath) (artifact : ArtifactDescr) : IO Unit := do
  unless (← computeBinFileHash path) == artifact.hash do
    throw <| IO.userError s!"artifact differs from the Lake trace: {path}"

private def recordedOutputs (trace : FilePath) : IO Json := do
  let metadata ← IO.ofExcept (BuildMetadata.parse (← IO.FS.readFile trace))
  let some outputs := metadata.outputs?
    | throw <| IO.userError s!"no recorded outputs in {trace}"
  return outputs

private def isNativeLibrary (path : FilePath) : Bool :=
  path.extension == some "dylib" || path.extension == some "so" || path.extension == some "dll"

private def checkNativeLibrary (path : FilePath) : IO Unit := do
  let recorded ← recordedOutputs (path.addExtension "trace")
  let artifact : ArtifactDescr ← IO.ofExcept (fromJson? recorded)
  checkArtifact path artifact

def main : IO Unit := do
  let some searchPath ← IO.getEnv "LEAN_PATH"
    | throw <| IO.userError "Lake did not supply a Lean search path"
  let toolchain ← IO.FS.realPath (← Lean.getLibDir (← Lean.findSysroot))
  let mut checked := 0
  for root in SearchPath.parse searchPath do
    if !(← root.isDir) then continue
    if (← IO.FS.realPath root) == toolchain then continue
    -- Lake places module libraries in lib/lean and package libraries in lib.
    if let some lib := root.parent then
      for entry in ← lib.readDir do
        if isNativeLibrary entry.path then
          checkNativeLibrary entry.path
    for path in ← root.walkDir do
      if isNativeLibrary path then
        checkNativeLibrary path
      if path.extension != some "olean" then continue
      let recorded ← recordedOutputs (path.withExtension "trace")
      let outputs : ModuleOutputDescrs ← IO.ofExcept (fromJson? recorded)
      checkArtifact path outputs.olean
      for (extension, artifact) in [
          ("olean.server", outputs.oleanServer?), ("olean.private", outputs.oleanPrivate?),
          ("ir.sig", outputs.irSig?), ("ir", outputs.ir?)] do
        if let some artifact := artifact then
          checkArtifact (path.withExtension extension) artifact
      checked := checked + 1
  if checked == 0 then
    throw <| IO.userError "Lake supplied no built modules"
  IO.println (toJson checked).compress
