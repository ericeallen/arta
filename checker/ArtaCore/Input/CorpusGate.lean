import ArtaCore.Input.Release

/-! Ask the release process about the named module without importing it. -/
open ArtaCore.Input

def main (names : List String) : IO Unit := do
  for spelling in names do
    try
      verifyCorpusModule spelling.toName
      throw <| IO.userError s!"unexpectedly admitted {spelling}"
    catch error =>
      unless (toString error).contains ("outside this release's checked corpus: " ++ spelling) do
        throw error
      IO.println s!"REFUSED/{spelling}: {error}"
