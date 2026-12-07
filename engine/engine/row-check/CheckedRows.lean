module
public import CheckedInput
public import ArtaReader.Stream

public section
open ArtaReader

private def checked (h c s : String) (inv host : Option String) : IO UInt32 := do
  let startup ← try
    ReaderInput.check h c s (inv.map System.FilePath.mk) (host.map System.FilePath.mk)
  catch e => pure (.noVerdict e.toString)
  match startup with
  | .checked data =>
    -- Once serving, stdout contains only replies to requests.
    try
      serve data.sigs data.definition
      return 0
    catch e =>
      IO.eprintln e
      return 2
  | .refused e => IO.eprintln e; IO.println "refused"; return 1
  | .noVerdict e => IO.eprintln e; IO.println "no verdict"; return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | [h, c, s] => checked h c s none none
  | [h, c, s, i] => checked h c s (some i) none
  | ["--host", host, h, c, s] => checked h c s none (some host)
  | ["--host", host, h, c, s, i] => checked h c s (some i) (some host)
  | _ => throw (.userError "usage: arta-checked-rows [--host HOST] HEADINGS CHALLENGE SOLUTION [INVENTORY]")
