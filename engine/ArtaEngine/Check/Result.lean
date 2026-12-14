module
public import ArtaEngine.Core.Types
public import ArtaEngine.Check.Verdict

public section
namespace ArtaEngine.Check
open ArtaEngine.Core

/-- The one function from Core's `Result` to a verdict: it forgets the value and the cause, and
keeps the class the producer decided. -/
def Result.verdict {α : Type} : Core.Result α → Verdict
  | .ok _ => .accepted
  | .refused _ => .refused
  | .unavailable _ => .noVerdict

end ArtaEngine.Check
