import ArtaModules.Inert

/-! Conditional evidence for one displacement or incompatible reading. The
linker's independent inventory supplies the formation and candidate for the
same directed comparison. This worker checks exactly those two records. -/
namespace ArtaModules
open ConLeche ConLeche.Cached ConLeche.Modular

structure ProbeInventory where
  private mk ::
  formation : Declaration
  candidate : Declaration
  name : Name

/-- One decoder for the reference records emitted for both kernel tiers. -/
def ProbeInventory.read (wire : ByteArray) : Check ProbeInventory := do
  let parsed ← (Frontend.parseBytes wire).mapError fun _ => .internal "malformed comparison inventory"
  let #[formed@(.defnDecl f _ _), probe@(.thmDecl t _)] := parsed.decls
    | throw (.internal "expected one formation followed by one probe theorem")
  if f.name == t.name then throw (.internal "probe and formation have the same name")
  return ⟨formed, probe, t.name⟩

private def finalJob (c : BoundChapter) (candidate : Declaration) : Except CheckError Unit :=
  let records := c.context ++ c.own
  recordJob .verified natOpPinSets maxNatSizeDefault none
    (buildIndex (records.push candidate)).freeze records.size candidate

/-- A verified prefix ended with exactly the required formation and one
specific appended record failed its theorem type check. -/
structure RejectedProbe (checked : CheckedDevelopment) (site : Fin checked.chapters.size)
    (p : ProbeInventory) : Prop where
  formed : checked.chapters[site].own.back? = some p.formation
  mismatch : finalJob checked.chapters[site] p.candidate =
    .error (.invalid s!"type mismatch in theorem {p.name}")

def checkNegative (checked : CheckedDevelopment) (site : Fin checked.chapters.size)
    (p : ProbeInventory) (wire : ByteArray) : Check (PLift (RejectedProbe checked site p)) := do
  let c := checked.chapters[site]
  let parsed ← (Frontend.parseBytes wire).mapError fun _ => .internal "malformed negative probe"
  unless parsed.decls == #[p.candidate] do throw (.internal "negative probe differs from its inventory")
  if formed : c.own.back? = some p.formation then
    if (c.context ++ c.own).any (fun d => (declNames d).contains p.name) then
      throw (.internal "probe name is already present")
    match ran : finalJob c p.candidate with
    | .ok () => throw (.invalid "the proposed negative comparison succeeded")
    | .error (.invalid msg) =>
      if eq : msg = s!"type mismatch in theorem {p.name}" then
        return ⟨⟨formed, by simpa only [eq] using ran⟩⟩
      else throw (.internal s!"unexpected negative probe rejection: {msg}")
    | .error e => throw (.internal s!"negative probe did not establish a mismatch: {e}")
  else throw (.internal "verified prefix does not end with the inventoried formation")

end ArtaModules
