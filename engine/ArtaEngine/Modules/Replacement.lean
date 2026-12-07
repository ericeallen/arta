module
public import ArtaEngine.Modules.Manifest

public section
/-! Check the public records on both sides of a single chapter replacement.
The local kernel jobs separately justify the newly supplied implementation. -/
namespace ArtaEngine.Modules

/-- Positions in two independently verified closures. Retaining the equality of
the actual canonical records makes the authorization independent of hash collisions. -/
structure ReplacedInterface (before after : CheckedInterfaces) where
  private mk ::
  oldOwner : Fin before.chapters.size
  newOwner : Fin after.chapters.size
  sameInterface : before.chapters[oldOwner].canonicalBytes = after.chapters[newOwner].canonicalBytes

def CheckedInterfaces.replaceOwner (before after : CheckedInterfaces) (owner : ChapterId) :
    Except AdmissionError (ReplacedInterface before after) := do
  unless before.graph.subject.key == after.graph.subject.key &&
      before.chapters.size == after.chapters.size do throw (.refused "replacement changes the book or its closure")
  let locate (book : CheckedInterfaces) (id : ChapterId) : Except AdmissionError (Fin book.chapters.size) := do
    let some i := (Array.finRange book.chapters.size).find? (fun i => book.chapters[i].shape.id == id)
      | throw (.refused s!"replacement lacks chapter {id.book}.{id.chapter}")
    return i
  let i ← locate before owner
  let j ← locate after owner
  if same : before.chapters[i].canonicalBytes = after.chapters[j].canonicalBytes then
    for other in before.chapters do
      if other.shape.id == owner then continue
      let k ← locate after other.shape.id
      let current := after.chapters[k]
      unless current.shape.source.bytes == other.shape.source.bytes &&
          current.canonicalBytes == other.canonicalBytes do
        throw (.refused s!"replacement changes a second chapter: {other.shape.id.book}.{other.shape.id.chapter}")
    return ⟨i,j,same⟩
  else throw (.refused s!"replacement changes the interface of {owner.book}.{owner.chapter}")

end ArtaEngine.Modules
