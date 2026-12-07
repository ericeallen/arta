module

/-! The closer frame limits, rendered by engine/closer/limits.py from their one table,
engine/closer/sandbox/frame_limits.h. Edit the table, not this file: the trusted build and the
worker's build refuse a rendering that is not current. -/
public section
namespace ArtaEngine.Closer.Frame

/-- The largest payload of a request frame, in bytes (`ARTA_MAX_REQUEST`). -/
def requestLimit : Nat := 67108864

/-- The largest payload of a reply frame, in bytes (`ARTA_MAX_REPLY`), whether the reply comes from
a launcher or is read back from a record. -/
def replyLimit : Nat := 67108864

end ArtaEngine.Closer.Frame
