module
public import Lean.Data.NameMap

/-! Build-only policy shared by the source and compiled ownership checks. -/
public section
open Lean
namespace ArtaSealRegistry

structure Entry where
  typeName : Name
  owner : Name
  friends : List Name := []

def Entry.allows (entry : Entry) (client : Name) : Bool :=
  client == entry.owner || entry.friends.contains client

def core := `ArtaEngine.Core

private def coreType (name owner : Name) (friends : List Name := []) : Entry :=
  ⟨core ++ name, core ++ owner, friends.map (core ++ ·)⟩

-- Adding a friend changes the Core API and requires the same review.
def entries : List Entry := [
  ⟨`ArtaEngine.InputName, `ArtaEngine.InputName, []⟩,
  ⟨`ArtaEngine.Closer.Bracket, `ArtaEngine.Closer.Call, []⟩,
  ⟨`ArtaEngine.Closer.FixedPremises, `ArtaEngine.Closer.Call, []⟩,
  ⟨`ArtaEngine.Closer.Fact, `ArtaEngine.Closer.Call, []⟩,
  ⟨`ArtaEngine.Closer.Catalog, `ArtaEngine.Closer.Call, []⟩,
  ⟨`ArtaEngine.Closer.Dispatch.Slot, `ArtaEngine.Closer.Dispatch, []⟩,
  ⟨`ArtaEngine.Closer.WitnessBlock, `ArtaEngine.Closer.View, []⟩,
  ⟨`ArtaEngine.HelperProjection.Projection, `ArtaEngine.HelperProjection, []⟩,
  ⟨`ArtaEngine.Closer.RecordSite, `ArtaEngine.Closer.RecordSite, []⟩,
  ⟨`ArtaEngine.Closer.PreparedRows, `ArtaEngine.Closer.Prepare, []⟩,
  ⟨`ArtaEngine.Closer.Choices, `ArtaEngine.Closer.Choices, []⟩,
  ⟨`ArtaEngine.Rules.Citations, `ArtaEngine.Rules.Brackets, []⟩,
  ⟨`ArtaEngine.Rules.CloserFrame, `ArtaEngine.Rules.Signature, []⟩,
  ⟨`ArtaEngine.Rules.Conversion, `ArtaEngine.Rules.Reading, []⟩,
  ⟨`ArtaEngine.Rules.Derivation, `ArtaEngine.Rules.Derivation, []⟩,
  ⟨`ArtaEngine.Rules.Evident.Layout, `ArtaEngine.Rules.EvidentChoices, []⟩,
  ⟨`ArtaEngine.Rules.Language, `ArtaEngine.Rules.Reason, []⟩,
  ⟨`ArtaEngine.Rules.ReadInterpreter, `ArtaEngine.Rules.Reading, []⟩,
  ⟨`ArtaEngine.Rules.Reader, `ArtaEngine.Rules.Reading, []⟩,
  ⟨`ArtaEngine.Rules.RuleData, `ArtaEngine.Rules.Signature, []⟩,
  ⟨`ArtaEngine.Rules.RuleInterpreter, `ArtaEngine.Rules.Derivation, []⟩,
  ⟨`ArtaEngine.Rules.TupleView, `ArtaEngine.Rules.Signature, []⟩,
  ⟨`ArtaEngine.Rules.Sealed, `ArtaEngine.Rules.Reading, []⟩,
  ⟨`ArtaEngine.Rules.Supplied, `ArtaEngine.Rules.Reading, []⟩,
  coreType `Work `Types, coreType `BinderId `Types [`Term],
  coreType `Ident `Types,
  coreType `Global `Types, coreType `FormulaOrigin `Types,
  coreType `Tm `Term [`Codec], coreType `Goal `Term,
  coreType `Ctx `Term, coreType `Formation `Term [`Adapter],
  coreType `Digest `Digest, coreType `Source `Source, coreType `Artifact `Source, coreType `Pin `Source,
  coreType `Foundation `Interface, coreType `HostExport `Interface,
  coreType `Codec.ViewEntries `Codec, coreType `ExtensionBatch `Adapter, coreType `WitnessTerm `Adapter, coreType `ForwardClaim `Adapter,
  ⟨core ++ `Codec.Encoded, core ++ `Codec, [`ArtaEngine.Closer.RequestPipe]⟩,
  -- CORE-3-0's rows, one per line in type order.
  coreType `Arena `Arena [`Codec, `Compare, `Interface],
  coreType `Frozen `Types [`Interface],
  coreType `Inclusion `Types,
  coreType `Extension `Extension [`Adapter],
  coreType `GeneratedSite `Extension,
  coreType `HeadingSite `Extension,
  coreType `Kernel `Adapter,
  coreType `Proposal `Adapter,
  coreType `Reduction `Term [`Codec],
  coreType `ViewPrefix `Adapter,
  ⟨`ArtaEngine.Closer.Wire.DecodedWitness, `ArtaEngine.Closer.Wire.Rows, []⟩,
  -- A checked page: only the readback makes the first, and only publication the second.
  ⟨`ArtaEngine.StatementPage.CheckedEditions, `ArtaEngine.StatementPage, []⟩,
  ⟨`ArtaEngine.StatementPage.Published, `ArtaEngine.StatementPage.Publish, []⟩,
  ⟨`ArtaEngine.Check.Book.Fixed, `ArtaEngine.Check.Book, []⟩,
  -- The one public result: only stopped and completed make one.
  ⟨`ArtaEngine.Check.FinalRecord, `ArtaEngine.Check.FinalRecord, []⟩,
  -- A rules audit: only pass and fail make one, and fail gives a blank reason a diagnostic.
  ⟨`ArtaEngine.Check.Audit, `ArtaEngine.Check.FinalRecord, []⟩,
  ⟨`ArtaEngine.Check.Passed, `ArtaEngine.Check.FinalRecord, []⟩,
  -- An input's path, bytes and digest from one read: only snapshot makes one.
  ⟨`ArtaEngine.Check.Snapshot, `ArtaEngine.Check.Kernel, []⟩,
  -- The replayed solution's path and digest from one write: only retain makes one.
  ⟨`ArtaEngine.Check.SolutionExport, `ArtaEngine.Check.Kernel, []⟩]

def friend (client owner : Name) : Bool :=
  client == owner || entries.any fun e => e.owner == owner && e.friends.contains client

def forbidsPrivateImport (client owner : Name) : Bool :=
  (core.isPrefixOf owner || entries.any (·.owner == owner)) && !friend client owner

end ArtaSealRegistry
