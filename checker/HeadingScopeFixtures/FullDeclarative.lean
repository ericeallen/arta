import ArtaReader
import HeadingScopeFixtures.Declarative

namespace HeadingScopeFixtures

/-- The same native theorem with ArtaReader's declaration elaborators in scope. -/
theorem fullArtaPick : picked = picked := rfl

end HeadingScopeFixtures
