import ArtaReader
import HeadingScopeFixtures.Same

namespace HeadingScopeFixtures

/-- The same native theorem with ArtaReader's declaration elaborators in scope. -/
theorem fullArtaPick : picked = picked := rfl

end HeadingScopeFixtures
