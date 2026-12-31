import FourTiesColour.LocalBounds
import FourTiesColour.Main

/-! # The statements of `Statement.lean`, without hypotheses -/

namespace FourTiesColour

/-- **There is no Kochen-Specker system on 29 rays whose bases are four bow-ties and three loose bases.** -/
theorem noSystem : NoSystem := noSystem_of localBounds

/-- **Four bow-ties and three loose bases always have a colouring.** -/
theorem hasColouring : HasColouring := hasColouring_of localBounds

/-- A smallest system with 29 rays and 11 bases does not have exactly three loose bases. -/
theorem notThreeLoose : NotThreeLoose := notThreeLoose_of localBounds

end FourTiesColour
