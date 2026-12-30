import TenRequired.Main
import SharedDegree.Main

/-! # The theorem in the form used by other libraries, and math-model 041 without a hypothesis -/

namespace TenRequired

open TriangleRules

/-- `Partial.ColourPrice 11`: every list of fewer than eleven bases on rays has a colouring. -/
theorem colourPrice : Partial.ColourPrice 11 := by
  intro V x F hx hF hc
  by_contra no
  refine ten_graph (orthGraph x) x F hx.ne_zero (fun v w h => h.2) hF (by omega) fun c h => ?_
  by_contra h'
  push Not at h'
  exact no ⟨c, fun a ha b hb ne e => h a ha b hb ⟨ne, e⟩, h'⟩

/-- **math-model 041**, now without a hypothesis: an uncolourable list of bases on at most 31 rays has a shared ray of
degree at least five. -/
theorem shared_five_31 : SharedDegree.SharedFive 31 := SharedDegree.shared_five colourPrice

/-- The same for Kochen-Specker systems. -/
theorem shared_system_31 : SharedDegree.SystemForm 31 := SharedDegree.system_31 colourPrice

end TenRequired
