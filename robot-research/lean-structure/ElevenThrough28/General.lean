import ElevenThrough28.Main

/-!
# A form without a number of rays
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ElevenThrough28

open EndPrices TwoMoreLines
open EndpointCaps (Sh mem_Sh)

/-- **At most four centres**: in an uncolourable system with at most eleven bases, any number of rays, at most four rays lie in two bases. -/
theorem centres_le_four (K : ContactLimits) {V : Type} [Fintype V] {x : V → E} (S : Covered11 x) : (Sh (orthGraph x)).card ≤ 4 := by
  obtain ⟨c1, c2⟩ := counts (G := orthGraph x) S.flat
  have h : numShared (orthGraph x) = (Sh (orthGraph x)).card := by unfold numShared Sh; congr
  rw [S.eleven] at c2
  have := covered_card K S
  omega

/-- The other form of the theorem: an uncolourable system on at most 28 rays has at least twelve bases. -/
theorem twelve_bases (K : ContactLimits) {V : Type} [Fintype V] {x : V → E} (h : IsKS x) (hn : Fintype.card V ≤ 28) : 12 ≤ (bases (orthGraph x)).card := by
  by_contra h'
  have := (covered29 K x h (by omega)).trans (Finset.card_le_univ _)
  omega

end ElevenThrough28
