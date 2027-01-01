import MovingHole.Long

/-! # The numbers of the text -/

open HoleLimits
namespace MovingHole

/-- The two maxima in the table of section 3, and that they are maxima. -/
theorem maxima : top 29 14 7 0 = 5999373865318 ∧ top 30 8 4 0 = 5987195720456 ∧ (∀ h < 30, ∀ p < 30, 29 < h + p ∨ top 29 14 h p ≤ 5999373865318) ∧
    ∀ h < 31, ∀ p < 31, 30 < h + p ∨ top 30 8 h p ≤ 5987195720456 := by decide +kernel

/-- The two sums of section 2, in millionths. -/
theorem sums : 29 * (4 * ka) + (2 * 64 - 4 * 29) * (kb + 3 * qq - 2 * ka) = 5.981637917804 ∧ 30 * (4 * ka) + (2 * 63 - 4 * 30) * (kb + 3 * qq - 2 * ka) = 5.969588772942 := by
  unfold ka kb qq; norm_num

end MovingHole
