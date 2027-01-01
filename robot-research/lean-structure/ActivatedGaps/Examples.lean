import ActivatedGaps.Main

/-!
# Controls
-/

namespace ActivatedGaps

/-- The ratios of the text, with `L`, `B`, `P`, `H`, `R` of `activated.txt`. -/
theorem ratios : let L : ℚ := 86472835657861; let B : ℚ := 80448382994211; let P : ℚ := 100000000000012; let H : ℚ := 74848515362352
    let R : ℚ := 12049375768083; let C := P - B - R
    C = 7502241237718 ∧ 2.510 < (6 * L - 5 * P) / C ∧ (6 * L - 5 * P) / C < 3 ∧ 4.313 < (5 * L - 4 * P) / C ∧ (5 * L - 4 * P) / C < 4.5 ∧
      0.707 < (7 * L - 6 * P) / C ∧ (7 * L - 6 * P) / C < 1 ∧ 0.2516 < (6 * L - 5 * P) / H ∧ 0.0512 < (6 * L - 5 * P - 2 * C) / H := by
  norm_num

/-- **Five picked sides is the limit of the forest argument**: the hexagon has six vertices in two classes, six edges and no four-cycle. -/
theorem hexagon : let K : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun k => k.1 ≠ k.2
    K.card = 6 ∧ ∀ a a' : Fin 3, a ≠ a' → ∀ b b', (a, b) ∈ K → (a', b) ∈ K → (a, b') ∈ K → (a', b') ∈ K → b = b' := by
  decide

/-- The common part in section 4 for intervals of lengths 1/2 and 3/4 of the line: 1/4, and nothing for 1/2 and 1/2. -/
theorem joint_example : max 0 (min (1 : ℚ) (2 * (1 / 4)) + min 1 (2 * (3 / 8)) - 1) = 1 / 4 ∧
    max 0 (min (1 : ℚ) (2 * (1 / 4)) + min 1 (2 * (1 / 4)) - 1) = 0 := by
  norm_num

/-- At four counted sides of which one is strong: `4 - 3/2 = 2.5 < 2.51`, excluded; two strong ones are not. -/
theorem at_four : (4 - 3 / 2 : ℚ) < 2.51 ∧ ¬(4 - 2 / 2 : ℚ) < 2.51 := by norm_num

end ActivatedGaps
