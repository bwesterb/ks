import TwoHoles.Second

/-! # The second check, run by the kernel: 30 rays -/

namespace TwoHoles.Check
set_option maxRecDepth 100000
theorem sec30_00 : second true 6 24 1200 0 0 = true := by decide +kernel
theorem sec30_01 : second true 6 24 1200 0 1 = true := by decide +kernel
theorem sec30_02 : second true 6 24 1200 0 2 = true := by decide +kernel
theorem sec30_03 : second true 6 24 1200 0 3 = true := by decide +kernel
theorem sec30_04 : second true 6 24 1200 0 4 = true := by decide +kernel
theorem sec30_05 : second true 6 24 1200 0 5 = true := by decide +kernel
theorem sec30_06 : second true 6 24 1200 0 6 = true := by decide +kernel
theorem sec30_10 : second true 6 24 1200 1 0 = true := by decide +kernel
theorem sec30_11 : second true 6 24 1200 1 1 = true := by decide +kernel
theorem sec30_12 : second true 6 24 1200 1 2 = true := by decide +kernel
theorem sec30_13 : second true 6 24 1200 1 3 = true := by decide +kernel
theorem sec30_14 : second true 6 24 1200 1 4 = true := by decide +kernel
theorem sec30_15 : second true 6 24 1200 1 5 = true := by decide +kernel
theorem sec30_20 : second true 6 24 1200 2 0 = true := by decide +kernel
theorem sec30_21 : second true 6 24 1200 2 1 = true := by decide +kernel
theorem sec30_22 : second true 6 24 1200 2 2 = true := by decide +kernel
theorem sec30_23 : second true 6 24 1200 2 3 = true := by decide +kernel
theorem sec30_24 : second true 6 24 1200 2 4 = true := by decide +kernel
theorem sec30_30 : second true 6 24 1200 3 0 = true := by decide +kernel
theorem sec30_31 : second true 6 24 1200 3 1 = true := by decide +kernel
theorem sec30_32 : second true 6 24 1200 3 2 = true := by decide +kernel
theorem sec30_33 : second true 6 24 1200 3 3 = true := by decide +kernel
theorem sec30_40 : second true 6 24 1200 4 0 = true := by decide +kernel
theorem sec30_41 : second true 6 24 1200 4 1 = true := by decide +kernel
theorem sec30_42 : second true 6 24 1200 4 2 = true := by decide +kernel
theorem sec30_50 : second true 6 24 1200 5 0 = true := by decide +kernel
theorem sec30_51 : second true 6 24 1200 5 1 = true := by decide +kernel
theorem sec30_60 : second true 6 24 1200 6 0 = true := by decide +kernel

lemma sec30 : ∀ a b : ℕ, a + b ≤ 6 → second true 6 24 1200 a b = true
  | 0, 0, _ => sec30_00
  | 0, 1, _ => sec30_01
  | 0, 2, _ => sec30_02
  | 0, 3, _ => sec30_03
  | 0, 4, _ => sec30_04
  | 0, 5, _ => sec30_05
  | 0, 6, _ => sec30_06
  | 1, 0, _ => sec30_10
  | 1, 1, _ => sec30_11
  | 1, 2, _ => sec30_12
  | 1, 3, _ => sec30_13
  | 1, 4, _ => sec30_14
  | 1, 5, _ => sec30_15
  | 2, 0, _ => sec30_20
  | 2, 1, _ => sec30_21
  | 2, 2, _ => sec30_22
  | 2, 3, _ => sec30_23
  | 2, 4, _ => sec30_24
  | 3, 0, _ => sec30_30
  | 3, 1, _ => sec30_31
  | 3, 2, _ => sec30_32
  | 3, 3, _ => sec30_33
  | 4, 0, _ => sec30_40
  | 4, 1, _ => sec30_41
  | 4, 2, _ => sec30_42
  | 5, 0, _ => sec30_50
  | 5, 1, _ => sec30_51
  | 6, 0, _ => sec30_60
  | 0, b + 7, h => absurd h (by omega)
  | 1, b + 6, h => absurd h (by omega)
  | 2, b + 5, h => absurd h (by omega)
  | 3, b + 4, h => absurd h (by omega)
  | 4, b + 3, h => absurd h (by omega)
  | 5, b + 2, h => absurd h (by omega)
  | 6, b + 1, h => absurd h (by omega)
  | a + 7, b, h => absurd h (by omega)

end TwoHoles.Check
