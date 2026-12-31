import TwoHoles.Runs29a

/-! # The second check, run by the kernel: 29 rays -/

namespace TwoHoles.Check
set_option maxRecDepth 100000
theorem sec29_01 : second false 7 22 1208 0 1 = true := by decide +kernel
theorem sec29_02 : second false 7 22 1208 0 2 = true := by decide +kernel
theorem sec29_03 : second false 7 22 1208 0 3 = true := by decide +kernel
theorem sec29_04 : second false 7 22 1208 0 4 = true := by decide +kernel
theorem sec29_05 : second false 7 22 1208 0 5 = true := by decide +kernel
theorem sec29_06 : second false 7 22 1208 0 6 = true := by decide +kernel
theorem sec29_07 : second false 7 22 1208 0 7 = true := by decide +kernel
theorem sec29_10 : second false 7 22 1208 1 0 = true := by decide +kernel
theorem sec29_11 : second false 7 22 1208 1 1 = true := by decide +kernel
theorem sec29_12 : second false 7 22 1208 1 2 = true := by decide +kernel
theorem sec29_13 : second false 7 22 1208 1 3 = true := by decide +kernel
theorem sec29_14 : second false 7 22 1208 1 4 = true := by decide +kernel
theorem sec29_15 : second false 7 22 1208 1 5 = true := by decide +kernel
theorem sec29_16 : second false 7 22 1208 1 6 = true := by decide +kernel
theorem sec29_20 : second false 7 22 1208 2 0 = true := by decide +kernel
theorem sec29_21 : second false 7 22 1208 2 1 = true := by decide +kernel
theorem sec29_22 : second false 7 22 1208 2 2 = true := by decide +kernel
theorem sec29_23 : second false 7 22 1208 2 3 = true := by decide +kernel
theorem sec29_24 : second false 7 22 1208 2 4 = true := by decide +kernel
theorem sec29_25 : second false 7 22 1208 2 5 = true := by decide +kernel
theorem sec29_30 : second false 7 22 1208 3 0 = true := by decide +kernel
theorem sec29_31 : second false 7 22 1208 3 1 = true := by decide +kernel
theorem sec29_32 : second false 7 22 1208 3 2 = true := by decide +kernel
theorem sec29_33 : second false 7 22 1208 3 3 = true := by decide +kernel
theorem sec29_34 : second false 7 22 1208 3 4 = true := by decide +kernel
theorem sec29_40 : second false 7 22 1208 4 0 = true := by decide +kernel
theorem sec29_41 : second false 7 22 1208 4 1 = true := by decide +kernel
theorem sec29_42 : second false 7 22 1208 4 2 = true := by decide +kernel
theorem sec29_43 : second false 7 22 1208 4 3 = true := by decide +kernel
theorem sec29_50 : second false 7 22 1208 5 0 = true := by decide +kernel
theorem sec29_51 : second false 7 22 1208 5 1 = true := by decide +kernel
theorem sec29_52 : second false 7 22 1208 5 2 = true := by decide +kernel
theorem sec29_60 : second false 7 22 1208 6 0 = true := by decide +kernel
theorem sec29_61 : second false 7 22 1208 6 1 = true := by decide +kernel
theorem sec29_70 : second false 7 22 1208 7 0 = true := by decide +kernel

lemma sec29 : ∀ a b : ℕ, a + b ≤ 7 → second false 7 22 1208 a b = true
  | 0, 0, _ => sec29_00
  | 0, 1, _ => sec29_01
  | 0, 2, _ => sec29_02
  | 0, 3, _ => sec29_03
  | 0, 4, _ => sec29_04
  | 0, 5, _ => sec29_05
  | 0, 6, _ => sec29_06
  | 0, 7, _ => sec29_07
  | 1, 0, _ => sec29_10
  | 1, 1, _ => sec29_11
  | 1, 2, _ => sec29_12
  | 1, 3, _ => sec29_13
  | 1, 4, _ => sec29_14
  | 1, 5, _ => sec29_15
  | 1, 6, _ => sec29_16
  | 2, 0, _ => sec29_20
  | 2, 1, _ => sec29_21
  | 2, 2, _ => sec29_22
  | 2, 3, _ => sec29_23
  | 2, 4, _ => sec29_24
  | 2, 5, _ => sec29_25
  | 3, 0, _ => sec29_30
  | 3, 1, _ => sec29_31
  | 3, 2, _ => sec29_32
  | 3, 3, _ => sec29_33
  | 3, 4, _ => sec29_34
  | 4, 0, _ => sec29_40
  | 4, 1, _ => sec29_41
  | 4, 2, _ => sec29_42
  | 4, 3, _ => sec29_43
  | 5, 0, _ => sec29_50
  | 5, 1, _ => sec29_51
  | 5, 2, _ => sec29_52
  | 6, 0, _ => sec29_60
  | 6, 1, _ => sec29_61
  | 7, 0, _ => sec29_70
  | 0, b + 8, h => absurd h (by omega)
  | 1, b + 7, h => absurd h (by omega)
  | 2, b + 6, h => absurd h (by omega)
  | 3, b + 5, h => absurd h (by omega)
  | 4, b + 4, h => absurd h (by omega)
  | 5, b + 3, h => absurd h (by omega)
  | 6, b + 2, h => absurd h (by omega)
  | 7, b + 1, h => absurd h (by omega)
  | a + 8, b, h => absurd h (by omega)

end TwoHoles.Check
