import StrongLinks.NinthData

/-! # The integer checks of `Ninth.lean`, done by the kernel in 48 pieces (so that little memory is needed) -/

namespace StrongLinks

set_option maxRecDepth 100000

theorem s0_0 : stepOK 0 0 = true := by decide +kernel
theorem s0_1 : stepOK 0 1 = true := by decide +kernel
theorem s0_2 : stepOK 0 2 = true := by decide +kernel
theorem s0_3 : stepOK 0 3 = true := by decide +kernel
theorem s0_4 : stepOK 0 4 = true := by decide +kernel
theorem s0_5 : stepOK 0 5 = true := by decide +kernel
theorem s0_6 : stepOK 0 6 = true := by decide +kernel
theorem s0_7 : stepOK 0 7 = true := by decide +kernel
theorem s0_8 : stepOK 0 8 = true := by decide +kernel
theorem s0_9 : stepOK 0 9 = true := by decide +kernel
theorem s0_10 : stepOK 0 10 = true := by decide +kernel
theorem s0_11 : stepOK 0 11 = true := by decide +kernel
theorem s0_12 : stepOK 0 12 = true := by decide +kernel
theorem s0_13 : stepOK 0 13 = true := by decide +kernel
theorem s0_14 : stepOK 0 14 = true := by decide +kernel
theorem s0_15 : stepOK 0 15 = true := by decide +kernel
theorem s0_16 : stepOK 0 16 = true := by decide +kernel
theorem s0_17 : stepOK 0 17 = true := by decide +kernel
theorem s0_18 : stepOK 0 18 = true := by decide +kernel
theorem s0_19 : stepOK 0 19 = true := by decide +kernel
theorem s0_20 : stepOK 0 20 = true := by decide +kernel
theorem s0_21 : stepOK 0 21 = true := by decide +kernel
theorem s0_22 : stepOK 0 22 = true := by decide +kernel
theorem s0_23 : stepOK 0 23 = true := by decide +kernel
theorem s1_0 : stepOK 1 0 = true := by decide +kernel
theorem s1_1 : stepOK 1 1 = true := by decide +kernel
theorem s1_2 : stepOK 1 2 = true := by decide +kernel
theorem s1_3 : stepOK 1 3 = true := by decide +kernel
theorem s1_4 : stepOK 1 4 = true := by decide +kernel
theorem s1_5 : stepOK 1 5 = true := by decide +kernel
theorem s1_6 : stepOK 1 6 = true := by decide +kernel
theorem s1_7 : stepOK 1 7 = true := by decide +kernel
theorem s1_8 : stepOK 1 8 = true := by decide +kernel
theorem s1_9 : stepOK 1 9 = true := by decide +kernel
theorem s1_10 : stepOK 1 10 = true := by decide +kernel
theorem s1_11 : stepOK 1 11 = true := by decide +kernel
theorem s1_12 : stepOK 1 12 = true := by decide +kernel
theorem s1_13 : stepOK 1 13 = true := by decide +kernel
theorem s1_14 : stepOK 1 14 = true := by decide +kernel
theorem s1_15 : stepOK 1 15 = true := by decide +kernel
theorem s1_16 : stepOK 1 16 = true := by decide +kernel
theorem s1_17 : stepOK 1 17 = true := by decide +kernel
theorem s1_18 : stepOK 1 18 = true := by decide +kernel
theorem s1_19 : stepOK 1 19 = true := by decide +kernel
theorem s1_20 : stepOK 1 20 = true := by decide +kernel
theorem s1_21 : stepOK 1 21 = true := by decide +kernel
theorem s1_22 : stepOK 1 22 = true := by decide +kernel
theorem s1_23 : stepOK 1 23 = true := by decide +kernel

theorem steps (m : Fin 2) (n : ℕ) (h : n < 24) : stepOK m n = true := by
  fin_cases m <;> interval_cases n
  exacts [s0_0, s0_1, s0_2, s0_3, s0_4, s0_5, s0_6, s0_7, s0_8, s0_9, s0_10, s0_11, s0_12, s0_13, s0_14, s0_15, s0_16, s0_17, s0_18, s0_19, s0_20, s0_21, s0_22, s0_23, s1_0, s1_1, s1_2, s1_3, s1_4, s1_5, s1_6, s1_7, s1_8, s1_9, s1_10, s1_11, s1_12, s1_13, s1_14, s1_15, s1_16, s1_17, s1_18, s1_19, s1_20, s1_21, s1_22, s1_23]

/-- The list is the table of coordinates. -/
theorem rows_eq (m : Fin 2) : rows m = (List.finRange 24).map fun n => (coord m n 0, coord m n 1, coord m n 2) := by
  fin_cases m <;> decide +kernel

end StrongLinks
