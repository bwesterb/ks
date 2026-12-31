import FiveMoreRays.RunB0
import FiveMoreRays.RunB1
import FiveMoreRays.RunB2
import FiveMoreRays.RunB3
import FiveMoreRays.RunB4
import FiveMoreRays.RunB5
import FiveMoreRays.RunB6

/-! Written by `py/genrun.py`: the pieces of the search put together. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem nodeB : node syB openB startB = true := by decide +kernel
theorem lengthB : firstB.length = 65 := by decide +kernel
theorem cB_0 : ∀ j < (ls1 syB startB firstB 0).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 0 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 0).length 84 = true := by decide +kernel
  intro j hj
  have h : j < 84 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pB_0_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pB_0_13⟩ else
  if h28 : j < 46 then exact ⟨28, 18, by omega, by omega, pB_0_28⟩ else
  if h46 : j < 72 then exact ⟨46, 26, by omega, by omega, pB_0_46⟩ else
  exact ⟨72, 12, by omega, by omega, pB_0_72⟩
theorem cB_1 : ∀ j < (ls1 syB startB firstB 1).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 1 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 1).length 83 = true := by decide +kernel
  intro j hj
  have h : j < 83 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pB_1_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pB_1_13⟩ else
  if h28 : j < 47 then exact ⟨28, 19, by omega, by omega, pB_1_28⟩ else
  if h47 : j < 75 then exact ⟨47, 28, by omega, by omega, pB_1_47⟩ else
  exact ⟨75, 8, by omega, by omega, pB_1_75⟩
theorem cB_2 : ∀ j < (ls1 syB startB firstB 2).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 2 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 2).length 82 = true := by decide +kernel
  intro j hj
  have h : j < 82 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pB_2_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pB_2_13⟩ else
  if h28 : j < 47 then exact ⟨28, 19, by omega, by omega, pB_2_28⟩ else
  exact ⟨47, 35, by omega, by omega, pB_2_47⟩
theorem cB_3 : ∀ j < (ls1 syB startB firstB 3).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 3 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 3).length 81 = true := by decide +kernel
  intro j hj
  have h : j < 81 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pB_3_0⟩ else
  if h13 : j < 29 then exact ⟨13, 16, by omega, by omega, pB_3_13⟩ else
  if h29 : j < 49 then exact ⟨29, 20, by omega, by omega, pB_3_29⟩ else
  exact ⟨49, 32, by omega, by omega, pB_3_49⟩
theorem cB_4 : ∀ j < (ls1 syB startB firstB 4).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 4 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 4).length 80 = true := by decide +kernel
  intro j hj
  have h : j < 80 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pB_4_0⟩ else
  if h14 : j < 30 then exact ⟨14, 16, by omega, by omega, pB_4_14⟩ else
  if h30 : j < 50 then exact ⟨30, 20, by omega, by omega, pB_4_30⟩ else
  exact ⟨50, 30, by omega, by omega, pB_4_50⟩
theorem cB_5 : ∀ j < (ls1 syB startB firstB 5).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 5 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 5).length 79 = true := by decide +kernel
  intro j hj
  have h : j < 79 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pB_5_0⟩ else
  if h14 : j < 30 then exact ⟨14, 16, by omega, by omega, pB_5_14⟩ else
  if h30 : j < 51 then exact ⟨30, 21, by omega, by omega, pB_5_30⟩ else
  exact ⟨51, 28, by omega, by omega, pB_5_51⟩
theorem cB_6 : ∀ j < (ls1 syB startB firstB 6).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 6 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 6).length 78 = true := by decide +kernel
  intro j hj
  have h : j < 78 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pB_6_0⟩ else
  if h14 : j < 30 then exact ⟨14, 16, by omega, by omega, pB_6_14⟩ else
  if h30 : j < 51 then exact ⟨30, 21, by omega, by omega, pB_6_30⟩ else
  exact ⟨51, 27, by omega, by omega, pB_6_51⟩
theorem cB_7 : ∀ j < (ls1 syB startB firstB 7).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 7 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 7).length 77 = true := by decide +kernel
  intro j hj
  have h : j < 77 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pB_7_0⟩ else
  if h14 : j < 31 then exact ⟨14, 17, by omega, by omega, pB_7_14⟩ else
  if h31 : j < 53 then exact ⟨31, 22, by omega, by omega, pB_7_31⟩ else
  exact ⟨53, 24, by omega, by omega, pB_7_53⟩
theorem cB_8 : ∀ j < (ls1 syB startB firstB 8).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 8 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 8).length 76 = true := by decide +kernel
  intro j hj
  have h : j < 76 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pB_8_0⟩ else
  if h14 : j < 31 then exact ⟨14, 17, by omega, by omega, pB_8_14⟩ else
  if h31 : j < 53 then exact ⟨31, 22, by omega, by omega, pB_8_31⟩ else
  exact ⟨53, 23, by omega, by omega, pB_8_53⟩
theorem cB_9 : ∀ j < (ls1 syB startB firstB 9).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 9 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 9).length 75 = true := by decide +kernel
  intro j hj
  have h : j < 75 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pB_9_0⟩ else
  if h14 : j < 31 then exact ⟨14, 17, by omega, by omega, pB_9_14⟩ else
  if h31 : j < 54 then exact ⟨31, 23, by omega, by omega, pB_9_31⟩ else
  exact ⟨54, 21, by omega, by omega, pB_9_54⟩
theorem cB_10 : ∀ j < (ls1 syB startB firstB 10).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 10 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 10).length 74 = true := by decide +kernel
  intro j hj
  have h : j < 74 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pB_10_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pB_10_15⟩ else
  if h33 : j < 57 then exact ⟨33, 24, by omega, by omega, pB_10_33⟩ else
  exact ⟨57, 17, by omega, by omega, pB_10_57⟩
theorem cB_11 : ∀ j < (ls1 syB startB firstB 11).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 11 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 11).length 73 = true := by decide +kernel
  intro j hj
  have h : j < 73 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pB_11_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pB_11_15⟩ else
  if h33 : j < 58 then exact ⟨33, 25, by omega, by omega, pB_11_33⟩ else
  exact ⟨58, 15, by omega, by omega, pB_11_58⟩
theorem cB_12 : ∀ j < (ls1 syB startB firstB 12).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 12 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 12).length 72 = true := by decide +kernel
  intro j hj
  have h : j < 72 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pB_12_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pB_12_15⟩ else
  if h33 : j < 58 then exact ⟨33, 25, by omega, by omega, pB_12_33⟩ else
  exact ⟨58, 14, by omega, by omega, pB_12_58⟩
theorem cB_13 : ∀ j < (ls1 syB startB firstB 13).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 13 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 13).length 71 = true := by decide +kernel
  intro j hj
  have h : j < 71 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pB_13_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pB_13_15⟩ else
  if h33 : j < 59 then exact ⟨33, 26, by omega, by omega, pB_13_33⟩ else
  exact ⟨59, 12, by omega, by omega, pB_13_59⟩
theorem cB_14 : ∀ j < (ls1 syB startB firstB 14).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 14 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 14).length 70 = true := by decide +kernel
  intro j hj
  have h : j < 70 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pB_14_0⟩ else
  if h15 : j < 34 then exact ⟨15, 19, by omega, by omega, pB_14_15⟩ else
  if h34 : j < 62 then exact ⟨34, 28, by omega, by omega, pB_14_34⟩ else
  exact ⟨62, 8, by omega, by omega, pB_14_62⟩
theorem cB_15 : ∀ j < (ls1 syB startB firstB 15).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 15 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 15).length 69 = true := by decide +kernel
  intro j hj
  have h : j < 69 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pB_15_0⟩ else
  if h15 : j < 34 then exact ⟨15, 19, by omega, by omega, pB_15_15⟩ else
  exact ⟨34, 35, by omega, by omega, pB_15_34⟩
theorem cB_16 : ∀ j < (ls1 syB startB firstB 16).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 16 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 16).length 68 = true := by decide +kernel
  intro j hj
  have h : j < 68 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pB_16_0⟩ else
  if h16 : j < 36 then exact ⟨16, 20, by omega, by omega, pB_16_16⟩ else
  exact ⟨36, 32, by omega, by omega, pB_16_36⟩
theorem cB_17 : ∀ j < (ls1 syB startB firstB 17).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 17 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 17).length 67 = true := by decide +kernel
  intro j hj
  have h : j < 67 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pB_17_0⟩ else
  if h16 : j < 36 then exact ⟨16, 20, by omega, by omega, pB_17_16⟩ else
  exact ⟨36, 31, by omega, by omega, pB_17_36⟩
theorem cB_18 : ∀ j < (ls1 syB startB firstB 18).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 18 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 18).length 66 = true := by decide +kernel
  intro j hj
  have h : j < 66 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pB_18_0⟩ else
  if h16 : j < 36 then exact ⟨16, 20, by omega, by omega, pB_18_16⟩ else
  exact ⟨36, 30, by omega, by omega, pB_18_36⟩
theorem cB_19 : ∀ j < (ls1 syB startB firstB 19).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 19 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 19).length 65 = true := by decide +kernel
  intro j hj
  have h : j < 65 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pB_19_0⟩ else
  if h16 : j < 37 then exact ⟨16, 21, by omega, by omega, pB_19_16⟩ else
  exact ⟨37, 28, by omega, by omega, pB_19_37⟩
theorem cB_20 : ∀ j < (ls1 syB startB firstB 20).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 20 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 20).length 64 = true := by decide +kernel
  intro j hj
  have h : j < 64 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pB_20_0⟩ else
  if h16 : j < 37 then exact ⟨16, 21, by omega, by omega, pB_20_16⟩ else
  exact ⟨37, 27, by omega, by omega, pB_20_37⟩
theorem cB_21 : ∀ j < (ls1 syB startB firstB 21).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 21 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 21).length 63 = true := by decide +kernel
  intro j hj
  have h : j < 63 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pB_21_0⟩ else
  if h17 : j < 39 then exact ⟨17, 22, by omega, by omega, pB_21_17⟩ else
  exact ⟨39, 24, by omega, by omega, pB_21_39⟩
theorem cB_22 : ∀ j < (ls1 syB startB firstB 22).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 22 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 22).length 62 = true := by decide +kernel
  intro j hj
  have h : j < 62 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pB_22_0⟩ else
  if h17 : j < 39 then exact ⟨17, 22, by omega, by omega, pB_22_17⟩ else
  exact ⟨39, 23, by omega, by omega, pB_22_39⟩
theorem cB_23 : ∀ j < (ls1 syB startB firstB 23).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 23 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 23).length 61 = true := by decide +kernel
  intro j hj
  have h : j < 61 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pB_23_0⟩ else
  if h17 : j < 40 then exact ⟨17, 23, by omega, by omega, pB_23_17⟩ else
  exact ⟨40, 21, by omega, by omega, pB_23_40⟩
theorem cB_24 : ∀ j < (ls1 syB startB firstB 24).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 24 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 24).length 60 = true := by decide +kernel
  intro j hj
  have h : j < 60 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pB_24_0⟩ else
  if h17 : j < 40 then exact ⟨17, 23, by omega, by omega, pB_24_17⟩ else
  exact ⟨40, 20, by omega, by omega, pB_24_40⟩
theorem cB_25 : ∀ j < (ls1 syB startB firstB 25).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 25 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 25).length 59 = true := by decide +kernel
  intro j hj
  have h : j < 59 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pB_25_0⟩ else
  if h18 : j < 42 then exact ⟨18, 24, by omega, by omega, pB_25_18⟩ else
  exact ⟨42, 17, by omega, by omega, pB_25_42⟩
theorem cB_26 : ∀ j < (ls1 syB startB firstB 26).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 26 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 26).length 58 = true := by decide +kernel
  intro j hj
  have h : j < 58 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pB_26_0⟩ else
  if h18 : j < 43 then exact ⟨18, 25, by omega, by omega, pB_26_18⟩ else
  exact ⟨43, 15, by omega, by omega, pB_26_43⟩
theorem cB_27 : ∀ j < (ls1 syB startB firstB 27).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 27 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 27).length 57 = true := by decide +kernel
  intro j hj
  have h : j < 57 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pB_27_0⟩ else
  if h18 : j < 43 then exact ⟨18, 25, by omega, by omega, pB_27_18⟩ else
  exact ⟨43, 14, by omega, by omega, pB_27_43⟩
theorem cB_28 : ∀ j < (ls1 syB startB firstB 28).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 28 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 28).length 56 = true := by decide +kernel
  intro j hj
  have h : j < 56 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pB_28_0⟩ else
  if h18 : j < 44 then exact ⟨18, 26, by omega, by omega, pB_28_18⟩ else
  exact ⟨44, 12, by omega, by omega, pB_28_44⟩
theorem cB_29 : ∀ j < (ls1 syB startB firstB 29).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 29 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 29).length 55 = true := by decide +kernel
  intro j hj
  have h : j < 55 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 19 then exact ⟨0, 19, by omega, by omega, pB_29_0⟩ else
  if h19 : j < 47 then exact ⟨19, 28, by omega, by omega, pB_29_19⟩ else
  exact ⟨47, 8, by omega, by omega, pB_29_47⟩
theorem cB_30 : ∀ j < (ls1 syB startB firstB 30).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 30 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 30).length 54 = true := by decide +kernel
  intro j hj
  have h : j < 54 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 19 then exact ⟨0, 19, by omega, by omega, pB_30_0⟩ else
  exact ⟨19, 35, by omega, by omega, pB_30_19⟩
theorem cB_31 : ∀ j < (ls1 syB startB firstB 31).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 31 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 31).length 53 = true := by decide +kernel
  intro j hj
  have h : j < 53 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 19 then exact ⟨0, 19, by omega, by omega, pB_31_0⟩ else
  exact ⟨19, 34, by omega, by omega, pB_31_19⟩
theorem cB_32 : ∀ j < (ls1 syB startB firstB 32).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 32 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 32).length 52 = true := by decide +kernel
  intro j hj
  have h : j < 52 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 20 then exact ⟨0, 20, by omega, by omega, pB_32_0⟩ else
  exact ⟨20, 32, by omega, by omega, pB_32_20⟩
theorem cB_33 : ∀ j < (ls1 syB startB firstB 33).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 33 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 33).length 51 = true := by decide +kernel
  intro j hj
  have h : j < 51 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 20 then exact ⟨0, 20, by omega, by omega, pB_33_0⟩ else
  exact ⟨20, 31, by omega, by omega, pB_33_20⟩
theorem cB_34 : ∀ j < (ls1 syB startB firstB 34).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 34 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 34).length 50 = true := by decide +kernel
  intro j hj
  have h : j < 50 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 20 then exact ⟨0, 20, by omega, by omega, pB_34_0⟩ else
  exact ⟨20, 30, by omega, by omega, pB_34_20⟩
theorem cB_35 : ∀ j < (ls1 syB startB firstB 35).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 35 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 35).length 49 = true := by decide +kernel
  intro j hj
  have h : j < 49 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 21 then exact ⟨0, 21, by omega, by omega, pB_35_0⟩ else
  exact ⟨21, 28, by omega, by omega, pB_35_21⟩
theorem cB_36 : ∀ j < (ls1 syB startB firstB 36).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 36 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 36).length 48 = true := by decide +kernel
  intro j hj
  have h : j < 48 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 21 then exact ⟨0, 21, by omega, by omega, pB_36_0⟩ else
  exact ⟨21, 27, by omega, by omega, pB_36_21⟩
theorem cB_37 : ∀ j < (ls1 syB startB firstB 37).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 37 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 37).length 47 = true := by decide +kernel
  intro j hj
  have h : j < 47 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 21 then exact ⟨0, 21, by omega, by omega, pB_37_0⟩ else
  exact ⟨21, 26, by omega, by omega, pB_37_21⟩
theorem cB_38 : ∀ j < (ls1 syB startB firstB 38).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 38 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 38).length 46 = true := by decide +kernel
  intro j hj
  have h : j < 46 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 22 then exact ⟨0, 22, by omega, by omega, pB_38_0⟩ else
  exact ⟨22, 24, by omega, by omega, pB_38_22⟩
theorem cB_39 : ∀ j < (ls1 syB startB firstB 39).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 39 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 39).length 45 = true := by decide +kernel
  intro j hj
  have h : j < 45 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 22 then exact ⟨0, 22, by omega, by omega, pB_39_0⟩ else
  exact ⟨22, 23, by omega, by omega, pB_39_22⟩
theorem cB_40 : ∀ j < (ls1 syB startB firstB 40).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 40 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 40).length 44 = true := by decide +kernel
  intro j hj
  have h : j < 44 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 23 then exact ⟨0, 23, by omega, by omega, pB_40_0⟩ else
  exact ⟨23, 21, by omega, by omega, pB_40_23⟩
theorem cB_41 : ∀ j < (ls1 syB startB firstB 41).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 41 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 41).length 43 = true := by decide +kernel
  intro j hj
  have h : j < 43 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 23 then exact ⟨0, 23, by omega, by omega, pB_41_0⟩ else
  exact ⟨23, 20, by omega, by omega, pB_41_23⟩
theorem cB_42 : ∀ j < (ls1 syB startB firstB 42).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 42 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 42).length 42 = true := by decide +kernel
  intro j hj
  have h : j < 42 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 24 then exact ⟨0, 24, by omega, by omega, pB_42_0⟩ else
  exact ⟨24, 18, by omega, by omega, pB_42_24⟩
theorem cB_43 : ∀ j < (ls1 syB startB firstB 43).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 43 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 43).length 41 = true := by decide +kernel
  intro j hj
  have h : j < 41 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 24 then exact ⟨0, 24, by omega, by omega, pB_43_0⟩ else
  exact ⟨24, 17, by omega, by omega, pB_43_24⟩
theorem cB_44 : ∀ j < (ls1 syB startB firstB 44).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 44 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 44).length 40 = true := by decide +kernel
  intro j hj
  have h : j < 40 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 25 then exact ⟨0, 25, by omega, by omega, pB_44_0⟩ else
  exact ⟨25, 15, by omega, by omega, pB_44_25⟩
theorem cB_45 : ∀ j < (ls1 syB startB firstB 45).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 45 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 45).length 39 = true := by decide +kernel
  intro j hj
  have h : j < 39 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 25 then exact ⟨0, 25, by omega, by omega, pB_45_0⟩ else
  exact ⟨25, 14, by omega, by omega, pB_45_25⟩
theorem cB_46 : ∀ j < (ls1 syB startB firstB 46).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 46 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 46).length 38 = true := by decide +kernel
  intro j hj
  have h : j < 38 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 26 then exact ⟨0, 26, by omega, by omega, pB_46_0⟩ else
  exact ⟨26, 12, by omega, by omega, pB_46_26⟩
theorem cB_47 : ∀ j < (ls1 syB startB firstB 47).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 47 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 47).length 37 = true := by decide +kernel
  intro j hj
  have h : j < 37 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 27 then exact ⟨0, 27, by omega, by omega, pB_47_0⟩ else
  exact ⟨27, 10, by omega, by omega, pB_47_27⟩
theorem cB_48 : ∀ j < (ls1 syB startB firstB 48).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 48 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 48).length 36 = true := by decide +kernel
  intro j hj
  have h : j < 36 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 28 then exact ⟨0, 28, by omega, by omega, pB_48_0⟩ else
  exact ⟨28, 8, by omega, by omega, pB_48_28⟩
theorem cB_49 : ∀ j < (ls1 syB startB firstB 49).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 49 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 49).length 35 = true := by decide +kernel
  intro j hj
  have h : j < 35 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 35, by omega, by omega, pB_49_0⟩
theorem cB_50 : ∀ j < (ls1 syB startB firstB 50).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 50 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 50).length 34 = true := by decide +kernel
  intro j hj
  have h : j < 34 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 34, by omega, by omega, pB_50_0⟩
theorem cB_51 : ∀ j < (ls1 syB startB firstB 51).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 51 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 51).length 33 = true := by decide +kernel
  intro j hj
  have h : j < 33 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 33, by omega, by omega, pB_51_0⟩
theorem cB_52 : ∀ j < (ls1 syB startB firstB 52).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 52 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 52).length 32 = true := by decide +kernel
  intro j hj
  have h : j < 32 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 32, by omega, by omega, pB_52_0⟩
theorem cB_53 : ∀ j < (ls1 syB startB firstB 53).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 53 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 53).length 31 = true := by decide +kernel
  intro j hj
  have h : j < 31 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 31, by omega, by omega, pB_53_0⟩
theorem cB_54 : ∀ j < (ls1 syB startB firstB 54).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 54 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 54).length 30 = true := by decide +kernel
  intro j hj
  have h : j < 30 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 30, by omega, by omega, pB_54_0⟩
theorem cB_55 : ∀ j < (ls1 syB startB firstB 55).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 55 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 55).length 29 = true := by decide +kernel
  intro j hj
  have h : j < 29 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 29, by omega, by omega, pB_55_0⟩
theorem cB_56 : ∀ j < (ls1 syB startB firstB 56).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 56 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 56).length 28 = true := by decide +kernel
  intro j hj
  have h : j < 28 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 28, by omega, by omega, pB_56_0⟩
theorem cB_57 : ∀ j < (ls1 syB startB firstB 57).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 57 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 57).length 27 = true := by decide +kernel
  intro j hj
  have h : j < 27 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 27, by omega, by omega, pB_57_0⟩
theorem cB_58 : ∀ j < (ls1 syB startB firstB 58).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 58 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 58).length 26 = true := by decide +kernel
  intro j hj
  have h : j < 26 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 26, by omega, by omega, pB_58_0⟩
theorem cB_59 : ∀ j < (ls1 syB startB firstB 59).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 59 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 59).length 25 = true := by decide +kernel
  intro j hj
  have h : j < 25 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 25, by omega, by omega, pB_59_0⟩
theorem cB_60 : ∀ j < (ls1 syB startB firstB 60).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 60 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 60).length 24 = true := by decide +kernel
  intro j hj
  have h : j < 24 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 24, by omega, by omega, pB_60_0⟩
theorem cB_61 : ∀ j < (ls1 syB startB firstB 61).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 61 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 61).length 23 = true := by decide +kernel
  intro j hj
  have h : j < 23 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 23, by omega, by omega, pB_61_0⟩
theorem cB_62 : ∀ j < (ls1 syB startB firstB 62).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 62 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 62).length 22 = true := by decide +kernel
  intro j hj
  have h : j < 22 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 22, by omega, by omega, pB_62_0⟩
theorem cB_63 : ∀ j < (ls1 syB startB firstB 63).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 63 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 63).length 21 = true := by decide +kernel
  intro j hj
  have h : j < 21 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 21, by omega, by omega, pB_63_0⟩
theorem cB_64 : ∀ j < (ls1 syB startB firstB 64).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syB openB startB firstB 64 a c = true := by
  have h : Nat.ble (ls1 syB startB firstB 64).length 20 = true := by decide +kernel
  intro j hj
  have h : j < 20 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 20, by omega, by omega, pB_64_0⟩

/-- **The search of the system B succeeds.** -/
theorem searchB : search syB openB 3 startB firstB = true := by
  refine search_of_pieces nodeB (fun i hi => ?_) (fun i hi => ?_) <;> rw [lengthB] at hi
  · match i, hi with
    | 0, _ => exact hB_0
    | 1, _ => exact hB_1
    | 2, _ => exact hB_2
    | 3, _ => exact hB_3
    | 4, _ => exact hB_4
    | 5, _ => exact hB_5
    | 6, _ => exact hB_6
    | 7, _ => exact hB_7
    | 8, _ => exact hB_8
    | 9, _ => exact hB_9
    | 10, _ => exact hB_10
    | 11, _ => exact hB_11
    | 12, _ => exact hB_12
    | 13, _ => exact hB_13
    | 14, _ => exact hB_14
    | 15, _ => exact hB_15
    | 16, _ => exact hB_16
    | 17, _ => exact hB_17
    | 18, _ => exact hB_18
    | 19, _ => exact hB_19
    | 20, _ => exact hB_20
    | 21, _ => exact hB_21
    | 22, _ => exact hB_22
    | 23, _ => exact hB_23
    | 24, _ => exact hB_24
    | 25, _ => exact hB_25
    | 26, _ => exact hB_26
    | 27, _ => exact hB_27
    | 28, _ => exact hB_28
    | 29, _ => exact hB_29
    | 30, _ => exact hB_30
    | 31, _ => exact hB_31
    | 32, _ => exact hB_32
    | 33, _ => exact hB_33
    | 34, _ => exact hB_34
    | 35, _ => exact hB_35
    | 36, _ => exact hB_36
    | 37, _ => exact hB_37
    | 38, _ => exact hB_38
    | 39, _ => exact hB_39
    | 40, _ => exact hB_40
    | 41, _ => exact hB_41
    | 42, _ => exact hB_42
    | 43, _ => exact hB_43
    | 44, _ => exact hB_44
    | 45, _ => exact hB_45
    | 46, _ => exact hB_46
    | 47, _ => exact hB_47
    | 48, _ => exact hB_48
    | 49, _ => exact hB_49
    | 50, _ => exact hB_50
    | 51, _ => exact hB_51
    | 52, _ => exact hB_52
    | 53, _ => exact hB_53
    | 54, _ => exact hB_54
    | 55, _ => exact hB_55
    | 56, _ => exact hB_56
    | 57, _ => exact hB_57
    | 58, _ => exact hB_58
    | 59, _ => exact hB_59
    | 60, _ => exact hB_60
    | 61, _ => exact hB_61
    | 62, _ => exact hB_62
    | 63, _ => exact hB_63
    | 64, _ => exact hB_64
    | i + 65, h => exact absurd h (by omega)
  · match i, hi with
    | 0, _ => exact cB_0
    | 1, _ => exact cB_1
    | 2, _ => exact cB_2
    | 3, _ => exact cB_3
    | 4, _ => exact cB_4
    | 5, _ => exact cB_5
    | 6, _ => exact cB_6
    | 7, _ => exact cB_7
    | 8, _ => exact cB_8
    | 9, _ => exact cB_9
    | 10, _ => exact cB_10
    | 11, _ => exact cB_11
    | 12, _ => exact cB_12
    | 13, _ => exact cB_13
    | 14, _ => exact cB_14
    | 15, _ => exact cB_15
    | 16, _ => exact cB_16
    | 17, _ => exact cB_17
    | 18, _ => exact cB_18
    | 19, _ => exact cB_19
    | 20, _ => exact cB_20
    | 21, _ => exact cB_21
    | 22, _ => exact cB_22
    | 23, _ => exact cB_23
    | 24, _ => exact cB_24
    | 25, _ => exact cB_25
    | 26, _ => exact cB_26
    | 27, _ => exact cB_27
    | 28, _ => exact cB_28
    | 29, _ => exact cB_29
    | 30, _ => exact cB_30
    | 31, _ => exact cB_31
    | 32, _ => exact cB_32
    | 33, _ => exact cB_33
    | 34, _ => exact cB_34
    | 35, _ => exact cB_35
    | 36, _ => exact cB_36
    | 37, _ => exact cB_37
    | 38, _ => exact cB_38
    | 39, _ => exact cB_39
    | 40, _ => exact cB_40
    | 41, _ => exact cB_41
    | 42, _ => exact cB_42
    | 43, _ => exact cB_43
    | 44, _ => exact cB_44
    | 45, _ => exact cB_45
    | 46, _ => exact cB_46
    | 47, _ => exact cB_47
    | 48, _ => exact cB_48
    | 49, _ => exact cB_49
    | 50, _ => exact cB_50
    | 51, _ => exact cB_51
    | 52, _ => exact cB_52
    | 53, _ => exact cB_53
    | 54, _ => exact cB_54
    | 55, _ => exact cB_55
    | 56, _ => exact cB_56
    | 57, _ => exact cB_57
    | 58, _ => exact cB_58
    | 59, _ => exact cB_59
    | 60, _ => exact cB_60
    | 61, _ => exact cB_61
    | 62, _ => exact cB_62
    | 63, _ => exact cB_63
    | 64, _ => exact cB_64
    | i + 65, h => exact absurd h (by omega)

end FiveMoreRays.Machine
