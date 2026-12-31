import FiveMoreRays.RunA0
import FiveMoreRays.RunA1
import FiveMoreRays.RunA2
import FiveMoreRays.RunA3
import FiveMoreRays.RunA4
import FiveMoreRays.RunA5
import FiveMoreRays.RunA6
import FiveMoreRays.RunA7
import FiveMoreRays.RunA8
import FiveMoreRays.RunA9

/-! Written by `py/genrun.py`: the pieces of the search put together. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem nodeA : node syA openA startA = true := by decide +kernel
theorem lengthA : firstA.length = 79 := by decide +kernel
theorem cA_0 : ∀ j < (ls1 syA startA firstA 0).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 0 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 0).length 98 = true := by decide +kernel
  intro j hj
  have h : j < 98 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pA_0_0⟩ else
  if h12 : j < 25 then exact ⟨12, 13, by omega, by omega, pA_0_12⟩ else
  if h25 : j < 40 then exact ⟨25, 15, by omega, by omega, pA_0_25⟩ else
  if h40 : j < 58 then exact ⟨40, 18, by omega, by omega, pA_0_40⟩ else
  if h58 : j < 83 then exact ⟨58, 25, by omega, by omega, pA_0_58⟩ else
  exact ⟨83, 15, by omega, by omega, pA_0_83⟩
theorem cA_1 : ∀ j < (ls1 syA startA firstA 1).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 1 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 1).length 97 = true := by decide +kernel
  intro j hj
  have h : j < 97 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pA_1_0⟩ else
  if h12 : j < 25 then exact ⟨12, 13, by omega, by omega, pA_1_12⟩ else
  if h25 : j < 40 then exact ⟨25, 15, by omega, by omega, pA_1_25⟩ else
  if h40 : j < 58 then exact ⟨40, 18, by omega, by omega, pA_1_40⟩ else
  if h58 : j < 83 then exact ⟨58, 25, by omega, by omega, pA_1_58⟩ else
  exact ⟨83, 14, by omega, by omega, pA_1_83⟩
theorem cA_2 : ∀ j < (ls1 syA startA firstA 2).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 2 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 2).length 96 = true := by decide +kernel
  intro j hj
  have h : j < 96 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pA_2_0⟩ else
  if h12 : j < 25 then exact ⟨12, 13, by omega, by omega, pA_2_12⟩ else
  if h25 : j < 40 then exact ⟨25, 15, by omega, by omega, pA_2_25⟩ else
  if h40 : j < 58 then exact ⟨40, 18, by omega, by omega, pA_2_40⟩ else
  if h58 : j < 84 then exact ⟨58, 26, by omega, by omega, pA_2_58⟩ else
  exact ⟨84, 12, by omega, by omega, pA_2_84⟩
theorem cA_3 : ∀ j < (ls1 syA startA firstA 3).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 3 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 3).length 95 = true := by decide +kernel
  intro j hj
  have h : j < 95 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pA_3_0⟩ else
  if h12 : j < 25 then exact ⟨12, 13, by omega, by omega, pA_3_12⟩ else
  if h25 : j < 40 then exact ⟨25, 15, by omega, by omega, pA_3_25⟩ else
  if h40 : j < 59 then exact ⟨40, 19, by omega, by omega, pA_3_40⟩ else
  if h59 : j < 87 then exact ⟨59, 28, by omega, by omega, pA_3_59⟩ else
  exact ⟨87, 8, by omega, by omega, pA_3_87⟩
theorem cA_4 : ∀ j < (ls1 syA startA firstA 4).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 4 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 4).length 94 = true := by decide +kernel
  intro j hj
  have h : j < 94 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pA_4_0⟩ else
  if h12 : j < 25 then exact ⟨12, 13, by omega, by omega, pA_4_12⟩ else
  if h25 : j < 40 then exact ⟨25, 15, by omega, by omega, pA_4_25⟩ else
  if h40 : j < 59 then exact ⟨40, 19, by omega, by omega, pA_4_40⟩ else
  exact ⟨59, 35, by omega, by omega, pA_4_59⟩
theorem cA_5 : ∀ j < (ls1 syA startA firstA 5).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 5 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 5).length 93 = true := by decide +kernel
  intro j hj
  have h : j < 93 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pA_5_0⟩ else
  if h12 : j < 25 then exact ⟨12, 13, by omega, by omega, pA_5_12⟩ else
  if h25 : j < 41 then exact ⟨25, 16, by omega, by omega, pA_5_25⟩ else
  if h41 : j < 61 then exact ⟨41, 20, by omega, by omega, pA_5_41⟩ else
  exact ⟨61, 32, by omega, by omega, pA_5_61⟩
theorem cA_6 : ∀ j < (ls1 syA startA firstA 6).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 6 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 6).length 92 = true := by decide +kernel
  intro j hj
  have h : j < 92 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pA_6_0⟩ else
  if h12 : j < 26 then exact ⟨12, 14, by omega, by omega, pA_6_12⟩ else
  if h26 : j < 42 then exact ⟨26, 16, by omega, by omega, pA_6_26⟩ else
  if h42 : j < 62 then exact ⟨42, 20, by omega, by omega, pA_6_42⟩ else
  exact ⟨62, 30, by omega, by omega, pA_6_62⟩
theorem cA_7 : ∀ j < (ls1 syA startA firstA 7).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 7 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 7).length 91 = true := by decide +kernel
  intro j hj
  have h : j < 91 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pA_7_0⟩ else
  if h12 : j < 26 then exact ⟨12, 14, by omega, by omega, pA_7_12⟩ else
  if h26 : j < 42 then exact ⟨26, 16, by omega, by omega, pA_7_26⟩ else
  if h42 : j < 63 then exact ⟨42, 21, by omega, by omega, pA_7_42⟩ else
  exact ⟨63, 28, by omega, by omega, pA_7_63⟩
theorem cA_8 : ∀ j < (ls1 syA startA firstA 8).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 8 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 8).length 90 = true := by decide +kernel
  intro j hj
  have h : j < 90 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pA_8_0⟩ else
  if h12 : j < 26 then exact ⟨12, 14, by omega, by omega, pA_8_12⟩ else
  if h26 : j < 42 then exact ⟨26, 16, by omega, by omega, pA_8_26⟩ else
  if h42 : j < 63 then exact ⟨42, 21, by omega, by omega, pA_8_42⟩ else
  exact ⟨63, 27, by omega, by omega, pA_8_63⟩
theorem cA_9 : ∀ j < (ls1 syA startA firstA 9).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 9 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 9).length 89 = true := by decide +kernel
  intro j hj
  have h : j < 89 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pA_9_0⟩ else
  if h12 : j < 26 then exact ⟨12, 14, by omega, by omega, pA_9_12⟩ else
  if h26 : j < 43 then exact ⟨26, 17, by omega, by omega, pA_9_26⟩ else
  if h43 : j < 65 then exact ⟨43, 22, by omega, by omega, pA_9_43⟩ else
  exact ⟨65, 24, by omega, by omega, pA_9_65⟩
theorem cA_10 : ∀ j < (ls1 syA startA firstA 10).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 10 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 10).length 88 = true := by decide +kernel
  intro j hj
  have h : j < 88 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pA_10_0⟩ else
  if h13 : j < 27 then exact ⟨13, 14, by omega, by omega, pA_10_13⟩ else
  if h27 : j < 44 then exact ⟨27, 17, by omega, by omega, pA_10_27⟩ else
  if h44 : j < 67 then exact ⟨44, 23, by omega, by omega, pA_10_44⟩ else
  exact ⟨67, 21, by omega, by omega, pA_10_67⟩
theorem cA_11 : ∀ j < (ls1 syA startA firstA 11).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 11 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 11).length 87 = true := by decide +kernel
  intro j hj
  have h : j < 87 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pA_11_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pA_11_13⟩ else
  if h28 : j < 46 then exact ⟨28, 18, by omega, by omega, pA_11_28⟩ else
  if h46 : j < 70 then exact ⟨46, 24, by omega, by omega, pA_11_46⟩ else
  exact ⟨70, 17, by omega, by omega, pA_11_70⟩
theorem cA_12 : ∀ j < (ls1 syA startA firstA 12).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 12 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 12).length 86 = true := by decide +kernel
  intro j hj
  have h : j < 86 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pA_12_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pA_12_13⟩ else
  if h28 : j < 46 then exact ⟨28, 18, by omega, by omega, pA_12_28⟩ else
  if h46 : j < 71 then exact ⟨46, 25, by omega, by omega, pA_12_46⟩ else
  exact ⟨71, 15, by omega, by omega, pA_12_71⟩
theorem cA_13 : ∀ j < (ls1 syA startA firstA 13).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 13 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 13).length 85 = true := by decide +kernel
  intro j hj
  have h : j < 85 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pA_13_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pA_13_13⟩ else
  if h28 : j < 46 then exact ⟨28, 18, by omega, by omega, pA_13_28⟩ else
  if h46 : j < 71 then exact ⟨46, 25, by omega, by omega, pA_13_46⟩ else
  exact ⟨71, 14, by omega, by omega, pA_13_71⟩
theorem cA_14 : ∀ j < (ls1 syA startA firstA 14).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 14 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 14).length 84 = true := by decide +kernel
  intro j hj
  have h : j < 84 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pA_14_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pA_14_13⟩ else
  if h28 : j < 46 then exact ⟨28, 18, by omega, by omega, pA_14_28⟩ else
  if h46 : j < 72 then exact ⟨46, 26, by omega, by omega, pA_14_46⟩ else
  exact ⟨72, 12, by omega, by omega, pA_14_72⟩
theorem cA_15 : ∀ j < (ls1 syA startA firstA 15).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 15 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 15).length 83 = true := by decide +kernel
  intro j hj
  have h : j < 83 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pA_15_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pA_15_13⟩ else
  if h28 : j < 47 then exact ⟨28, 19, by omega, by omega, pA_15_28⟩ else
  if h47 : j < 75 then exact ⟨47, 28, by omega, by omega, pA_15_47⟩ else
  exact ⟨75, 8, by omega, by omega, pA_15_75⟩
theorem cA_16 : ∀ j < (ls1 syA startA firstA 16).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 16 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 16).length 82 = true := by decide +kernel
  intro j hj
  have h : j < 82 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pA_16_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pA_16_13⟩ else
  if h28 : j < 47 then exact ⟨28, 19, by omega, by omega, pA_16_28⟩ else
  exact ⟨47, 35, by omega, by omega, pA_16_47⟩
theorem cA_17 : ∀ j < (ls1 syA startA firstA 17).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 17 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 17).length 81 = true := by decide +kernel
  intro j hj
  have h : j < 81 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pA_17_0⟩ else
  if h13 : j < 29 then exact ⟨13, 16, by omega, by omega, pA_17_13⟩ else
  if h29 : j < 49 then exact ⟨29, 20, by omega, by omega, pA_17_29⟩ else
  exact ⟨49, 32, by omega, by omega, pA_17_49⟩
theorem cA_18 : ∀ j < (ls1 syA startA firstA 18).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 18 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 18).length 80 = true := by decide +kernel
  intro j hj
  have h : j < 80 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pA_18_0⟩ else
  if h14 : j < 30 then exact ⟨14, 16, by omega, by omega, pA_18_14⟩ else
  if h30 : j < 50 then exact ⟨30, 20, by omega, by omega, pA_18_30⟩ else
  exact ⟨50, 30, by omega, by omega, pA_18_50⟩
theorem cA_19 : ∀ j < (ls1 syA startA firstA 19).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 19 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 19).length 79 = true := by decide +kernel
  intro j hj
  have h : j < 79 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pA_19_0⟩ else
  if h14 : j < 30 then exact ⟨14, 16, by omega, by omega, pA_19_14⟩ else
  if h30 : j < 51 then exact ⟨30, 21, by omega, by omega, pA_19_30⟩ else
  exact ⟨51, 28, by omega, by omega, pA_19_51⟩
theorem cA_20 : ∀ j < (ls1 syA startA firstA 20).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 20 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 20).length 78 = true := by decide +kernel
  intro j hj
  have h : j < 78 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pA_20_0⟩ else
  if h14 : j < 30 then exact ⟨14, 16, by omega, by omega, pA_20_14⟩ else
  if h30 : j < 51 then exact ⟨30, 21, by omega, by omega, pA_20_30⟩ else
  exact ⟨51, 27, by omega, by omega, pA_20_51⟩
theorem cA_21 : ∀ j < (ls1 syA startA firstA 21).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 21 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 21).length 77 = true := by decide +kernel
  intro j hj
  have h : j < 77 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pA_21_0⟩ else
  if h14 : j < 31 then exact ⟨14, 17, by omega, by omega, pA_21_14⟩ else
  if h31 : j < 53 then exact ⟨31, 22, by omega, by omega, pA_21_31⟩ else
  exact ⟨53, 24, by omega, by omega, pA_21_53⟩
theorem cA_22 : ∀ j < (ls1 syA startA firstA 22).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 22 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 22).length 76 = true := by decide +kernel
  intro j hj
  have h : j < 76 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pA_22_0⟩ else
  if h14 : j < 31 then exact ⟨14, 17, by omega, by omega, pA_22_14⟩ else
  if h31 : j < 53 then exact ⟨31, 22, by omega, by omega, pA_22_31⟩ else
  exact ⟨53, 23, by omega, by omega, pA_22_53⟩
theorem cA_23 : ∀ j < (ls1 syA startA firstA 23).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 23 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 23).length 75 = true := by decide +kernel
  intro j hj
  have h : j < 75 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pA_23_0⟩ else
  if h14 : j < 31 then exact ⟨14, 17, by omega, by omega, pA_23_14⟩ else
  if h31 : j < 54 then exact ⟨31, 23, by omega, by omega, pA_23_31⟩ else
  exact ⟨54, 21, by omega, by omega, pA_23_54⟩
theorem cA_24 : ∀ j < (ls1 syA startA firstA 24).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 24 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 24).length 74 = true := by decide +kernel
  intro j hj
  have h : j < 74 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pA_24_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pA_24_15⟩ else
  if h33 : j < 57 then exact ⟨33, 24, by omega, by omega, pA_24_33⟩ else
  exact ⟨57, 17, by omega, by omega, pA_24_57⟩
theorem cA_25 : ∀ j < (ls1 syA startA firstA 25).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 25 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 25).length 73 = true := by decide +kernel
  intro j hj
  have h : j < 73 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pA_25_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pA_25_15⟩ else
  if h33 : j < 58 then exact ⟨33, 25, by omega, by omega, pA_25_33⟩ else
  exact ⟨58, 15, by omega, by omega, pA_25_58⟩
theorem cA_26 : ∀ j < (ls1 syA startA firstA 26).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 26 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 26).length 72 = true := by decide +kernel
  intro j hj
  have h : j < 72 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pA_26_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pA_26_15⟩ else
  if h33 : j < 58 then exact ⟨33, 25, by omega, by omega, pA_26_33⟩ else
  exact ⟨58, 14, by omega, by omega, pA_26_58⟩
theorem cA_27 : ∀ j < (ls1 syA startA firstA 27).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 27 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 27).length 71 = true := by decide +kernel
  intro j hj
  have h : j < 71 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pA_27_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pA_27_15⟩ else
  if h33 : j < 59 then exact ⟨33, 26, by omega, by omega, pA_27_33⟩ else
  exact ⟨59, 12, by omega, by omega, pA_27_59⟩
theorem cA_28 : ∀ j < (ls1 syA startA firstA 28).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 28 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 28).length 70 = true := by decide +kernel
  intro j hj
  have h : j < 70 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pA_28_0⟩ else
  if h15 : j < 34 then exact ⟨15, 19, by omega, by omega, pA_28_15⟩ else
  if h34 : j < 62 then exact ⟨34, 28, by omega, by omega, pA_28_34⟩ else
  exact ⟨62, 8, by omega, by omega, pA_28_62⟩
theorem cA_29 : ∀ j < (ls1 syA startA firstA 29).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 29 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 29).length 69 = true := by decide +kernel
  intro j hj
  have h : j < 69 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pA_29_0⟩ else
  if h15 : j < 34 then exact ⟨15, 19, by omega, by omega, pA_29_15⟩ else
  exact ⟨34, 35, by omega, by omega, pA_29_34⟩
theorem cA_30 : ∀ j < (ls1 syA startA firstA 30).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 30 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 30).length 68 = true := by decide +kernel
  intro j hj
  have h : j < 68 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pA_30_0⟩ else
  if h16 : j < 36 then exact ⟨16, 20, by omega, by omega, pA_30_16⟩ else
  exact ⟨36, 32, by omega, by omega, pA_30_36⟩
theorem cA_31 : ∀ j < (ls1 syA startA firstA 31).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 31 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 31).length 67 = true := by decide +kernel
  intro j hj
  have h : j < 67 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pA_31_0⟩ else
  if h16 : j < 36 then exact ⟨16, 20, by omega, by omega, pA_31_16⟩ else
  exact ⟨36, 31, by omega, by omega, pA_31_36⟩
theorem cA_32 : ∀ j < (ls1 syA startA firstA 32).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 32 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 32).length 66 = true := by decide +kernel
  intro j hj
  have h : j < 66 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pA_32_0⟩ else
  if h16 : j < 36 then exact ⟨16, 20, by omega, by omega, pA_32_16⟩ else
  exact ⟨36, 30, by omega, by omega, pA_32_36⟩
theorem cA_33 : ∀ j < (ls1 syA startA firstA 33).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 33 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 33).length 65 = true := by decide +kernel
  intro j hj
  have h : j < 65 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pA_33_0⟩ else
  if h16 : j < 37 then exact ⟨16, 21, by omega, by omega, pA_33_16⟩ else
  exact ⟨37, 28, by omega, by omega, pA_33_37⟩
theorem cA_34 : ∀ j < (ls1 syA startA firstA 34).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 34 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 34).length 64 = true := by decide +kernel
  intro j hj
  have h : j < 64 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pA_34_0⟩ else
  if h16 : j < 37 then exact ⟨16, 21, by omega, by omega, pA_34_16⟩ else
  exact ⟨37, 27, by omega, by omega, pA_34_37⟩
theorem cA_35 : ∀ j < (ls1 syA startA firstA 35).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 35 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 35).length 63 = true := by decide +kernel
  intro j hj
  have h : j < 63 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pA_35_0⟩ else
  if h17 : j < 39 then exact ⟨17, 22, by omega, by omega, pA_35_17⟩ else
  exact ⟨39, 24, by omega, by omega, pA_35_39⟩
theorem cA_36 : ∀ j < (ls1 syA startA firstA 36).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 36 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 36).length 62 = true := by decide +kernel
  intro j hj
  have h : j < 62 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pA_36_0⟩ else
  if h17 : j < 39 then exact ⟨17, 22, by omega, by omega, pA_36_17⟩ else
  exact ⟨39, 23, by omega, by omega, pA_36_39⟩
theorem cA_37 : ∀ j < (ls1 syA startA firstA 37).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 37 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 37).length 61 = true := by decide +kernel
  intro j hj
  have h : j < 61 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pA_37_0⟩ else
  if h17 : j < 40 then exact ⟨17, 23, by omega, by omega, pA_37_17⟩ else
  exact ⟨40, 21, by omega, by omega, pA_37_40⟩
theorem cA_38 : ∀ j < (ls1 syA startA firstA 38).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 38 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 38).length 60 = true := by decide +kernel
  intro j hj
  have h : j < 60 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pA_38_0⟩ else
  if h17 : j < 40 then exact ⟨17, 23, by omega, by omega, pA_38_17⟩ else
  exact ⟨40, 20, by omega, by omega, pA_38_40⟩
theorem cA_39 : ∀ j < (ls1 syA startA firstA 39).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 39 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 39).length 59 = true := by decide +kernel
  intro j hj
  have h : j < 59 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pA_39_0⟩ else
  if h18 : j < 42 then exact ⟨18, 24, by omega, by omega, pA_39_18⟩ else
  exact ⟨42, 17, by omega, by omega, pA_39_42⟩
theorem cA_40 : ∀ j < (ls1 syA startA firstA 40).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 40 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 40).length 58 = true := by decide +kernel
  intro j hj
  have h : j < 58 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pA_40_0⟩ else
  if h18 : j < 43 then exact ⟨18, 25, by omega, by omega, pA_40_18⟩ else
  exact ⟨43, 15, by omega, by omega, pA_40_43⟩
theorem cA_41 : ∀ j < (ls1 syA startA firstA 41).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 41 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 41).length 57 = true := by decide +kernel
  intro j hj
  have h : j < 57 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pA_41_0⟩ else
  if h18 : j < 43 then exact ⟨18, 25, by omega, by omega, pA_41_18⟩ else
  exact ⟨43, 14, by omega, by omega, pA_41_43⟩
theorem cA_42 : ∀ j < (ls1 syA startA firstA 42).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 42 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 42).length 56 = true := by decide +kernel
  intro j hj
  have h : j < 56 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pA_42_0⟩ else
  if h18 : j < 44 then exact ⟨18, 26, by omega, by omega, pA_42_18⟩ else
  exact ⟨44, 12, by omega, by omega, pA_42_44⟩
theorem cA_43 : ∀ j < (ls1 syA startA firstA 43).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 43 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 43).length 55 = true := by decide +kernel
  intro j hj
  have h : j < 55 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 19 then exact ⟨0, 19, by omega, by omega, pA_43_0⟩ else
  if h19 : j < 47 then exact ⟨19, 28, by omega, by omega, pA_43_19⟩ else
  exact ⟨47, 8, by omega, by omega, pA_43_47⟩
theorem cA_44 : ∀ j < (ls1 syA startA firstA 44).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 44 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 44).length 54 = true := by decide +kernel
  intro j hj
  have h : j < 54 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 19 then exact ⟨0, 19, by omega, by omega, pA_44_0⟩ else
  exact ⟨19, 35, by omega, by omega, pA_44_19⟩
theorem cA_45 : ∀ j < (ls1 syA startA firstA 45).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 45 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 45).length 53 = true := by decide +kernel
  intro j hj
  have h : j < 53 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 19 then exact ⟨0, 19, by omega, by omega, pA_45_0⟩ else
  exact ⟨19, 34, by omega, by omega, pA_45_19⟩
theorem cA_46 : ∀ j < (ls1 syA startA firstA 46).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 46 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 46).length 52 = true := by decide +kernel
  intro j hj
  have h : j < 52 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 20 then exact ⟨0, 20, by omega, by omega, pA_46_0⟩ else
  exact ⟨20, 32, by omega, by omega, pA_46_20⟩
theorem cA_47 : ∀ j < (ls1 syA startA firstA 47).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 47 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 47).length 51 = true := by decide +kernel
  intro j hj
  have h : j < 51 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 20 then exact ⟨0, 20, by omega, by omega, pA_47_0⟩ else
  exact ⟨20, 31, by omega, by omega, pA_47_20⟩
theorem cA_48 : ∀ j < (ls1 syA startA firstA 48).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 48 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 48).length 50 = true := by decide +kernel
  intro j hj
  have h : j < 50 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 20 then exact ⟨0, 20, by omega, by omega, pA_48_0⟩ else
  exact ⟨20, 30, by omega, by omega, pA_48_20⟩
theorem cA_49 : ∀ j < (ls1 syA startA firstA 49).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 49 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 49).length 49 = true := by decide +kernel
  intro j hj
  have h : j < 49 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 21 then exact ⟨0, 21, by omega, by omega, pA_49_0⟩ else
  exact ⟨21, 28, by omega, by omega, pA_49_21⟩
theorem cA_50 : ∀ j < (ls1 syA startA firstA 50).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 50 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 50).length 48 = true := by decide +kernel
  intro j hj
  have h : j < 48 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 21 then exact ⟨0, 21, by omega, by omega, pA_50_0⟩ else
  exact ⟨21, 27, by omega, by omega, pA_50_21⟩
theorem cA_51 : ∀ j < (ls1 syA startA firstA 51).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 51 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 51).length 47 = true := by decide +kernel
  intro j hj
  have h : j < 47 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 21 then exact ⟨0, 21, by omega, by omega, pA_51_0⟩ else
  exact ⟨21, 26, by omega, by omega, pA_51_21⟩
theorem cA_52 : ∀ j < (ls1 syA startA firstA 52).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 52 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 52).length 46 = true := by decide +kernel
  intro j hj
  have h : j < 46 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 22 then exact ⟨0, 22, by omega, by omega, pA_52_0⟩ else
  exact ⟨22, 24, by omega, by omega, pA_52_22⟩
theorem cA_53 : ∀ j < (ls1 syA startA firstA 53).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 53 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 53).length 45 = true := by decide +kernel
  intro j hj
  have h : j < 45 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 22 then exact ⟨0, 22, by omega, by omega, pA_53_0⟩ else
  exact ⟨22, 23, by omega, by omega, pA_53_22⟩
theorem cA_54 : ∀ j < (ls1 syA startA firstA 54).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 54 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 54).length 44 = true := by decide +kernel
  intro j hj
  have h : j < 44 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 23 then exact ⟨0, 23, by omega, by omega, pA_54_0⟩ else
  exact ⟨23, 21, by omega, by omega, pA_54_23⟩
theorem cA_55 : ∀ j < (ls1 syA startA firstA 55).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 55 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 55).length 43 = true := by decide +kernel
  intro j hj
  have h : j < 43 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 23 then exact ⟨0, 23, by omega, by omega, pA_55_0⟩ else
  exact ⟨23, 20, by omega, by omega, pA_55_23⟩
theorem cA_56 : ∀ j < (ls1 syA startA firstA 56).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 56 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 56).length 42 = true := by decide +kernel
  intro j hj
  have h : j < 42 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 24 then exact ⟨0, 24, by omega, by omega, pA_56_0⟩ else
  exact ⟨24, 18, by omega, by omega, pA_56_24⟩
theorem cA_57 : ∀ j < (ls1 syA startA firstA 57).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 57 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 57).length 41 = true := by decide +kernel
  intro j hj
  have h : j < 41 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 24 then exact ⟨0, 24, by omega, by omega, pA_57_0⟩ else
  exact ⟨24, 17, by omega, by omega, pA_57_24⟩
theorem cA_58 : ∀ j < (ls1 syA startA firstA 58).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 58 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 58).length 40 = true := by decide +kernel
  intro j hj
  have h : j < 40 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 25 then exact ⟨0, 25, by omega, by omega, pA_58_0⟩ else
  exact ⟨25, 15, by omega, by omega, pA_58_25⟩
theorem cA_59 : ∀ j < (ls1 syA startA firstA 59).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 59 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 59).length 39 = true := by decide +kernel
  intro j hj
  have h : j < 39 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 25 then exact ⟨0, 25, by omega, by omega, pA_59_0⟩ else
  exact ⟨25, 14, by omega, by omega, pA_59_25⟩
theorem cA_60 : ∀ j < (ls1 syA startA firstA 60).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 60 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 60).length 38 = true := by decide +kernel
  intro j hj
  have h : j < 38 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 26 then exact ⟨0, 26, by omega, by omega, pA_60_0⟩ else
  exact ⟨26, 12, by omega, by omega, pA_60_26⟩
theorem cA_61 : ∀ j < (ls1 syA startA firstA 61).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 61 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 61).length 37 = true := by decide +kernel
  intro j hj
  have h : j < 37 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 27 then exact ⟨0, 27, by omega, by omega, pA_61_0⟩ else
  exact ⟨27, 10, by omega, by omega, pA_61_27⟩
theorem cA_62 : ∀ j < (ls1 syA startA firstA 62).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 62 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 62).length 36 = true := by decide +kernel
  intro j hj
  have h : j < 36 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 28 then exact ⟨0, 28, by omega, by omega, pA_62_0⟩ else
  exact ⟨28, 8, by omega, by omega, pA_62_28⟩
theorem cA_63 : ∀ j < (ls1 syA startA firstA 63).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 63 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 63).length 35 = true := by decide +kernel
  intro j hj
  have h : j < 35 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 35, by omega, by omega, pA_63_0⟩
theorem cA_64 : ∀ j < (ls1 syA startA firstA 64).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 64 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 64).length 34 = true := by decide +kernel
  intro j hj
  have h : j < 34 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 34, by omega, by omega, pA_64_0⟩
theorem cA_65 : ∀ j < (ls1 syA startA firstA 65).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 65 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 65).length 33 = true := by decide +kernel
  intro j hj
  have h : j < 33 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 33, by omega, by omega, pA_65_0⟩
theorem cA_66 : ∀ j < (ls1 syA startA firstA 66).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 66 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 66).length 32 = true := by decide +kernel
  intro j hj
  have h : j < 32 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 32, by omega, by omega, pA_66_0⟩
theorem cA_67 : ∀ j < (ls1 syA startA firstA 67).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 67 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 67).length 31 = true := by decide +kernel
  intro j hj
  have h : j < 31 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 31, by omega, by omega, pA_67_0⟩
theorem cA_68 : ∀ j < (ls1 syA startA firstA 68).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 68 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 68).length 30 = true := by decide +kernel
  intro j hj
  have h : j < 30 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 30, by omega, by omega, pA_68_0⟩
theorem cA_69 : ∀ j < (ls1 syA startA firstA 69).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 69 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 69).length 29 = true := by decide +kernel
  intro j hj
  have h : j < 29 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 29, by omega, by omega, pA_69_0⟩
theorem cA_70 : ∀ j < (ls1 syA startA firstA 70).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 70 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 70).length 28 = true := by decide +kernel
  intro j hj
  have h : j < 28 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 28, by omega, by omega, pA_70_0⟩
theorem cA_71 : ∀ j < (ls1 syA startA firstA 71).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 71 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 71).length 27 = true := by decide +kernel
  intro j hj
  have h : j < 27 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 27, by omega, by omega, pA_71_0⟩
theorem cA_72 : ∀ j < (ls1 syA startA firstA 72).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 72 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 72).length 26 = true := by decide +kernel
  intro j hj
  have h : j < 26 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 26, by omega, by omega, pA_72_0⟩
theorem cA_73 : ∀ j < (ls1 syA startA firstA 73).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 73 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 73).length 25 = true := by decide +kernel
  intro j hj
  have h : j < 25 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 25, by omega, by omega, pA_73_0⟩
theorem cA_74 : ∀ j < (ls1 syA startA firstA 74).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 74 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 74).length 24 = true := by decide +kernel
  intro j hj
  have h : j < 24 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 24, by omega, by omega, pA_74_0⟩
theorem cA_75 : ∀ j < (ls1 syA startA firstA 75).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 75 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 75).length 23 = true := by decide +kernel
  intro j hj
  have h : j < 23 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 23, by omega, by omega, pA_75_0⟩
theorem cA_76 : ∀ j < (ls1 syA startA firstA 76).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 76 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 76).length 22 = true := by decide +kernel
  intro j hj
  have h : j < 22 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 22, by omega, by omega, pA_76_0⟩
theorem cA_77 : ∀ j < (ls1 syA startA firstA 77).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 77 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 77).length 21 = true := by decide +kernel
  intro j hj
  have h : j < 21 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 21, by omega, by omega, pA_77_0⟩
theorem cA_78 : ∀ j < (ls1 syA startA firstA 78).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syA openA startA firstA 78 a c = true := by
  have h : Nat.ble (ls1 syA startA firstA 78).length 20 = true := by decide +kernel
  intro j hj
  have h : j < 20 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 20, by omega, by omega, pA_78_0⟩

/-- **The search of the system A succeeds.** -/
theorem searchA : search syA openA 3 startA firstA = true := by
  refine search_of_pieces nodeA (fun i hi => ?_) (fun i hi => ?_) <;> rw [lengthA] at hi
  · match i, hi with
    | 0, _ => exact hA_0
    | 1, _ => exact hA_1
    | 2, _ => exact hA_2
    | 3, _ => exact hA_3
    | 4, _ => exact hA_4
    | 5, _ => exact hA_5
    | 6, _ => exact hA_6
    | 7, _ => exact hA_7
    | 8, _ => exact hA_8
    | 9, _ => exact hA_9
    | 10, _ => exact hA_10
    | 11, _ => exact hA_11
    | 12, _ => exact hA_12
    | 13, _ => exact hA_13
    | 14, _ => exact hA_14
    | 15, _ => exact hA_15
    | 16, _ => exact hA_16
    | 17, _ => exact hA_17
    | 18, _ => exact hA_18
    | 19, _ => exact hA_19
    | 20, _ => exact hA_20
    | 21, _ => exact hA_21
    | 22, _ => exact hA_22
    | 23, _ => exact hA_23
    | 24, _ => exact hA_24
    | 25, _ => exact hA_25
    | 26, _ => exact hA_26
    | 27, _ => exact hA_27
    | 28, _ => exact hA_28
    | 29, _ => exact hA_29
    | 30, _ => exact hA_30
    | 31, _ => exact hA_31
    | 32, _ => exact hA_32
    | 33, _ => exact hA_33
    | 34, _ => exact hA_34
    | 35, _ => exact hA_35
    | 36, _ => exact hA_36
    | 37, _ => exact hA_37
    | 38, _ => exact hA_38
    | 39, _ => exact hA_39
    | 40, _ => exact hA_40
    | 41, _ => exact hA_41
    | 42, _ => exact hA_42
    | 43, _ => exact hA_43
    | 44, _ => exact hA_44
    | 45, _ => exact hA_45
    | 46, _ => exact hA_46
    | 47, _ => exact hA_47
    | 48, _ => exact hA_48
    | 49, _ => exact hA_49
    | 50, _ => exact hA_50
    | 51, _ => exact hA_51
    | 52, _ => exact hA_52
    | 53, _ => exact hA_53
    | 54, _ => exact hA_54
    | 55, _ => exact hA_55
    | 56, _ => exact hA_56
    | 57, _ => exact hA_57
    | 58, _ => exact hA_58
    | 59, _ => exact hA_59
    | 60, _ => exact hA_60
    | 61, _ => exact hA_61
    | 62, _ => exact hA_62
    | 63, _ => exact hA_63
    | 64, _ => exact hA_64
    | 65, _ => exact hA_65
    | 66, _ => exact hA_66
    | 67, _ => exact hA_67
    | 68, _ => exact hA_68
    | 69, _ => exact hA_69
    | 70, _ => exact hA_70
    | 71, _ => exact hA_71
    | 72, _ => exact hA_72
    | 73, _ => exact hA_73
    | 74, _ => exact hA_74
    | 75, _ => exact hA_75
    | 76, _ => exact hA_76
    | 77, _ => exact hA_77
    | 78, _ => exact hA_78
    | i + 79, h => exact absurd h (by omega)
  · match i, hi with
    | 0, _ => exact cA_0
    | 1, _ => exact cA_1
    | 2, _ => exact cA_2
    | 3, _ => exact cA_3
    | 4, _ => exact cA_4
    | 5, _ => exact cA_5
    | 6, _ => exact cA_6
    | 7, _ => exact cA_7
    | 8, _ => exact cA_8
    | 9, _ => exact cA_9
    | 10, _ => exact cA_10
    | 11, _ => exact cA_11
    | 12, _ => exact cA_12
    | 13, _ => exact cA_13
    | 14, _ => exact cA_14
    | 15, _ => exact cA_15
    | 16, _ => exact cA_16
    | 17, _ => exact cA_17
    | 18, _ => exact cA_18
    | 19, _ => exact cA_19
    | 20, _ => exact cA_20
    | 21, _ => exact cA_21
    | 22, _ => exact cA_22
    | 23, _ => exact cA_23
    | 24, _ => exact cA_24
    | 25, _ => exact cA_25
    | 26, _ => exact cA_26
    | 27, _ => exact cA_27
    | 28, _ => exact cA_28
    | 29, _ => exact cA_29
    | 30, _ => exact cA_30
    | 31, _ => exact cA_31
    | 32, _ => exact cA_32
    | 33, _ => exact cA_33
    | 34, _ => exact cA_34
    | 35, _ => exact cA_35
    | 36, _ => exact cA_36
    | 37, _ => exact cA_37
    | 38, _ => exact cA_38
    | 39, _ => exact cA_39
    | 40, _ => exact cA_40
    | 41, _ => exact cA_41
    | 42, _ => exact cA_42
    | 43, _ => exact cA_43
    | 44, _ => exact cA_44
    | 45, _ => exact cA_45
    | 46, _ => exact cA_46
    | 47, _ => exact cA_47
    | 48, _ => exact cA_48
    | 49, _ => exact cA_49
    | 50, _ => exact cA_50
    | 51, _ => exact cA_51
    | 52, _ => exact cA_52
    | 53, _ => exact cA_53
    | 54, _ => exact cA_54
    | 55, _ => exact cA_55
    | 56, _ => exact cA_56
    | 57, _ => exact cA_57
    | 58, _ => exact cA_58
    | 59, _ => exact cA_59
    | 60, _ => exact cA_60
    | 61, _ => exact cA_61
    | 62, _ => exact cA_62
    | 63, _ => exact cA_63
    | 64, _ => exact cA_64
    | 65, _ => exact cA_65
    | 66, _ => exact cA_66
    | 67, _ => exact cA_67
    | 68, _ => exact cA_68
    | 69, _ => exact cA_69
    | 70, _ => exact cA_70
    | 71, _ => exact cA_71
    | 72, _ => exact cA_72
    | 73, _ => exact cA_73
    | 74, _ => exact cA_74
    | 75, _ => exact cA_75
    | 76, _ => exact cA_76
    | 77, _ => exact cA_77
    | 78, _ => exact cA_78
    | i + 79, h => exact absurd h (by omega)

end FiveMoreRays.Machine
