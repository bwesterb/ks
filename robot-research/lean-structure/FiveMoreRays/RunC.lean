import FiveMoreRays.RunC0
import FiveMoreRays.RunC1
import FiveMoreRays.RunC2
import FiveMoreRays.RunC3
import FiveMoreRays.RunC4
import FiveMoreRays.RunC5
import FiveMoreRays.RunC6

/-! Written by `py/genrun.py`: the pieces of the search put together. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem nodeC : node syC openC startC = true := by decide +kernel
theorem lengthC : firstC.length = 66 := by decide +kernel
theorem cC_0 : ∀ j < (ls1 syC startC firstC 0).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 0 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 0).length 85 = true := by decide +kernel
  intro j hj
  have h : j < 85 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pC_0_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pC_0_13⟩ else
  if h28 : j < 46 then exact ⟨28, 18, by omega, by omega, pC_0_28⟩ else
  if h46 : j < 71 then exact ⟨46, 25, by omega, by omega, pC_0_46⟩ else
  exact ⟨71, 14, by omega, by omega, pC_0_71⟩
theorem cC_1 : ∀ j < (ls1 syC startC firstC 1).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 1 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 1).length 84 = true := by decide +kernel
  intro j hj
  have h : j < 84 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pC_1_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pC_1_13⟩ else
  if h28 : j < 46 then exact ⟨28, 18, by omega, by omega, pC_1_28⟩ else
  if h46 : j < 72 then exact ⟨46, 26, by omega, by omega, pC_1_46⟩ else
  exact ⟨72, 12, by omega, by omega, pC_1_72⟩
theorem cC_2 : ∀ j < (ls1 syC startC firstC 2).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 2 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 2).length 83 = true := by decide +kernel
  intro j hj
  have h : j < 83 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pC_2_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pC_2_13⟩ else
  if h28 : j < 47 then exact ⟨28, 19, by omega, by omega, pC_2_28⟩ else
  if h47 : j < 75 then exact ⟨47, 28, by omega, by omega, pC_2_47⟩ else
  exact ⟨75, 8, by omega, by omega, pC_2_75⟩
theorem cC_3 : ∀ j < (ls1 syC startC firstC 3).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 3 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 3).length 82 = true := by decide +kernel
  intro j hj
  have h : j < 82 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pC_3_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pC_3_13⟩ else
  if h28 : j < 47 then exact ⟨28, 19, by omega, by omega, pC_3_28⟩ else
  exact ⟨47, 35, by omega, by omega, pC_3_47⟩
theorem cC_4 : ∀ j < (ls1 syC startC firstC 4).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 4 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 4).length 81 = true := by decide +kernel
  intro j hj
  have h : j < 81 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pC_4_0⟩ else
  if h13 : j < 29 then exact ⟨13, 16, by omega, by omega, pC_4_13⟩ else
  if h29 : j < 49 then exact ⟨29, 20, by omega, by omega, pC_4_29⟩ else
  exact ⟨49, 32, by omega, by omega, pC_4_49⟩
theorem cC_5 : ∀ j < (ls1 syC startC firstC 5).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 5 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 5).length 80 = true := by decide +kernel
  intro j hj
  have h : j < 80 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pC_5_0⟩ else
  if h14 : j < 30 then exact ⟨14, 16, by omega, by omega, pC_5_14⟩ else
  if h30 : j < 50 then exact ⟨30, 20, by omega, by omega, pC_5_30⟩ else
  exact ⟨50, 30, by omega, by omega, pC_5_50⟩
theorem cC_6 : ∀ j < (ls1 syC startC firstC 6).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 6 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 6).length 79 = true := by decide +kernel
  intro j hj
  have h : j < 79 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pC_6_0⟩ else
  if h14 : j < 30 then exact ⟨14, 16, by omega, by omega, pC_6_14⟩ else
  if h30 : j < 51 then exact ⟨30, 21, by omega, by omega, pC_6_30⟩ else
  exact ⟨51, 28, by omega, by omega, pC_6_51⟩
theorem cC_7 : ∀ j < (ls1 syC startC firstC 7).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 7 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 7).length 78 = true := by decide +kernel
  intro j hj
  have h : j < 78 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pC_7_0⟩ else
  if h14 : j < 30 then exact ⟨14, 16, by omega, by omega, pC_7_14⟩ else
  if h30 : j < 51 then exact ⟨30, 21, by omega, by omega, pC_7_30⟩ else
  exact ⟨51, 27, by omega, by omega, pC_7_51⟩
theorem cC_8 : ∀ j < (ls1 syC startC firstC 8).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 8 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 8).length 77 = true := by decide +kernel
  intro j hj
  have h : j < 77 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pC_8_0⟩ else
  if h14 : j < 31 then exact ⟨14, 17, by omega, by omega, pC_8_14⟩ else
  if h31 : j < 53 then exact ⟨31, 22, by omega, by omega, pC_8_31⟩ else
  exact ⟨53, 24, by omega, by omega, pC_8_53⟩
theorem cC_9 : ∀ j < (ls1 syC startC firstC 9).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 9 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 9).length 76 = true := by decide +kernel
  intro j hj
  have h : j < 76 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pC_9_0⟩ else
  if h14 : j < 31 then exact ⟨14, 17, by omega, by omega, pC_9_14⟩ else
  if h31 : j < 53 then exact ⟨31, 22, by omega, by omega, pC_9_31⟩ else
  exact ⟨53, 23, by omega, by omega, pC_9_53⟩
theorem cC_10 : ∀ j < (ls1 syC startC firstC 10).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 10 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 10).length 75 = true := by decide +kernel
  intro j hj
  have h : j < 75 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pC_10_0⟩ else
  if h14 : j < 31 then exact ⟨14, 17, by omega, by omega, pC_10_14⟩ else
  if h31 : j < 54 then exact ⟨31, 23, by omega, by omega, pC_10_31⟩ else
  exact ⟨54, 21, by omega, by omega, pC_10_54⟩
theorem cC_11 : ∀ j < (ls1 syC startC firstC 11).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 11 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 11).length 74 = true := by decide +kernel
  intro j hj
  have h : j < 74 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pC_11_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pC_11_15⟩ else
  if h33 : j < 57 then exact ⟨33, 24, by omega, by omega, pC_11_33⟩ else
  exact ⟨57, 17, by omega, by omega, pC_11_57⟩
theorem cC_12 : ∀ j < (ls1 syC startC firstC 12).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 12 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 12).length 73 = true := by decide +kernel
  intro j hj
  have h : j < 73 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pC_12_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pC_12_15⟩ else
  if h33 : j < 58 then exact ⟨33, 25, by omega, by omega, pC_12_33⟩ else
  exact ⟨58, 15, by omega, by omega, pC_12_58⟩
theorem cC_13 : ∀ j < (ls1 syC startC firstC 13).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 13 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 13).length 72 = true := by decide +kernel
  intro j hj
  have h : j < 72 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pC_13_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pC_13_15⟩ else
  if h33 : j < 58 then exact ⟨33, 25, by omega, by omega, pC_13_33⟩ else
  exact ⟨58, 14, by omega, by omega, pC_13_58⟩
theorem cC_14 : ∀ j < (ls1 syC startC firstC 14).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 14 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 14).length 71 = true := by decide +kernel
  intro j hj
  have h : j < 71 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pC_14_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pC_14_15⟩ else
  if h33 : j < 59 then exact ⟨33, 26, by omega, by omega, pC_14_33⟩ else
  exact ⟨59, 12, by omega, by omega, pC_14_59⟩
theorem cC_15 : ∀ j < (ls1 syC startC firstC 15).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 15 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 15).length 70 = true := by decide +kernel
  intro j hj
  have h : j < 70 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pC_15_0⟩ else
  if h15 : j < 34 then exact ⟨15, 19, by omega, by omega, pC_15_15⟩ else
  if h34 : j < 62 then exact ⟨34, 28, by omega, by omega, pC_15_34⟩ else
  exact ⟨62, 8, by omega, by omega, pC_15_62⟩
theorem cC_16 : ∀ j < (ls1 syC startC firstC 16).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 16 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 16).length 69 = true := by decide +kernel
  intro j hj
  have h : j < 69 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pC_16_0⟩ else
  if h15 : j < 34 then exact ⟨15, 19, by omega, by omega, pC_16_15⟩ else
  exact ⟨34, 35, by omega, by omega, pC_16_34⟩
theorem cC_17 : ∀ j < (ls1 syC startC firstC 17).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 17 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 17).length 68 = true := by decide +kernel
  intro j hj
  have h : j < 68 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pC_17_0⟩ else
  if h16 : j < 36 then exact ⟨16, 20, by omega, by omega, pC_17_16⟩ else
  exact ⟨36, 32, by omega, by omega, pC_17_36⟩
theorem cC_18 : ∀ j < (ls1 syC startC firstC 18).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 18 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 18).length 67 = true := by decide +kernel
  intro j hj
  have h : j < 67 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pC_18_0⟩ else
  if h16 : j < 36 then exact ⟨16, 20, by omega, by omega, pC_18_16⟩ else
  exact ⟨36, 31, by omega, by omega, pC_18_36⟩
theorem cC_19 : ∀ j < (ls1 syC startC firstC 19).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 19 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 19).length 66 = true := by decide +kernel
  intro j hj
  have h : j < 66 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pC_19_0⟩ else
  if h16 : j < 36 then exact ⟨16, 20, by omega, by omega, pC_19_16⟩ else
  exact ⟨36, 30, by omega, by omega, pC_19_36⟩
theorem cC_20 : ∀ j < (ls1 syC startC firstC 20).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 20 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 20).length 65 = true := by decide +kernel
  intro j hj
  have h : j < 65 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pC_20_0⟩ else
  if h16 : j < 37 then exact ⟨16, 21, by omega, by omega, pC_20_16⟩ else
  exact ⟨37, 28, by omega, by omega, pC_20_37⟩
theorem cC_21 : ∀ j < (ls1 syC startC firstC 21).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 21 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 21).length 64 = true := by decide +kernel
  intro j hj
  have h : j < 64 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pC_21_0⟩ else
  if h16 : j < 37 then exact ⟨16, 21, by omega, by omega, pC_21_16⟩ else
  exact ⟨37, 27, by omega, by omega, pC_21_37⟩
theorem cC_22 : ∀ j < (ls1 syC startC firstC 22).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 22 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 22).length 63 = true := by decide +kernel
  intro j hj
  have h : j < 63 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pC_22_0⟩ else
  if h17 : j < 39 then exact ⟨17, 22, by omega, by omega, pC_22_17⟩ else
  exact ⟨39, 24, by omega, by omega, pC_22_39⟩
theorem cC_23 : ∀ j < (ls1 syC startC firstC 23).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 23 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 23).length 62 = true := by decide +kernel
  intro j hj
  have h : j < 62 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pC_23_0⟩ else
  if h17 : j < 39 then exact ⟨17, 22, by omega, by omega, pC_23_17⟩ else
  exact ⟨39, 23, by omega, by omega, pC_23_39⟩
theorem cC_24 : ∀ j < (ls1 syC startC firstC 24).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 24 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 24).length 61 = true := by decide +kernel
  intro j hj
  have h : j < 61 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pC_24_0⟩ else
  if h17 : j < 40 then exact ⟨17, 23, by omega, by omega, pC_24_17⟩ else
  exact ⟨40, 21, by omega, by omega, pC_24_40⟩
theorem cC_25 : ∀ j < (ls1 syC startC firstC 25).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 25 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 25).length 60 = true := by decide +kernel
  intro j hj
  have h : j < 60 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pC_25_0⟩ else
  if h17 : j < 40 then exact ⟨17, 23, by omega, by omega, pC_25_17⟩ else
  exact ⟨40, 20, by omega, by omega, pC_25_40⟩
theorem cC_26 : ∀ j < (ls1 syC startC firstC 26).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 26 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 26).length 59 = true := by decide +kernel
  intro j hj
  have h : j < 59 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pC_26_0⟩ else
  if h18 : j < 42 then exact ⟨18, 24, by omega, by omega, pC_26_18⟩ else
  exact ⟨42, 17, by omega, by omega, pC_26_42⟩
theorem cC_27 : ∀ j < (ls1 syC startC firstC 27).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 27 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 27).length 58 = true := by decide +kernel
  intro j hj
  have h : j < 58 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pC_27_0⟩ else
  if h18 : j < 43 then exact ⟨18, 25, by omega, by omega, pC_27_18⟩ else
  exact ⟨43, 15, by omega, by omega, pC_27_43⟩
theorem cC_28 : ∀ j < (ls1 syC startC firstC 28).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 28 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 28).length 57 = true := by decide +kernel
  intro j hj
  have h : j < 57 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pC_28_0⟩ else
  if h18 : j < 43 then exact ⟨18, 25, by omega, by omega, pC_28_18⟩ else
  exact ⟨43, 14, by omega, by omega, pC_28_43⟩
theorem cC_29 : ∀ j < (ls1 syC startC firstC 29).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 29 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 29).length 56 = true := by decide +kernel
  intro j hj
  have h : j < 56 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pC_29_0⟩ else
  if h18 : j < 44 then exact ⟨18, 26, by omega, by omega, pC_29_18⟩ else
  exact ⟨44, 12, by omega, by omega, pC_29_44⟩
theorem cC_30 : ∀ j < (ls1 syC startC firstC 30).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 30 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 30).length 55 = true := by decide +kernel
  intro j hj
  have h : j < 55 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 19 then exact ⟨0, 19, by omega, by omega, pC_30_0⟩ else
  if h19 : j < 47 then exact ⟨19, 28, by omega, by omega, pC_30_19⟩ else
  exact ⟨47, 8, by omega, by omega, pC_30_47⟩
theorem cC_31 : ∀ j < (ls1 syC startC firstC 31).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 31 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 31).length 54 = true := by decide +kernel
  intro j hj
  have h : j < 54 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 19 then exact ⟨0, 19, by omega, by omega, pC_31_0⟩ else
  exact ⟨19, 35, by omega, by omega, pC_31_19⟩
theorem cC_32 : ∀ j < (ls1 syC startC firstC 32).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 32 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 32).length 53 = true := by decide +kernel
  intro j hj
  have h : j < 53 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 19 then exact ⟨0, 19, by omega, by omega, pC_32_0⟩ else
  exact ⟨19, 34, by omega, by omega, pC_32_19⟩
theorem cC_33 : ∀ j < (ls1 syC startC firstC 33).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 33 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 33).length 52 = true := by decide +kernel
  intro j hj
  have h : j < 52 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 20 then exact ⟨0, 20, by omega, by omega, pC_33_0⟩ else
  exact ⟨20, 32, by omega, by omega, pC_33_20⟩
theorem cC_34 : ∀ j < (ls1 syC startC firstC 34).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 34 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 34).length 51 = true := by decide +kernel
  intro j hj
  have h : j < 51 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 20 then exact ⟨0, 20, by omega, by omega, pC_34_0⟩ else
  exact ⟨20, 31, by omega, by omega, pC_34_20⟩
theorem cC_35 : ∀ j < (ls1 syC startC firstC 35).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 35 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 35).length 50 = true := by decide +kernel
  intro j hj
  have h : j < 50 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 20 then exact ⟨0, 20, by omega, by omega, pC_35_0⟩ else
  exact ⟨20, 30, by omega, by omega, pC_35_20⟩
theorem cC_36 : ∀ j < (ls1 syC startC firstC 36).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 36 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 36).length 49 = true := by decide +kernel
  intro j hj
  have h : j < 49 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 21 then exact ⟨0, 21, by omega, by omega, pC_36_0⟩ else
  exact ⟨21, 28, by omega, by omega, pC_36_21⟩
theorem cC_37 : ∀ j < (ls1 syC startC firstC 37).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 37 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 37).length 48 = true := by decide +kernel
  intro j hj
  have h : j < 48 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 21 then exact ⟨0, 21, by omega, by omega, pC_37_0⟩ else
  exact ⟨21, 27, by omega, by omega, pC_37_21⟩
theorem cC_38 : ∀ j < (ls1 syC startC firstC 38).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 38 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 38).length 47 = true := by decide +kernel
  intro j hj
  have h : j < 47 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 21 then exact ⟨0, 21, by omega, by omega, pC_38_0⟩ else
  exact ⟨21, 26, by omega, by omega, pC_38_21⟩
theorem cC_39 : ∀ j < (ls1 syC startC firstC 39).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 39 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 39).length 46 = true := by decide +kernel
  intro j hj
  have h : j < 46 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 22 then exact ⟨0, 22, by omega, by omega, pC_39_0⟩ else
  exact ⟨22, 24, by omega, by omega, pC_39_22⟩
theorem cC_40 : ∀ j < (ls1 syC startC firstC 40).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 40 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 40).length 45 = true := by decide +kernel
  intro j hj
  have h : j < 45 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 22 then exact ⟨0, 22, by omega, by omega, pC_40_0⟩ else
  exact ⟨22, 23, by omega, by omega, pC_40_22⟩
theorem cC_41 : ∀ j < (ls1 syC startC firstC 41).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 41 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 41).length 44 = true := by decide +kernel
  intro j hj
  have h : j < 44 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 23 then exact ⟨0, 23, by omega, by omega, pC_41_0⟩ else
  exact ⟨23, 21, by omega, by omega, pC_41_23⟩
theorem cC_42 : ∀ j < (ls1 syC startC firstC 42).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 42 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 42).length 43 = true := by decide +kernel
  intro j hj
  have h : j < 43 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 23 then exact ⟨0, 23, by omega, by omega, pC_42_0⟩ else
  exact ⟨23, 20, by omega, by omega, pC_42_23⟩
theorem cC_43 : ∀ j < (ls1 syC startC firstC 43).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 43 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 43).length 42 = true := by decide +kernel
  intro j hj
  have h : j < 42 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 24 then exact ⟨0, 24, by omega, by omega, pC_43_0⟩ else
  exact ⟨24, 18, by omega, by omega, pC_43_24⟩
theorem cC_44 : ∀ j < (ls1 syC startC firstC 44).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 44 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 44).length 41 = true := by decide +kernel
  intro j hj
  have h : j < 41 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 24 then exact ⟨0, 24, by omega, by omega, pC_44_0⟩ else
  exact ⟨24, 17, by omega, by omega, pC_44_24⟩
theorem cC_45 : ∀ j < (ls1 syC startC firstC 45).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 45 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 45).length 40 = true := by decide +kernel
  intro j hj
  have h : j < 40 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 25 then exact ⟨0, 25, by omega, by omega, pC_45_0⟩ else
  exact ⟨25, 15, by omega, by omega, pC_45_25⟩
theorem cC_46 : ∀ j < (ls1 syC startC firstC 46).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 46 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 46).length 39 = true := by decide +kernel
  intro j hj
  have h : j < 39 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 25 then exact ⟨0, 25, by omega, by omega, pC_46_0⟩ else
  exact ⟨25, 14, by omega, by omega, pC_46_25⟩
theorem cC_47 : ∀ j < (ls1 syC startC firstC 47).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 47 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 47).length 38 = true := by decide +kernel
  intro j hj
  have h : j < 38 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 26 then exact ⟨0, 26, by omega, by omega, pC_47_0⟩ else
  exact ⟨26, 12, by omega, by omega, pC_47_26⟩
theorem cC_48 : ∀ j < (ls1 syC startC firstC 48).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 48 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 48).length 37 = true := by decide +kernel
  intro j hj
  have h : j < 37 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 27 then exact ⟨0, 27, by omega, by omega, pC_48_0⟩ else
  exact ⟨27, 10, by omega, by omega, pC_48_27⟩
theorem cC_49 : ∀ j < (ls1 syC startC firstC 49).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 49 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 49).length 36 = true := by decide +kernel
  intro j hj
  have h : j < 36 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 28 then exact ⟨0, 28, by omega, by omega, pC_49_0⟩ else
  exact ⟨28, 8, by omega, by omega, pC_49_28⟩
theorem cC_50 : ∀ j < (ls1 syC startC firstC 50).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 50 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 50).length 35 = true := by decide +kernel
  intro j hj
  have h : j < 35 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 35, by omega, by omega, pC_50_0⟩
theorem cC_51 : ∀ j < (ls1 syC startC firstC 51).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 51 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 51).length 34 = true := by decide +kernel
  intro j hj
  have h : j < 34 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 34, by omega, by omega, pC_51_0⟩
theorem cC_52 : ∀ j < (ls1 syC startC firstC 52).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 52 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 52).length 33 = true := by decide +kernel
  intro j hj
  have h : j < 33 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 33, by omega, by omega, pC_52_0⟩
theorem cC_53 : ∀ j < (ls1 syC startC firstC 53).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 53 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 53).length 32 = true := by decide +kernel
  intro j hj
  have h : j < 32 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 32, by omega, by omega, pC_53_0⟩
theorem cC_54 : ∀ j < (ls1 syC startC firstC 54).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 54 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 54).length 31 = true := by decide +kernel
  intro j hj
  have h : j < 31 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 31, by omega, by omega, pC_54_0⟩
theorem cC_55 : ∀ j < (ls1 syC startC firstC 55).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 55 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 55).length 30 = true := by decide +kernel
  intro j hj
  have h : j < 30 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 30, by omega, by omega, pC_55_0⟩
theorem cC_56 : ∀ j < (ls1 syC startC firstC 56).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 56 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 56).length 29 = true := by decide +kernel
  intro j hj
  have h : j < 29 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 29, by omega, by omega, pC_56_0⟩
theorem cC_57 : ∀ j < (ls1 syC startC firstC 57).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 57 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 57).length 28 = true := by decide +kernel
  intro j hj
  have h : j < 28 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 28, by omega, by omega, pC_57_0⟩
theorem cC_58 : ∀ j < (ls1 syC startC firstC 58).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 58 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 58).length 27 = true := by decide +kernel
  intro j hj
  have h : j < 27 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 27, by omega, by omega, pC_58_0⟩
theorem cC_59 : ∀ j < (ls1 syC startC firstC 59).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 59 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 59).length 26 = true := by decide +kernel
  intro j hj
  have h : j < 26 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 26, by omega, by omega, pC_59_0⟩
theorem cC_60 : ∀ j < (ls1 syC startC firstC 60).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 60 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 60).length 25 = true := by decide +kernel
  intro j hj
  have h : j < 25 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 25, by omega, by omega, pC_60_0⟩
theorem cC_61 : ∀ j < (ls1 syC startC firstC 61).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 61 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 61).length 24 = true := by decide +kernel
  intro j hj
  have h : j < 24 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 24, by omega, by omega, pC_61_0⟩
theorem cC_62 : ∀ j < (ls1 syC startC firstC 62).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 62 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 62).length 23 = true := by decide +kernel
  intro j hj
  have h : j < 23 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 23, by omega, by omega, pC_62_0⟩
theorem cC_63 : ∀ j < (ls1 syC startC firstC 63).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 63 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 63).length 22 = true := by decide +kernel
  intro j hj
  have h : j < 22 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 22, by omega, by omega, pC_63_0⟩
theorem cC_64 : ∀ j < (ls1 syC startC firstC 64).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 64 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 64).length 21 = true := by decide +kernel
  intro j hj
  have h : j < 21 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 21, by omega, by omega, pC_64_0⟩
theorem cC_65 : ∀ j < (ls1 syC startC firstC 65).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syC openC startC firstC 65 a c = true := by
  have h : Nat.ble (ls1 syC startC firstC 65).length 20 = true := by decide +kernel
  intro j hj
  have h : j < 20 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 20, by omega, by omega, pC_65_0⟩

/-- **The search of the system C succeeds.** -/
theorem searchC : search syC openC 3 startC firstC = true := by
  refine search_of_pieces nodeC (fun i hi => ?_) (fun i hi => ?_) <;> rw [lengthC] at hi
  · match i, hi with
    | 0, _ => exact hC_0
    | 1, _ => exact hC_1
    | 2, _ => exact hC_2
    | 3, _ => exact hC_3
    | 4, _ => exact hC_4
    | 5, _ => exact hC_5
    | 6, _ => exact hC_6
    | 7, _ => exact hC_7
    | 8, _ => exact hC_8
    | 9, _ => exact hC_9
    | 10, _ => exact hC_10
    | 11, _ => exact hC_11
    | 12, _ => exact hC_12
    | 13, _ => exact hC_13
    | 14, _ => exact hC_14
    | 15, _ => exact hC_15
    | 16, _ => exact hC_16
    | 17, _ => exact hC_17
    | 18, _ => exact hC_18
    | 19, _ => exact hC_19
    | 20, _ => exact hC_20
    | 21, _ => exact hC_21
    | 22, _ => exact hC_22
    | 23, _ => exact hC_23
    | 24, _ => exact hC_24
    | 25, _ => exact hC_25
    | 26, _ => exact hC_26
    | 27, _ => exact hC_27
    | 28, _ => exact hC_28
    | 29, _ => exact hC_29
    | 30, _ => exact hC_30
    | 31, _ => exact hC_31
    | 32, _ => exact hC_32
    | 33, _ => exact hC_33
    | 34, _ => exact hC_34
    | 35, _ => exact hC_35
    | 36, _ => exact hC_36
    | 37, _ => exact hC_37
    | 38, _ => exact hC_38
    | 39, _ => exact hC_39
    | 40, _ => exact hC_40
    | 41, _ => exact hC_41
    | 42, _ => exact hC_42
    | 43, _ => exact hC_43
    | 44, _ => exact hC_44
    | 45, _ => exact hC_45
    | 46, _ => exact hC_46
    | 47, _ => exact hC_47
    | 48, _ => exact hC_48
    | 49, _ => exact hC_49
    | 50, _ => exact hC_50
    | 51, _ => exact hC_51
    | 52, _ => exact hC_52
    | 53, _ => exact hC_53
    | 54, _ => exact hC_54
    | 55, _ => exact hC_55
    | 56, _ => exact hC_56
    | 57, _ => exact hC_57
    | 58, _ => exact hC_58
    | 59, _ => exact hC_59
    | 60, _ => exact hC_60
    | 61, _ => exact hC_61
    | 62, _ => exact hC_62
    | 63, _ => exact hC_63
    | 64, _ => exact hC_64
    | 65, _ => exact hC_65
    | i + 66, h => exact absurd h (by omega)
  · match i, hi with
    | 0, _ => exact cC_0
    | 1, _ => exact cC_1
    | 2, _ => exact cC_2
    | 3, _ => exact cC_3
    | 4, _ => exact cC_4
    | 5, _ => exact cC_5
    | 6, _ => exact cC_6
    | 7, _ => exact cC_7
    | 8, _ => exact cC_8
    | 9, _ => exact cC_9
    | 10, _ => exact cC_10
    | 11, _ => exact cC_11
    | 12, _ => exact cC_12
    | 13, _ => exact cC_13
    | 14, _ => exact cC_14
    | 15, _ => exact cC_15
    | 16, _ => exact cC_16
    | 17, _ => exact cC_17
    | 18, _ => exact cC_18
    | 19, _ => exact cC_19
    | 20, _ => exact cC_20
    | 21, _ => exact cC_21
    | 22, _ => exact cC_22
    | 23, _ => exact cC_23
    | 24, _ => exact cC_24
    | 25, _ => exact cC_25
    | 26, _ => exact cC_26
    | 27, _ => exact cC_27
    | 28, _ => exact cC_28
    | 29, _ => exact cC_29
    | 30, _ => exact cC_30
    | 31, _ => exact cC_31
    | 32, _ => exact cC_32
    | 33, _ => exact cC_33
    | 34, _ => exact cC_34
    | 35, _ => exact cC_35
    | 36, _ => exact cC_36
    | 37, _ => exact cC_37
    | 38, _ => exact cC_38
    | 39, _ => exact cC_39
    | 40, _ => exact cC_40
    | 41, _ => exact cC_41
    | 42, _ => exact cC_42
    | 43, _ => exact cC_43
    | 44, _ => exact cC_44
    | 45, _ => exact cC_45
    | 46, _ => exact cC_46
    | 47, _ => exact cC_47
    | 48, _ => exact cC_48
    | 49, _ => exact cC_49
    | 50, _ => exact cC_50
    | 51, _ => exact cC_51
    | 52, _ => exact cC_52
    | 53, _ => exact cC_53
    | 54, _ => exact cC_54
    | 55, _ => exact cC_55
    | 56, _ => exact cC_56
    | 57, _ => exact cC_57
    | 58, _ => exact cC_58
    | 59, _ => exact cC_59
    | 60, _ => exact cC_60
    | 61, _ => exact cC_61
    | 62, _ => exact cC_62
    | 63, _ => exact cC_63
    | 64, _ => exact cC_64
    | 65, _ => exact cC_65
    | i + 66, h => exact absurd h (by omega)

end FiveMoreRays.Machine
