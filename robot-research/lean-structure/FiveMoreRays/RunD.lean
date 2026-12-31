import FiveMoreRays.RunD0
import FiveMoreRays.RunD1
import FiveMoreRays.RunD2
import FiveMoreRays.RunD3
import FiveMoreRays.RunD4
import FiveMoreRays.RunD5
import FiveMoreRays.RunD6
import FiveMoreRays.RunD7
import FiveMoreRays.RunD8
import FiveMoreRays.RunD9
import FiveMoreRays.RunD10
import FiveMoreRays.RunD11
import FiveMoreRays.RunD12
import FiveMoreRays.RunD13
import FiveMoreRays.RunD14

/-! Written by `py/genrun.py`: the pieces of the search put together. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem nodeD : node syD openD startD = true := by decide +kernel
theorem lengthD : firstD.length = 95 := by decide +kernel
theorem cD_0 : ∀ j < (ls1 syD startD firstD 0).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 0 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 0).length 115 = true := by decide +kernel
  intro j hj
  have h : j < 115 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 10 then exact ⟨0, 10, by omega, by omega, pD_0_0⟩ else
  if h10 : j < 21 then exact ⟨10, 11, by omega, by omega, pD_0_10⟩ else
  if h21 : j < 33 then exact ⟨21, 12, by omega, by omega, pD_0_21⟩ else
  if h33 : j < 46 then exact ⟨33, 13, by omega, by omega, pD_0_33⟩ else
  if h46 : j < 61 then exact ⟨46, 15, by omega, by omega, pD_0_46⟩ else
  if h61 : j < 80 then exact ⟨61, 19, by omega, by omega, pD_0_61⟩ else
  exact ⟨80, 35, by omega, by omega, pD_0_80⟩
theorem cD_1 : ∀ j < (ls1 syD startD firstD 1).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 1 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 1).length 114 = true := by decide +kernel
  intro j hj
  have h : j < 114 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 10 then exact ⟨0, 10, by omega, by omega, pD_1_0⟩ else
  if h10 : j < 21 then exact ⟨10, 11, by omega, by omega, pD_1_10⟩ else
  if h21 : j < 33 then exact ⟨21, 12, by omega, by omega, pD_1_21⟩ else
  if h33 : j < 46 then exact ⟨33, 13, by omega, by omega, pD_1_33⟩ else
  if h46 : j < 61 then exact ⟨46, 15, by omega, by omega, pD_1_46⟩ else
  if h61 : j < 80 then exact ⟨61, 19, by omega, by omega, pD_1_61⟩ else
  exact ⟨80, 34, by omega, by omega, pD_1_80⟩
theorem cD_2 : ∀ j < (ls1 syD startD firstD 2).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 2 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 2).length 113 = true := by decide +kernel
  intro j hj
  have h : j < 113 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 10 then exact ⟨0, 10, by omega, by omega, pD_2_0⟩ else
  if h10 : j < 21 then exact ⟨10, 11, by omega, by omega, pD_2_10⟩ else
  if h21 : j < 33 then exact ⟨21, 12, by omega, by omega, pD_2_21⟩ else
  if h33 : j < 46 then exact ⟨33, 13, by omega, by omega, pD_2_33⟩ else
  if h46 : j < 62 then exact ⟨46, 16, by omega, by omega, pD_2_46⟩ else
  if h62 : j < 82 then exact ⟨62, 20, by omega, by omega, pD_2_62⟩ else
  exact ⟨82, 31, by omega, by omega, pD_2_82⟩
theorem cD_3 : ∀ j < (ls1 syD startD firstD 3).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 3 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 3).length 112 = true := by decide +kernel
  intro j hj
  have h : j < 112 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 10 then exact ⟨0, 10, by omega, by omega, pD_3_0⟩ else
  if h10 : j < 21 then exact ⟨10, 11, by omega, by omega, pD_3_10⟩ else
  if h21 : j < 33 then exact ⟨21, 12, by omega, by omega, pD_3_21⟩ else
  if h33 : j < 47 then exact ⟨33, 14, by omega, by omega, pD_3_33⟩ else
  if h47 : j < 63 then exact ⟨47, 16, by omega, by omega, pD_3_47⟩ else
  if h63 : j < 83 then exact ⟨63, 20, by omega, by omega, pD_3_63⟩ else
  exact ⟨83, 29, by omega, by omega, pD_3_83⟩
theorem cD_4 : ∀ j < (ls1 syD startD firstD 4).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 4 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 4).length 111 = true := by decide +kernel
  intro j hj
  have h : j < 111 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 10 then exact ⟨0, 10, by omega, by omega, pD_4_0⟩ else
  if h10 : j < 21 then exact ⟨10, 11, by omega, by omega, pD_4_10⟩ else
  if h21 : j < 33 then exact ⟨21, 12, by omega, by omega, pD_4_21⟩ else
  if h33 : j < 47 then exact ⟨33, 14, by omega, by omega, pD_4_33⟩ else
  if h47 : j < 63 then exact ⟨47, 16, by omega, by omega, pD_4_47⟩ else
  if h63 : j < 84 then exact ⟨63, 21, by omega, by omega, pD_4_63⟩ else
  exact ⟨84, 27, by omega, by omega, pD_4_84⟩
theorem cD_5 : ∀ j < (ls1 syD startD firstD 5).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 5 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 5).length 110 = true := by decide +kernel
  intro j hj
  have h : j < 110 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 10 then exact ⟨0, 10, by omega, by omega, pD_5_0⟩ else
  if h10 : j < 21 then exact ⟨10, 11, by omega, by omega, pD_5_10⟩ else
  if h21 : j < 33 then exact ⟨21, 12, by omega, by omega, pD_5_21⟩ else
  if h33 : j < 47 then exact ⟨33, 14, by omega, by omega, pD_5_33⟩ else
  if h47 : j < 63 then exact ⟨47, 16, by omega, by omega, pD_5_47⟩ else
  if h63 : j < 84 then exact ⟨63, 21, by omega, by omega, pD_5_63⟩ else
  exact ⟨84, 26, by omega, by omega, pD_5_84⟩
theorem cD_6 : ∀ j < (ls1 syD startD firstD 6).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 6 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 6).length 109 = true := by decide +kernel
  intro j hj
  have h : j < 109 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 10 then exact ⟨0, 10, by omega, by omega, pD_6_0⟩ else
  if h10 : j < 21 then exact ⟨10, 11, by omega, by omega, pD_6_10⟩ else
  if h21 : j < 33 then exact ⟨21, 12, by omega, by omega, pD_6_21⟩ else
  if h33 : j < 47 then exact ⟨33, 14, by omega, by omega, pD_6_33⟩ else
  if h47 : j < 64 then exact ⟨47, 17, by omega, by omega, pD_6_47⟩ else
  if h64 : j < 86 then exact ⟨64, 22, by omega, by omega, pD_6_64⟩ else
  exact ⟨86, 23, by omega, by omega, pD_6_86⟩
theorem cD_7 : ∀ j < (ls1 syD startD firstD 7).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 7 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 7).length 108 = true := by decide +kernel
  intro j hj
  have h : j < 108 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 11 then exact ⟨0, 11, by omega, by omega, pD_7_0⟩ else
  if h11 : j < 23 then exact ⟨11, 12, by omega, by omega, pD_7_11⟩ else
  if h23 : j < 36 then exact ⟨23, 13, by omega, by omega, pD_7_23⟩ else
  if h36 : j < 51 then exact ⟨36, 15, by omega, by omega, pD_7_36⟩ else
  if h51 : j < 69 then exact ⟨51, 18, by omega, by omega, pD_7_51⟩ else
  if h69 : j < 94 then exact ⟨69, 25, by omega, by omega, pD_7_69⟩ else
  exact ⟨94, 14, by omega, by omega, pD_7_94⟩
theorem cD_8 : ∀ j < (ls1 syD startD firstD 8).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 8 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 8).length 107 = true := by decide +kernel
  intro j hj
  have h : j < 107 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 11 then exact ⟨0, 11, by omega, by omega, pD_8_0⟩ else
  if h11 : j < 23 then exact ⟨11, 12, by omega, by omega, pD_8_11⟩ else
  if h23 : j < 36 then exact ⟨23, 13, by omega, by omega, pD_8_23⟩ else
  if h36 : j < 51 then exact ⟨36, 15, by omega, by omega, pD_8_36⟩ else
  if h51 : j < 69 then exact ⟨51, 18, by omega, by omega, pD_8_51⟩ else
  if h69 : j < 94 then exact ⟨69, 25, by omega, by omega, pD_8_69⟩ else
  exact ⟨94, 13, by omega, by omega, pD_8_94⟩
theorem cD_9 : ∀ j < (ls1 syD startD firstD 9).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 9 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 9).length 106 = true := by decide +kernel
  intro j hj
  have h : j < 106 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 11 then exact ⟨0, 11, by omega, by omega, pD_9_0⟩ else
  if h11 : j < 23 then exact ⟨11, 12, by omega, by omega, pD_9_11⟩ else
  if h23 : j < 36 then exact ⟨23, 13, by omega, by omega, pD_9_23⟩ else
  if h36 : j < 51 then exact ⟨36, 15, by omega, by omega, pD_9_36⟩ else
  if h51 : j < 69 then exact ⟨51, 18, by omega, by omega, pD_9_51⟩ else
  if h69 : j < 95 then exact ⟨69, 26, by omega, by omega, pD_9_69⟩ else
  exact ⟨95, 11, by omega, by omega, pD_9_95⟩
theorem cD_10 : ∀ j < (ls1 syD startD firstD 10).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 10 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 10).length 105 = true := by decide +kernel
  intro j hj
  have h : j < 105 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 11 then exact ⟨0, 11, by omega, by omega, pD_10_0⟩ else
  if h11 : j < 23 then exact ⟨11, 12, by omega, by omega, pD_10_11⟩ else
  if h23 : j < 36 then exact ⟨23, 13, by omega, by omega, pD_10_23⟩ else
  if h36 : j < 51 then exact ⟨36, 15, by omega, by omega, pD_10_36⟩ else
  if h51 : j < 70 then exact ⟨51, 19, by omega, by omega, pD_10_51⟩ else
  exact ⟨70, 35, by omega, by omega, pD_10_70⟩
theorem cD_11 : ∀ j < (ls1 syD startD firstD 11).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 11 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 11).length 104 = true := by decide +kernel
  intro j hj
  have h : j < 104 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 11 then exact ⟨0, 11, by omega, by omega, pD_11_0⟩ else
  if h11 : j < 23 then exact ⟨11, 12, by omega, by omega, pD_11_11⟩ else
  if h23 : j < 36 then exact ⟨23, 13, by omega, by omega, pD_11_23⟩ else
  if h36 : j < 51 then exact ⟨36, 15, by omega, by omega, pD_11_36⟩ else
  if h51 : j < 70 then exact ⟨51, 19, by omega, by omega, pD_11_51⟩ else
  exact ⟨70, 34, by omega, by omega, pD_11_70⟩
theorem cD_12 : ∀ j < (ls1 syD startD firstD 12).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 12 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 12).length 103 = true := by decide +kernel
  intro j hj
  have h : j < 103 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 11 then exact ⟨0, 11, by omega, by omega, pD_12_0⟩ else
  if h11 : j < 23 then exact ⟨11, 12, by omega, by omega, pD_12_11⟩ else
  if h23 : j < 36 then exact ⟨23, 13, by omega, by omega, pD_12_23⟩ else
  if h36 : j < 52 then exact ⟨36, 16, by omega, by omega, pD_12_36⟩ else
  if h52 : j < 72 then exact ⟨52, 20, by omega, by omega, pD_12_52⟩ else
  exact ⟨72, 31, by omega, by omega, pD_12_72⟩
theorem cD_13 : ∀ j < (ls1 syD startD firstD 13).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 13 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 13).length 102 = true := by decide +kernel
  intro j hj
  have h : j < 102 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 11 then exact ⟨0, 11, by omega, by omega, pD_13_0⟩ else
  if h11 : j < 23 then exact ⟨11, 12, by omega, by omega, pD_13_11⟩ else
  if h23 : j < 37 then exact ⟨23, 14, by omega, by omega, pD_13_23⟩ else
  if h37 : j < 53 then exact ⟨37, 16, by omega, by omega, pD_13_37⟩ else
  if h53 : j < 73 then exact ⟨53, 20, by omega, by omega, pD_13_53⟩ else
  exact ⟨73, 29, by omega, by omega, pD_13_73⟩
theorem cD_14 : ∀ j < (ls1 syD startD firstD 14).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 14 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 14).length 101 = true := by decide +kernel
  intro j hj
  have h : j < 101 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 11 then exact ⟨0, 11, by omega, by omega, pD_14_0⟩ else
  if h11 : j < 23 then exact ⟨11, 12, by omega, by omega, pD_14_11⟩ else
  if h23 : j < 37 then exact ⟨23, 14, by omega, by omega, pD_14_23⟩ else
  if h37 : j < 53 then exact ⟨37, 16, by omega, by omega, pD_14_37⟩ else
  if h53 : j < 74 then exact ⟨53, 21, by omega, by omega, pD_14_53⟩ else
  exact ⟨74, 27, by omega, by omega, pD_14_74⟩
theorem cD_15 : ∀ j < (ls1 syD startD firstD 15).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 15 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 15).length 100 = true := by decide +kernel
  intro j hj
  have h : j < 100 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 11 then exact ⟨0, 11, by omega, by omega, pD_15_0⟩ else
  if h11 : j < 23 then exact ⟨11, 12, by omega, by omega, pD_15_11⟩ else
  if h23 : j < 37 then exact ⟨23, 14, by omega, by omega, pD_15_23⟩ else
  if h37 : j < 53 then exact ⟨37, 16, by omega, by omega, pD_15_37⟩ else
  if h53 : j < 74 then exact ⟨53, 21, by omega, by omega, pD_15_53⟩ else
  exact ⟨74, 26, by omega, by omega, pD_15_74⟩
theorem cD_16 : ∀ j < (ls1 syD startD firstD 16).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 16 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 16).length 99 = true := by decide +kernel
  intro j hj
  have h : j < 99 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 11 then exact ⟨0, 11, by omega, by omega, pD_16_0⟩ else
  if h11 : j < 23 then exact ⟨11, 12, by omega, by omega, pD_16_11⟩ else
  if h23 : j < 37 then exact ⟨23, 14, by omega, by omega, pD_16_23⟩ else
  if h37 : j < 54 then exact ⟨37, 17, by omega, by omega, pD_16_37⟩ else
  if h54 : j < 76 then exact ⟨54, 22, by omega, by omega, pD_16_54⟩ else
  exact ⟨76, 23, by omega, by omega, pD_16_76⟩
theorem cD_17 : ∀ j < (ls1 syD startD firstD 17).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 17 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 17).length 98 = true := by decide +kernel
  intro j hj
  have h : j < 98 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 11 then exact ⟨0, 11, by omega, by omega, pD_17_0⟩ else
  if h11 : j < 24 then exact ⟨11, 13, by omega, by omega, pD_17_11⟩ else
  if h24 : j < 38 then exact ⟨24, 14, by omega, by omega, pD_17_24⟩ else
  if h38 : j < 55 then exact ⟨38, 17, by omega, by omega, pD_17_38⟩ else
  if h55 : j < 78 then exact ⟨55, 23, by omega, by omega, pD_17_55⟩ else
  exact ⟨78, 20, by omega, by omega, pD_17_78⟩
theorem cD_18 : ∀ j < (ls1 syD startD firstD 18).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 18 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 18).length 97 = true := by decide +kernel
  intro j hj
  have h : j < 97 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pD_18_0⟩ else
  if h12 : j < 25 then exact ⟨12, 13, by omega, by omega, pD_18_12⟩ else
  if h25 : j < 40 then exact ⟨25, 15, by omega, by omega, pD_18_25⟩ else
  if h40 : j < 58 then exact ⟨40, 18, by omega, by omega, pD_18_40⟩ else
  if h58 : j < 83 then exact ⟨58, 25, by omega, by omega, pD_18_58⟩ else
  exact ⟨83, 14, by omega, by omega, pD_18_83⟩
theorem cD_19 : ∀ j < (ls1 syD startD firstD 19).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 19 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 19).length 96 = true := by decide +kernel
  intro j hj
  have h : j < 96 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pD_19_0⟩ else
  if h12 : j < 25 then exact ⟨12, 13, by omega, by omega, pD_19_12⟩ else
  if h25 : j < 40 then exact ⟨25, 15, by omega, by omega, pD_19_25⟩ else
  if h40 : j < 58 then exact ⟨40, 18, by omega, by omega, pD_19_40⟩ else
  if h58 : j < 83 then exact ⟨58, 25, by omega, by omega, pD_19_58⟩ else
  exact ⟨83, 13, by omega, by omega, pD_19_83⟩
theorem cD_20 : ∀ j < (ls1 syD startD firstD 20).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 20 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 20).length 95 = true := by decide +kernel
  intro j hj
  have h : j < 95 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pD_20_0⟩ else
  if h12 : j < 25 then exact ⟨12, 13, by omega, by omega, pD_20_12⟩ else
  if h25 : j < 40 then exact ⟨25, 15, by omega, by omega, pD_20_25⟩ else
  if h40 : j < 58 then exact ⟨40, 18, by omega, by omega, pD_20_40⟩ else
  if h58 : j < 84 then exact ⟨58, 26, by omega, by omega, pD_20_58⟩ else
  exact ⟨84, 11, by omega, by omega, pD_20_84⟩
theorem cD_21 : ∀ j < (ls1 syD startD firstD 21).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 21 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 21).length 94 = true := by decide +kernel
  intro j hj
  have h : j < 94 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pD_21_0⟩ else
  if h12 : j < 25 then exact ⟨12, 13, by omega, by omega, pD_21_12⟩ else
  if h25 : j < 40 then exact ⟨25, 15, by omega, by omega, pD_21_25⟩ else
  if h40 : j < 59 then exact ⟨40, 19, by omega, by omega, pD_21_40⟩ else
  exact ⟨59, 35, by omega, by omega, pD_21_59⟩
theorem cD_22 : ∀ j < (ls1 syD startD firstD 22).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 22 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 22).length 93 = true := by decide +kernel
  intro j hj
  have h : j < 93 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pD_22_0⟩ else
  if h12 : j < 25 then exact ⟨12, 13, by omega, by omega, pD_22_12⟩ else
  if h25 : j < 40 then exact ⟨25, 15, by omega, by omega, pD_22_25⟩ else
  if h40 : j < 59 then exact ⟨40, 19, by omega, by omega, pD_22_40⟩ else
  exact ⟨59, 34, by omega, by omega, pD_22_59⟩
theorem cD_23 : ∀ j < (ls1 syD startD firstD 23).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 23 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 23).length 92 = true := by decide +kernel
  intro j hj
  have h : j < 92 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pD_23_0⟩ else
  if h12 : j < 25 then exact ⟨12, 13, by omega, by omega, pD_23_12⟩ else
  if h25 : j < 41 then exact ⟨25, 16, by omega, by omega, pD_23_25⟩ else
  if h41 : j < 61 then exact ⟨41, 20, by omega, by omega, pD_23_41⟩ else
  exact ⟨61, 31, by omega, by omega, pD_23_61⟩
theorem cD_24 : ∀ j < (ls1 syD startD firstD 24).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 24 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 24).length 91 = true := by decide +kernel
  intro j hj
  have h : j < 91 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pD_24_0⟩ else
  if h12 : j < 26 then exact ⟨12, 14, by omega, by omega, pD_24_12⟩ else
  if h26 : j < 42 then exact ⟨26, 16, by omega, by omega, pD_24_26⟩ else
  if h42 : j < 62 then exact ⟨42, 20, by omega, by omega, pD_24_42⟩ else
  exact ⟨62, 29, by omega, by omega, pD_24_62⟩
theorem cD_25 : ∀ j < (ls1 syD startD firstD 25).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 25 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 25).length 90 = true := by decide +kernel
  intro j hj
  have h : j < 90 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pD_25_0⟩ else
  if h12 : j < 26 then exact ⟨12, 14, by omega, by omega, pD_25_12⟩ else
  if h26 : j < 42 then exact ⟨26, 16, by omega, by omega, pD_25_26⟩ else
  if h42 : j < 63 then exact ⟨42, 21, by omega, by omega, pD_25_42⟩ else
  exact ⟨63, 27, by omega, by omega, pD_25_63⟩
theorem cD_26 : ∀ j < (ls1 syD startD firstD 26).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 26 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 26).length 89 = true := by decide +kernel
  intro j hj
  have h : j < 89 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pD_26_0⟩ else
  if h12 : j < 26 then exact ⟨12, 14, by omega, by omega, pD_26_12⟩ else
  if h26 : j < 42 then exact ⟨26, 16, by omega, by omega, pD_26_26⟩ else
  if h42 : j < 63 then exact ⟨42, 21, by omega, by omega, pD_26_42⟩ else
  exact ⟨63, 26, by omega, by omega, pD_26_63⟩
theorem cD_27 : ∀ j < (ls1 syD startD firstD 27).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 27 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 27).length 88 = true := by decide +kernel
  intro j hj
  have h : j < 88 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 12 then exact ⟨0, 12, by omega, by omega, pD_27_0⟩ else
  if h12 : j < 26 then exact ⟨12, 14, by omega, by omega, pD_27_12⟩ else
  if h26 : j < 43 then exact ⟨26, 17, by omega, by omega, pD_27_26⟩ else
  if h43 : j < 65 then exact ⟨43, 22, by omega, by omega, pD_27_43⟩ else
  exact ⟨65, 23, by omega, by omega, pD_27_65⟩
theorem cD_28 : ∀ j < (ls1 syD startD firstD 28).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 28 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 28).length 87 = true := by decide +kernel
  intro j hj
  have h : j < 87 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pD_28_0⟩ else
  if h13 : j < 27 then exact ⟨13, 14, by omega, by omega, pD_28_13⟩ else
  if h27 : j < 44 then exact ⟨27, 17, by omega, by omega, pD_28_27⟩ else
  if h44 : j < 67 then exact ⟨44, 23, by omega, by omega, pD_28_44⟩ else
  exact ⟨67, 20, by omega, by omega, pD_28_67⟩
theorem cD_29 : ∀ j < (ls1 syD startD firstD 29).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 29 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 29).length 86 = true := by decide +kernel
  intro j hj
  have h : j < 86 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pD_29_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pD_29_13⟩ else
  if h28 : j < 46 then exact ⟨28, 18, by omega, by omega, pD_29_28⟩ else
  if h46 : j < 70 then exact ⟨46, 24, by omega, by omega, pD_29_46⟩ else
  exact ⟨70, 16, by omega, by omega, pD_29_70⟩
theorem cD_30 : ∀ j < (ls1 syD startD firstD 30).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 30 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 30).length 85 = true := by decide +kernel
  intro j hj
  have h : j < 85 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pD_30_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pD_30_13⟩ else
  if h28 : j < 46 then exact ⟨28, 18, by omega, by omega, pD_30_28⟩ else
  if h46 : j < 71 then exact ⟨46, 25, by omega, by omega, pD_30_46⟩ else
  exact ⟨71, 14, by omega, by omega, pD_30_71⟩
theorem cD_31 : ∀ j < (ls1 syD startD firstD 31).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 31 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 31).length 84 = true := by decide +kernel
  intro j hj
  have h : j < 84 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pD_31_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pD_31_13⟩ else
  if h28 : j < 46 then exact ⟨28, 18, by omega, by omega, pD_31_28⟩ else
  if h46 : j < 71 then exact ⟨46, 25, by omega, by omega, pD_31_46⟩ else
  exact ⟨71, 13, by omega, by omega, pD_31_71⟩
theorem cD_32 : ∀ j < (ls1 syD startD firstD 32).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 32 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 32).length 83 = true := by decide +kernel
  intro j hj
  have h : j < 83 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pD_32_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pD_32_13⟩ else
  if h28 : j < 46 then exact ⟨28, 18, by omega, by omega, pD_32_28⟩ else
  if h46 : j < 72 then exact ⟨46, 26, by omega, by omega, pD_32_46⟩ else
  exact ⟨72, 11, by omega, by omega, pD_32_72⟩
theorem cD_33 : ∀ j < (ls1 syD startD firstD 33).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 33 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 33).length 82 = true := by decide +kernel
  intro j hj
  have h : j < 82 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pD_33_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pD_33_13⟩ else
  if h28 : j < 47 then exact ⟨28, 19, by omega, by omega, pD_33_28⟩ else
  exact ⟨47, 35, by omega, by omega, pD_33_47⟩
theorem cD_34 : ∀ j < (ls1 syD startD firstD 34).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 34 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 34).length 81 = true := by decide +kernel
  intro j hj
  have h : j < 81 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pD_34_0⟩ else
  if h13 : j < 28 then exact ⟨13, 15, by omega, by omega, pD_34_13⟩ else
  if h28 : j < 47 then exact ⟨28, 19, by omega, by omega, pD_34_28⟩ else
  exact ⟨47, 34, by omega, by omega, pD_34_47⟩
theorem cD_35 : ∀ j < (ls1 syD startD firstD 35).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 35 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 35).length 80 = true := by decide +kernel
  intro j hj
  have h : j < 80 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 13 then exact ⟨0, 13, by omega, by omega, pD_35_0⟩ else
  if h13 : j < 29 then exact ⟨13, 16, by omega, by omega, pD_35_13⟩ else
  if h29 : j < 49 then exact ⟨29, 20, by omega, by omega, pD_35_29⟩ else
  exact ⟨49, 31, by omega, by omega, pD_35_49⟩
theorem cD_36 : ∀ j < (ls1 syD startD firstD 36).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 36 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 36).length 79 = true := by decide +kernel
  intro j hj
  have h : j < 79 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pD_36_0⟩ else
  if h14 : j < 30 then exact ⟨14, 16, by omega, by omega, pD_36_14⟩ else
  if h30 : j < 50 then exact ⟨30, 20, by omega, by omega, pD_36_30⟩ else
  exact ⟨50, 29, by omega, by omega, pD_36_50⟩
theorem cD_37 : ∀ j < (ls1 syD startD firstD 37).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 37 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 37).length 78 = true := by decide +kernel
  intro j hj
  have h : j < 78 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pD_37_0⟩ else
  if h14 : j < 30 then exact ⟨14, 16, by omega, by omega, pD_37_14⟩ else
  if h30 : j < 51 then exact ⟨30, 21, by omega, by omega, pD_37_30⟩ else
  exact ⟨51, 27, by omega, by omega, pD_37_51⟩
theorem cD_38 : ∀ j < (ls1 syD startD firstD 38).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 38 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 38).length 77 = true := by decide +kernel
  intro j hj
  have h : j < 77 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pD_38_0⟩ else
  if h14 : j < 30 then exact ⟨14, 16, by omega, by omega, pD_38_14⟩ else
  if h30 : j < 51 then exact ⟨30, 21, by omega, by omega, pD_38_30⟩ else
  exact ⟨51, 26, by omega, by omega, pD_38_51⟩
theorem cD_39 : ∀ j < (ls1 syD startD firstD 39).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 39 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 39).length 76 = true := by decide +kernel
  intro j hj
  have h : j < 76 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pD_39_0⟩ else
  if h14 : j < 31 then exact ⟨14, 17, by omega, by omega, pD_39_14⟩ else
  if h31 : j < 53 then exact ⟨31, 22, by omega, by omega, pD_39_31⟩ else
  exact ⟨53, 23, by omega, by omega, pD_39_53⟩
theorem cD_40 : ∀ j < (ls1 syD startD firstD 40).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 40 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 40).length 75 = true := by decide +kernel
  intro j hj
  have h : j < 75 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pD_40_0⟩ else
  if h14 : j < 31 then exact ⟨14, 17, by omega, by omega, pD_40_14⟩ else
  if h31 : j < 53 then exact ⟨31, 22, by omega, by omega, pD_40_31⟩ else
  exact ⟨53, 22, by omega, by omega, pD_40_53⟩
theorem cD_41 : ∀ j < (ls1 syD startD firstD 41).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 41 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 41).length 74 = true := by decide +kernel
  intro j hj
  have h : j < 74 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 14 then exact ⟨0, 14, by omega, by omega, pD_41_0⟩ else
  if h14 : j < 31 then exact ⟨14, 17, by omega, by omega, pD_41_14⟩ else
  if h31 : j < 54 then exact ⟨31, 23, by omega, by omega, pD_41_31⟩ else
  exact ⟨54, 20, by omega, by omega, pD_41_54⟩
theorem cD_42 : ∀ j < (ls1 syD startD firstD 42).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 42 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 42).length 73 = true := by decide +kernel
  intro j hj
  have h : j < 73 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pD_42_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pD_42_15⟩ else
  if h33 : j < 57 then exact ⟨33, 24, by omega, by omega, pD_42_33⟩ else
  exact ⟨57, 16, by omega, by omega, pD_42_57⟩
theorem cD_43 : ∀ j < (ls1 syD startD firstD 43).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 43 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 43).length 72 = true := by decide +kernel
  intro j hj
  have h : j < 72 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pD_43_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pD_43_15⟩ else
  if h33 : j < 58 then exact ⟨33, 25, by omega, by omega, pD_43_33⟩ else
  exact ⟨58, 14, by omega, by omega, pD_43_58⟩
theorem cD_44 : ∀ j < (ls1 syD startD firstD 44).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 44 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 44).length 71 = true := by decide +kernel
  intro j hj
  have h : j < 71 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pD_44_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pD_44_15⟩ else
  if h33 : j < 58 then exact ⟨33, 25, by omega, by omega, pD_44_33⟩ else
  exact ⟨58, 13, by omega, by omega, pD_44_58⟩
theorem cD_45 : ∀ j < (ls1 syD startD firstD 45).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 45 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 45).length 70 = true := by decide +kernel
  intro j hj
  have h : j < 70 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pD_45_0⟩ else
  if h15 : j < 33 then exact ⟨15, 18, by omega, by omega, pD_45_15⟩ else
  if h33 : j < 59 then exact ⟨33, 26, by omega, by omega, pD_45_33⟩ else
  exact ⟨59, 11, by omega, by omega, pD_45_59⟩
theorem cD_46 : ∀ j < (ls1 syD startD firstD 46).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 46 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 46).length 69 = true := by decide +kernel
  intro j hj
  have h : j < 69 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pD_46_0⟩ else
  if h15 : j < 34 then exact ⟨15, 19, by omega, by omega, pD_46_15⟩ else
  exact ⟨34, 35, by omega, by omega, pD_46_34⟩
theorem cD_47 : ∀ j < (ls1 syD startD firstD 47).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 47 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 47).length 68 = true := by decide +kernel
  intro j hj
  have h : j < 68 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 15 then exact ⟨0, 15, by omega, by omega, pD_47_0⟩ else
  if h15 : j < 34 then exact ⟨15, 19, by omega, by omega, pD_47_15⟩ else
  exact ⟨34, 34, by omega, by omega, pD_47_34⟩
theorem cD_48 : ∀ j < (ls1 syD startD firstD 48).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 48 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 48).length 67 = true := by decide +kernel
  intro j hj
  have h : j < 67 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pD_48_0⟩ else
  if h16 : j < 36 then exact ⟨16, 20, by omega, by omega, pD_48_16⟩ else
  exact ⟨36, 31, by omega, by omega, pD_48_36⟩
theorem cD_49 : ∀ j < (ls1 syD startD firstD 49).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 49 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 49).length 66 = true := by decide +kernel
  intro j hj
  have h : j < 66 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pD_49_0⟩ else
  if h16 : j < 36 then exact ⟨16, 20, by omega, by omega, pD_49_16⟩ else
  exact ⟨36, 30, by omega, by omega, pD_49_36⟩
theorem cD_50 : ∀ j < (ls1 syD startD firstD 50).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 50 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 50).length 65 = true := by decide +kernel
  intro j hj
  have h : j < 65 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pD_50_0⟩ else
  if h16 : j < 36 then exact ⟨16, 20, by omega, by omega, pD_50_16⟩ else
  exact ⟨36, 29, by omega, by omega, pD_50_36⟩
theorem cD_51 : ∀ j < (ls1 syD startD firstD 51).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 51 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 51).length 64 = true := by decide +kernel
  intro j hj
  have h : j < 64 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pD_51_0⟩ else
  if h16 : j < 37 then exact ⟨16, 21, by omega, by omega, pD_51_16⟩ else
  exact ⟨37, 27, by omega, by omega, pD_51_37⟩
theorem cD_52 : ∀ j < (ls1 syD startD firstD 52).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 52 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 52).length 63 = true := by decide +kernel
  intro j hj
  have h : j < 63 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 16 then exact ⟨0, 16, by omega, by omega, pD_52_0⟩ else
  if h16 : j < 37 then exact ⟨16, 21, by omega, by omega, pD_52_16⟩ else
  exact ⟨37, 26, by omega, by omega, pD_52_37⟩
theorem cD_53 : ∀ j < (ls1 syD startD firstD 53).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 53 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 53).length 62 = true := by decide +kernel
  intro j hj
  have h : j < 62 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pD_53_0⟩ else
  if h17 : j < 39 then exact ⟨17, 22, by omega, by omega, pD_53_17⟩ else
  exact ⟨39, 23, by omega, by omega, pD_53_39⟩
theorem cD_54 : ∀ j < (ls1 syD startD firstD 54).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 54 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 54).length 61 = true := by decide +kernel
  intro j hj
  have h : j < 61 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pD_54_0⟩ else
  if h17 : j < 39 then exact ⟨17, 22, by omega, by omega, pD_54_17⟩ else
  exact ⟨39, 22, by omega, by omega, pD_54_39⟩
theorem cD_55 : ∀ j < (ls1 syD startD firstD 55).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 55 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 55).length 60 = true := by decide +kernel
  intro j hj
  have h : j < 60 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pD_55_0⟩ else
  if h17 : j < 40 then exact ⟨17, 23, by omega, by omega, pD_55_17⟩ else
  exact ⟨40, 20, by omega, by omega, pD_55_40⟩
theorem cD_56 : ∀ j < (ls1 syD startD firstD 56).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 56 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 56).length 59 = true := by decide +kernel
  intro j hj
  have h : j < 59 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 17 then exact ⟨0, 17, by omega, by omega, pD_56_0⟩ else
  if h17 : j < 40 then exact ⟨17, 23, by omega, by omega, pD_56_17⟩ else
  exact ⟨40, 19, by omega, by omega, pD_56_40⟩
theorem cD_57 : ∀ j < (ls1 syD startD firstD 57).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 57 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 57).length 58 = true := by decide +kernel
  intro j hj
  have h : j < 58 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pD_57_0⟩ else
  if h18 : j < 42 then exact ⟨18, 24, by omega, by omega, pD_57_18⟩ else
  exact ⟨42, 16, by omega, by omega, pD_57_42⟩
theorem cD_58 : ∀ j < (ls1 syD startD firstD 58).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 58 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 58).length 57 = true := by decide +kernel
  intro j hj
  have h : j < 57 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pD_58_0⟩ else
  if h18 : j < 43 then exact ⟨18, 25, by omega, by omega, pD_58_18⟩ else
  exact ⟨43, 14, by omega, by omega, pD_58_43⟩
theorem cD_59 : ∀ j < (ls1 syD startD firstD 59).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 59 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 59).length 56 = true := by decide +kernel
  intro j hj
  have h : j < 56 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pD_59_0⟩ else
  if h18 : j < 43 then exact ⟨18, 25, by omega, by omega, pD_59_18⟩ else
  exact ⟨43, 13, by omega, by omega, pD_59_43⟩
theorem cD_60 : ∀ j < (ls1 syD startD firstD 60).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 60 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 60).length 55 = true := by decide +kernel
  intro j hj
  have h : j < 55 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 18 then exact ⟨0, 18, by omega, by omega, pD_60_0⟩ else
  if h18 : j < 44 then exact ⟨18, 26, by omega, by omega, pD_60_18⟩ else
  exact ⟨44, 11, by omega, by omega, pD_60_44⟩
theorem cD_61 : ∀ j < (ls1 syD startD firstD 61).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 61 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 61).length 54 = true := by decide +kernel
  intro j hj
  have h : j < 54 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 19 then exact ⟨0, 19, by omega, by omega, pD_61_0⟩ else
  exact ⟨19, 35, by omega, by omega, pD_61_19⟩
theorem cD_62 : ∀ j < (ls1 syD startD firstD 62).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 62 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 62).length 53 = true := by decide +kernel
  intro j hj
  have h : j < 53 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 19 then exact ⟨0, 19, by omega, by omega, pD_62_0⟩ else
  exact ⟨19, 34, by omega, by omega, pD_62_19⟩
theorem cD_63 : ∀ j < (ls1 syD startD firstD 63).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 63 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 63).length 52 = true := by decide +kernel
  intro j hj
  have h : j < 52 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 19 then exact ⟨0, 19, by omega, by omega, pD_63_0⟩ else
  exact ⟨19, 33, by omega, by omega, pD_63_19⟩
theorem cD_64 : ∀ j < (ls1 syD startD firstD 64).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 64 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 64).length 51 = true := by decide +kernel
  intro j hj
  have h : j < 51 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 20 then exact ⟨0, 20, by omega, by omega, pD_64_0⟩ else
  exact ⟨20, 31, by omega, by omega, pD_64_20⟩
theorem cD_65 : ∀ j < (ls1 syD startD firstD 65).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 65 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 65).length 50 = true := by decide +kernel
  intro j hj
  have h : j < 50 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 20 then exact ⟨0, 20, by omega, by omega, pD_65_0⟩ else
  exact ⟨20, 30, by omega, by omega, pD_65_20⟩
theorem cD_66 : ∀ j < (ls1 syD startD firstD 66).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 66 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 66).length 49 = true := by decide +kernel
  intro j hj
  have h : j < 49 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 20 then exact ⟨0, 20, by omega, by omega, pD_66_0⟩ else
  exact ⟨20, 29, by omega, by omega, pD_66_20⟩
theorem cD_67 : ∀ j < (ls1 syD startD firstD 67).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 67 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 67).length 48 = true := by decide +kernel
  intro j hj
  have h : j < 48 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 21 then exact ⟨0, 21, by omega, by omega, pD_67_0⟩ else
  exact ⟨21, 27, by omega, by omega, pD_67_21⟩
theorem cD_68 : ∀ j < (ls1 syD startD firstD 68).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 68 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 68).length 47 = true := by decide +kernel
  intro j hj
  have h : j < 47 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 21 then exact ⟨0, 21, by omega, by omega, pD_68_0⟩ else
  exact ⟨21, 26, by omega, by omega, pD_68_21⟩
theorem cD_69 : ∀ j < (ls1 syD startD firstD 69).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 69 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 69).length 46 = true := by decide +kernel
  intro j hj
  have h : j < 46 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 21 then exact ⟨0, 21, by omega, by omega, pD_69_0⟩ else
  exact ⟨21, 25, by omega, by omega, pD_69_21⟩
theorem cD_70 : ∀ j < (ls1 syD startD firstD 70).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 70 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 70).length 45 = true := by decide +kernel
  intro j hj
  have h : j < 45 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 22 then exact ⟨0, 22, by omega, by omega, pD_70_0⟩ else
  exact ⟨22, 23, by omega, by omega, pD_70_22⟩
theorem cD_71 : ∀ j < (ls1 syD startD firstD 71).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 71 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 71).length 44 = true := by decide +kernel
  intro j hj
  have h : j < 44 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 22 then exact ⟨0, 22, by omega, by omega, pD_71_0⟩ else
  exact ⟨22, 22, by omega, by omega, pD_71_22⟩
theorem cD_72 : ∀ j < (ls1 syD startD firstD 72).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 72 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 72).length 43 = true := by decide +kernel
  intro j hj
  have h : j < 43 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 23 then exact ⟨0, 23, by omega, by omega, pD_72_0⟩ else
  exact ⟨23, 20, by omega, by omega, pD_72_23⟩
theorem cD_73 : ∀ j < (ls1 syD startD firstD 73).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 73 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 73).length 42 = true := by decide +kernel
  intro j hj
  have h : j < 42 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 23 then exact ⟨0, 23, by omega, by omega, pD_73_0⟩ else
  exact ⟨23, 19, by omega, by omega, pD_73_23⟩
theorem cD_74 : ∀ j < (ls1 syD startD firstD 74).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 74 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 74).length 41 = true := by decide +kernel
  intro j hj
  have h : j < 41 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 24 then exact ⟨0, 24, by omega, by omega, pD_74_0⟩ else
  exact ⟨24, 17, by omega, by omega, pD_74_24⟩
theorem cD_75 : ∀ j < (ls1 syD startD firstD 75).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 75 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 75).length 40 = true := by decide +kernel
  intro j hj
  have h : j < 40 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 24 then exact ⟨0, 24, by omega, by omega, pD_75_0⟩ else
  exact ⟨24, 16, by omega, by omega, pD_75_24⟩
theorem cD_76 : ∀ j < (ls1 syD startD firstD 76).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 76 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 76).length 39 = true := by decide +kernel
  intro j hj
  have h : j < 39 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 25 then exact ⟨0, 25, by omega, by omega, pD_76_0⟩ else
  exact ⟨25, 14, by omega, by omega, pD_76_25⟩
theorem cD_77 : ∀ j < (ls1 syD startD firstD 77).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 77 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 77).length 38 = true := by decide +kernel
  intro j hj
  have h : j < 38 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 25 then exact ⟨0, 25, by omega, by omega, pD_77_0⟩ else
  exact ⟨25, 13, by omega, by omega, pD_77_25⟩
theorem cD_78 : ∀ j < (ls1 syD startD firstD 78).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 78 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 78).length 37 = true := by decide +kernel
  intro j hj
  have h : j < 37 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 26 then exact ⟨0, 26, by omega, by omega, pD_78_0⟩ else
  exact ⟨26, 11, by omega, by omega, pD_78_26⟩
theorem cD_79 : ∀ j < (ls1 syD startD firstD 79).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 79 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 79).length 36 = true := by decide +kernel
  intro j hj
  have h : j < 36 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  if h0 : j < 27 then exact ⟨0, 27, by omega, by omega, pD_79_0⟩ else
  exact ⟨27, 9, by omega, by omega, pD_79_27⟩
theorem cD_80 : ∀ j < (ls1 syD startD firstD 80).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 80 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 80).length 35 = true := by decide +kernel
  intro j hj
  have h : j < 35 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 35, by omega, by omega, pD_80_0⟩
theorem cD_81 : ∀ j < (ls1 syD startD firstD 81).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 81 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 81).length 34 = true := by decide +kernel
  intro j hj
  have h : j < 34 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 34, by omega, by omega, pD_81_0⟩
theorem cD_82 : ∀ j < (ls1 syD startD firstD 82).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 82 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 82).length 33 = true := by decide +kernel
  intro j hj
  have h : j < 33 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 33, by omega, by omega, pD_82_0⟩
theorem cD_83 : ∀ j < (ls1 syD startD firstD 83).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 83 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 83).length 32 = true := by decide +kernel
  intro j hj
  have h : j < 32 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 32, by omega, by omega, pD_83_0⟩
theorem cD_84 : ∀ j < (ls1 syD startD firstD 84).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 84 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 84).length 31 = true := by decide +kernel
  intro j hj
  have h : j < 31 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 31, by omega, by omega, pD_84_0⟩
theorem cD_85 : ∀ j < (ls1 syD startD firstD 85).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 85 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 85).length 30 = true := by decide +kernel
  intro j hj
  have h : j < 30 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 30, by omega, by omega, pD_85_0⟩
theorem cD_86 : ∀ j < (ls1 syD startD firstD 86).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 86 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 86).length 29 = true := by decide +kernel
  intro j hj
  have h : j < 29 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 29, by omega, by omega, pD_86_0⟩
theorem cD_87 : ∀ j < (ls1 syD startD firstD 87).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 87 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 87).length 28 = true := by decide +kernel
  intro j hj
  have h : j < 28 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 28, by omega, by omega, pD_87_0⟩
theorem cD_88 : ∀ j < (ls1 syD startD firstD 88).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 88 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 88).length 27 = true := by decide +kernel
  intro j hj
  have h : j < 27 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 27, by omega, by omega, pD_88_0⟩
theorem cD_89 : ∀ j < (ls1 syD startD firstD 89).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 89 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 89).length 26 = true := by decide +kernel
  intro j hj
  have h : j < 26 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 26, by omega, by omega, pD_89_0⟩
theorem cD_90 : ∀ j < (ls1 syD startD firstD 90).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 90 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 90).length 25 = true := by decide +kernel
  intro j hj
  have h : j < 25 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 25, by omega, by omega, pD_90_0⟩
theorem cD_91 : ∀ j < (ls1 syD startD firstD 91).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 91 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 91).length 24 = true := by decide +kernel
  intro j hj
  have h : j < 24 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 24, by omega, by omega, pD_91_0⟩
theorem cD_92 : ∀ j < (ls1 syD startD firstD 92).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 92 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 92).length 23 = true := by decide +kernel
  intro j hj
  have h : j < 23 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 23, by omega, by omega, pD_92_0⟩
theorem cD_93 : ∀ j < (ls1 syD startD firstD 93).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 93 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 93).length 22 = true := by decide +kernel
  intro j hj
  have h : j < 22 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 22, by omega, by omega, pD_93_0⟩
theorem cD_94 : ∀ j < (ls1 syD startD firstD 94).length, ∃ a c, a ≤ j ∧ j < a + c ∧ piece syD openD startD firstD 94 a c = true := by
  have h : Nat.ble (ls1 syD startD firstD 94).length 21 = true := by decide +kernel
  intro j hj
  have h : j < 21 := Nat.lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)
  exact ⟨0, 21, by omega, by omega, pD_94_0⟩

/-- **The search of the system D succeeds.** -/
theorem searchD : search syD openD 3 startD firstD = true := by
  refine search_of_pieces nodeD (fun i hi => ?_) (fun i hi => ?_) <;> rw [lengthD] at hi
  · match i, hi with
    | 0, _ => exact hD_0
    | 1, _ => exact hD_1
    | 2, _ => exact hD_2
    | 3, _ => exact hD_3
    | 4, _ => exact hD_4
    | 5, _ => exact hD_5
    | 6, _ => exact hD_6
    | 7, _ => exact hD_7
    | 8, _ => exact hD_8
    | 9, _ => exact hD_9
    | 10, _ => exact hD_10
    | 11, _ => exact hD_11
    | 12, _ => exact hD_12
    | 13, _ => exact hD_13
    | 14, _ => exact hD_14
    | 15, _ => exact hD_15
    | 16, _ => exact hD_16
    | 17, _ => exact hD_17
    | 18, _ => exact hD_18
    | 19, _ => exact hD_19
    | 20, _ => exact hD_20
    | 21, _ => exact hD_21
    | 22, _ => exact hD_22
    | 23, _ => exact hD_23
    | 24, _ => exact hD_24
    | 25, _ => exact hD_25
    | 26, _ => exact hD_26
    | 27, _ => exact hD_27
    | 28, _ => exact hD_28
    | 29, _ => exact hD_29
    | 30, _ => exact hD_30
    | 31, _ => exact hD_31
    | 32, _ => exact hD_32
    | 33, _ => exact hD_33
    | 34, _ => exact hD_34
    | 35, _ => exact hD_35
    | 36, _ => exact hD_36
    | 37, _ => exact hD_37
    | 38, _ => exact hD_38
    | 39, _ => exact hD_39
    | 40, _ => exact hD_40
    | 41, _ => exact hD_41
    | 42, _ => exact hD_42
    | 43, _ => exact hD_43
    | 44, _ => exact hD_44
    | 45, _ => exact hD_45
    | 46, _ => exact hD_46
    | 47, _ => exact hD_47
    | 48, _ => exact hD_48
    | 49, _ => exact hD_49
    | 50, _ => exact hD_50
    | 51, _ => exact hD_51
    | 52, _ => exact hD_52
    | 53, _ => exact hD_53
    | 54, _ => exact hD_54
    | 55, _ => exact hD_55
    | 56, _ => exact hD_56
    | 57, _ => exact hD_57
    | 58, _ => exact hD_58
    | 59, _ => exact hD_59
    | 60, _ => exact hD_60
    | 61, _ => exact hD_61
    | 62, _ => exact hD_62
    | 63, _ => exact hD_63
    | 64, _ => exact hD_64
    | 65, _ => exact hD_65
    | 66, _ => exact hD_66
    | 67, _ => exact hD_67
    | 68, _ => exact hD_68
    | 69, _ => exact hD_69
    | 70, _ => exact hD_70
    | 71, _ => exact hD_71
    | 72, _ => exact hD_72
    | 73, _ => exact hD_73
    | 74, _ => exact hD_74
    | 75, _ => exact hD_75
    | 76, _ => exact hD_76
    | 77, _ => exact hD_77
    | 78, _ => exact hD_78
    | 79, _ => exact hD_79
    | 80, _ => exact hD_80
    | 81, _ => exact hD_81
    | 82, _ => exact hD_82
    | 83, _ => exact hD_83
    | 84, _ => exact hD_84
    | 85, _ => exact hD_85
    | 86, _ => exact hD_86
    | 87, _ => exact hD_87
    | 88, _ => exact hD_88
    | 89, _ => exact hD_89
    | 90, _ => exact hD_90
    | 91, _ => exact hD_91
    | 92, _ => exact hD_92
    | 93, _ => exact hD_93
    | 94, _ => exact hD_94
    | i + 95, h => exact absurd h (by omega)
  · match i, hi with
    | 0, _ => exact cD_0
    | 1, _ => exact cD_1
    | 2, _ => exact cD_2
    | 3, _ => exact cD_3
    | 4, _ => exact cD_4
    | 5, _ => exact cD_5
    | 6, _ => exact cD_6
    | 7, _ => exact cD_7
    | 8, _ => exact cD_8
    | 9, _ => exact cD_9
    | 10, _ => exact cD_10
    | 11, _ => exact cD_11
    | 12, _ => exact cD_12
    | 13, _ => exact cD_13
    | 14, _ => exact cD_14
    | 15, _ => exact cD_15
    | 16, _ => exact cD_16
    | 17, _ => exact cD_17
    | 18, _ => exact cD_18
    | 19, _ => exact cD_19
    | 20, _ => exact cD_20
    | 21, _ => exact cD_21
    | 22, _ => exact cD_22
    | 23, _ => exact cD_23
    | 24, _ => exact cD_24
    | 25, _ => exact cD_25
    | 26, _ => exact cD_26
    | 27, _ => exact cD_27
    | 28, _ => exact cD_28
    | 29, _ => exact cD_29
    | 30, _ => exact cD_30
    | 31, _ => exact cD_31
    | 32, _ => exact cD_32
    | 33, _ => exact cD_33
    | 34, _ => exact cD_34
    | 35, _ => exact cD_35
    | 36, _ => exact cD_36
    | 37, _ => exact cD_37
    | 38, _ => exact cD_38
    | 39, _ => exact cD_39
    | 40, _ => exact cD_40
    | 41, _ => exact cD_41
    | 42, _ => exact cD_42
    | 43, _ => exact cD_43
    | 44, _ => exact cD_44
    | 45, _ => exact cD_45
    | 46, _ => exact cD_46
    | 47, _ => exact cD_47
    | 48, _ => exact cD_48
    | 49, _ => exact cD_49
    | 50, _ => exact cD_50
    | 51, _ => exact cD_51
    | 52, _ => exact cD_52
    | 53, _ => exact cD_53
    | 54, _ => exact cD_54
    | 55, _ => exact cD_55
    | 56, _ => exact cD_56
    | 57, _ => exact cD_57
    | 58, _ => exact cD_58
    | 59, _ => exact cD_59
    | 60, _ => exact cD_60
    | 61, _ => exact cD_61
    | 62, _ => exact cD_62
    | 63, _ => exact cD_63
    | 64, _ => exact cD_64
    | 65, _ => exact cD_65
    | 66, _ => exact cD_66
    | 67, _ => exact cD_67
    | 68, _ => exact cD_68
    | 69, _ => exact cD_69
    | 70, _ => exact cD_70
    | 71, _ => exact cD_71
    | 72, _ => exact cD_72
    | 73, _ => exact cD_73
    | 74, _ => exact cD_74
    | 75, _ => exact cD_75
    | 76, _ => exact cD_76
    | 77, _ => exact cD_77
    | 78, _ => exact cD_78
    | 79, _ => exact cD_79
    | 80, _ => exact cD_80
    | 81, _ => exact cD_81
    | 82, _ => exact cD_82
    | 83, _ => exact cD_83
    | 84, _ => exact cD_84
    | 85, _ => exact cD_85
    | 86, _ => exact cD_86
    | 87, _ => exact cD_87
    | 88, _ => exact cD_88
    | 89, _ => exact cD_89
    | 90, _ => exact cD_90
    | 91, _ => exact cD_91
    | 92, _ => exact cD_92
    | 93, _ => exact cD_93
    | 94, _ => exact cD_94
    | i + 95, h => exact absurd h (by omega)

end FiveMoreRays.Machine
