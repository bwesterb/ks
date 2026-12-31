import SwitchOffCap.Blocks
import SwitchOffCap.Lists
import SwitchOffCap.Isos

/-! Written by num/mk.py: the kernel runs the check in blocks. -/

set_option maxRecDepth 100000

namespace SwitchOffCap

theorem lvl0_0 : lvl 0 1 L1 L0 C0 0 1 = true := by decide +kernel
theorem lvl0 : ∀ i < 1, lvl 0 1 L1 L0 C0 i 1 = true :=
  fun i hi => by
    have h : 0 ≤ i ∧ i < 0 + 1 := by omega
    exact lvl_one lvl0_0 h.1 h.2

theorem lvl1_0 : lvl 1 2 L2 L1 C1 0 1 = true := by decide +kernel
theorem lvl1 : ∀ i < 1, lvl 1 2 L2 L1 C1 i 1 = true :=
  fun i hi => by
    have h : 0 ≤ i ∧ i < 0 + 1 := by omega
    exact lvl_one lvl1_0 h.1 h.2

theorem lvl2_0 : lvl 2 4 L3 L2 C2 0 2 = true := by decide +kernel
theorem lvl2 : ∀ i < 2, lvl 2 4 L3 L2 C2 i 1 = true :=
  fun i hi => by
    have h : 0 ≤ i ∧ i < 0 + 2 := by omega
    exact lvl_one lvl2_0 h.1 h.2

theorem lvl3_0 : lvl 3 8 L4 L3 C3 0 4 = true := by decide +kernel
theorem lvl3 : ∀ i < 4, lvl 3 8 L4 L3 C3 i 1 = true :=
  fun i hi => by
    have h : 0 ≤ i ∧ i < 0 + 4 := by omega
    exact lvl_one lvl3_0 h.1 h.2

theorem lvl4_0 : lvl 4 18 L5 L4 C4 0 8 = true := by decide +kernel
theorem lvl4 : ∀ i < 8, lvl 4 18 L5 L4 C4 i 1 = true :=
  fun i hi => by
    have h : 0 ≤ i ∧ i < 0 + 8 := by omega
    exact lvl_one lvl4_0 h.1 h.2

theorem lvl5_0 : lvl 5 44 L6 L5 C5 0 18 = true := by decide +kernel
theorem lvl5 : ∀ i < 18, lvl 5 44 L6 L5 C5 i 1 = true :=
  fun i hi => by
    have h : 0 ≤ i ∧ i < 0 + 18 := by omega
    exact lvl_one lvl5_0 h.1 h.2

theorem lvl6_0 : lvl 6 117 L7 L6 C6 0 20 = true := by decide +kernel
theorem lvl6_1 : lvl 6 117 L7 L6 C6 20 20 = true := by decide +kernel
theorem lvl6_2 : lvl 6 117 L7 L6 C6 40 4 = true := by decide +kernel
theorem lvl6 : ∀ i < 44, lvl 6 117 L7 L6 C6 i 1 = true :=
  fun i hi => by
    rcases (show (0 ≤ i ∧ i < 0 + 20) ∨ (20 ≤ i ∧ i < 20 + 20) ∨ (40 ≤ i ∧ i < 40 + 4) by omega) with h | h | h
    · exact lvl_one lvl6_0 h.1 h.2
    · exact lvl_one lvl6_1 h.1 h.2
    · exact lvl_one lvl6_2 h.1 h.2

theorem lvl7_0 : lvl 7 351 L8 L7 C7 0 20 = true := by decide +kernel
theorem lvl7_1 : lvl 7 351 L8 L7 C7 20 20 = true := by decide +kernel
theorem lvl7_2 : lvl 7 351 L8 L7 C7 40 20 = true := by decide +kernel
theorem lvl7_3 : lvl 7 351 L8 L7 C7 60 20 = true := by decide +kernel
theorem lvl7_4 : lvl 7 351 L8 L7 C7 80 20 = true := by decide +kernel
theorem lvl7_5 : lvl 7 351 L8 L7 C7 100 17 = true := by decide +kernel
theorem lvl7 : ∀ i < 117, lvl 7 351 L8 L7 C7 i 1 = true :=
  fun i hi => by
    rcases (show (0 ≤ i ∧ i < 0 + 20) ∨ (20 ≤ i ∧ i < 20 + 20) ∨ (40 ≤ i ∧ i < 40 + 20) ∨ (60 ≤ i ∧ i < 60 + 20) ∨ (80 ≤ i ∧ i < 80 + 20) ∨ (100 ≤ i ∧ i < 100 + 17) by omega) with h | h | h | h | h | h
    · exact lvl_one lvl7_0 h.1 h.2
    · exact lvl_one lvl7_1 h.1 h.2
    · exact lvl_one lvl7_2 h.1 h.2
    · exact lvl_one lvl7_3 h.1 h.2
    · exact lvl_one lvl7_4 h.1 h.2
    · exact lvl_one lvl7_5 h.1 h.2

theorem lvl8_0 : lvl 8 1230 L9 L8 C8 0 20 = true := by decide +kernel
theorem lvl8_1 : lvl 8 1230 L9 L8 C8 20 20 = true := by decide +kernel
theorem lvl8_2 : lvl 8 1230 L9 L8 C8 40 20 = true := by decide +kernel
theorem lvl8_3 : lvl 8 1230 L9 L8 C8 60 20 = true := by decide +kernel
theorem lvl8_4 : lvl 8 1230 L9 L8 C8 80 20 = true := by decide +kernel
theorem lvl8_5 : lvl 8 1230 L9 L8 C8 100 20 = true := by decide +kernel
theorem lvl8_6 : lvl 8 1230 L9 L8 C8 120 20 = true := by decide +kernel
theorem lvl8_7 : lvl 8 1230 L9 L8 C8 140 20 = true := by decide +kernel
theorem lvl8_8 : lvl 8 1230 L9 L8 C8 160 20 = true := by decide +kernel
theorem lvl8_9 : lvl 8 1230 L9 L8 C8 180 20 = true := by decide +kernel
theorem lvl8_10 : lvl 8 1230 L9 L8 C8 200 20 = true := by decide +kernel
theorem lvl8_11 : lvl 8 1230 L9 L8 C8 220 20 = true := by decide +kernel
theorem lvl8_12 : lvl 8 1230 L9 L8 C8 240 20 = true := by decide +kernel
theorem lvl8_13 : lvl 8 1230 L9 L8 C8 260 20 = true := by decide +kernel
theorem lvl8_14 : lvl 8 1230 L9 L8 C8 280 20 = true := by decide +kernel
theorem lvl8_15 : lvl 8 1230 L9 L8 C8 300 20 = true := by decide +kernel
theorem lvl8_16 : lvl 8 1230 L9 L8 C8 320 20 = true := by decide +kernel
theorem lvl8_17 : lvl 8 1230 L9 L8 C8 340 11 = true := by decide +kernel
theorem lvl8 : ∀ i < 351, lvl 8 1230 L9 L8 C8 i 1 = true :=
  fun i hi => by
    rcases (show (0 ≤ i ∧ i < 0 + 20) ∨ (20 ≤ i ∧ i < 20 + 20) ∨ (40 ≤ i ∧ i < 40 + 20) ∨ (60 ≤ i ∧ i < 60 + 20) ∨ (80 ≤ i ∧ i < 80 + 20) ∨ (100 ≤ i ∧ i < 100 + 20) ∨ (120 ≤ i ∧ i < 120 + 20) ∨ (140 ≤ i ∧ i < 140 + 20) ∨ (160 ≤ i ∧ i < 160 + 20) ∨ (180 ≤ i ∧ i < 180 + 20) ∨ (200 ≤ i ∧ i < 200 + 20) ∨ (220 ≤ i ∧ i < 220 + 20) ∨ (240 ≤ i ∧ i < 240 + 20) ∨ (260 ≤ i ∧ i < 260 + 20) ∨ (280 ≤ i ∧ i < 280 + 20) ∨ (300 ≤ i ∧ i < 300 + 20) ∨ (320 ≤ i ∧ i < 320 + 20) ∨ (340 ≤ i ∧ i < 340 + 11) by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact lvl_one lvl8_0 h.1 h.2
    · exact lvl_one lvl8_1 h.1 h.2
    · exact lvl_one lvl8_2 h.1 h.2
    · exact lvl_one lvl8_3 h.1 h.2
    · exact lvl_one lvl8_4 h.1 h.2
    · exact lvl_one lvl8_5 h.1 h.2
    · exact lvl_one lvl8_6 h.1 h.2
    · exact lvl_one lvl8_7 h.1 h.2
    · exact lvl_one lvl8_8 h.1 h.2
    · exact lvl_one lvl8_9 h.1 h.2
    · exact lvl_one lvl8_10 h.1 h.2
    · exact lvl_one lvl8_11 h.1 h.2
    · exact lvl_one lvl8_12 h.1 h.2
    · exact lvl_one lvl8_13 h.1 h.2
    · exact lvl_one lvl8_14 h.1 h.2
    · exact lvl_one lvl8_15 h.1 h.2
    · exact lvl_one lvl8_16 h.1 h.2
    · exact lvl_one lvl8_17 h.1 h.2

end SwitchOffCap
