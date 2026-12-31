import SwitchOffCap.Blocks
import SwitchOffCap.Lists
import SwitchOffCap.Trees

/-! Written by num/mk.py: the kernel runs the check in blocks. -/

set_option maxRecDepth 100000

namespace SwitchOffCap

theorem ref1_0 : ref 0 36 L0 R1 0 1 = true := by decide +kernel
theorem ref1 : ∀ i < 1, ref 0 36 L0 R1 i 1 = true :=
  fun i hi => by
    have h : 0 ≤ i ∧ i < 0 + 1 := by omega
    exact ref_one ref1_0 h.1 h.2

theorem ref2_0 : ref 1 36 L1 R2 0 1 = true := by decide +kernel
theorem ref2 : ∀ i < 1, ref 1 36 L1 R2 i 1 = true :=
  fun i hi => by
    have h : 0 ≤ i ∧ i < 0 + 1 := by omega
    exact ref_one ref2_0 h.1 h.2

theorem ref3_0 : ref 2 36 L2 R3 0 2 = true := by decide +kernel
theorem ref3 : ∀ i < 2, ref 2 36 L2 R3 i 1 = true :=
  fun i hi => by
    have h : 0 ≤ i ∧ i < 0 + 2 := by omega
    exact ref_one ref3_0 h.1 h.2

theorem ref4_0 : ref 3 36 L3 R4 0 4 = true := by decide +kernel
theorem ref4 : ∀ i < 4, ref 3 36 L3 R4 i 1 = true :=
  fun i hi => by
    have h : 0 ≤ i ∧ i < 0 + 4 := by omega
    exact ref_one ref4_0 h.1 h.2

theorem ref5_0 : ref 4 36 L4 R5 0 8 = true := by decide +kernel
theorem ref5 : ∀ i < 8, ref 4 36 L4 R5 i 1 = true :=
  fun i hi => by
    have h : 0 ≤ i ∧ i < 0 + 8 := by omega
    exact ref_one ref5_0 h.1 h.2

theorem ref6_0 : ref 5 36 L5 R6 0 18 = true := by decide +kernel
theorem ref6 : ∀ i < 18, ref 5 36 L5 R6 i 1 = true :=
  fun i hi => by
    have h : 0 ≤ i ∧ i < 0 + 18 := by omega
    exact ref_one ref6_0 h.1 h.2

theorem ref7_0 : ref 6 6 L6 R7 0 30 = true := by decide +kernel
theorem ref7_1 : ref 6 6 L6 R7 30 14 = true := by decide +kernel
theorem ref7 : ∀ i < 44, ref 6 6 L6 R7 i 1 = true :=
  fun i hi => by
    rcases (show (0 ≤ i ∧ i < 0 + 30) ∨ (30 ≤ i ∧ i < 30 + 14) by omega) with h | h
    · exact ref_one ref7_0 h.1 h.2
    · exact ref_one ref7_1 h.1 h.2

theorem ref8_0 : ref 7 5 L7 R8 0 30 = true := by decide +kernel
theorem ref8_1 : ref 7 5 L7 R8 30 30 = true := by decide +kernel
theorem ref8_2 : ref 7 5 L7 R8 60 30 = true := by decide +kernel
theorem ref8_3 : ref 7 5 L7 R8 90 27 = true := by decide +kernel
theorem ref8 : ∀ i < 117, ref 7 5 L7 R8 i 1 = true :=
  fun i hi => by
    rcases (show (0 ≤ i ∧ i < 0 + 30) ∨ (30 ≤ i ∧ i < 30 + 30) ∨ (60 ≤ i ∧ i < 60 + 30) ∨ (90 ≤ i ∧ i < 90 + 27) by omega) with h | h | h | h
    · exact ref_one ref8_0 h.1 h.2
    · exact ref_one ref8_1 h.1 h.2
    · exact ref_one ref8_2 h.1 h.2
    · exact ref_one ref8_3 h.1 h.2

theorem ref9_0 : ref 8 4 L8 R9 0 30 = true := by decide +kernel
theorem ref9_1 : ref 8 4 L8 R9 30 30 = true := by decide +kernel
theorem ref9_2 : ref 8 4 L8 R9 60 30 = true := by decide +kernel
theorem ref9_3 : ref 8 4 L8 R9 90 30 = true := by decide +kernel
theorem ref9_4 : ref 8 4 L8 R9 120 30 = true := by decide +kernel
theorem ref9_5 : ref 8 4 L8 R9 150 30 = true := by decide +kernel
theorem ref9_6 : ref 8 4 L8 R9 180 30 = true := by decide +kernel
theorem ref9_7 : ref 8 4 L8 R9 210 30 = true := by decide +kernel
theorem ref9_8 : ref 8 4 L8 R9 240 30 = true := by decide +kernel
theorem ref9_9 : ref 8 4 L8 R9 270 30 = true := by decide +kernel
theorem ref9_10 : ref 8 4 L8 R9 300 30 = true := by decide +kernel
theorem ref9_11 : ref 8 4 L8 R9 330 21 = true := by decide +kernel
theorem ref9 : ∀ i < 351, ref 8 4 L8 R9 i 1 = true :=
  fun i hi => by
    rcases (show (0 ≤ i ∧ i < 0 + 30) ∨ (30 ≤ i ∧ i < 30 + 30) ∨ (60 ≤ i ∧ i < 60 + 30) ∨ (90 ≤ i ∧ i < 90 + 30) ∨ (120 ≤ i ∧ i < 120 + 30) ∨ (150 ≤ i ∧ i < 150 + 30) ∨ (180 ≤ i ∧ i < 180 + 30) ∨ (210 ≤ i ∧ i < 210 + 30) ∨ (240 ≤ i ∧ i < 240 + 30) ∨ (270 ≤ i ∧ i < 270 + 30) ∨ (300 ≤ i ∧ i < 300 + 30) ∨ (330 ≤ i ∧ i < 330 + 21) by omega) with h | h | h | h | h | h | h | h | h | h | h | h
    · exact ref_one ref9_0 h.1 h.2
    · exact ref_one ref9_1 h.1 h.2
    · exact ref_one ref9_2 h.1 h.2
    · exact ref_one ref9_3 h.1 h.2
    · exact ref_one ref9_4 h.1 h.2
    · exact ref_one ref9_5 h.1 h.2
    · exact ref_one ref9_6 h.1 h.2
    · exact ref_one ref9_7 h.1 h.2
    · exact ref_one ref9_8 h.1 h.2
    · exact ref_one ref9_9 h.1 h.2
    · exact ref_one ref9_10 h.1 h.2
    · exact ref_one ref9_11 h.1 h.2

theorem ref10_0 : ref 9 3 L9 R10 0 30 = true := by decide +kernel
theorem ref10_1 : ref 9 3 L9 R10 30 30 = true := by decide +kernel
theorem ref10_2 : ref 9 3 L9 R10 60 30 = true := by decide +kernel
theorem ref10_3 : ref 9 3 L9 R10 90 30 = true := by decide +kernel
theorem ref10_4 : ref 9 3 L9 R10 120 30 = true := by decide +kernel
theorem ref10_5 : ref 9 3 L9 R10 150 30 = true := by decide +kernel
theorem ref10_6 : ref 9 3 L9 R10 180 30 = true := by decide +kernel
theorem ref10_7 : ref 9 3 L9 R10 210 30 = true := by decide +kernel
theorem ref10_8 : ref 9 3 L9 R10 240 30 = true := by decide +kernel
theorem ref10_9 : ref 9 3 L9 R10 270 30 = true := by decide +kernel
theorem ref10_10 : ref 9 3 L9 R10 300 30 = true := by decide +kernel
theorem ref10_11 : ref 9 3 L9 R10 330 30 = true := by decide +kernel
theorem ref10_12 : ref 9 3 L9 R10 360 30 = true := by decide +kernel
theorem ref10_13 : ref 9 3 L9 R10 390 30 = true := by decide +kernel
theorem ref10_14 : ref 9 3 L9 R10 420 30 = true := by decide +kernel
theorem ref10_15 : ref 9 3 L9 R10 450 30 = true := by decide +kernel
theorem ref10_16 : ref 9 3 L9 R10 480 30 = true := by decide +kernel
theorem ref10_17 : ref 9 3 L9 R10 510 30 = true := by decide +kernel
theorem ref10_18 : ref 9 3 L9 R10 540 30 = true := by decide +kernel
theorem ref10_19 : ref 9 3 L9 R10 570 30 = true := by decide +kernel
theorem ref10_20 : ref 9 3 L9 R10 600 30 = true := by decide +kernel
theorem ref10_21 : ref 9 3 L9 R10 630 30 = true := by decide +kernel
theorem ref10_22 : ref 9 3 L9 R10 660 30 = true := by decide +kernel
theorem ref10_23 : ref 9 3 L9 R10 690 30 = true := by decide +kernel
theorem ref10_24 : ref 9 3 L9 R10 720 30 = true := by decide +kernel
theorem ref10_25 : ref 9 3 L9 R10 750 30 = true := by decide +kernel
theorem ref10_26 : ref 9 3 L9 R10 780 30 = true := by decide +kernel
theorem ref10_27 : ref 9 3 L9 R10 810 30 = true := by decide +kernel
theorem ref10_28 : ref 9 3 L9 R10 840 30 = true := by decide +kernel
theorem ref10_29 : ref 9 3 L9 R10 870 30 = true := by decide +kernel
theorem ref10_30 : ref 9 3 L9 R10 900 30 = true := by decide +kernel
theorem ref10_31 : ref 9 3 L9 R10 930 30 = true := by decide +kernel
theorem ref10_32 : ref 9 3 L9 R10 960 30 = true := by decide +kernel
theorem ref10_33 : ref 9 3 L9 R10 990 30 = true := by decide +kernel
theorem ref10_34 : ref 9 3 L9 R10 1020 30 = true := by decide +kernel
theorem ref10_35 : ref 9 3 L9 R10 1050 30 = true := by decide +kernel
theorem ref10_36 : ref 9 3 L9 R10 1080 30 = true := by decide +kernel
theorem ref10_37 : ref 9 3 L9 R10 1110 30 = true := by decide +kernel
theorem ref10_38 : ref 9 3 L9 R10 1140 30 = true := by decide +kernel
theorem ref10_39 : ref 9 3 L9 R10 1170 30 = true := by decide +kernel
theorem ref10_40 : ref 9 3 L9 R10 1200 30 = true := by decide +kernel
theorem ref10 : ∀ i < 1230, ref 9 3 L9 R10 i 1 = true :=
  fun i hi => by
    rcases (show (0 ≤ i ∧ i < 0 + 30) ∨ (30 ≤ i ∧ i < 30 + 30) ∨ (60 ≤ i ∧ i < 60 + 30) ∨ (90 ≤ i ∧ i < 90 + 30) ∨ (120 ≤ i ∧ i < 120 + 30) ∨ (150 ≤ i ∧ i < 150 + 30) ∨ (180 ≤ i ∧ i < 180 + 30) ∨ (210 ≤ i ∧ i < 210 + 30) ∨ (240 ≤ i ∧ i < 240 + 30) ∨ (270 ≤ i ∧ i < 270 + 30) ∨ (300 ≤ i ∧ i < 300 + 30) ∨ (330 ≤ i ∧ i < 330 + 30) ∨ (360 ≤ i ∧ i < 360 + 30) ∨ (390 ≤ i ∧ i < 390 + 30) ∨ (420 ≤ i ∧ i < 420 + 30) ∨ (450 ≤ i ∧ i < 450 + 30) ∨ (480 ≤ i ∧ i < 480 + 30) ∨ (510 ≤ i ∧ i < 510 + 30) ∨ (540 ≤ i ∧ i < 540 + 30) ∨ (570 ≤ i ∧ i < 570 + 30) ∨ (600 ≤ i ∧ i < 600 + 30) ∨ (630 ≤ i ∧ i < 630 + 30) ∨ (660 ≤ i ∧ i < 660 + 30) ∨ (690 ≤ i ∧ i < 690 + 30) ∨ (720 ≤ i ∧ i < 720 + 30) ∨ (750 ≤ i ∧ i < 750 + 30) ∨ (780 ≤ i ∧ i < 780 + 30) ∨ (810 ≤ i ∧ i < 810 + 30) ∨ (840 ≤ i ∧ i < 840 + 30) ∨ (870 ≤ i ∧ i < 870 + 30) ∨ (900 ≤ i ∧ i < 900 + 30) ∨ (930 ≤ i ∧ i < 930 + 30) ∨ (960 ≤ i ∧ i < 960 + 30) ∨ (990 ≤ i ∧ i < 990 + 30) ∨ (1020 ≤ i ∧ i < 1020 + 30) ∨ (1050 ≤ i ∧ i < 1050 + 30) ∨ (1080 ≤ i ∧ i < 1080 + 30) ∨ (1110 ≤ i ∧ i < 1110 + 30) ∨ (1140 ≤ i ∧ i < 1140 + 30) ∨ (1170 ≤ i ∧ i < 1170 + 30) ∨ (1200 ≤ i ∧ i < 1200 + 30) by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ref_one ref10_0 h.1 h.2
    · exact ref_one ref10_1 h.1 h.2
    · exact ref_one ref10_2 h.1 h.2
    · exact ref_one ref10_3 h.1 h.2
    · exact ref_one ref10_4 h.1 h.2
    · exact ref_one ref10_5 h.1 h.2
    · exact ref_one ref10_6 h.1 h.2
    · exact ref_one ref10_7 h.1 h.2
    · exact ref_one ref10_8 h.1 h.2
    · exact ref_one ref10_9 h.1 h.2
    · exact ref_one ref10_10 h.1 h.2
    · exact ref_one ref10_11 h.1 h.2
    · exact ref_one ref10_12 h.1 h.2
    · exact ref_one ref10_13 h.1 h.2
    · exact ref_one ref10_14 h.1 h.2
    · exact ref_one ref10_15 h.1 h.2
    · exact ref_one ref10_16 h.1 h.2
    · exact ref_one ref10_17 h.1 h.2
    · exact ref_one ref10_18 h.1 h.2
    · exact ref_one ref10_19 h.1 h.2
    · exact ref_one ref10_20 h.1 h.2
    · exact ref_one ref10_21 h.1 h.2
    · exact ref_one ref10_22 h.1 h.2
    · exact ref_one ref10_23 h.1 h.2
    · exact ref_one ref10_24 h.1 h.2
    · exact ref_one ref10_25 h.1 h.2
    · exact ref_one ref10_26 h.1 h.2
    · exact ref_one ref10_27 h.1 h.2
    · exact ref_one ref10_28 h.1 h.2
    · exact ref_one ref10_29 h.1 h.2
    · exact ref_one ref10_30 h.1 h.2
    · exact ref_one ref10_31 h.1 h.2
    · exact ref_one ref10_32 h.1 h.2
    · exact ref_one ref10_33 h.1 h.2
    · exact ref_one ref10_34 h.1 h.2
    · exact ref_one ref10_35 h.1 h.2
    · exact ref_one ref10_36 h.1 h.2
    · exact ref_one ref10_37 h.1 h.2
    · exact ref_one ref10_38 h.1 h.2
    · exact ref_one ref10_39 h.1 h.2
    · exact ref_one ref10_40 h.1 h.2

end SwitchOffCap
