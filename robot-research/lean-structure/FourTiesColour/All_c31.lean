import FourTiesColour.Run_c31_0
import FourTiesColour.Run_c31_1
import FourTiesColour.Run_c31_2
import FourTiesColour.Run_c31_3
import FourTiesColour.Run_c31_4
import FourTiesColour.Run_c31_5
import FourTiesColour.Run_c31_6
import FourTiesColour.Run_c31_7
import FourTiesColour.Run_c31_8
import FourTiesColour.Run_c31_9
import FourTiesColour.Run_c31_10
import FourTiesColour.Run_c31_11
import FourTiesColour.Run_c31_12
import FourTiesColour.Run_c31_13
import FourTiesColour.Run_c31_14
import FourTiesColour.Run_c31_15
import FourTiesColour.Run_c31_16
import FourTiesColour.Run_c31_17
import FourTiesColour.Run_c31_18
import FourTiesColour.Run_c31_19
import FourTiesColour.Run_c31_20
import FourTiesColour.Run_c31_21
import FourTiesColour.Run_c31_22
import FourTiesColour.Run_c31_23
import FourTiesColour.Run_c31_24
import FourTiesColour.Run_c31_25
import FourTiesColour.Run_c31_26
import FourTiesColour.Run_c31_27
import FourTiesColour.Run_c31_28
import FourTiesColour.Run_c31_29
import FourTiesColour.Run_c31_30
import FourTiesColour.Run_c31_31
import FourTiesColour.Run_c31_32
import FourTiesColour.Run_c31_33
import FourTiesColour.Run_c31_34
import FourTiesColour.Run_c31_35
import FourTiesColour.Run_c31_36
import FourTiesColour.Run_c31_37
import FourTiesColour.Run_c31_38
import FourTiesColour.Run_c31_39
import FourTiesColour.Run_c31_40
import FourTiesColour.Run_c31_41
import FourTiesColour.Run_c31_42
import FourTiesColour.Run_c31_43
import FourTiesColour.Run_c31_44
import FourTiesColour.Run_c31_45
import FourTiesColour.Run_c31_46
import FourTiesColour.Run_c31_47
import FourTiesColour.Run_c31_48
import FourTiesColour.Run_c31_49
import FourTiesColour.Run_c31_50
import FourTiesColour.Run_c31_51

namespace FourTiesColour

theorem c31_b0 : c31.BoxOK [0, 1, 2, 3, 4] (box0 9 [0, 1, 1]) :=
  c31_g0.1
theorem c31_b1 : c31.BoxOK [4, 5, 6, 7, 8] (box0 9 [0, 1, 1]) :=
  c31_g0.2.1
theorem c31_b2 : c31.BoxOK [8, 9, 10, 11, 12] (box0 9 [0, 1, 1]) :=
  c31_g0.2.2.1
theorem c31_b3 : c31.BoxOK [12, 13, 14, 15, 16] (box0 9 [0, 1, 1]) :=
  c31_g0.2.2.2.1
theorem c31_b4 : c31.BoxOK [16, 17, 18, 19, 20] (box0 9 [0, 1, 1]) :=
  c31_g0.2.2.2.2.1
theorem c31_b5 : c31.BoxOK [20, 21, 22, 23, 24] (box0 9 [0, 1, 1]) :=
  c31_g0.2.2.2.2.2.1
theorem c31_b6 : c31.BoxOK [24, 25, 26, 27, 28] (box0 9 [0, 1, 1]) :=
  c31_g0.2.2.2.2.2.2.1
theorem c31_b7 : c31.BoxOK [28, 29, 30, 31, 32] (box0 9 [0, 1, 1]) :=
  c31_g1.1
theorem c31_b8 : c31.BoxOK [32, 33, 34, 35, 36] (box0 9 [0, 1, 1]) :=
  c31_g1.2.1
theorem c31_b9 : c31.BoxOK [36, 37, 38, 39, 40] (box0 9 [0, 1, 1]) :=
  c31_g1.2.2.1
theorem c31_b10 : c31.BoxOK [40, 41, 42, 43, 44] (box0 9 [0, 1, 1]) :=
  c31_g2.1
theorem c31_b11 : c31.BoxOK [44, 45, 46, 47, 48] (box0 9 [0, 1, 1]) :=
  c31_g3.1
theorem c31_b12 : c31.BoxOK [48, 49, 50, 51, 52] (box0 9 [0, 1, 1]) :=
  c31_g4.1
theorem c31_b13 : c31.BoxOK [52, 53, 54, 55, 56] (box0 9 [0, 1, 1]) :=
  c31_g5.1
theorem c31_b14 : c31.BoxOK [56, 57, 58, 59, 60] (box0 9 [0, 1, 1]) :=
  (box_split 0 (box_split 1 c31_g6.1 c31_g7.1) c31_g7.2.1)
theorem c31_b15 : c31.BoxOK [60, 61, 62, 63, 64] (box0 9 [0, 1, 1]) :=
  (box_split 0 (box_split 1 (box_split 2 c31_g8.1 c31_g9.1) c31_g10.1) c31_g10.2.1)
theorem c31_b16 : c31.BoxOK [64, 65, 66, 67, 68] (box0 9 [0, 1, 1]) :=
  (box_split 0 (box_split 1 (box_split 2 c31_g11.1 (box_split 0 c31_g11.2.1 c31_g12.1)) c31_g12.2.1) c31_g13.1)
theorem c31_b17 : c31.BoxOK [68, 69, 70, 71, 72] (box0 9 [0, 1, 1]) :=
  (box_split 0 (box_split 1 (box_split 2 c31_g13.2.1 (box_split 0 c31_g14.1 c31_g15.1)) c31_g16.1) (box_split 1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 c31_g16.2.1 c31_g17.1) c31_g18.1) (box_bad (by decide) (by decide))) c31_g18.2.1) c31_g18.2.2.1))
theorem c31_b18 : c31.BoxOK [72, 73, 74, 75, 76] (box0 9 [0, 1, 1]) :=
  (box_split 0 (box_split 1 (box_split 2 c31_g19.1 (box_split 0 (box_split 1 c31_g19.2.1 (box_split 2 (box_split 0 c31_g20.1 c31_g21.1) (box_bad (by decide) (by decide)))) (box_split 1 (box_split 2 (box_split 0 c31_g21.2.1 c31_g22.1) (box_bad (by decide) (by decide))) c31_g23.1))) c31_g23.2.1) (box_split 1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 c31_g24.1 (box_split 0 c31_g24.2.1 c31_g25.1)) c31_g26.1) (box_bad (by decide) (by decide))) c31_g26.2.1) c31_g26.2.2.1))
theorem c31_b19 : c31.BoxOK [76, 77, 78, 79, 80] (box0 9 [0, 1, 1]) :=
  (box_split 0 (box_split 1 (box_split 2 c31_g27.1 (box_split 0 (box_split 1 c31_g28.1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 (box_split 0 c31_g28.2.1 (box_split 1 c31_g29.1 c31_g30.1)) c31_g31.1) c31_g31.2.1) c31_g32.1) (box_bad (by decide) (by decide)))) (box_split 1 (box_split 2 (box_split 0 c31_g33.1 (box_split 1 c31_g33.2.1 (box_split 2 c31_g33.2.2.1 (box_split 0 c31_g34.1 (box_split 1 c31_g34.2.1 (box_split 2 c31_g34.2.2.1 c31_g35.1)))))) (box_bad (by decide) (by decide))) c31_g36.1))) c31_g37.1) (box_split 1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 c31_g38.1 (box_split 0 c31_g38.2.1 (box_split 1 c31_g39.1 (box_split 2 c31_g39.2.1 c31_g40.1)))) c31_g40.2.1) (box_bad (by decide) (by decide))) c31_g41.1) c31_g41.2.1))
theorem c31_b20 : c31.BoxOK [80, 81, 82, 83, 84] (box0 9 [0, 1, 1]) :=
  (box_split 0 (box_split 1 (box_split 2 c31_g41.2.2.1 (box_split 0 (box_split 1 c31_g42.1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 (box_split 0 c31_g42.2.1 (box_split 1 c31_g42.2.2.1 (box_split 2 c31_g42.2.2.2.1 c31_g43.1))) c31_g44.1) c31_g44.2.1) c31_g45.1) (box_bad (by decide) (by decide)))) (box_split 1 (box_split 2 (box_split 0 c31_g46.1 (box_split 1 c31_g46.2.1 (box_split 2 c31_g46.2.2.1 (box_split 0 c31_g47.1 (box_split 1 c31_g47.2.1 (box_split 2 c31_g47.2.2.1 (box_split 0 c31_g48.1 c31_g49.1))))))) (box_bad (by decide) (by decide))) c31_g49.2.1))) c31_g50.1) (box_split 1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 c31_g51.1 (box_split 0 c31_g52.1 (box_split 1 c31_g52.2.1 c31_g53.1))) c31_g54.1) (box_bad (by decide) (by decide))) c31_g54.2.1) c31_g55.1))
theorem c31_b21 : c31.BoxOK [84, 85, 86, 87, 88] (box0 9 [0, 1, 1]) :=
  (box_split 0 (box_split 1 (box_split 2 c31_g55.2.1 (box_split 0 (box_split 1 c31_g56.1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 (box_split 0 c31_g56.2.1 (box_split 1 c31_g56.2.2.1 (box_split 2 c31_g57.1 c31_g58.1))) c31_g59.1) c31_g59.2.1) c31_g60.1) (box_bad (by decide) (by decide)))) (box_split 1 (box_split 2 (box_split 0 c31_g61.1 (box_split 1 c31_g62.1 (box_split 2 c31_g62.2.1 (box_split 0 c31_g62.2.2.1 (box_split 1 c31_g62.2.2.2.1 (box_split 2 c31_g63.1 (box_split 0 c31_g63.2.1 c31_g64.1))))))) (box_bad (by decide) (by decide))) c31_g64.2.1))) c31_g65.1) (box_split 1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 c31_g66.1 (box_split 0 c31_g67.1 (box_split 1 c31_g67.2.1 (box_split 2 c31_g68.1 c31_g69.1)))) c31_g70.1) (box_bad (by decide) (by decide))) c31_g70.2.1) c31_g71.1))
theorem c31_b22 : c31.BoxOK [88, 89, 90, 91, 92] (box0 9 [0, 1, 1]) :=
  (box_split 0 (box_split 1 (box_split 2 c31_g71.2.1 (box_split 0 (box_split 1 c31_g72.1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 (box_split 0 c31_g72.2.1 (box_split 1 c31_g72.2.2.1 c31_g73.1)) c31_g74.1) c31_g74.2.1) c31_g75.1) (box_bad (by decide) (by decide)))) (box_split 1 (box_split 2 (box_split 0 c31_g76.1 (box_split 1 c31_g77.1 (box_split 2 c31_g77.2.1 (box_split 0 c31_g77.2.2.1 c31_g78.1)))) (box_bad (by decide) (by decide))) c31_g79.1))) c31_g80.1) (box_split 1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 c31_g81.1 (box_split 0 c31_g82.1 (box_split 1 c31_g83.1 (box_split 2 c31_g83.2.1 c31_g84.1)))) c31_g85.1) (box_bad (by decide) (by decide))) c31_g85.2.1) c31_g85.2.2.1))
theorem c31_b23 : c31.BoxOK [92, 93, 94, 95, 96] (box0 9 [0, 1, 1]) :=
  (box_split 0 (box_split 1 (box_split 2 (box_split 0 c31_g86.1 c31_g87.1) (box_split 0 (box_split 1 c31_g87.2.1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 (box_split 0 c31_g88.1 c31_g89.1) c31_g90.1) c31_g90.2.1) c31_g91.1) (box_bad (by decide) (by decide)))) (box_split 1 (box_split 2 (box_split 0 c31_g92.1 (box_split 1 c31_g93.1 (box_split 2 c31_g93.2.1 c31_g94.1))) (box_bad (by decide) (by decide))) c31_g95.1))) c31_g96.1) (box_split 1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 c31_g97.1 (box_split 0 c31_g98.1 (box_split 1 c31_g99.1 (box_split 2 c31_g99.2.1 c31_g100.1)))) c31_g101.1) (box_bad (by decide) (by decide))) c31_g101.2.1) c31_g102.1))

/-- All second bases. -/
theorem c31_ok : ∀ a, 0 ≤ a → a < 96 → c31.OK a (a + 1) := by
  intro a h0 h1
  rcases lt_or_ge a 4 with h | h
  · exact ok_box c31_b0 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 8 with h | h
  · exact ok_box c31_b1 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 12 with h | h
  · exact ok_box c31_b2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 16 with h | h
  · exact ok_box c31_b3 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 20 with h | h
  · exact ok_box c31_b4 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 24 with h | h
  · exact ok_box c31_b5 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 28 with h | h
  · exact ok_box c31_b6 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 32 with h | h
  · exact ok_box c31_b7 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 36 with h | h
  · exact ok_box c31_b8 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 40 with h | h
  · exact ok_box c31_b9 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 44 with h | h
  · exact ok_box c31_b10 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 48 with h | h
  · exact ok_box c31_b11 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 52 with h | h
  · exact ok_box c31_b12 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 56 with h | h
  · exact ok_box c31_b13 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 60 with h | h
  · exact ok_box c31_b14 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 64 with h | h
  · exact ok_box c31_b15 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 68 with h | h
  · exact ok_box c31_b16 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 72 with h | h
  · exact ok_box c31_b17 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 76 with h | h
  · exact ok_box c31_b18 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 80 with h | h
  · exact ok_box c31_b19 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 84 with h | h
  · exact ok_box c31_b20 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 88 with h | h
  · exact ok_box c31_b21 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 92 with h | h
  · exact ok_box c31_b22 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  exact ok_box c31_b23 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

end FourTiesColour
