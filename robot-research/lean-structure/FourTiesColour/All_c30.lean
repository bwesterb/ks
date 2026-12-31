import FourTiesColour.Run_c30_0
import FourTiesColour.Run_c30_1
import FourTiesColour.Run_c30_2
import FourTiesColour.Run_c30_3
import FourTiesColour.Run_c30_4
import FourTiesColour.Run_c30_5
import FourTiesColour.Run_c30_6
import FourTiesColour.Run_c30_7
import FourTiesColour.Run_c30_8
import FourTiesColour.Run_c30_9
import FourTiesColour.Run_c30_10
import FourTiesColour.Run_c30_11
import FourTiesColour.Run_c30_12
import FourTiesColour.Run_c30_13
import FourTiesColour.Run_c30_14
import FourTiesColour.Run_c30_15
import FourTiesColour.Run_c30_16
import FourTiesColour.Run_c30_17
import FourTiesColour.Run_c30_18
import FourTiesColour.Run_c30_19
import FourTiesColour.Run_c30_20
import FourTiesColour.Run_c30_21
import FourTiesColour.Run_c30_22
import FourTiesColour.Run_c30_23

namespace FourTiesColour

theorem c30_b0 : c30.BoxOK [0, 1, 2, 3, 4] (box0 9 [0, 0, 0]) :=
  c30_g0.1
theorem c30_b1 : c30.BoxOK [4, 5, 6, 7, 8] (box0 9 [0, 0, 0]) :=
  c30_g0.2.1
theorem c30_b2 : c30.BoxOK [8, 9, 10, 11, 12] (box0 9 [0, 0, 0]) :=
  c30_g0.2.2.1
theorem c30_b3 : c30.BoxOK [12, 13, 14, 15, 16] (box0 9 [0, 0, 0]) :=
  c30_g0.2.2.2.1
theorem c30_b4 : c30.BoxOK [16, 17, 18, 19, 20] (box0 9 [0, 0, 0]) :=
  c30_g0.2.2.2.2.1
theorem c30_b5 : c30.BoxOK [20, 21, 22, 23, 24] (box0 9 [0, 0, 0]) :=
  c30_g0.2.2.2.2.2.1
theorem c30_b6 : c30.BoxOK [24, 25, 26, 27, 28] (box0 9 [0, 0, 0]) :=
  c30_g0.2.2.2.2.2.2.1
theorem c30_b7 : c30.BoxOK [28, 29, 30, 31, 32] (box0 9 [0, 0, 0]) :=
  c30_g0.2.2.2.2.2.2.2.1
theorem c30_b8 : c30.BoxOK [32, 33, 34, 35, 36] (box0 9 [0, 0, 0]) :=
  c30_g0.2.2.2.2.2.2.2.2.1
theorem c30_b9 : c30.BoxOK [36, 37, 38, 39, 40] (box0 9 [0, 0, 0]) :=
  c30_g1.1
theorem c30_b10 : c30.BoxOK [40, 41, 42, 43, 44] (box0 9 [0, 0, 0]) :=
  c30_g1.2.1
theorem c30_b11 : c30.BoxOK [44, 45, 46, 47, 48] (box0 9 [0, 0, 0]) :=
  c30_g1.2.2.1
theorem c30_b12 : c30.BoxOK [48, 49, 50, 51, 52] (box0 9 [0, 0, 0]) :=
  c30_g2.1
theorem c30_b13 : c30.BoxOK [52, 53, 54, 55, 56] (box0 9 [0, 0, 0]) :=
  c30_g3.1
theorem c30_b14 : c30.BoxOK [56, 57, 58, 59, 60] (box0 9 [0, 0, 0]) :=
  (box_split 0 (box_split 1 c30_g4.1 c30_g5.1) c30_g5.2.1)
theorem c30_b15 : c30.BoxOK [60, 61, 62, 63, 64] (box0 9 [0, 0, 0]) :=
  (box_split 0 (box_split 1 (box_split 2 c30_g5.2.2.1 (box_split 0 (box_split 1 c30_g5.2.2.2.1 c30_g6.1) c30_g7.1)) c30_g7.2.1) c30_g7.2.2.1)
theorem c30_b16 : c30.BoxOK [64, 65, 66, 67, 68] (box0 9 [0, 0, 0]) :=
  (box_split 0 (box_split 1 (box_split 2 c30_g7.2.2.2.1 (box_split 0 (box_split 1 c30_g7.2.2.2.2.1 (box_split 2 (box_split 0 c30_g8.1 c30_g9.1) (box_bad (by decide) (by decide)))) c30_g10.1)) c30_g10.2.1) c30_g10.2.2.1)
theorem c30_b17 : c30.BoxOK [68, 69, 70, 71, 72] (box0 9 [0, 0, 0]) :=
  (box_split 0 (box_split 1 (box_split 2 c30_g10.2.2.2.1 (box_split 0 (box_split 1 c30_g11.1 (box_split 2 (box_split 0 c30_g11.2.1 (box_split 1 c30_g12.1 c30_g13.1)) (box_bad (by decide) (by decide)))) c30_g13.2.1)) c30_g14.1) c30_g14.2.1)
theorem c30_b18 : c30.BoxOK [72, 73, 74, 75, 76] (box0 9 [0, 0, 0]) :=
  (box_split 0 (box_split 1 (box_split 2 c30_g14.2.2.1 (box_split 0 (box_split 1 c30_g15.1 (box_split 2 (box_split 0 c30_g16.1 (box_split 1 c30_g17.1 c30_g18.1)) (box_bad (by decide) (by decide)))) c30_g19.1)) c30_g20.1) c30_g20.2.1)
theorem c30_b19 : c30.BoxOK [76, 77, 78, 79, 80] (box0 9 [0, 0, 0]) :=
  (box_split 0 (box_split 1 (box_split 2 c30_g20.2.2.1 (box_split 0 (box_split 1 c30_g21.1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 (box_split 0 c30_g21.2.1 c30_g22.1) c30_g22.2.1) c30_g23.1) (box_split 1 c30_g23.2.1 (box_split 2 c30_g23.2.2.1 (box_split 0 c30_g23.2.2.2.1 (box_split 1 c30_g23.2.2.2.2.1 c30_g24.1))))) (box_bad (by decide) (by decide)))) c30_g25.1)) c30_g25.2.1) c30_g25.2.2.1)
theorem c30_b20 : c30.BoxOK [80, 81, 82, 83, 84] (box0 9 [0, 0, 0]) :=
  (box_split 0 (box_split 1 (box_split 2 c30_g26.1 (box_split 0 (box_split 1 c30_g26.2.1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 (box_split 0 c30_g26.2.2.1 (box_split 1 c30_g27.1 c30_g28.1)) c30_g28.2.1) c30_g29.1) (box_split 1 c30_g29.2.1 (box_split 2 c30_g29.2.2.1 (box_split 0 c30_g29.2.2.2.1 (box_split 1 c30_g29.2.2.2.2.1 (box_split 2 c30_g30.1 c30_g31.1)))))) (box_bad (by decide) (by decide)))) c30_g31.2.1)) c30_g32.1) c30_g32.2.1)
theorem c30_b21 : c30.BoxOK [84, 85, 86, 87, 88] (box0 9 [0, 0, 0]) :=
  (box_split 0 (box_split 1 (box_split 2 c30_g32.2.2.1 (box_split 0 (box_split 1 c30_g32.2.2.2.1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 (box_split 0 c30_g33.1 (box_split 1 c30_g33.2.1 c30_g34.1)) c30_g34.2.1) c30_g34.2.2.1) (box_split 1 c30_g35.1 (box_split 2 c30_g35.2.1 (box_split 0 c30_g35.2.2.1 (box_split 1 c30_g35.2.2.2.1 (box_split 2 c30_g36.1 c30_g37.1)))))) (box_bad (by decide) (by decide)))) c30_g37.2.1)) c30_g38.1) c30_g38.2.1)
theorem c30_b22 : c30.BoxOK [88, 89, 90, 91, 92] (box0 9 [0, 0, 0]) :=
  (box_split 0 (box_split 1 (box_split 2 c30_g38.2.2.1 (box_split 0 (box_split 1 c30_g38.2.2.2.1 (box_split 2 (box_split 0 (box_split 1 (box_split 2 (box_split 0 c30_g38.2.2.2.2.1 c30_g39.1) c30_g40.1) c30_g40.2.1) (box_split 1 c30_g40.2.2.1 (box_split 2 c30_g40.2.2.2.1 (box_split 0 c30_g40.2.2.2.2.1 c30_g41.1)))) (box_bad (by decide) (by decide)))) c30_g42.1)) c30_g42.2.1) c30_g42.2.2.1)
theorem c30_b23 : c30.BoxOK [92, 93, 94, 95, 96] (box0 9 [0, 0, 0]) :=
  (box_split 0 (box_split 1 (box_split 2 c30_g42.2.2.2.1 (box_split 0 (box_split 1 c30_g43.1 (box_split 2 (box_split 0 (box_split 1 c30_g44.1 c30_g45.1) (box_split 1 c30_g45.2.1 c30_g46.1)) (box_bad (by decide) (by decide)))) c30_g47.1)) c30_g47.2.1) c30_g47.2.2.1)

/-- All second bases. -/
theorem c30_ok : ∀ a, 0 ≤ a → a < 96 → c30.OK a (a + 1) := by
  intro a h0 h1
  rcases lt_or_ge a 4 with h | h
  · exact ok_box c30_b0 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 8 with h | h
  · exact ok_box c30_b1 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 12 with h | h
  · exact ok_box c30_b2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 16 with h | h
  · exact ok_box c30_b3 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 20 with h | h
  · exact ok_box c30_b4 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 24 with h | h
  · exact ok_box c30_b5 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 28 with h | h
  · exact ok_box c30_b6 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 32 with h | h
  · exact ok_box c30_b7 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 36 with h | h
  · exact ok_box c30_b8 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 40 with h | h
  · exact ok_box c30_b9 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 44 with h | h
  · exact ok_box c30_b10 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 48 with h | h
  · exact ok_box c30_b11 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 52 with h | h
  · exact ok_box c30_b12 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 56 with h | h
  · exact ok_box c30_b13 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 60 with h | h
  · exact ok_box c30_b14 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 64 with h | h
  · exact ok_box c30_b15 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 68 with h | h
  · exact ok_box c30_b16 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 72 with h | h
  · exact ok_box c30_b17 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 76 with h | h
  · exact ok_box c30_b18 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 80 with h | h
  · exact ok_box c30_b19 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 84 with h | h
  · exact ok_box c30_b20 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 88 with h | h
  · exact ok_box c30_b21 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 92 with h | h
  · exact ok_box c30_b22 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  exact ok_box c30_b23 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

end FourTiesColour
