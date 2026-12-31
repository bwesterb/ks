import FourTiesColour.Run_c20_0

namespace FourTiesColour

theorem c20_b0 : c20.BoxOK [0, 1, 2, 3, 4] (box0 9 [0, 0]) :=
  c20_g0.1
theorem c20_b1 : c20.BoxOK [4, 5, 6, 7, 8] (box0 9 [0, 0]) :=
  c20_g0.2.1
theorem c20_b2 : c20.BoxOK [8, 9, 10, 11, 12] (box0 9 [0, 0]) :=
  c20_g0.2.2.1
theorem c20_b3 : c20.BoxOK [12, 13, 14, 15, 16] (box0 9 [0, 0]) :=
  c20_g0.2.2.2.1
theorem c20_b4 : c20.BoxOK [16, 17, 18, 19, 20] (box0 9 [0, 0]) :=
  c20_g0.2.2.2.2.1
theorem c20_b5 : c20.BoxOK [20, 21, 22, 23, 24] (box0 9 [0, 0]) :=
  c20_g0.2.2.2.2.2.1
theorem c20_b6 : c20.BoxOK [24, 25, 26, 27, 28] (box0 9 [0, 0]) :=
  c20_g0.2.2.2.2.2.2.1
theorem c20_b7 : c20.BoxOK [28, 29, 30, 31, 32] (box0 9 [0, 0]) :=
  c20_g0.2.2.2.2.2.2.2.1
theorem c20_b8 : c20.BoxOK [32, 33, 34, 35, 36] (box0 9 [0, 0]) :=
  c20_g0.2.2.2.2.2.2.2.2.1
theorem c20_b9 : c20.BoxOK [36, 37, 38, 39, 40] (box0 9 [0, 0]) :=
  c20_g0.2.2.2.2.2.2.2.2.2.1
theorem c20_b10 : c20.BoxOK [40, 41, 42, 43, 44] (box0 9 [0, 0]) :=
  c20_g0.2.2.2.2.2.2.2.2.2.2.1
theorem c20_b11 : c20.BoxOK [44, 45, 46, 47, 48] (box0 9 [0, 0]) :=
  c20_g0.2.2.2.2.2.2.2.2.2.2.2.1
theorem c20_b12 : c20.BoxOK [48, 49, 50, 51, 52] (box0 9 [0, 0]) :=
  c20_g0.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c20_b13 : c20.BoxOK [52, 53, 54, 55, 56] (box0 9 [0, 0]) :=
  c20_g0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c20_b14 : c20.BoxOK [56, 57, 58, 59, 60] (box0 9 [0, 0]) :=
  c20_g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c20_b15 : c20.BoxOK [60, 61, 62, 63, 64] (box0 9 [0, 0]) :=
  c20_g0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem c20_b16 : c20.BoxOK [64, 65, 66, 67, 68] (box0 9 [0, 0]) :=
  c20_g1.1
theorem c20_b17 : c20.BoxOK [68, 69, 70, 71, 72] (box0 9 [0, 0]) :=
  c20_g1.2.1
theorem c20_b18 : c20.BoxOK [72, 73, 74, 75, 76] (box0 9 [0, 0]) :=
  c20_g1.2.2.1
theorem c20_b19 : c20.BoxOK [76, 77, 78, 79, 80] (box0 9 [0, 0]) :=
  c20_g1.2.2.2.1
theorem c20_b20 : c20.BoxOK [80, 81, 82, 83, 84] (box0 9 [0, 0]) :=
  c20_g1.2.2.2.2.1
theorem c20_b21 : c20.BoxOK [84, 85, 86, 87, 88] (box0 9 [0, 0]) :=
  c20_g1.2.2.2.2.2.1
theorem c20_b22 : c20.BoxOK [88, 89, 90, 91, 92] (box0 9 [0, 0]) :=
  c20_g1.2.2.2.2.2.2.1
theorem c20_b23 : c20.BoxOK [92, 93, 94, 95, 96] (box0 9 [0, 0]) :=
  c20_g1.2.2.2.2.2.2.2.1

/-- All second bases. -/
theorem c20_ok : ∀ a, 0 ≤ a → a < 96 → c20.OK a (a + 1) := by
  intro a h0 h1
  rcases lt_or_ge a 4 with h | h
  · exact ok_box c20_b0 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 8 with h | h
  · exact ok_box c20_b1 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 12 with h | h
  · exact ok_box c20_b2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 16 with h | h
  · exact ok_box c20_b3 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 20 with h | h
  · exact ok_box c20_b4 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 24 with h | h
  · exact ok_box c20_b5 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 28 with h | h
  · exact ok_box c20_b6 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 32 with h | h
  · exact ok_box c20_b7 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 36 with h | h
  · exact ok_box c20_b8 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 40 with h | h
  · exact ok_box c20_b9 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 44 with h | h
  · exact ok_box c20_b10 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 48 with h | h
  · exact ok_box c20_b11 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 52 with h | h
  · exact ok_box c20_b12 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 56 with h | h
  · exact ok_box c20_b13 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 60 with h | h
  · exact ok_box c20_b14 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 64 with h | h
  · exact ok_box c20_b15 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 68 with h | h
  · exact ok_box c20_b16 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 72 with h | h
  · exact ok_box c20_b17 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 76 with h | h
  · exact ok_box c20_b18 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 80 with h | h
  · exact ok_box c20_b19 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 84 with h | h
  · exact ok_box c20_b20 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 88 with h | h
  · exact ok_box c20_b21 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  rcases lt_or_ge a 92 with h | h
  · exact ok_box c20_b22 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  exact ok_box c20_b23 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

end FourTiesColour
