import PentagonCut.Table

/-! The runs of the checker with 5 and 6 bases (kernel). -/

namespace PentagonCut.Tab

theorem run5_00 : check (eleven 5 6) 5 6 (0, 1) (0, 1) = true := by decide +kernel
theorem run5_01 : check (eleven 5 6) 5 6 (0, 1) (1, 0) = true := by decide +kernel
theorem run5_02 : check (eleven 5 6) 5 6 (0, 1) (1, 1) = true := by decide +kernel
theorem run5_10 : check (eleven 5 6) 5 6 (1, 0) (0, 1) = true := by decide +kernel
theorem run5_11 : check (eleven 5 6) 5 6 (1, 0) (1, 0) = true := by decide +kernel
theorem run5_12 : check (eleven 5 6) 5 6 (1, 0) (1, 1) = true := by decide +kernel
theorem run5_20 : check (eleven 5 6) 5 6 (1, 1) (0, 1) = true := by decide +kernel
theorem run5_21 : check (eleven 5 6) 5 6 (1, 1) (1, 0) = true := by decide +kernel
theorem run5_22 : check (eleven 5 6) 5 6 (1, 1) (1, 1) = true := by decide +kernel

theorem run5 : ∀ v ∈ T, ∀ w ∈ T, check (eleven 5 6) 5 6 v w = true := by
  simp only [T, List.mem_cons, List.not_mem_nil, or_false]
  rintro v (rfl | rfl | rfl) w (rfl | rfl | rfl)
  · exact run5_00
  · exact run5_01
  · exact run5_02
  · exact run5_10
  · exact run5_11
  · exact run5_12
  · exact run5_20
  · exact run5_21
  · exact run5_22

end PentagonCut.Tab
