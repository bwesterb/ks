import PentagonCut.Table

/-! The runs of the checker with 4 and 7 bases (kernel). -/

namespace PentagonCut.Tab

theorem run4_00 : check (eleven 4 7) 4 7 (0, 1) (0, 1) = true := by decide +kernel
theorem run4_01 : check (eleven 4 7) 4 7 (0, 1) (1, 0) = true := by decide +kernel
theorem run4_02 : check (eleven 4 7) 4 7 (0, 1) (1, 1) = true := by decide +kernel
theorem run4_10 : check (eleven 4 7) 4 7 (1, 0) (0, 1) = true := by decide +kernel
theorem run4_11 : check (eleven 4 7) 4 7 (1, 0) (1, 0) = true := by decide +kernel
theorem run4_12 : check (eleven 4 7) 4 7 (1, 0) (1, 1) = true := by decide +kernel
theorem run4_20 : check (eleven 4 7) 4 7 (1, 1) (0, 1) = true := by decide +kernel
theorem run4_21 : check (eleven 4 7) 4 7 (1, 1) (1, 0) = true := by decide +kernel
theorem run4_22 : check (eleven 4 7) 4 7 (1, 1) (1, 1) = true := by decide +kernel

theorem run4 : ∀ v ∈ T, ∀ w ∈ T, check (eleven 4 7) 4 7 v w = true := by
  simp only [T, List.mem_cons, List.not_mem_nil, or_false]
  rintro v (rfl | rfl | rfl) w (rfl | rfl | rfl)
  · exact run4_00
  · exact run4_01
  · exact run4_02
  · exact run4_10
  · exact run4_11
  · exact run4_12
  · exact run4_20
  · exact run4_21
  · exact run4_22

end PentagonCut.Tab
