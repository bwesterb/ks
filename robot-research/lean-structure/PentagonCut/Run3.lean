import PentagonCut.Table

/-! The runs of the checker with 3 and 8 bases (kernel). -/

namespace PentagonCut.Tab

theorem run3_00 : check (eleven 3 8) 3 8 (0, 1) (0, 1) = true := by decide +kernel
theorem run3_01 : check (eleven 3 8) 3 8 (0, 1) (1, 0) = true := by decide +kernel
theorem run3_02 : check (eleven 3 8) 3 8 (0, 1) (1, 1) = true := by decide +kernel
theorem run3_10 : check (eleven 3 8) 3 8 (1, 0) (0, 1) = true := by decide +kernel
theorem run3_11 : check (eleven 3 8) 3 8 (1, 0) (1, 0) = true := by decide +kernel
theorem run3_12 : check (eleven 3 8) 3 8 (1, 0) (1, 1) = true := by decide +kernel
theorem run3_20 : check (eleven 3 8) 3 8 (1, 1) (0, 1) = true := by decide +kernel
theorem run3_21 : check (eleven 3 8) 3 8 (1, 1) (1, 0) = true := by decide +kernel
theorem run3_22 : check (eleven 3 8) 3 8 (1, 1) (1, 1) = true := by decide +kernel

theorem run3 : ∀ v ∈ T, ∀ w ∈ T, check (eleven 3 8) 3 8 v w = true := by
  simp only [T, List.mem_cons, List.not_mem_nil, or_false]
  rintro v (rfl | rfl | rfl) w (rfl | rfl | rfl)
  · exact run3_00
  · exact run3_01
  · exact run3_02
  · exact run3_10
  · exact run3_11
  · exact run3_12
  · exact run3_20
  · exact run3_21
  · exact run3_22

end PentagonCut.Tab
