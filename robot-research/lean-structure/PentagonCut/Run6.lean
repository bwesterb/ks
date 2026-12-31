import PentagonCut.Table

/-! The runs of the checker with 6 and 6 bases (kernel). -/

namespace PentagonCut.Tab

theorem run6_00 : check notBoth 6 6 (0, 1) (0, 1) = true := by decide +kernel
theorem run6_01 : check notBoth 6 6 (0, 1) (1, 0) = true := by decide +kernel
theorem run6_02 : check notBoth 6 6 (0, 1) (1, 1) = true := by decide +kernel
theorem run6_10 : check notBoth 6 6 (1, 0) (0, 1) = true := by decide +kernel
theorem run6_11 : check notBoth 6 6 (1, 0) (1, 0) = true := by decide +kernel
theorem run6_12 : check notBoth 6 6 (1, 0) (1, 1) = true := by decide +kernel
theorem run6_20 : check notBoth 6 6 (1, 1) (0, 1) = true := by decide +kernel
theorem run6_21 : check notBoth 6 6 (1, 1) (1, 0) = true := by decide +kernel
theorem run6_22 : check notBoth 6 6 (1, 1) (1, 1) = true := by decide +kernel

theorem run6 : ∀ v ∈ T, ∀ w ∈ T, check notBoth 6 6 v w = true := by
  simp only [T, List.mem_cons, List.not_mem_nil, or_false]
  rintro v (rfl | rfl | rfl) w (rfl | rfl | rfl)
  · exact run6_00
  · exact run6_01
  · exact run6_02
  · exact run6_10
  · exact run6_11
  · exact run6_12
  · exact run6_20
  · exact run6_21
  · exact run6_22

end PentagonCut.Tab
