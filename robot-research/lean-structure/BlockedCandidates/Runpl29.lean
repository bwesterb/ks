import BlockedCandidates.Check

/-! # The degree checks, by the kernel, pl29 -/

namespace BlockedCandidates

open ElevenThrough28 (deg dec gr lv6 lv7)

theorem pl29_0 : ((List.range 6).all fun i => pl29 (0 + i)) = true := by decide +kernel
theorem pl29_1 : ((List.range 6).all fun i => pl29 (6 + i)) = true := by decide +kernel
theorem pl29_2 : ((List.range 6).all fun i => pl29 (12 + i)) = true := by decide +kernel
theorem pl29_3 : ((List.range 6).all fun i => pl29 (18 + i)) = true := by decide +kernel
theorem pl29_4 : ((List.range 6).all fun i => pl29 (24 + i)) = true := by decide +kernel
theorem pl29_5 : ((List.range 6).all fun i => pl29 (30 + i)) = true := by decide +kernel
theorem pl29_6 : ((List.range 6).all fun i => pl29 (36 + i)) = true := by decide +kernel
theorem pl29_7 : ((List.range 6).all fun i => pl29 (42 + i)) = true := by decide +kernel
theorem pl29_8 : ((List.range 2).all fun i => pl29 (48 + i)) = true := by decide +kernel

theorem pl29_all : ∀ i < 50, pl29 i = true := by
  intro i hi
  obtain ⟨k, j, hk, hj, rfl⟩ : ∃ k j, k < 9 ∧ j < 6 ∧ i = 6 * k + j := ⟨i / 6, i % 6, by omega, by omega, by omega⟩
  interval_cases k
  · exact List.all_eq_true.1 pl29_0 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 pl29_1 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 pl29_2 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 pl29_3 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 pl29_4 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 pl29_5 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 pl29_6 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 pl29_7 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 pl29_8 j (List.mem_range.2 (by omega))

end BlockedCandidates
