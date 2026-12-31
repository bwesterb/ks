import BlockedCandidates.Check

/-! # The degree checks, by the kernel, pl30 -/

namespace BlockedCandidates

open ElevenThrough28 (deg dec gr lv6 lv7)

theorem pl30_0 : ((List.range 6).all fun i => pl30 (0 + i)) = true := by decide +kernel
theorem pl30_1 : ((List.range 6).all fun i => pl30 (6 + i)) = true := by decide +kernel
theorem pl30_2 : ((List.range 6).all fun i => pl30 (12 + i)) = true := by decide +kernel
theorem pl30_3 : ((List.range 6).all fun i => pl30 (18 + i)) = true := by decide +kernel
theorem pl30_4 : ((List.range 3).all fun i => pl30 (24 + i)) = true := by decide +kernel

theorem pl30_all : ∀ i < 27, pl30 i = true := by
  intro i hi
  obtain ⟨k, j, hk, hj, rfl⟩ : ∃ k j, k < 5 ∧ j < 6 ∧ i = 6 * k + j := ⟨i / 6, i % 6, by omega, by omega, by omega⟩
  interval_cases k
  · exact List.all_eq_true.1 pl30_0 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 pl30_1 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 pl30_2 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 pl30_3 j (List.mem_range.2 hj)
  · exact List.all_eq_true.1 pl30_4 j (List.mem_range.2 (by omega))

end BlockedCandidates
