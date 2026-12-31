import TwoHoles.Check

/-! # The integer check of 052d, section 4, run by the kernel -/

namespace TwoHoles.Check
set_option maxRecDepth 100000
theorem run1_000 : chkR 1 0 0 0 = true := by decide +kernel
theorem run1_001 : chkR 1 0 0 1 = true := by decide +kernel
theorem run1_010 : chkR 1 0 1 0 = true := by decide +kernel
theorem run1_011 : chkR 1 0 1 1 = true := by decide +kernel
theorem run1_100 : chkR 1 1 0 0 = true := by decide +kernel
theorem run1_101 : chkR 1 1 0 1 = true := by decide +kernel
theorem run1_110 : chkR 1 1 1 0 = true := by decide +kernel
theorem run1_111 : chkR 1 1 1 1 = true := by decide +kernel
theorem run2_000 : chkR 2 0 0 0 = true := by decide +kernel
theorem run2_001 : chkR 2 0 0 1 = true := by decide +kernel
theorem run2_010 : chkR 2 0 1 0 = true := by decide +kernel
theorem run2_011 : chkR 2 0 1 1 = true := by decide +kernel
theorem run2_100 : chkR 2 1 0 0 = true := by decide +kernel
theorem run2_101 : chkR 2 1 0 1 = true := by decide +kernel
theorem run2_110 : chkR 2 1 1 0 = true := by decide +kernel
theorem run2_111 : chkR 2 1 1 1 = true := by decide +kernel
theorem run3_000 : chkR 3 0 0 0 = true := by decide +kernel
theorem run3_001 : chkR 3 0 0 1 = true := by decide +kernel
theorem run3_010 : chkR 3 0 1 0 = true := by decide +kernel
theorem run3_011 : chkR 3 0 1 1 = true := by decide +kernel
theorem run3_100 : chkR 3 1 0 0 = true := by decide +kernel
theorem run3_101 : chkR 3 1 0 1 = true := by decide +kernel
theorem run3_110 : chkR 3 1 1 0 = true := by decide +kernel
theorem run3_111 : chkR 3 1 1 1 = true := by decide +kernel
theorem run4_000 : chkR 4 0 0 0 = true := by decide +kernel
theorem run4_001 : chkR 4 0 0 1 = true := by decide +kernel
theorem run4_010 : chkR 4 0 1 0 = true := by decide +kernel
theorem run4_011 : chkR 4 0 1 1 = true := by decide +kernel
theorem run4_100 : chkR 4 1 0 0 = true := by decide +kernel
theorem run4_101 : chkR 4 1 0 1 = true := by decide +kernel
theorem run4_110 : chkR 4 1 1 0 = true := by decide +kernel
theorem run4_111 : chkR 4 1 1 1 = true := by decide +kernel
theorem run5_000 : chkR 5 0 0 0 = true := by decide +kernel
theorem run5_001 : chkR 5 0 0 1 = true := by decide +kernel
theorem run5_010 : chkR 5 0 1 0 = true := by decide +kernel
theorem run5_011 : chkR 5 0 1 1 = true := by decide +kernel
theorem run5_100 : chkR 5 1 0 0 = true := by decide +kernel
theorem run5_101 : chkR 5 1 0 1 = true := by decide +kernel
theorem run5_110 : chkR 5 1 1 0 = true := by decide +kernel
theorem run5_111 : chkR 5 1 1 1 = true := by decide +kernel
theorem run6_000 : chkR 6 0 0 0 = true := by decide +kernel
theorem run6_001 : chkR 6 0 0 1 = true := by decide +kernel
theorem run6_010 : chkR 6 0 1 0 = true := by decide +kernel
theorem run6_011 : chkR 6 0 1 1 = true := by decide +kernel
theorem run6_100 : chkR 6 1 0 0 = true := by decide +kernel
theorem run6_101 : chkR 6 1 0 1 = true := by decide +kernel
theorem run6_110 : chkR 6 1 1 0 = true := by decide +kernel
theorem run6_111 : chkR 6 1 1 1 = true := by decide +kernel

lemma chkR_all (r0 e0 e1 e2 : ℕ) (h1 : 1 ≤ r0) (h2 : r0 ≤ 6) (h3 : e0 ≤ 1) (h4 : e1 ≤ 1) (h5 : e2 ≤ 1) : chkR r0 e0 e1 e2 = true := by
  have a : r0 = 1 ∨ r0 = 2 ∨ r0 = 3 ∨ r0 = 4 ∨ r0 = 5 ∨ r0 = 6 := by omega
  have b : e0 = 0 ∨ e0 = 1 := by omega
  have c : e1 = 0 ∨ e1 = 1 := by omega
  have d : e2 = 0 ∨ e2 = 1 := by omega
  rcases a with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases b with rfl | rfl <;> rcases c with rfl | rfl <;> rcases d with rfl | rfl
  exacts [run1_000, run1_001, run1_010, run1_011, run1_100, run1_101, run1_110, run1_111, run2_000, run2_001, run2_010, run2_011, run2_100, run2_101, run2_110, run2_111, run3_000, run3_001, run3_010, run3_011, run3_100, run3_101, run3_110, run3_111, run4_000, run4_001, run4_010, run4_011, run4_100, run4_101, run4_110, run4_111, run5_000, run5_001, run5_010, run5_011, run5_100, run5_101, run5_110, run5_111, run6_000, run6_001, run6_010, run6_011, run6_100, run6_101, run6_110, run6_111]

end TwoHoles.Check
