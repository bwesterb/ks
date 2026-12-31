import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem pB_5_30 : piece syB openB startB firstB 5 30 21 = true := by decide +kernel
theorem pB_5_51 : piece syB openB startB firstB 5 51 28 = true := by decide +kernel
theorem hB_6 : head1 syB openB startB firstB 6 = true := by decide +kernel
theorem pB_6_0 : piece syB openB startB firstB 6 0 14 = true := by decide +kernel
theorem pB_6_14 : piece syB openB startB firstB 6 14 16 = true := by decide +kernel
theorem pB_6_30 : piece syB openB startB firstB 6 30 21 = true := by decide +kernel
theorem pB_6_51 : piece syB openB startB firstB 6 51 27 = true := by decide +kernel
theorem hB_7 : head1 syB openB startB firstB 7 = true := by decide +kernel
theorem pB_7_0 : piece syB openB startB firstB 7 0 14 = true := by decide +kernel
theorem pB_7_14 : piece syB openB startB firstB 7 14 17 = true := by decide +kernel
theorem pB_7_31 : piece syB openB startB firstB 7 31 22 = true := by decide +kernel
theorem pB_7_53 : piece syB openB startB firstB 7 53 24 = true := by decide +kernel
theorem hB_8 : head1 syB openB startB firstB 8 = true := by decide +kernel
theorem pB_8_0 : piece syB openB startB firstB 8 0 14 = true := by decide +kernel
theorem pB_8_14 : piece syB openB startB firstB 8 14 17 = true := by decide +kernel
theorem pB_8_31 : piece syB openB startB firstB 8 31 22 = true := by decide +kernel
theorem pB_8_53 : piece syB openB startB firstB 8 53 23 = true := by decide +kernel
theorem hB_9 : head1 syB openB startB firstB 9 = true := by decide +kernel
theorem pB_9_0 : piece syB openB startB firstB 9 0 14 = true := by decide +kernel
theorem pB_9_14 : piece syB openB startB firstB 9 14 17 = true := by decide +kernel
theorem pB_9_31 : piece syB openB startB firstB 9 31 23 = true := by decide +kernel
theorem pB_9_54 : piece syB openB startB firstB 9 54 21 = true := by decide +kernel
theorem hB_10 : head1 syB openB startB firstB 10 = true := by decide +kernel
theorem pB_10_0 : piece syB openB startB firstB 10 0 15 = true := by decide +kernel
theorem pB_10_15 : piece syB openB startB firstB 10 15 18 = true := by decide +kernel
theorem pB_10_33 : piece syB openB startB firstB 10 33 24 = true := by decide +kernel
theorem pB_10_57 : piece syB openB startB firstB 10 57 17 = true := by decide +kernel
theorem hB_11 : head1 syB openB startB firstB 11 = true := by decide +kernel
theorem pB_11_0 : piece syB openB startB firstB 11 0 15 = true := by decide +kernel
theorem pB_11_15 : piece syB openB startB firstB 11 15 18 = true := by decide +kernel

end FiveMoreRays.Machine
