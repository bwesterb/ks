import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem hB_0 : head1 syB openB startB firstB 0 = true := by decide +kernel
theorem pB_0_0 : piece syB openB startB firstB 0 0 13 = true := by decide +kernel
theorem pB_0_13 : piece syB openB startB firstB 0 13 15 = true := by decide +kernel
theorem pB_0_28 : piece syB openB startB firstB 0 28 18 = true := by decide +kernel
theorem pB_0_46 : piece syB openB startB firstB 0 46 26 = true := by decide +kernel
theorem pB_0_72 : piece syB openB startB firstB 0 72 12 = true := by decide +kernel
theorem hB_1 : head1 syB openB startB firstB 1 = true := by decide +kernel
theorem pB_1_0 : piece syB openB startB firstB 1 0 13 = true := by decide +kernel
theorem pB_1_13 : piece syB openB startB firstB 1 13 15 = true := by decide +kernel
theorem pB_1_28 : piece syB openB startB firstB 1 28 19 = true := by decide +kernel
theorem pB_1_47 : piece syB openB startB firstB 1 47 28 = true := by decide +kernel
theorem pB_1_75 : piece syB openB startB firstB 1 75 8 = true := by decide +kernel
theorem hB_2 : head1 syB openB startB firstB 2 = true := by decide +kernel
theorem pB_2_0 : piece syB openB startB firstB 2 0 13 = true := by decide +kernel
theorem pB_2_13 : piece syB openB startB firstB 2 13 15 = true := by decide +kernel
theorem pB_2_28 : piece syB openB startB firstB 2 28 19 = true := by decide +kernel
theorem pB_2_47 : piece syB openB startB firstB 2 47 35 = true := by decide +kernel
theorem hB_3 : head1 syB openB startB firstB 3 = true := by decide +kernel
theorem pB_3_0 : piece syB openB startB firstB 3 0 13 = true := by decide +kernel
theorem pB_3_13 : piece syB openB startB firstB 3 13 16 = true := by decide +kernel
theorem pB_3_29 : piece syB openB startB firstB 3 29 20 = true := by decide +kernel
theorem pB_3_49 : piece syB openB startB firstB 3 49 32 = true := by decide +kernel
theorem hB_4 : head1 syB openB startB firstB 4 = true := by decide +kernel
theorem pB_4_0 : piece syB openB startB firstB 4 0 14 = true := by decide +kernel
theorem pB_4_14 : piece syB openB startB firstB 4 14 16 = true := by decide +kernel
theorem pB_4_30 : piece syB openB startB firstB 4 30 20 = true := by decide +kernel
theorem pB_4_50 : piece syB openB startB firstB 4 50 30 = true := by decide +kernel
theorem hB_5 : head1 syB openB startB firstB 5 = true := by decide +kernel
theorem pB_5_0 : piece syB openB startB firstB 5 0 14 = true := by decide +kernel
theorem pB_5_14 : piece syB openB startB firstB 5 14 16 = true := by decide +kernel

end FiveMoreRays.Machine
