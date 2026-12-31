import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem pB_18_16 : piece syB openB startB firstB 18 16 20 = true := by decide +kernel
theorem pB_18_36 : piece syB openB startB firstB 18 36 30 = true := by decide +kernel
theorem hB_19 : head1 syB openB startB firstB 19 = true := by decide +kernel
theorem pB_19_0 : piece syB openB startB firstB 19 0 16 = true := by decide +kernel
theorem pB_19_16 : piece syB openB startB firstB 19 16 21 = true := by decide +kernel
theorem pB_19_37 : piece syB openB startB firstB 19 37 28 = true := by decide +kernel
theorem hB_20 : head1 syB openB startB firstB 20 = true := by decide +kernel
theorem pB_20_0 : piece syB openB startB firstB 20 0 16 = true := by decide +kernel
theorem pB_20_16 : piece syB openB startB firstB 20 16 21 = true := by decide +kernel
theorem pB_20_37 : piece syB openB startB firstB 20 37 27 = true := by decide +kernel
theorem hB_21 : head1 syB openB startB firstB 21 = true := by decide +kernel
theorem pB_21_0 : piece syB openB startB firstB 21 0 17 = true := by decide +kernel
theorem pB_21_17 : piece syB openB startB firstB 21 17 22 = true := by decide +kernel
theorem pB_21_39 : piece syB openB startB firstB 21 39 24 = true := by decide +kernel
theorem hB_22 : head1 syB openB startB firstB 22 = true := by decide +kernel
theorem pB_22_0 : piece syB openB startB firstB 22 0 17 = true := by decide +kernel
theorem pB_22_17 : piece syB openB startB firstB 22 17 22 = true := by decide +kernel
theorem pB_22_39 : piece syB openB startB firstB 22 39 23 = true := by decide +kernel
theorem hB_23 : head1 syB openB startB firstB 23 = true := by decide +kernel
theorem pB_23_0 : piece syB openB startB firstB 23 0 17 = true := by decide +kernel
theorem pB_23_17 : piece syB openB startB firstB 23 17 23 = true := by decide +kernel
theorem pB_23_40 : piece syB openB startB firstB 23 40 21 = true := by decide +kernel
theorem hB_24 : head1 syB openB startB firstB 24 = true := by decide +kernel
theorem pB_24_0 : piece syB openB startB firstB 24 0 17 = true := by decide +kernel
theorem pB_24_17 : piece syB openB startB firstB 24 17 23 = true := by decide +kernel
theorem pB_24_40 : piece syB openB startB firstB 24 40 20 = true := by decide +kernel
theorem hB_25 : head1 syB openB startB firstB 25 = true := by decide +kernel
theorem pB_25_0 : piece syB openB startB firstB 25 0 18 = true := by decide +kernel
theorem pB_25_18 : piece syB openB startB firstB 25 18 24 = true := by decide +kernel
theorem pB_25_42 : piece syB openB startB firstB 25 42 17 = true := by decide +kernel
theorem hB_26 : head1 syB openB startB firstB 26 = true := by decide +kernel
theorem pB_26_0 : piece syB openB startB firstB 26 0 18 = true := by decide +kernel

end FiveMoreRays.Machine
