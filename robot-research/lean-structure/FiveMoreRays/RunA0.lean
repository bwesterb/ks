import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem hA_0 : head1 syA openA startA firstA 0 = true := by decide +kernel
theorem pA_0_0 : piece syA openA startA firstA 0 0 12 = true := by decide +kernel
theorem pA_0_12 : piece syA openA startA firstA 0 12 13 = true := by decide +kernel
theorem pA_0_25 : piece syA openA startA firstA 0 25 15 = true := by decide +kernel
theorem pA_0_40 : piece syA openA startA firstA 0 40 18 = true := by decide +kernel
theorem pA_0_58 : piece syA openA startA firstA 0 58 25 = true := by decide +kernel
theorem pA_0_83 : piece syA openA startA firstA 0 83 15 = true := by decide +kernel
theorem hA_1 : head1 syA openA startA firstA 1 = true := by decide +kernel
theorem pA_1_0 : piece syA openA startA firstA 1 0 12 = true := by decide +kernel
theorem pA_1_12 : piece syA openA startA firstA 1 12 13 = true := by decide +kernel
theorem pA_1_25 : piece syA openA startA firstA 1 25 15 = true := by decide +kernel
theorem pA_1_40 : piece syA openA startA firstA 1 40 18 = true := by decide +kernel
theorem pA_1_58 : piece syA openA startA firstA 1 58 25 = true := by decide +kernel
theorem pA_1_83 : piece syA openA startA firstA 1 83 14 = true := by decide +kernel
theorem hA_2 : head1 syA openA startA firstA 2 = true := by decide +kernel
theorem pA_2_0 : piece syA openA startA firstA 2 0 12 = true := by decide +kernel
theorem pA_2_12 : piece syA openA startA firstA 2 12 13 = true := by decide +kernel
theorem pA_2_25 : piece syA openA startA firstA 2 25 15 = true := by decide +kernel
theorem pA_2_40 : piece syA openA startA firstA 2 40 18 = true := by decide +kernel
theorem pA_2_58 : piece syA openA startA firstA 2 58 26 = true := by decide +kernel
theorem pA_2_84 : piece syA openA startA firstA 2 84 12 = true := by decide +kernel
theorem hA_3 : head1 syA openA startA firstA 3 = true := by decide +kernel
theorem pA_3_0 : piece syA openA startA firstA 3 0 12 = true := by decide +kernel
theorem pA_3_12 : piece syA openA startA firstA 3 12 13 = true := by decide +kernel
theorem pA_3_25 : piece syA openA startA firstA 3 25 15 = true := by decide +kernel
theorem pA_3_40 : piece syA openA startA firstA 3 40 19 = true := by decide +kernel
theorem pA_3_59 : piece syA openA startA firstA 3 59 28 = true := by decide +kernel
theorem pA_3_87 : piece syA openA startA firstA 3 87 8 = true := by decide +kernel

end FiveMoreRays.Machine
