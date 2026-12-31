import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem pA_8_63 : piece syA openA startA firstA 8 63 27 = true := by decide +kernel
theorem hA_9 : head1 syA openA startA firstA 9 = true := by decide +kernel
theorem pA_9_0 : piece syA openA startA firstA 9 0 12 = true := by decide +kernel
theorem pA_9_12 : piece syA openA startA firstA 9 12 14 = true := by decide +kernel
theorem pA_9_26 : piece syA openA startA firstA 9 26 17 = true := by decide +kernel
theorem pA_9_43 : piece syA openA startA firstA 9 43 22 = true := by decide +kernel
theorem pA_9_65 : piece syA openA startA firstA 9 65 24 = true := by decide +kernel
theorem hA_10 : head1 syA openA startA firstA 10 = true := by decide +kernel
theorem pA_10_0 : piece syA openA startA firstA 10 0 13 = true := by decide +kernel
theorem pA_10_13 : piece syA openA startA firstA 10 13 14 = true := by decide +kernel
theorem pA_10_27 : piece syA openA startA firstA 10 27 17 = true := by decide +kernel
theorem pA_10_44 : piece syA openA startA firstA 10 44 23 = true := by decide +kernel
theorem pA_10_67 : piece syA openA startA firstA 10 67 21 = true := by decide +kernel
theorem hA_11 : head1 syA openA startA firstA 11 = true := by decide +kernel
theorem pA_11_0 : piece syA openA startA firstA 11 0 13 = true := by decide +kernel
theorem pA_11_13 : piece syA openA startA firstA 11 13 15 = true := by decide +kernel
theorem pA_11_28 : piece syA openA startA firstA 11 28 18 = true := by decide +kernel
theorem pA_11_46 : piece syA openA startA firstA 11 46 24 = true := by decide +kernel
theorem pA_11_70 : piece syA openA startA firstA 11 70 17 = true := by decide +kernel
theorem hA_12 : head1 syA openA startA firstA 12 = true := by decide +kernel
theorem pA_12_0 : piece syA openA startA firstA 12 0 13 = true := by decide +kernel
theorem pA_12_13 : piece syA openA startA firstA 12 13 15 = true := by decide +kernel
theorem pA_12_28 : piece syA openA startA firstA 12 28 18 = true := by decide +kernel
theorem pA_12_46 : piece syA openA startA firstA 12 46 25 = true := by decide +kernel
theorem pA_12_71 : piece syA openA startA firstA 12 71 15 = true := by decide +kernel
theorem hA_13 : head1 syA openA startA firstA 13 = true := by decide +kernel
theorem pA_13_0 : piece syA openA startA firstA 13 0 13 = true := by decide +kernel
theorem pA_13_13 : piece syA openA startA firstA 13 13 15 = true := by decide +kernel
theorem pA_13_28 : piece syA openA startA firstA 13 28 18 = true := by decide +kernel

end FiveMoreRays.Machine
