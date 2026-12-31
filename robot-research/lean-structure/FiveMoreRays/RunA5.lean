import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem hA_25 : head1 syA openA startA firstA 25 = true := by decide +kernel
theorem pA_25_0 : piece syA openA startA firstA 25 0 15 = true := by decide +kernel
theorem pA_25_15 : piece syA openA startA firstA 25 15 18 = true := by decide +kernel
theorem pA_25_33 : piece syA openA startA firstA 25 33 25 = true := by decide +kernel
theorem pA_25_58 : piece syA openA startA firstA 25 58 15 = true := by decide +kernel
theorem hA_26 : head1 syA openA startA firstA 26 = true := by decide +kernel
theorem pA_26_0 : piece syA openA startA firstA 26 0 15 = true := by decide +kernel
theorem pA_26_15 : piece syA openA startA firstA 26 15 18 = true := by decide +kernel
theorem pA_26_33 : piece syA openA startA firstA 26 33 25 = true := by decide +kernel
theorem pA_26_58 : piece syA openA startA firstA 26 58 14 = true := by decide +kernel
theorem hA_27 : head1 syA openA startA firstA 27 = true := by decide +kernel
theorem pA_27_0 : piece syA openA startA firstA 27 0 15 = true := by decide +kernel
theorem pA_27_15 : piece syA openA startA firstA 27 15 18 = true := by decide +kernel
theorem pA_27_33 : piece syA openA startA firstA 27 33 26 = true := by decide +kernel
theorem pA_27_59 : piece syA openA startA firstA 27 59 12 = true := by decide +kernel
theorem hA_28 : head1 syA openA startA firstA 28 = true := by decide +kernel
theorem pA_28_0 : piece syA openA startA firstA 28 0 15 = true := by decide +kernel
theorem pA_28_15 : piece syA openA startA firstA 28 15 19 = true := by decide +kernel
theorem pA_28_34 : piece syA openA startA firstA 28 34 28 = true := by decide +kernel
theorem pA_28_62 : piece syA openA startA firstA 28 62 8 = true := by decide +kernel
theorem hA_29 : head1 syA openA startA firstA 29 = true := by decide +kernel
theorem pA_29_0 : piece syA openA startA firstA 29 0 15 = true := by decide +kernel
theorem pA_29_15 : piece syA openA startA firstA 29 15 19 = true := by decide +kernel
theorem pA_29_34 : piece syA openA startA firstA 29 34 35 = true := by decide +kernel
theorem hA_30 : head1 syA openA startA firstA 30 = true := by decide +kernel
theorem pA_30_0 : piece syA openA startA firstA 30 0 16 = true := by decide +kernel
theorem pA_30_16 : piece syA openA startA firstA 30 16 20 = true := by decide +kernel
theorem pA_30_36 : piece syA openA startA firstA 30 36 32 = true := by decide +kernel
theorem hA_31 : head1 syA openA startA firstA 31 = true := by decide +kernel
theorem pA_31_0 : piece syA openA startA firstA 31 0 16 = true := by decide +kernel
theorem pA_31_16 : piece syA openA startA firstA 31 16 20 = true := by decide +kernel

end FiveMoreRays.Machine
