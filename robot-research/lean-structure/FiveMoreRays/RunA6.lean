import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem pA_31_36 : piece syA openA startA firstA 31 36 31 = true := by decide +kernel
theorem hA_32 : head1 syA openA startA firstA 32 = true := by decide +kernel
theorem pA_32_0 : piece syA openA startA firstA 32 0 16 = true := by decide +kernel
theorem pA_32_16 : piece syA openA startA firstA 32 16 20 = true := by decide +kernel
theorem pA_32_36 : piece syA openA startA firstA 32 36 30 = true := by decide +kernel
theorem hA_33 : head1 syA openA startA firstA 33 = true := by decide +kernel
theorem pA_33_0 : piece syA openA startA firstA 33 0 16 = true := by decide +kernel
theorem pA_33_16 : piece syA openA startA firstA 33 16 21 = true := by decide +kernel
theorem pA_33_37 : piece syA openA startA firstA 33 37 28 = true := by decide +kernel
theorem hA_34 : head1 syA openA startA firstA 34 = true := by decide +kernel
theorem pA_34_0 : piece syA openA startA firstA 34 0 16 = true := by decide +kernel
theorem pA_34_16 : piece syA openA startA firstA 34 16 21 = true := by decide +kernel
theorem pA_34_37 : piece syA openA startA firstA 34 37 27 = true := by decide +kernel
theorem hA_35 : head1 syA openA startA firstA 35 = true := by decide +kernel
theorem pA_35_0 : piece syA openA startA firstA 35 0 17 = true := by decide +kernel
theorem pA_35_17 : piece syA openA startA firstA 35 17 22 = true := by decide +kernel
theorem pA_35_39 : piece syA openA startA firstA 35 39 24 = true := by decide +kernel
theorem hA_36 : head1 syA openA startA firstA 36 = true := by decide +kernel
theorem pA_36_0 : piece syA openA startA firstA 36 0 17 = true := by decide +kernel
theorem pA_36_17 : piece syA openA startA firstA 36 17 22 = true := by decide +kernel
theorem pA_36_39 : piece syA openA startA firstA 36 39 23 = true := by decide +kernel
theorem hA_37 : head1 syA openA startA firstA 37 = true := by decide +kernel
theorem pA_37_0 : piece syA openA startA firstA 37 0 17 = true := by decide +kernel
theorem pA_37_17 : piece syA openA startA firstA 37 17 23 = true := by decide +kernel
theorem pA_37_40 : piece syA openA startA firstA 37 40 21 = true := by decide +kernel
theorem hA_38 : head1 syA openA startA firstA 38 = true := by decide +kernel
theorem pA_38_0 : piece syA openA startA firstA 38 0 17 = true := by decide +kernel
theorem pA_38_17 : piece syA openA startA firstA 38 17 23 = true := by decide +kernel
theorem pA_38_40 : piece syA openA startA firstA 38 40 20 = true := by decide +kernel
theorem hA_39 : head1 syA openA startA firstA 39 = true := by decide +kernel
theorem pA_39_0 : piece syA openA startA firstA 39 0 18 = true := by decide +kernel
theorem pA_39_18 : piece syA openA startA firstA 39 18 24 = true := by decide +kernel

end FiveMoreRays.Machine
