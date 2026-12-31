import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem hA_4 : head1 syA openA startA firstA 4 = true := by decide +kernel
theorem pA_4_0 : piece syA openA startA firstA 4 0 12 = true := by decide +kernel
theorem pA_4_12 : piece syA openA startA firstA 4 12 13 = true := by decide +kernel
theorem pA_4_25 : piece syA openA startA firstA 4 25 15 = true := by decide +kernel
theorem pA_4_40 : piece syA openA startA firstA 4 40 19 = true := by decide +kernel
theorem pA_4_59 : piece syA openA startA firstA 4 59 35 = true := by decide +kernel
theorem hA_5 : head1 syA openA startA firstA 5 = true := by decide +kernel
theorem pA_5_0 : piece syA openA startA firstA 5 0 12 = true := by decide +kernel
theorem pA_5_12 : piece syA openA startA firstA 5 12 13 = true := by decide +kernel
theorem pA_5_25 : piece syA openA startA firstA 5 25 16 = true := by decide +kernel
theorem pA_5_41 : piece syA openA startA firstA 5 41 20 = true := by decide +kernel
theorem pA_5_61 : piece syA openA startA firstA 5 61 32 = true := by decide +kernel
theorem hA_6 : head1 syA openA startA firstA 6 = true := by decide +kernel
theorem pA_6_0 : piece syA openA startA firstA 6 0 12 = true := by decide +kernel
theorem pA_6_12 : piece syA openA startA firstA 6 12 14 = true := by decide +kernel
theorem pA_6_26 : piece syA openA startA firstA 6 26 16 = true := by decide +kernel
theorem pA_6_42 : piece syA openA startA firstA 6 42 20 = true := by decide +kernel
theorem pA_6_62 : piece syA openA startA firstA 6 62 30 = true := by decide +kernel
theorem hA_7 : head1 syA openA startA firstA 7 = true := by decide +kernel
theorem pA_7_0 : piece syA openA startA firstA 7 0 12 = true := by decide +kernel
theorem pA_7_12 : piece syA openA startA firstA 7 12 14 = true := by decide +kernel
theorem pA_7_26 : piece syA openA startA firstA 7 26 16 = true := by decide +kernel
theorem pA_7_42 : piece syA openA startA firstA 7 42 21 = true := by decide +kernel
theorem pA_7_63 : piece syA openA startA firstA 7 63 28 = true := by decide +kernel
theorem hA_8 : head1 syA openA startA firstA 8 = true := by decide +kernel
theorem pA_8_0 : piece syA openA startA firstA 8 0 12 = true := by decide +kernel
theorem pA_8_12 : piece syA openA startA firstA 8 12 14 = true := by decide +kernel
theorem pA_8_26 : piece syA openA startA firstA 8 26 16 = true := by decide +kernel
theorem pA_8_42 : piece syA openA startA firstA 8 42 21 = true := by decide +kernel

end FiveMoreRays.Machine
