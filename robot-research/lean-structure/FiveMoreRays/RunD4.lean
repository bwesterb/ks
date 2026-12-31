import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem pD_14_23 : piece syD openD startD firstD 14 23 14 = true := by decide +kernel
theorem pD_14_37 : piece syD openD startD firstD 14 37 16 = true := by decide +kernel
theorem pD_14_53 : piece syD openD startD firstD 14 53 21 = true := by decide +kernel
theorem pD_14_74 : piece syD openD startD firstD 14 74 27 = true := by decide +kernel
theorem hD_15 : head1 syD openD startD firstD 15 = true := by decide +kernel
theorem pD_15_0 : piece syD openD startD firstD 15 0 11 = true := by decide +kernel
theorem pD_15_11 : piece syD openD startD firstD 15 11 12 = true := by decide +kernel
theorem pD_15_23 : piece syD openD startD firstD 15 23 14 = true := by decide +kernel
theorem pD_15_37 : piece syD openD startD firstD 15 37 16 = true := by decide +kernel
theorem pD_15_53 : piece syD openD startD firstD 15 53 21 = true := by decide +kernel
theorem pD_15_74 : piece syD openD startD firstD 15 74 26 = true := by decide +kernel
theorem hD_16 : head1 syD openD startD firstD 16 = true := by decide +kernel
theorem pD_16_0 : piece syD openD startD firstD 16 0 11 = true := by decide +kernel
theorem pD_16_11 : piece syD openD startD firstD 16 11 12 = true := by decide +kernel
theorem pD_16_23 : piece syD openD startD firstD 16 23 14 = true := by decide +kernel
theorem pD_16_37 : piece syD openD startD firstD 16 37 17 = true := by decide +kernel
theorem pD_16_54 : piece syD openD startD firstD 16 54 22 = true := by decide +kernel
theorem pD_16_76 : piece syD openD startD firstD 16 76 23 = true := by decide +kernel
theorem hD_17 : head1 syD openD startD firstD 17 = true := by decide +kernel
theorem pD_17_0 : piece syD openD startD firstD 17 0 11 = true := by decide +kernel
theorem pD_17_11 : piece syD openD startD firstD 17 11 13 = true := by decide +kernel
theorem pD_17_24 : piece syD openD startD firstD 17 24 14 = true := by decide +kernel
theorem pD_17_38 : piece syD openD startD firstD 17 38 17 = true := by decide +kernel
theorem pD_17_55 : piece syD openD startD firstD 17 55 23 = true := by decide +kernel
theorem pD_17_78 : piece syD openD startD firstD 17 78 20 = true := by decide +kernel
theorem hD_18 : head1 syD openD startD firstD 18 = true := by decide +kernel
theorem pD_18_0 : piece syD openD startD firstD 18 0 12 = true := by decide +kernel
theorem pD_18_12 : piece syD openD startD firstD 18 12 13 = true := by decide +kernel

end FiveMoreRays.Machine
