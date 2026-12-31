import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem hD_0 : head1 syD openD startD firstD 0 = true := by decide +kernel
theorem pD_0_0 : piece syD openD startD firstD 0 0 10 = true := by decide +kernel
theorem pD_0_10 : piece syD openD startD firstD 0 10 11 = true := by decide +kernel
theorem pD_0_21 : piece syD openD startD firstD 0 21 12 = true := by decide +kernel
theorem pD_0_33 : piece syD openD startD firstD 0 33 13 = true := by decide +kernel
theorem pD_0_46 : piece syD openD startD firstD 0 46 15 = true := by decide +kernel
theorem pD_0_61 : piece syD openD startD firstD 0 61 19 = true := by decide +kernel
theorem pD_0_80 : piece syD openD startD firstD 0 80 35 = true := by decide +kernel
theorem hD_1 : head1 syD openD startD firstD 1 = true := by decide +kernel
theorem pD_1_0 : piece syD openD startD firstD 1 0 10 = true := by decide +kernel
theorem pD_1_10 : piece syD openD startD firstD 1 10 11 = true := by decide +kernel
theorem pD_1_21 : piece syD openD startD firstD 1 21 12 = true := by decide +kernel
theorem pD_1_33 : piece syD openD startD firstD 1 33 13 = true := by decide +kernel
theorem pD_1_46 : piece syD openD startD firstD 1 46 15 = true := by decide +kernel
theorem pD_1_61 : piece syD openD startD firstD 1 61 19 = true := by decide +kernel
theorem pD_1_80 : piece syD openD startD firstD 1 80 34 = true := by decide +kernel
theorem hD_2 : head1 syD openD startD firstD 2 = true := by decide +kernel
theorem pD_2_0 : piece syD openD startD firstD 2 0 10 = true := by decide +kernel
theorem pD_2_10 : piece syD openD startD firstD 2 10 11 = true := by decide +kernel
theorem pD_2_21 : piece syD openD startD firstD 2 21 12 = true := by decide +kernel
theorem pD_2_33 : piece syD openD startD firstD 2 33 13 = true := by decide +kernel
theorem pD_2_46 : piece syD openD startD firstD 2 46 16 = true := by decide +kernel
theorem pD_2_62 : piece syD openD startD firstD 2 62 20 = true := by decide +kernel
theorem pD_2_82 : piece syD openD startD firstD 2 82 31 = true := by decide +kernel
theorem hD_3 : head1 syD openD startD firstD 3 = true := by decide +kernel
theorem pD_3_0 : piece syD openD startD firstD 3 0 10 = true := by decide +kernel
theorem pD_3_10 : piece syD openD startD firstD 3 10 11 = true := by decide +kernel
theorem pD_3_21 : piece syD openD startD firstD 3 21 12 = true := by decide +kernel

end FiveMoreRays.Machine
