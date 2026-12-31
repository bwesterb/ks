import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem pD_3_33 : piece syD openD startD firstD 3 33 14 = true := by decide +kernel
theorem pD_3_47 : piece syD openD startD firstD 3 47 16 = true := by decide +kernel
theorem pD_3_63 : piece syD openD startD firstD 3 63 20 = true := by decide +kernel
theorem pD_3_83 : piece syD openD startD firstD 3 83 29 = true := by decide +kernel
theorem hD_4 : head1 syD openD startD firstD 4 = true := by decide +kernel
theorem pD_4_0 : piece syD openD startD firstD 4 0 10 = true := by decide +kernel
theorem pD_4_10 : piece syD openD startD firstD 4 10 11 = true := by decide +kernel
theorem pD_4_21 : piece syD openD startD firstD 4 21 12 = true := by decide +kernel
theorem pD_4_33 : piece syD openD startD firstD 4 33 14 = true := by decide +kernel
theorem pD_4_47 : piece syD openD startD firstD 4 47 16 = true := by decide +kernel
theorem pD_4_63 : piece syD openD startD firstD 4 63 21 = true := by decide +kernel
theorem pD_4_84 : piece syD openD startD firstD 4 84 27 = true := by decide +kernel
theorem hD_5 : head1 syD openD startD firstD 5 = true := by decide +kernel
theorem pD_5_0 : piece syD openD startD firstD 5 0 10 = true := by decide +kernel
theorem pD_5_10 : piece syD openD startD firstD 5 10 11 = true := by decide +kernel
theorem pD_5_21 : piece syD openD startD firstD 5 21 12 = true := by decide +kernel
theorem pD_5_33 : piece syD openD startD firstD 5 33 14 = true := by decide +kernel
theorem pD_5_47 : piece syD openD startD firstD 5 47 16 = true := by decide +kernel
theorem pD_5_63 : piece syD openD startD firstD 5 63 21 = true := by decide +kernel
theorem pD_5_84 : piece syD openD startD firstD 5 84 26 = true := by decide +kernel
theorem hD_6 : head1 syD openD startD firstD 6 = true := by decide +kernel
theorem pD_6_0 : piece syD openD startD firstD 6 0 10 = true := by decide +kernel
theorem pD_6_10 : piece syD openD startD firstD 6 10 11 = true := by decide +kernel
theorem pD_6_21 : piece syD openD startD firstD 6 21 12 = true := by decide +kernel
theorem pD_6_33 : piece syD openD startD firstD 6 33 14 = true := by decide +kernel
theorem pD_6_47 : piece syD openD startD firstD 6 47 17 = true := by decide +kernel
theorem pD_6_64 : piece syD openD startD firstD 6 64 22 = true := by decide +kernel

end FiveMoreRays.Machine
