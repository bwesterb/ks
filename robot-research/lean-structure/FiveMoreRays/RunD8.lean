import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem pD_32_13 : piece syD openD startD firstD 32 13 15 = true := by decide +kernel
theorem pD_32_28 : piece syD openD startD firstD 32 28 18 = true := by decide +kernel
theorem pD_32_46 : piece syD openD startD firstD 32 46 26 = true := by decide +kernel
theorem pD_32_72 : piece syD openD startD firstD 32 72 11 = true := by decide +kernel
theorem hD_33 : head1 syD openD startD firstD 33 = true := by decide +kernel
theorem pD_33_0 : piece syD openD startD firstD 33 0 13 = true := by decide +kernel
theorem pD_33_13 : piece syD openD startD firstD 33 13 15 = true := by decide +kernel
theorem pD_33_28 : piece syD openD startD firstD 33 28 19 = true := by decide +kernel
theorem pD_33_47 : piece syD openD startD firstD 33 47 35 = true := by decide +kernel
theorem hD_34 : head1 syD openD startD firstD 34 = true := by decide +kernel
theorem pD_34_0 : piece syD openD startD firstD 34 0 13 = true := by decide +kernel
theorem pD_34_13 : piece syD openD startD firstD 34 13 15 = true := by decide +kernel
theorem pD_34_28 : piece syD openD startD firstD 34 28 19 = true := by decide +kernel
theorem pD_34_47 : piece syD openD startD firstD 34 47 34 = true := by decide +kernel
theorem hD_35 : head1 syD openD startD firstD 35 = true := by decide +kernel
theorem pD_35_0 : piece syD openD startD firstD 35 0 13 = true := by decide +kernel
theorem pD_35_13 : piece syD openD startD firstD 35 13 16 = true := by decide +kernel
theorem pD_35_29 : piece syD openD startD firstD 35 29 20 = true := by decide +kernel
theorem pD_35_49 : piece syD openD startD firstD 35 49 31 = true := by decide +kernel
theorem hD_36 : head1 syD openD startD firstD 36 = true := by decide +kernel
theorem pD_36_0 : piece syD openD startD firstD 36 0 14 = true := by decide +kernel
theorem pD_36_14 : piece syD openD startD firstD 36 14 16 = true := by decide +kernel
theorem pD_36_30 : piece syD openD startD firstD 36 30 20 = true := by decide +kernel
theorem pD_36_50 : piece syD openD startD firstD 36 50 29 = true := by decide +kernel
theorem hD_37 : head1 syD openD startD firstD 37 = true := by decide +kernel
theorem pD_37_0 : piece syD openD startD firstD 37 0 14 = true := by decide +kernel
theorem pD_37_14 : piece syD openD startD firstD 37 14 16 = true := by decide +kernel
theorem pD_37_30 : piece syD openD startD firstD 37 30 21 = true := by decide +kernel
theorem pD_37_51 : piece syD openD startD firstD 37 51 27 = true := by decide +kernel

end FiveMoreRays.Machine
