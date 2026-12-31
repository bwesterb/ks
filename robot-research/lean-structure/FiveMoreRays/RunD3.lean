import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem pD_10_23 : piece syD openD startD firstD 10 23 13 = true := by decide +kernel
theorem pD_10_36 : piece syD openD startD firstD 10 36 15 = true := by decide +kernel
theorem pD_10_51 : piece syD openD startD firstD 10 51 19 = true := by decide +kernel
theorem pD_10_70 : piece syD openD startD firstD 10 70 35 = true := by decide +kernel
theorem hD_11 : head1 syD openD startD firstD 11 = true := by decide +kernel
theorem pD_11_0 : piece syD openD startD firstD 11 0 11 = true := by decide +kernel
theorem pD_11_11 : piece syD openD startD firstD 11 11 12 = true := by decide +kernel
theorem pD_11_23 : piece syD openD startD firstD 11 23 13 = true := by decide +kernel
theorem pD_11_36 : piece syD openD startD firstD 11 36 15 = true := by decide +kernel
theorem pD_11_51 : piece syD openD startD firstD 11 51 19 = true := by decide +kernel
theorem pD_11_70 : piece syD openD startD firstD 11 70 34 = true := by decide +kernel
theorem hD_12 : head1 syD openD startD firstD 12 = true := by decide +kernel
theorem pD_12_0 : piece syD openD startD firstD 12 0 11 = true := by decide +kernel
theorem pD_12_11 : piece syD openD startD firstD 12 11 12 = true := by decide +kernel
theorem pD_12_23 : piece syD openD startD firstD 12 23 13 = true := by decide +kernel
theorem pD_12_36 : piece syD openD startD firstD 12 36 16 = true := by decide +kernel
theorem pD_12_52 : piece syD openD startD firstD 12 52 20 = true := by decide +kernel
theorem pD_12_72 : piece syD openD startD firstD 12 72 31 = true := by decide +kernel
theorem hD_13 : head1 syD openD startD firstD 13 = true := by decide +kernel
theorem pD_13_0 : piece syD openD startD firstD 13 0 11 = true := by decide +kernel
theorem pD_13_11 : piece syD openD startD firstD 13 11 12 = true := by decide +kernel
theorem pD_13_23 : piece syD openD startD firstD 13 23 14 = true := by decide +kernel
theorem pD_13_37 : piece syD openD startD firstD 13 37 16 = true := by decide +kernel
theorem pD_13_53 : piece syD openD startD firstD 13 53 20 = true := by decide +kernel
theorem pD_13_73 : piece syD openD startD firstD 13 73 29 = true := by decide +kernel
theorem hD_14 : head1 syD openD startD firstD 14 = true := by decide +kernel
theorem pD_14_0 : piece syD openD startD firstD 14 0 11 = true := by decide +kernel
theorem pD_14_11 : piece syD openD startD firstD 14 11 12 = true := by decide +kernel

end FiveMoreRays.Machine
