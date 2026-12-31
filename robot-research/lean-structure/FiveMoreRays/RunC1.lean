import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem pC_5_14 : piece syC openC startC firstC 5 14 16 = true := by decide +kernel
theorem pC_5_30 : piece syC openC startC firstC 5 30 20 = true := by decide +kernel
theorem pC_5_50 : piece syC openC startC firstC 5 50 30 = true := by decide +kernel
theorem hC_6 : head1 syC openC startC firstC 6 = true := by decide +kernel
theorem pC_6_0 : piece syC openC startC firstC 6 0 14 = true := by decide +kernel
theorem pC_6_14 : piece syC openC startC firstC 6 14 16 = true := by decide +kernel
theorem pC_6_30 : piece syC openC startC firstC 6 30 21 = true := by decide +kernel
theorem pC_6_51 : piece syC openC startC firstC 6 51 28 = true := by decide +kernel
theorem hC_7 : head1 syC openC startC firstC 7 = true := by decide +kernel
theorem pC_7_0 : piece syC openC startC firstC 7 0 14 = true := by decide +kernel
theorem pC_7_14 : piece syC openC startC firstC 7 14 16 = true := by decide +kernel
theorem pC_7_30 : piece syC openC startC firstC 7 30 21 = true := by decide +kernel
theorem pC_7_51 : piece syC openC startC firstC 7 51 27 = true := by decide +kernel
theorem hC_8 : head1 syC openC startC firstC 8 = true := by decide +kernel
theorem pC_8_0 : piece syC openC startC firstC 8 0 14 = true := by decide +kernel
theorem pC_8_14 : piece syC openC startC firstC 8 14 17 = true := by decide +kernel
theorem pC_8_31 : piece syC openC startC firstC 8 31 22 = true := by decide +kernel
theorem pC_8_53 : piece syC openC startC firstC 8 53 24 = true := by decide +kernel
theorem hC_9 : head1 syC openC startC firstC 9 = true := by decide +kernel
theorem pC_9_0 : piece syC openC startC firstC 9 0 14 = true := by decide +kernel
theorem pC_9_14 : piece syC openC startC firstC 9 14 17 = true := by decide +kernel
theorem pC_9_31 : piece syC openC startC firstC 9 31 22 = true := by decide +kernel
theorem pC_9_53 : piece syC openC startC firstC 9 53 23 = true := by decide +kernel
theorem hC_10 : head1 syC openC startC firstC 10 = true := by decide +kernel
theorem pC_10_0 : piece syC openC startC firstC 10 0 14 = true := by decide +kernel
theorem pC_10_14 : piece syC openC startC firstC 10 14 17 = true := by decide +kernel
theorem pC_10_31 : piece syC openC startC firstC 10 31 23 = true := by decide +kernel
theorem pC_10_54 : piece syC openC startC firstC 10 54 21 = true := by decide +kernel
theorem hC_11 : head1 syC openC startC firstC 11 = true := by decide +kernel
theorem pC_11_0 : piece syC openC startC firstC 11 0 15 = true := by decide +kernel

end FiveMoreRays.Machine
