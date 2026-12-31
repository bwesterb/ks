import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem hC_0 : head1 syC openC startC firstC 0 = true := by decide +kernel
theorem pC_0_0 : piece syC openC startC firstC 0 0 13 = true := by decide +kernel
theorem pC_0_13 : piece syC openC startC firstC 0 13 15 = true := by decide +kernel
theorem pC_0_28 : piece syC openC startC firstC 0 28 18 = true := by decide +kernel
theorem pC_0_46 : piece syC openC startC firstC 0 46 25 = true := by decide +kernel
theorem pC_0_71 : piece syC openC startC firstC 0 71 14 = true := by decide +kernel
theorem hC_1 : head1 syC openC startC firstC 1 = true := by decide +kernel
theorem pC_1_0 : piece syC openC startC firstC 1 0 13 = true := by decide +kernel
theorem pC_1_13 : piece syC openC startC firstC 1 13 15 = true := by decide +kernel
theorem pC_1_28 : piece syC openC startC firstC 1 28 18 = true := by decide +kernel
theorem pC_1_46 : piece syC openC startC firstC 1 46 26 = true := by decide +kernel
theorem pC_1_72 : piece syC openC startC firstC 1 72 12 = true := by decide +kernel
theorem hC_2 : head1 syC openC startC firstC 2 = true := by decide +kernel
theorem pC_2_0 : piece syC openC startC firstC 2 0 13 = true := by decide +kernel
theorem pC_2_13 : piece syC openC startC firstC 2 13 15 = true := by decide +kernel
theorem pC_2_28 : piece syC openC startC firstC 2 28 19 = true := by decide +kernel
theorem pC_2_47 : piece syC openC startC firstC 2 47 28 = true := by decide +kernel
theorem pC_2_75 : piece syC openC startC firstC 2 75 8 = true := by decide +kernel
theorem hC_3 : head1 syC openC startC firstC 3 = true := by decide +kernel
theorem pC_3_0 : piece syC openC startC firstC 3 0 13 = true := by decide +kernel
theorem pC_3_13 : piece syC openC startC firstC 3 13 15 = true := by decide +kernel
theorem pC_3_28 : piece syC openC startC firstC 3 28 19 = true := by decide +kernel
theorem pC_3_47 : piece syC openC startC firstC 3 47 35 = true := by decide +kernel
theorem hC_4 : head1 syC openC startC firstC 4 = true := by decide +kernel
theorem pC_4_0 : piece syC openC startC firstC 4 0 13 = true := by decide +kernel
theorem pC_4_13 : piece syC openC startC firstC 4 13 16 = true := by decide +kernel
theorem pC_4_29 : piece syC openC startC firstC 4 29 20 = true := by decide +kernel
theorem pC_4_49 : piece syC openC startC firstC 4 49 32 = true := by decide +kernel
theorem hC_5 : head1 syC openC startC firstC 5 = true := by decide +kernel
theorem pC_5_0 : piece syC openC startC firstC 5 0 14 = true := by decide +kernel

end FiveMoreRays.Machine
