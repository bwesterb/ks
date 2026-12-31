import FiveMoreRays.Chunk

/-! Written by `py/genrun.py`: pieces of the search, one kernel computation each. -/

set_option maxRecDepth 100000

namespace FiveMoreRays.Machine

theorem pC_11_15 : piece syC openC startC firstC 11 15 18 = true := by decide +kernel
theorem pC_11_33 : piece syC openC startC firstC 11 33 24 = true := by decide +kernel
theorem pC_11_57 : piece syC openC startC firstC 11 57 17 = true := by decide +kernel
theorem hC_12 : head1 syC openC startC firstC 12 = true := by decide +kernel
theorem pC_12_0 : piece syC openC startC firstC 12 0 15 = true := by decide +kernel
theorem pC_12_15 : piece syC openC startC firstC 12 15 18 = true := by decide +kernel
theorem pC_12_33 : piece syC openC startC firstC 12 33 25 = true := by decide +kernel
theorem pC_12_58 : piece syC openC startC firstC 12 58 15 = true := by decide +kernel
theorem hC_13 : head1 syC openC startC firstC 13 = true := by decide +kernel
theorem pC_13_0 : piece syC openC startC firstC 13 0 15 = true := by decide +kernel
theorem pC_13_15 : piece syC openC startC firstC 13 15 18 = true := by decide +kernel
theorem pC_13_33 : piece syC openC startC firstC 13 33 25 = true := by decide +kernel
theorem pC_13_58 : piece syC openC startC firstC 13 58 14 = true := by decide +kernel
theorem hC_14 : head1 syC openC startC firstC 14 = true := by decide +kernel
theorem pC_14_0 : piece syC openC startC firstC 14 0 15 = true := by decide +kernel
theorem pC_14_15 : piece syC openC startC firstC 14 15 18 = true := by decide +kernel
theorem pC_14_33 : piece syC openC startC firstC 14 33 26 = true := by decide +kernel
theorem pC_14_59 : piece syC openC startC firstC 14 59 12 = true := by decide +kernel
theorem hC_15 : head1 syC openC startC firstC 15 = true := by decide +kernel
theorem pC_15_0 : piece syC openC startC firstC 15 0 15 = true := by decide +kernel
theorem pC_15_15 : piece syC openC startC firstC 15 15 19 = true := by decide +kernel
theorem pC_15_34 : piece syC openC startC firstC 15 34 28 = true := by decide +kernel
theorem pC_15_62 : piece syC openC startC firstC 15 62 8 = true := by decide +kernel
theorem hC_16 : head1 syC openC startC firstC 16 = true := by decide +kernel
theorem pC_16_0 : piece syC openC startC firstC 16 0 15 = true := by decide +kernel
theorem pC_16_15 : piece syC openC startC firstC 16 15 19 = true := by decide +kernel
theorem pC_16_34 : piece syC openC startC firstC 16 34 35 = true := by decide +kernel
theorem hC_17 : head1 syC openC startC firstC 17 = true := by decide +kernel
theorem pC_17_0 : piece syC openC startC firstC 17 0 16 = true := by decide +kernel
theorem pC_17_16 : piece syC openC startC firstC 17 16 20 = true := by decide +kernel

end FiveMoreRays.Machine
