import ListedSigns.Tables

/-! Made by search/tables.py: 1 graphs with 16 vertices (digits of the graph6 string) and certificates. -/

set_option maxRecDepth 100000

namespace ParityBlocks

open PathSigns ListedSigns

def pair16P0 : List ℕ := [
0x548a2090a0882808501005a8030149]

theorem pair16P0_no : Part 16 20 pair16P0 :=
  part_parity (by decide) (by decide)
    (cs := [
0x14d4a0ed4a14d490ed4916f3210f3216f31d0f31d4b2a94b290ea2acea29165221452200e])
    (by decide +kernel) (by decide +kernel)

end ParityBlocks
