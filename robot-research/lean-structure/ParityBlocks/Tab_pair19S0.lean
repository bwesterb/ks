import ListedSigns.Tables

/-! Made by search/tables.py: 1 graphs with 19 vertices (digits of the graph6 string) and certificates. -/

set_option maxRecDepth 100000

namespace ParityBlocks

open PathSigns ListedSigns

def pair19S0 : List ℕ := [
0x15228824282208021014012801280040a0d004400b08]

theorem pair19S0_no : Part 19 29 pair19S0 :=
  part_check (by decide) (by decide)
    (cs := [
.sizes 2 3 0 4 [(1, 199748), (2, 266307), (1, 299075), (1, 332867), (1, 400486), (1, 365698), (1, 204933), (1, 370852), (1, 400584), (1, 433352), (1, 307430), (1, 406755), (1, 341222), (1, 402694), (1, 602404), (1, 411940), (1, 313701), (1, 278986), (1, 213453)] [(1, 199749), (1, 299077), (1, 332936), (1, 204937), (1, 402568), (1, 370850), (1, 601252), (1, 400579), (2, 105672), (1, 307427), (1, 438502), (1, 341219), (2, 406758), (1, 402692), (1, 140550), (1, 379172), (1, 213450), (1, 278989)]])
    (by decide +kernel) (by decide +kernel)

end ParityBlocks
