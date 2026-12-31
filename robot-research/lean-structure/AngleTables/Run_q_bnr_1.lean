import AngleTables.Tasks

/-!
# Runs of the checker

Written by `num/gen2.cpp` and `num/write.py`; nothing about the streams is assumed.
-/

namespace AngleTables

set_option maxRecDepth 100000
set_option Elab.async false

theorem q_bnr_1_0 : q_bnr.Hd [0] [(0, 0, 6), (1, 512, 6), (2, 320, 6)] :=
  piece_ok q_bnr_good (s := 0x14080014080002000001ff0001ff00000001f000040701000001ff0001ff000000001f00140500) (by decide +kernel)
theorem q_bnr_1_1 : q_bnr.Hd [0] [(0, 0, 6), (1, 576, 6), (2, 256, 7)] :=
  piece_ok q_bnr_good (s := 0x40800140800140800020100140b00001c08000001ff000001ffff000001f0001c0702001c08001c08000200140800001c09001c09001c0902010002010000001f00000001fc00000070001c07001c0902001c08001c0802001c0800001c0800020100001c09000007000000007e00000030001c070001ff000001ff070000007f001c060201000201000201001c0d001c0d02001c0800140800001f00000001f00000001c001c07020100140c0000001c000000001f0000001c001c07001c09001c09001c090201001c08000007000000001c0000000c001c070100000007000000001f00000018001c0700000700000000070000000c001c07000201001c08001c080001ff00000001ff0000001f001c06000007000000000700000003001c060002010002010002) (by decide +kernel)
theorem q_bnr_1_2 : q_bnr.Hd [0] [(0, 0, 6), (1, 512, 7), (2, 384, 7)] :=
  piece_ok q_bnr_good (s := 0x4080004080001ffffffff0000000001ff0014060201) (by decide +kernel)
theorem q_bnr_1_3 : q_bnr.Hd [0] [(0, 0, 6), (1, 640, 7), (2, 256, 8)] :=
  piece_ok q_bnr_good (s := 0x408ffff0001ffff0000000001ff00040601ff000001ff0000000001ff0014050201000408000408ffff00000001ffff000001ff001c07020102) (by decide +kernel)
theorem q_bnr_1_4 : q_bnr.Hd [0] [(0, 0, 6), (1, 512, 9), (2, 512, 9)] :=
  piece_ok q_bnr_good (s := 0x40800040802000408ffffffff00000000000001ff0004050200040801000408000408ffffffff00000000000001ff000405020102010201) (by decide +kernel)

def q_bnr_P1 : List (List ℕ × Box) :=
  [([0], [(0, 0, 6), (1, 512, 6), (2, 320, 6)]),
   ([0], [(0, 0, 6), (1, 576, 6), (2, 256, 7)]),
   ([0], [(0, 0, 6), (1, 512, 7), (2, 384, 7)]),
   ([0], [(0, 0, 6), (1, 640, 7), (2, 256, 8)]),
   ([0], [(0, 0, 6), (1, 512, 9), (2, 512, 9)])]
theorem q_bnr_all1 : ∀ p ∈ q_bnr_P1, q_bnr.Hd p.1 p.2 :=
  fa q_bnr_1_0 <| fa q_bnr_1_1 <| fa q_bnr_1_2 <| fa q_bnr_1_3 <| fa q_bnr_1_4 <| fa_nil

end AngleTables
