import AngleTables.Tasks

/-!
# Runs of the checker

Written by `num/gen2.cpp` and `num/write.py`; nothing about the streams is assumed.
-/

namespace AngleTables

set_option maxRecDepth 100000
set_option Elab.async false

theorem c1_q_0_0 : c1_q.Hd [0, 1, 2, 3, 4] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_1 : c1_q.Hd [4, 5, 6, 7, 8] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_2 : c1_q.Hd [8, 9, 10, 11, 12] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_3 : c1_q.Hd [12, 13, 14, 15, 16] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_4 : c1_q.Hd [16, 17, 18, 19, 20] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_5 : c1_q.Hd [20, 21, 22, 23, 24] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_6 : c1_q.Hd [24, 25, 26, 27, 28] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_7 : c1_q.Hd [28, 29, 30, 31, 32] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_8 : c1_q.Hd [32, 33, 34, 35, 36] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_9 : c1_q.Hd [36, 37, 38, 39, 40] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_10 : c1_q.Hd [40, 41, 42, 43, 44] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_11 : c1_q.Hd [44, 45, 46, 47, 48] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_12 : c1_q.Hd [48, 49, 50, 51, 52] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_13 : c1_q.Hd [52, 53, 54, 55, 56] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_14 : c1_q.Hd [56, 57, 58, 59, 60] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_15 : c1_q.Hd [60, 61, 62, 63, 64] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_16 : c1_q.Hd [64, 65, 66, 67, 68] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_17 : c1_q.Hd [68, 69, 70, 71, 72] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_18 : c1_q.Hd [72, 73, 74, 75, 76] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_19 : c1_q.Hd [76, 77, 78, 79, 80] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_20 : c1_q.Hd [80, 81, 82, 83, 84] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_21 : c1_q.Hd [84, 85, 86, 87, 88] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_22 : c1_q.Hd [88, 89, 90, 91, 92] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_q_0_23 : c1_q.Hd [92, 93, 94, 95, 96] [(0, 0, 10)] :=
  piece_ok c1_q_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)

def c1_q_P0 : List (List ℕ × Box) :=
  [([0, 1, 2, 3, 4], [(0, 0, 10)]),
   ([4, 5, 6, 7, 8], [(0, 0, 10)]),
   ([8, 9, 10, 11, 12], [(0, 0, 10)]),
   ([12, 13, 14, 15, 16], [(0, 0, 10)]),
   ([16, 17, 18, 19, 20], [(0, 0, 10)]),
   ([20, 21, 22, 23, 24], [(0, 0, 10)]),
   ([24, 25, 26, 27, 28], [(0, 0, 10)]),
   ([28, 29, 30, 31, 32], [(0, 0, 10)]),
   ([32, 33, 34, 35, 36], [(0, 0, 10)]),
   ([36, 37, 38, 39, 40], [(0, 0, 10)]),
   ([40, 41, 42, 43, 44], [(0, 0, 10)]),
   ([44, 45, 46, 47, 48], [(0, 0, 10)]),
   ([48, 49, 50, 51, 52], [(0, 0, 10)]),
   ([52, 53, 54, 55, 56], [(0, 0, 10)]),
   ([56, 57, 58, 59, 60], [(0, 0, 10)]),
   ([60, 61, 62, 63, 64], [(0, 0, 10)]),
   ([64, 65, 66, 67, 68], [(0, 0, 10)]),
   ([68, 69, 70, 71, 72], [(0, 0, 10)]),
   ([72, 73, 74, 75, 76], [(0, 0, 10)]),
   ([76, 77, 78, 79, 80], [(0, 0, 10)]),
   ([80, 81, 82, 83, 84], [(0, 0, 10)]),
   ([84, 85, 86, 87, 88], [(0, 0, 10)]),
   ([88, 89, 90, 91, 92], [(0, 0, 10)]),
   ([92, 93, 94, 95, 96], [(0, 0, 10)])]
theorem c1_q_all0 : ∀ p ∈ c1_q_P0, c1_q.Hd p.1 p.2 :=
  fa c1_q_0_0 <| fa c1_q_0_1 <| fa c1_q_0_2 <| fa c1_q_0_3 <| fa c1_q_0_4 <| fa c1_q_0_5 <| fa c1_q_0_6 <| fa c1_q_0_7 <| fa c1_q_0_8 <| fa c1_q_0_9 <| fa c1_q_0_10 <| fa c1_q_0_11 <| fa c1_q_0_12 <| fa c1_q_0_13 <| fa c1_q_0_14 <| fa c1_q_0_15 <| fa c1_q_0_16 <| fa c1_q_0_17 <| fa c1_q_0_18 <| fa c1_q_0_19 <| fa c1_q_0_20 <| fa c1_q_0_21 <| fa c1_q_0_22 <| fa c1_q_0_23 <| fa_nil

end AngleTables
