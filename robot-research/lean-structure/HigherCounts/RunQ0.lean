import AngleTables.Tasks

/-!
# Runs of the checker of `AngleTables`: a centre, labels q, bound 388500

Written by `num/mkcentre.py`; nothing about the streams is assumed.
-/

namespace HigherCounts

open AngleTables

set_option maxRecDepth 100000
set_option Elab.async false

def rQ : Task := ⟨true, true, [.q], [.q],
  [0], [(0, 768, 10)], m2, 312228000⟩
theorem rQ_good : rQ.good := by decide +kernel
theorem rQ_0_0 : rQ.Hd [0, 1, 2, 3, 4] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_1 : rQ.Hd [4, 5, 6, 7, 8] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_2 : rQ.Hd [8, 9, 10, 11, 12] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_3 : rQ.Hd [12, 13, 14, 15, 16] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_4 : rQ.Hd [16, 17, 18, 19, 20] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_5 : rQ.Hd [20, 21, 22, 23, 24] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_6 : rQ.Hd [24, 25, 26, 27, 28] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_7 : rQ.Hd [28, 29, 30, 31, 32] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_8 : rQ.Hd [32, 33, 34, 35, 36] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_9 : rQ.Hd [36, 37, 38, 39, 40] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_10 : rQ.Hd [40, 41, 42, 43, 44] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_11 : rQ.Hd [44, 45, 46, 47, 48] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_12 : rQ.Hd [48, 49, 50, 51, 52] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_13 : rQ.Hd [52, 53, 54, 55, 56] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_14 : rQ.Hd [56, 57, 58, 59, 60] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_15 : rQ.Hd [60, 61, 62, 63, 64] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_16 : rQ.Hd [64, 65, 66, 67, 68] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_17 : rQ.Hd [68, 69, 70, 71, 72] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_18 : rQ.Hd [72, 73, 74, 75, 76] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_19 : rQ.Hd [76, 77, 78, 79, 80] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_20 : rQ.Hd [80, 81, 82, 83, 84] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_21 : rQ.Hd [84, 85, 86, 87, 88] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_22 : rQ.Hd [88, 89, 90, 91, 92] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_23 : rQ.Hd [92, 93, 94, 95, 96] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_24 : rQ.Hd [96, 97, 98, 99, 100] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_25 : rQ.Hd [100, 101, 102, 103, 104] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_26 : rQ.Hd [104, 105, 106, 107, 108] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_27 : rQ.Hd [108, 109, 110, 111, 112] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_28 : rQ.Hd [112, 113, 114, 115, 116] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_29 : rQ.Hd [116, 117, 118, 119, 120] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_30 : rQ.Hd [120, 121, 122, 123, 124] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_31 : rQ.Hd [124, 125, 126, 127, 128] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_32 : rQ.Hd [128, 129, 130, 131, 132] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_33 : rQ.Hd [132, 133, 134, 135, 136] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_34 : rQ.Hd [136, 137, 138, 139, 140] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_35 : rQ.Hd [140, 141, 142, 143, 144] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_36 : rQ.Hd [144, 145, 146, 147, 148] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_37 : rQ.Hd [148, 149, 150, 151, 152] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_38 : rQ.Hd [152, 153, 154, 155, 156] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x4080004080000000408000c08000c08000c08000c080004080000000000000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_39 : rQ.Hd [156, 157, 158, 159, 160] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x4080004080000000408000c08000c08000c08000c080004080000000000000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_40 : rQ.Hd [160, 161, 162, 163, 164] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x4080004080000000408000c08000c08000c08000c080004080000000000000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_41 : rQ.Hd [164, 165, 166, 167, 168] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x4080004080000000408000c08000c08000c08000c080004080000000000000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_42 : rQ.Hd [168, 169, 170, 171, 172] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x4080004080000000408000c08000c08000c08000c080004080000000000000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_43 : rQ.Hd [172, 173, 174, 175, 176] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x4080004080000000408000c08000c08000c08000c080004080000000000000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_44 : rQ.Hd [176, 177, 178, 179, 180] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x4080004080000000408000c08000c08000c0800040800000000000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_45 : rQ.Hd [180, 181, 182, 183, 184] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x4080004080000000408000c08000c08000c0800040800000000000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_46 : rQ.Hd [184, 185, 186, 187, 188] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x4080004080000000408000c08000c08000c0800040800000000000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rQ_0_47 : rQ.Hd [188, 189, 190, 191, 192] [(0, 0, 10)] :=
  piece_ok rQ_good (s := 0x4080004080000000408000c08000c08000408000000000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
def rQ_P0 : List (List ℕ × Box) := [([0, 1, 2, 3, 4], [(0, 0, 10)]), ([4, 5, 6, 7, 8], [(0, 0, 10)]), ([8, 9, 10, 11, 12], [(0, 0, 10)]), ([12, 13, 14, 15, 16], [(0, 0, 10)]), ([16, 17, 18, 19, 20], [(0, 0, 10)]), ([20, 21, 22, 23, 24], [(0, 0, 10)]), ([24, 25, 26, 27, 28], [(0, 0, 10)]), ([28, 29, 30, 31, 32], [(0, 0, 10)]), ([32, 33, 34, 35, 36], [(0, 0, 10)]), ([36, 37, 38, 39, 40], [(0, 0, 10)]), ([40, 41, 42, 43, 44], [(0, 0, 10)]), ([44, 45, 46, 47, 48], [(0, 0, 10)]), ([48, 49, 50, 51, 52], [(0, 0, 10)]), ([52, 53, 54, 55, 56], [(0, 0, 10)]), ([56, 57, 58, 59, 60], [(0, 0, 10)]), ([60, 61, 62, 63, 64], [(0, 0, 10)]), ([64, 65, 66, 67, 68], [(0, 0, 10)]), ([68, 69, 70, 71, 72], [(0, 0, 10)]), ([72, 73, 74, 75, 76], [(0, 0, 10)]), ([76, 77, 78, 79, 80], [(0, 0, 10)]), ([80, 81, 82, 83, 84], [(0, 0, 10)]), ([84, 85, 86, 87, 88], [(0, 0, 10)]), ([88, 89, 90, 91, 92], [(0, 0, 10)]), ([92, 93, 94, 95, 96], [(0, 0, 10)]), ([96, 97, 98, 99, 100], [(0, 0, 10)]), ([100, 101, 102, 103, 104], [(0, 0, 10)]), ([104, 105, 106, 107, 108], [(0, 0, 10)]), ([108, 109, 110, 111, 112], [(0, 0, 10)]), ([112, 113, 114, 115, 116], [(0, 0, 10)]), ([116, 117, 118, 119, 120], [(0, 0, 10)]), ([120, 121, 122, 123, 124], [(0, 0, 10)]), ([124, 125, 126, 127, 128], [(0, 0, 10)]), ([128, 129, 130, 131, 132], [(0, 0, 10)]), ([132, 133, 134, 135, 136], [(0, 0, 10)]), ([136, 137, 138, 139, 140], [(0, 0, 10)]), ([140, 141, 142, 143, 144], [(0, 0, 10)]), ([144, 145, 146, 147, 148], [(0, 0, 10)]), ([148, 149, 150, 151, 152], [(0, 0, 10)]), ([152, 153, 154, 155, 156], [(0, 0, 10)]), ([156, 157, 158, 159, 160], [(0, 0, 10)]), ([160, 161, 162, 163, 164], [(0, 0, 10)]), ([164, 165, 166, 167, 168], [(0, 0, 10)]), ([168, 169, 170, 171, 172], [(0, 0, 10)]), ([172, 173, 174, 175, 176], [(0, 0, 10)]), ([176, 177, 178, 179, 180], [(0, 0, 10)]), ([180, 181, 182, 183, 184], [(0, 0, 10)]), ([184, 185, 186, 187, 188], [(0, 0, 10)]), ([188, 189, 190, 191, 192], [(0, 0, 10)])]
theorem rQ_all0 : ∀ p ∈ rQ_P0, rQ.Hd p.1 p.2 :=
  fa rQ_0_0 <| fa rQ_0_1 <| fa rQ_0_2 <| fa rQ_0_3 <| fa rQ_0_4 <| fa rQ_0_5 <| fa rQ_0_6 <| fa rQ_0_7 <| fa rQ_0_8 <| fa rQ_0_9 <| fa rQ_0_10 <| fa rQ_0_11 <| fa rQ_0_12 <| fa rQ_0_13 <| fa rQ_0_14 <| fa rQ_0_15 <| fa rQ_0_16 <| fa rQ_0_17 <| fa rQ_0_18 <| fa rQ_0_19 <| fa rQ_0_20 <| fa rQ_0_21 <| fa rQ_0_22 <| fa rQ_0_23 <| fa rQ_0_24 <| fa rQ_0_25 <| fa rQ_0_26 <| fa rQ_0_27 <| fa rQ_0_28 <| fa rQ_0_29 <| fa rQ_0_30 <| fa rQ_0_31 <| fa rQ_0_32 <| fa rQ_0_33 <| fa rQ_0_34 <| fa rQ_0_35 <| fa rQ_0_36 <| fa rQ_0_37 <| fa rQ_0_38 <| fa rQ_0_39 <| fa rQ_0_40 <| fa rQ_0_41 <| fa rQ_0_42 <| fa rQ_0_43 <| fa rQ_0_44 <| fa rQ_0_45 <| fa rQ_0_46 <| fa rQ_0_47 <| fa_nil

end HigherCounts
