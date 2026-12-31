import FivePrices.Prog

/-!
# Runs of the checker: code 11, m = 1, q = 0, the second centre mate at the second base, bound 474500

Written by `num/mkruns.py`; nothing about the streams is assumed.
-/

namespace FivePrices

open AngleTables

set_option maxRecDepth 100000
set_option Elab.async false

def rA : Task := ⟨⟨true, false, [.p], [.p], [0], [(0, 768, 10)], [], 0⟩,
  1, 1, false, false, 1, [([], 0), ([(0, 1)], 13824000), ([(0, 2)], 13824000), ([(1, 2)], 13824000)], 375504000⟩
theorem rA_good : rA.good := by decide +kernel
theorem rA_0_0 : rA.Hd [0, 1, 2, 3, 4] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_1 : rA.Hd [4, 5, 6, 7, 8] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_2 : rA.Hd [8, 9, 10, 11, 12] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_3 : rA.Hd [12, 13, 14, 15, 16] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_4 : rA.Hd [16, 17, 18, 19, 20] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_5 : rA.Hd [20, 21, 22, 23, 24] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_6 : rA.Hd [24, 25, 26, 27, 28] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_7 : rA.Hd [28, 29, 30, 31, 32] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_8 : rA.Hd [32, 33, 34, 35, 36] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_9 : rA.Hd [36, 37, 38, 39, 40] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_10 : rA.Hd [40, 41, 42, 43, 44] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_11 : rA.Hd [44, 45, 46, 47, 48] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_12 : rA.Hd [48, 49, 50, 51, 52] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_13 : rA.Hd [52, 53, 54, 55, 56] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_14 : rA.Hd [56, 57, 58, 59, 60] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_15 : rA.Hd [60, 61, 62, 63, 64] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_16 : rA.Hd [64, 65, 66, 67, 68] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_17 : rA.Hd [68, 69, 70, 71, 72] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_18 : rA.Hd [72, 73, 74, 75, 76] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_19 : rA.Hd [76, 77, 78, 79, 80] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_20 : rA.Hd [80, 81, 82, 83, 84] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_21 : rA.Hd [84, 85, 86, 87, 88] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_22 : rA.Hd [88, 89, 90, 91, 92] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_23 : rA.Hd [92, 93, 94, 95, 96] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_24 : rA.Hd [96, 97, 98, 99, 100] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_25 : rA.Hd [100, 101, 102, 103, 104] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_26 : rA.Hd [104, 105, 106, 107, 108] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_27 : rA.Hd [108, 109, 110, 111, 112] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_28 : rA.Hd [112, 113, 114, 115, 116] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_29 : rA.Hd [116, 117, 118, 119, 120] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_30 : rA.Hd [120, 121, 122, 123, 124] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x4080004080000001c0800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_31 : rA.Hd [124, 125, 126, 127, 128] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_32 : rA.Hd [128, 129, 130, 131, 132] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_33 : rA.Hd [132, 133, 134, 135, 136] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_34 : rA.Hd [136, 137, 138, 139, 140] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_35 : rA.Hd [140, 141, 142, 143, 144] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_36 : rA.Hd [144, 145, 146, 147, 148] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_37 : rA.Hd [148, 149, 150, 151, 152] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_38 : rA.Hd [152, 153, 154, 155, 156] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_39 : rA.Hd [156, 157, 158, 159, 160] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_40 : rA.Hd [160, 161, 162, 163, 164] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_41 : rA.Hd [164, 165, 166, 167, 168] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_42 : rA.Hd [168, 169, 170, 171, 172] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_43 : rA.Hd [172, 173, 174, 175, 176] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_44 : rA.Hd [176, 177, 178, 179, 180] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_45 : rA.Hd [180, 181, 182, 183, 184] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_46 : rA.Hd [184, 185, 186, 187, 188] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rA_0_47 : rA.Hd [188, 189, 190, 191, 192] [(0, 0, 10)] :=
  piece_ok rA_good (s := 0x408001c08000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
def rA_P0 : List (List ℕ × Box) := [([0, 1, 2, 3, 4], [(0, 0, 10)]), ([4, 5, 6, 7, 8], [(0, 0, 10)]), ([8, 9, 10, 11, 12], [(0, 0, 10)]), ([12, 13, 14, 15, 16], [(0, 0, 10)]), ([16, 17, 18, 19, 20], [(0, 0, 10)]), ([20, 21, 22, 23, 24], [(0, 0, 10)]), ([24, 25, 26, 27, 28], [(0, 0, 10)]), ([28, 29, 30, 31, 32], [(0, 0, 10)]), ([32, 33, 34, 35, 36], [(0, 0, 10)]), ([36, 37, 38, 39, 40], [(0, 0, 10)]), ([40, 41, 42, 43, 44], [(0, 0, 10)]), ([44, 45, 46, 47, 48], [(0, 0, 10)]), ([48, 49, 50, 51, 52], [(0, 0, 10)]), ([52, 53, 54, 55, 56], [(0, 0, 10)]), ([56, 57, 58, 59, 60], [(0, 0, 10)]), ([60, 61, 62, 63, 64], [(0, 0, 10)]), ([64, 65, 66, 67, 68], [(0, 0, 10)]), ([68, 69, 70, 71, 72], [(0, 0, 10)]), ([72, 73, 74, 75, 76], [(0, 0, 10)]), ([76, 77, 78, 79, 80], [(0, 0, 10)]), ([80, 81, 82, 83, 84], [(0, 0, 10)]), ([84, 85, 86, 87, 88], [(0, 0, 10)]), ([88, 89, 90, 91, 92], [(0, 0, 10)]), ([92, 93, 94, 95, 96], [(0, 0, 10)]), ([96, 97, 98, 99, 100], [(0, 0, 10)]), ([100, 101, 102, 103, 104], [(0, 0, 10)]), ([104, 105, 106, 107, 108], [(0, 0, 10)]), ([108, 109, 110, 111, 112], [(0, 0, 10)]), ([112, 113, 114, 115, 116], [(0, 0, 10)]), ([116, 117, 118, 119, 120], [(0, 0, 10)]), ([120, 121, 122, 123, 124], [(0, 0, 10)]), ([124, 125, 126, 127, 128], [(0, 0, 10)]), ([128, 129, 130, 131, 132], [(0, 0, 10)]), ([132, 133, 134, 135, 136], [(0, 0, 10)]), ([136, 137, 138, 139, 140], [(0, 0, 10)]), ([140, 141, 142, 143, 144], [(0, 0, 10)]), ([144, 145, 146, 147, 148], [(0, 0, 10)]), ([148, 149, 150, 151, 152], [(0, 0, 10)]), ([152, 153, 154, 155, 156], [(0, 0, 10)]), ([156, 157, 158, 159, 160], [(0, 0, 10)]), ([160, 161, 162, 163, 164], [(0, 0, 10)]), ([164, 165, 166, 167, 168], [(0, 0, 10)]), ([168, 169, 170, 171, 172], [(0, 0, 10)]), ([172, 173, 174, 175, 176], [(0, 0, 10)]), ([176, 177, 178, 179, 180], [(0, 0, 10)]), ([180, 181, 182, 183, 184], [(0, 0, 10)]), ([184, 185, 186, 187, 188], [(0, 0, 10)]), ([188, 189, 190, 191, 192], [(0, 0, 10)])]
theorem rA_all0 : ∀ p ∈ rA_P0, rA.Hd p.1 p.2 :=
  fa rA_0_0 <| fa rA_0_1 <| fa rA_0_2 <| fa rA_0_3 <| fa rA_0_4 <| fa rA_0_5 <| fa rA_0_6 <| fa rA_0_7 <| fa rA_0_8 <| fa rA_0_9 <| fa rA_0_10 <| fa rA_0_11 <| fa rA_0_12 <| fa rA_0_13 <| fa rA_0_14 <| fa rA_0_15 <| fa rA_0_16 <| fa rA_0_17 <| fa rA_0_18 <| fa rA_0_19 <| fa rA_0_20 <| fa rA_0_21 <| fa rA_0_22 <| fa rA_0_23 <| fa rA_0_24 <| fa rA_0_25 <| fa rA_0_26 <| fa rA_0_27 <| fa rA_0_28 <| fa rA_0_29 <| fa rA_0_30 <| fa rA_0_31 <| fa rA_0_32 <| fa rA_0_33 <| fa rA_0_34 <| fa rA_0_35 <| fa rA_0_36 <| fa rA_0_37 <| fa rA_0_38 <| fa rA_0_39 <| fa rA_0_40 <| fa rA_0_41 <| fa rA_0_42 <| fa rA_0_43 <| fa rA_0_44 <| fa rA_0_45 <| fa rA_0_46 <| fa rA_0_47 <| fa_nil

end FivePrices
