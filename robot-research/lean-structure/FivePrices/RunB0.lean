import FivePrices.Prog

/-!
# Runs of the checker: code 11, m = 1, q = 0, the second centre mate at 90 degrees from the second base, bound 474500

Written by `num/mkruns.py`; nothing about the streams is assumed.
-/

namespace FivePrices

open AngleTables

set_option maxRecDepth 100000
set_option Elab.async false

def rB : Task := ⟨⟨true, false, [.p], [.p], [0], [(0, 768, 10)], [], 0⟩,
  1, 2, false, false, 1, [([], 0), ([(0, 1)], 13824000), ([(0, 2)], 13824000), ([(1, 2)], 13824000)], 375504000⟩
theorem rB_good : rB.good := by decide +kernel
theorem rB_0_0 : rB.Hd [0, 1, 2, 3, 4] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_1 : rB.Hd [4, 5, 6, 7, 8] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_2 : rB.Hd [8, 9, 10, 11, 12] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_3 : rB.Hd [12, 13, 14, 15, 16] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_4 : rB.Hd [16, 17, 18, 19, 20] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_5 : rB.Hd [20, 21, 22, 23, 24] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_6 : rB.Hd [24, 25, 26, 27, 28] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_7 : rB.Hd [28, 29, 30, 31, 32] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_8 : rB.Hd [32, 33, 34, 35, 36] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_9 : rB.Hd [36, 37, 38, 39, 40] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_10 : rB.Hd [40, 41, 42, 43, 44] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_11 : rB.Hd [44, 45, 46, 47, 48] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_12 : rB.Hd [48, 49, 50, 51, 52] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_13 : rB.Hd [52, 53, 54, 55, 56] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_14 : rB.Hd [56, 57, 58, 59, 60] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_15 : rB.Hd [60, 61, 62, 63, 64] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08000c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_16 : rB.Hd [64, 65, 66, 67, 68] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_17 : rB.Hd [68, 69, 70, 71, 72] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_18 : rB.Hd [72, 73, 74, 75, 76] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_19 : rB.Hd [76, 77, 78, 79, 80] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_20 : rB.Hd [80, 81, 82, 83, 84] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_21 : rB.Hd [84, 85, 86, 87, 88] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_22 : rB.Hd [88, 89, 90, 91, 92] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_23 : rB.Hd [92, 93, 94, 95, 96] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_24 : rB.Hd [96, 97, 98, 99, 100] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_25 : rB.Hd [100, 101, 102, 103, 104] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_26 : rB.Hd [104, 105, 106, 107, 108] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_27 : rB.Hd [108, 109, 110, 111, 112] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_28 : rB.Hd [112, 113, 114, 115, 116] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_29 : rB.Hd [116, 117, 118, 119, 120] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_30 : rB.Hd [120, 121, 122, 123, 124] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0xc08000c080000000c08000c0800000c08001c08ffffffffffffffffffffffff000c0500000000) (by decide +kernel)
theorem rB_0_31 : rB.Hd [124, 125, 126, 127, 128] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x408000408000000040800040800000408001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_32 : rB.Hd [128, 129, 130, 131, 132] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x408000408000000040800040800000408001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_33 : rB.Hd [132, 133, 134, 135, 136] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x408000408000000040800040800001c08001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_34 : rB.Hd [136, 137, 138, 139, 140] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x408000408000000040800040800001c08001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_35 : rB.Hd [140, 141, 142, 143, 144] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x408000408000000040800040800001c08001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_36 : rB.Hd [144, 145, 146, 147, 148] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x408000408000000040800140800140800140800040800000000001c08001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_37 : rB.Hd [148, 149, 150, 151, 152] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x4080004080000000408001408001408001408001c0800000000001c08001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_38 : rB.Hd [152, 153, 154, 155, 156] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x4080004080000000408001408001408001408001408001c0800001c080000000000001c08001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_39 : rB.Hd [156, 157, 158, 159, 160] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x4080004080000000408001408001408001408001c08001c0800001c0800001c080000000000001c08001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_40 : rB.Hd [160, 161, 162, 163, 164] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x4080004080000000408001408001408001408001408001408001c08000000001c0800000000001c08001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_41 : rB.Hd [164, 165, 166, 167, 168] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x4080004080000000408001408001408001408001408001c08001c08000000001c0800000000001c08001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_42 : rB.Hd [168, 169, 170, 171, 172] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x4080004080000000408001408001408001408001408001c080000001c0800000000001c08001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_43 : rB.Hd [172, 173, 174, 175, 176] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x4080004080000000408001408001408001408001c0800001c0800000000001c08001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_44 : rB.Hd [176, 177, 178, 179, 180] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x4080004080000000408001408001408001408001c0800001c0800000000001c08001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_45 : rB.Hd [180, 181, 182, 183, 184] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x4080004080000000408001408001408001c08000000001c08001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_46 : rB.Hd [184, 185, 186, 187, 188] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x4080004080000000408001408001408001c08000000001c08001c08ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem rB_0_47 : rB.Hd [188, 189, 190, 191, 192] [(0, 0, 10)] :=
  piece_ok rB_good (s := 0x408000408000000040800040800001c08000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
def rB_P0 : List (List ℕ × Box) := [([0, 1, 2, 3, 4], [(0, 0, 10)]), ([4, 5, 6, 7, 8], [(0, 0, 10)]), ([8, 9, 10, 11, 12], [(0, 0, 10)]), ([12, 13, 14, 15, 16], [(0, 0, 10)]), ([16, 17, 18, 19, 20], [(0, 0, 10)]), ([20, 21, 22, 23, 24], [(0, 0, 10)]), ([24, 25, 26, 27, 28], [(0, 0, 10)]), ([28, 29, 30, 31, 32], [(0, 0, 10)]), ([32, 33, 34, 35, 36], [(0, 0, 10)]), ([36, 37, 38, 39, 40], [(0, 0, 10)]), ([40, 41, 42, 43, 44], [(0, 0, 10)]), ([44, 45, 46, 47, 48], [(0, 0, 10)]), ([48, 49, 50, 51, 52], [(0, 0, 10)]), ([52, 53, 54, 55, 56], [(0, 0, 10)]), ([56, 57, 58, 59, 60], [(0, 0, 10)]), ([60, 61, 62, 63, 64], [(0, 0, 10)]), ([64, 65, 66, 67, 68], [(0, 0, 10)]), ([68, 69, 70, 71, 72], [(0, 0, 10)]), ([72, 73, 74, 75, 76], [(0, 0, 10)]), ([76, 77, 78, 79, 80], [(0, 0, 10)]), ([80, 81, 82, 83, 84], [(0, 0, 10)]), ([84, 85, 86, 87, 88], [(0, 0, 10)]), ([88, 89, 90, 91, 92], [(0, 0, 10)]), ([92, 93, 94, 95, 96], [(0, 0, 10)]), ([96, 97, 98, 99, 100], [(0, 0, 10)]), ([100, 101, 102, 103, 104], [(0, 0, 10)]), ([104, 105, 106, 107, 108], [(0, 0, 10)]), ([108, 109, 110, 111, 112], [(0, 0, 10)]), ([112, 113, 114, 115, 116], [(0, 0, 10)]), ([116, 117, 118, 119, 120], [(0, 0, 10)]), ([120, 121, 122, 123, 124], [(0, 0, 10)]), ([124, 125, 126, 127, 128], [(0, 0, 10)]), ([128, 129, 130, 131, 132], [(0, 0, 10)]), ([132, 133, 134, 135, 136], [(0, 0, 10)]), ([136, 137, 138, 139, 140], [(0, 0, 10)]), ([140, 141, 142, 143, 144], [(0, 0, 10)]), ([144, 145, 146, 147, 148], [(0, 0, 10)]), ([148, 149, 150, 151, 152], [(0, 0, 10)]), ([152, 153, 154, 155, 156], [(0, 0, 10)]), ([156, 157, 158, 159, 160], [(0, 0, 10)]), ([160, 161, 162, 163, 164], [(0, 0, 10)]), ([164, 165, 166, 167, 168], [(0, 0, 10)]), ([168, 169, 170, 171, 172], [(0, 0, 10)]), ([172, 173, 174, 175, 176], [(0, 0, 10)]), ([176, 177, 178, 179, 180], [(0, 0, 10)]), ([180, 181, 182, 183, 184], [(0, 0, 10)]), ([184, 185, 186, 187, 188], [(0, 0, 10)]), ([188, 189, 190, 191, 192], [(0, 0, 10)])]
theorem rB_all0 : ∀ p ∈ rB_P0, rB.Hd p.1 p.2 :=
  fa rB_0_0 <| fa rB_0_1 <| fa rB_0_2 <| fa rB_0_3 <| fa rB_0_4 <| fa rB_0_5 <| fa rB_0_6 <| fa rB_0_7 <| fa rB_0_8 <| fa rB_0_9 <| fa rB_0_10 <| fa rB_0_11 <| fa rB_0_12 <| fa rB_0_13 <| fa rB_0_14 <| fa rB_0_15 <| fa rB_0_16 <| fa rB_0_17 <| fa rB_0_18 <| fa rB_0_19 <| fa rB_0_20 <| fa rB_0_21 <| fa rB_0_22 <| fa rB_0_23 <| fa rB_0_24 <| fa rB_0_25 <| fa rB_0_26 <| fa rB_0_27 <| fa rB_0_28 <| fa rB_0_29 <| fa rB_0_30 <| fa rB_0_31 <| fa rB_0_32 <| fa rB_0_33 <| fa rB_0_34 <| fa rB_0_35 <| fa rB_0_36 <| fa rB_0_37 <| fa rB_0_38 <| fa rB_0_39 <| fa rB_0_40 <| fa rB_0_41 <| fa rB_0_42 <| fa rB_0_43 <| fa rB_0_44 <| fa rB_0_45 <| fa rB_0_46 <| fa rB_0_47 <| fa_nil

end FivePrices
