import AngleTables.Run_c0_nnnn_0
import AngleTables.Run_c0_nnnn_1
import AngleTables.Run_c0_nnnn_2
import AngleTables.Run_c0_nnnn_3
import AngleTables.Run_c0_nnnn_4
import AngleTables.Run_c0_nnnn_5
import AngleTables.Run_c0_nnnn_6
import AngleTables.Run_c0_nnnn_7
import AngleTables.Run_c0_nnnn_8
import AngleTables.Run_c0_nnnn_9
import AngleTables.Run_c0_nnnn_10
import AngleTables.Run_c0_nnnn_11
import AngleTables.Run_c0_nnnn_12
import AngleTables.Run_c0_nnnn_13
import AngleTables.Run_c0_nnnn_14
import AngleTables.Run_c0_nnnn_15
import AngleTables.Run_c0_nnnn_16
import AngleTables.Run_c0_nnnn_17
import AngleTables.Run_c0_nnnn_18
import AngleTables.Run_c0_nnnn_19
import AngleTables.Run_c0_nnnn_20
import AngleTables.Run_c0_nnnn_21
import AngleTables.Run_c0_nnnn_22
import AngleTables.Run_c0_nnnn_23

/-!
# Runs of the checker

Written by `num/gen2.cpp` and `num/write.py`; nothing about the streams is assumed.
-/

namespace AngleTables

set_option maxRecDepth 100000
set_option Elab.async false

theorem c0_nnnn_ok : ∀ a, 0 ≤ a → a < 192 → c0_nnnn.OK a (a + 1) :=
  ok_of c0_nnnn_good (P := c0_nnnn_P0 ++ c0_nnnn_P1 ++ c0_nnnn_P2 ++ c0_nnnn_P3 ++ c0_nnnn_P4 ++ c0_nnnn_P5 ++ c0_nnnn_P6 ++ c0_nnnn_P7 ++ c0_nnnn_P8 ++ c0_nnnn_P9 ++ c0_nnnn_P10 ++ c0_nnnn_P11 ++ c0_nnnn_P12 ++ c0_nnnn_P13 ++ c0_nnnn_P14 ++ c0_nnnn_P15 ++ c0_nnnn_P16 ++ c0_nnnn_P17 ++ c0_nnnn_P18 ++ c0_nnnn_P19 ++ c0_nnnn_P20 ++ c0_nnnn_P21 ++ c0_nnnn_P22 ++ c0_nnnn_P23) (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app (fa_app c0_nnnn_all0 c0_nnnn_all1) c0_nnnn_all2) c0_nnnn_all3) c0_nnnn_all4) c0_nnnn_all5) c0_nnnn_all6) c0_nnnn_all7) c0_nnnn_all8) c0_nnnn_all9) c0_nnnn_all10) c0_nnnn_all11) c0_nnnn_all12) c0_nnnn_all13) c0_nnnn_all14) c0_nnnn_all15) c0_nnnn_all16) c0_nnnn_all17) c0_nnnn_all18) c0_nnnn_all19) c0_nnnn_all20) c0_nnnn_all21) c0_nnnn_all22) c0_nnnn_all23) (dss := [[0, 1, 2, 3, 4],
    [4, 5, 6, 7, 8],
    [8, 9, 10, 11, 12],
    [12, 13, 14, 15, 16],
    [16, 17, 18, 19, 20],
    [20, 21, 22, 23, 24],
    [24, 25, 26, 27, 28],
    [28, 29, 30, 31, 32],
    [32, 33, 34, 35, 36],
    [36, 37, 38, 39, 40],
    [40, 41, 42, 43, 44],
    [44, 45, 46, 47, 48],
    [48, 49, 50, 51, 52],
    [52, 53, 54, 55, 56],
    [56, 57, 58, 59, 60],
    [60, 61, 62, 63, 64],
    [64, 65, 66, 67, 68],
    [68, 69, 70, 71, 72],
    [72, 73, 74, 75, 76],
    [76, 77, 78, 79, 80],
    [80, 81, 82, 83, 84],
    [84, 85, 86, 87, 88],
    [88, 89, 90, 91, 92],
    [92, 93, 94, 95, 96],
    [96, 97, 98, 99, 100],
    [100, 101, 102, 103, 104],
    [104, 105, 106, 107, 108],
    [108, 109, 110, 111, 112],
    [112, 113, 114, 115, 116],
    [116, 117, 118, 119, 120],
    [120, 121, 122, 123, 124],
    [124, 125, 126, 127, 128],
    [128, 129, 130, 131, 132],
    [132, 133, 134, 135, 136],
    [136, 137, 138, 139, 140],
    [140, 141, 142, 143, 144],
    [144, 145, 146, 147, 148],
    [148, 149, 150, 151, 152],
    [152, 153, 154, 155, 156],
    [156, 157, 158, 159, 160],
    [160, 161, 162, 163, 164],
    [164, 165, 166, 167, 168],
    [168, 169, 170, 171, 172],
    [172, 173, 174, 175, 176],
    [176, 177, 178, 179, 180],
    [180, 181, 182, 183, 184],
    [184, 185, 186, 187, 188],
    [188, 189, 190, 191, 192]]) (by decide +kernel)

end AngleTables
