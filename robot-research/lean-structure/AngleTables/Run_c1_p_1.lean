import AngleTables.Tasks

/-!
# Runs of the checker

Written by `num/gen2.cpp` and `num/write.py`; nothing about the streams is assumed.
-/

namespace AngleTables

set_option maxRecDepth 100000
set_option Elab.async false

theorem c1_p_1_0 : c1_p.Hd [96, 97, 98, 99, 100] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_1 : c1_p.Hd [100, 101, 102, 103, 104] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_2 : c1_p.Hd [104, 105, 106, 107, 108] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_3 : c1_p.Hd [108, 109, 110, 111, 112] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_4 : c1_p.Hd [112, 113, 114, 115, 116] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_5 : c1_p.Hd [116, 117, 118, 119, 120] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_6 : c1_p.Hd [120, 121, 122, 123, 124] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_7 : c1_p.Hd [124, 125, 126, 127, 128] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_8 : c1_p.Hd [128, 129, 130, 131, 132] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_9 : c1_p.Hd [132, 133, 134, 135, 136] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_10 : c1_p.Hd [136, 137, 138, 139, 140] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_11 : c1_p.Hd [140, 141, 142, 143, 144] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_12 : c1_p.Hd [144, 145, 146, 147, 148] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_13 : c1_p.Hd [148, 149, 150, 151, 152] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_14 : c1_p.Hd [152, 153, 154, 155, 156] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_15 : c1_p.Hd [156, 157, 158, 159, 160] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_16 : c1_p.Hd [160, 161, 162, 163, 164] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_17 : c1_p.Hd [164, 165, 166, 167, 168] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_18 : c1_p.Hd [168, 169, 170, 171, 172] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_19 : c1_p.Hd [172, 173, 174, 175, 176] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_20 : c1_p.Hd [176, 177, 178, 179, 180] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_21 : c1_p.Hd [180, 181, 182, 183, 184] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_22 : c1_p.Hd [184, 185, 186, 187, 188] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)
theorem c1_p_1_23 : c1_p.Hd [188, 189, 190, 191, 192] [(0, 0, 10)] :=
  piece_ok c1_p_good (s := 0x408000408000000040800040800000408000408ffffffffffffffffffffffff00040500000000) (by decide +kernel)

def c1_p_P1 : List (List ℕ × Box) :=
  [([96, 97, 98, 99, 100], [(0, 0, 10)]),
   ([100, 101, 102, 103, 104], [(0, 0, 10)]),
   ([104, 105, 106, 107, 108], [(0, 0, 10)]),
   ([108, 109, 110, 111, 112], [(0, 0, 10)]),
   ([112, 113, 114, 115, 116], [(0, 0, 10)]),
   ([116, 117, 118, 119, 120], [(0, 0, 10)]),
   ([120, 121, 122, 123, 124], [(0, 0, 10)]),
   ([124, 125, 126, 127, 128], [(0, 0, 10)]),
   ([128, 129, 130, 131, 132], [(0, 0, 10)]),
   ([132, 133, 134, 135, 136], [(0, 0, 10)]),
   ([136, 137, 138, 139, 140], [(0, 0, 10)]),
   ([140, 141, 142, 143, 144], [(0, 0, 10)]),
   ([144, 145, 146, 147, 148], [(0, 0, 10)]),
   ([148, 149, 150, 151, 152], [(0, 0, 10)]),
   ([152, 153, 154, 155, 156], [(0, 0, 10)]),
   ([156, 157, 158, 159, 160], [(0, 0, 10)]),
   ([160, 161, 162, 163, 164], [(0, 0, 10)]),
   ([164, 165, 166, 167, 168], [(0, 0, 10)]),
   ([168, 169, 170, 171, 172], [(0, 0, 10)]),
   ([172, 173, 174, 175, 176], [(0, 0, 10)]),
   ([176, 177, 178, 179, 180], [(0, 0, 10)]),
   ([180, 181, 182, 183, 184], [(0, 0, 10)]),
   ([184, 185, 186, 187, 188], [(0, 0, 10)]),
   ([188, 189, 190, 191, 192], [(0, 0, 10)])]
theorem c1_p_all1 : ∀ p ∈ c1_p_P1, c1_p.Hd p.1 p.2 :=
  fa c1_p_1_0 <| fa c1_p_1_1 <| fa c1_p_1_2 <| fa c1_p_1_3 <| fa c1_p_1_4 <| fa c1_p_1_5 <| fa c1_p_1_6 <| fa c1_p_1_7 <| fa c1_p_1_8 <| fa c1_p_1_9 <| fa c1_p_1_10 <| fa c1_p_1_11 <| fa c1_p_1_12 <| fa c1_p_1_13 <| fa c1_p_1_14 <| fa c1_p_1_15 <| fa c1_p_1_16 <| fa c1_p_1_17 <| fa c1_p_1_18 <| fa c1_p_1_19 <| fa c1_p_1_20 <| fa c1_p_1_21 <| fa c1_p_1_22 <| fa c1_p_1_23 <| fa_nil

end AngleTables
