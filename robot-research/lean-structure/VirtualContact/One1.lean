import VirtualContact.OneDef

/-!
# One blocker without a mark, in windows for its angle to a mate

Written by `num/gen.py` (streams: `num/gen2.cpp` of `AngleTables`); nothing about the streams is assumed.
-/

namespace VirtualContact

open AngleTables WeightedWinners

set_option maxRecDepth 100000
set_option Elab.async false

def o0 : Task := ⟨false, false, [.n], [.n],
  [0], [(0, 52, 6)], m1, 74509344⟩
theorem o0_good : o0.good := by decide +kernel
theorem o0_0 : o0.Hd [0] [(0, 0, 6)] :=
  piece_ok o0_good (s := 0x40800000004080000000000000000000000007f00040500) (by decide +kernel)
theorem o0_ok : o0.OK 0 0 :=
  ok_zero o0_good (P := [([0], [(0, 0, 6)])])
    (fa o0_0 <| fa_nil) (by decide +kernel)
theorem o0_win : Win1 0 52 3063 93408 o0 := ⟨⟨o0_good, rfl, rfl, o0_ok, by decide +kernel⟩, rfl, ⟨_, rfl⟩, by decide +kernel, by norm_num⟩

def o1 : Task := ⟨false, false, [.n], [.n],
  [0], [(52, 66, 7)], m1, 84567840⟩
theorem o1_good : o1.good := by decide +kernel
theorem o1_0 : o1.Hd [0] [(0, 0, 7)] :=
  piece_ok o1_good (s := 0x40800000000000000000000000000000001ff00040500) (by decide +kernel)
theorem o1_ok : o1.OK 0 0 :=
  ok_zero o1_good (P := [([0], [(0, 0, 7)])])
    (fa o1_0 <| fa_nil) (by decide +kernel)
theorem o1_win : Win1 52 66 2480 106505 o1 := ⟨⟨o1_good, rfl, rfl, o1_ok, by decide +kernel⟩, rfl, ⟨_, rfl⟩, by decide +kernel, by norm_num⟩

def o2 : Task := ⟨false, false, [.n], [.n],
  [0], [(66, 75, 7)], m1, 89933088⟩
theorem o2_good : o2.good := by decide +kernel
theorem o2_0 : o2.Hd [0] [(0, 0, 7)] :=
  piece_ok o2_good (s := 0x40800000408000000000000000000000000030000040500000000) (by decide +kernel)
theorem o2_ok : o2.OK 0 0 :=
  ok_zero o2_good (P := [([0], [(0, 0, 7)])])
    (fa o2_0 <| fa_nil) (by decide +kernel)
theorem o2_win : Win1 66 75 2169 113491 o2 := ⟨⟨o2_good, rfl, rfl, o2_ok, by decide +kernel⟩, rfl, ⟨_, rfl⟩, by decide +kernel, by norm_num⟩

def o3 : Task := ⟨false, false, [.n], [.n],
  [0], [(75, 82, 7)], m1, 93693984⟩
theorem o3_good : o3.good := by decide +kernel
theorem o3_0 : o3.Hd [0] [(0, 0, 7)] :=
  piece_ok o3_good (s := 0x408000000000000000000000000000700000405000000) (by decide +kernel)
theorem o3_ok : o3.OK 0 0 :=
  ok_zero o3_good (P := [([0], [(0, 0, 7)])])
    (fa o3_0 <| fa_nil) (by decide +kernel)
theorem o3_win : Win1 75 82 1951 118388 o3 := ⟨⟨o3_good, rfl, rfl, o3_ok, by decide +kernel⟩, rfl, ⟨_, rfl⟩, by decide +kernel, by norm_num⟩

def o4 : Task := ⟨false, false, [.n], [.n],
  [0], [(82, 88, 7)], m1, 96713760⟩
theorem o4_good : o4.good := by decide +kernel
theorem o4_0 : o4.Hd [0] [(0, 0, 7)] :=
  piece_ok o4_good (s := 0xc0000040500000000) (by decide +kernel)
theorem o4_ok : o4.OK 0 0 :=
  ok_zero o4_good (P := [([0], [(0, 0, 7)])])
    (fa o4_0 <| fa_nil) (by decide +kernel)
theorem o4_win : Win1 82 88 1776 122320 o4 := ⟨⟨o4_good, rfl, rfl, o4_ok, by decide +kernel⟩, rfl, ⟨_, rfl⟩, by decide +kernel, by norm_num⟩

def o5 : Task := ⟨false, false, [.n], [.n],
  [0], [(88, 93, 7)], m1, 99335712⟩
theorem o5_good : o5.good := by decide +kernel
theorem o5_0 : o5.Hd [0] [(0, 0, 7)] :=
  piece_ok o5_good (s := 0x408000000040800000000000000000000000c0000040500000000) (by decide +kernel)
theorem o5_ok : o5.OK 0 0 :=
  ok_zero o5_good (P := [([0], [(0, 0, 7)])])
    (fa o5_0 <| fa_nil) (by decide +kernel)
theorem o5_win : Win1 88 93 1624 125734 o5 := ⟨⟨o5_good, rfl, rfl, o5_ok, by decide +kernel⟩, rfl, ⟨_, rfl⟩, by decide +kernel, by norm_num⟩

def o6 : Task := ⟨false, false, [.n], [.n],
  [0], [(93, 98, 7)], m1, 101509920⟩
theorem o6_good : o6.good := by decide +kernel
theorem o6_0 : o6.Hd [0] [(0, 0, 7)] :=
  piece_ok o6_good (s := 0x40800000000000000000000000000001f000004050000) (by decide +kernel)
theorem o6_ok : o6.OK 0 0 :=
  ok_zero o6_good (P := [([0], [(0, 0, 7)])])
    (fa o6_0 <| fa_nil) (by decide +kernel)
theorem o6_win : Win1 93 98 1498 128565 o6 := ⟨⟨o6_good, rfl, rfl, o6_ok, by decide +kernel⟩, rfl, ⟨_, rfl⟩, by decide +kernel, by norm_num⟩

def o7 : Task := ⟨false, false, [.n], [.n],
  [0], [(98, 103, 7)], m1, 103683360⟩
theorem o7_good : o7.good := by decide +kernel
theorem o7_0 : o7.Hd [0] [(0, 0, 7)] :=
  piece_ok o7_good (s := 0x40800000408000000000000000000000010000004050000000000) (by decide +kernel)
theorem o7_ok : o7.OK 0 0 :=
  ok_zero o7_good (P := [([0], [(0, 0, 7)])])
    (fa o7_0 <| fa_nil) (by decide +kernel)
theorem o7_win : Win1 98 103 1372 131395 o7 := ⟨⟨o7_good, rfl, rfl, o7_ok, by decide +kernel⟩, rfl, ⟨_, rfl⟩, by decide +kernel, by norm_num⟩

def o8 : Task := ⟨false, false, [.n], [.n],
  [0], [(103, 109, 7)], m1, 105805344⟩
theorem o8_good : o8.good := by decide +kernel
theorem o8_0 : o8.Hd [0] [(0, 0, 7)] :=
  piece_ok o8_good (s := 0x40800000004080000000000000000000000300000040500000000) (by decide +kernel)
theorem o8_ok : o8.OK 0 0 :=
  ok_zero o8_good (P := [([0], [(0, 0, 7)])])
    (fa o8_0 <| fa_nil) (by decide +kernel)
theorem o8_win : Win1 103 109 1249 134158 o8 := ⟨⟨o8_good, rfl, rfl, o8_ok, by decide +kernel⟩, rfl, ⟨_, rfl⟩, by decide +kernel, by norm_num⟩

def o9 : Task := ⟨false, false, [.n], [.n],
  [0], [(109, 117, 7)], m1, 108307488⟩
theorem o9_good : o9.good := by decide +kernel
theorem o9_0 : o9.Hd [0] [(0, 0, 7)] :=
  piece_ok o9_good (s := 0x40800000004080000000000000000000000007000000405000000) (by decide +kernel)
theorem o9_ok : o9.OK 0 0 :=
  ok_zero o9_good (P := [([0], [(0, 0, 7)])])
    (fa o9_0 <| fa_nil) (by decide +kernel)
theorem o9_win : Win1 109 117 1104 137416 o9 := ⟨⟨o9_good, rfl, rfl, o9_ok, by decide +kernel⟩, rfl, ⟨_, rfl⟩, by decide +kernel, by norm_num⟩

def o10 : Task := ⟨false, false, [.n], [.n],
  [0], [(117, 129, 8)], m1, 111499296⟩
theorem o10_good : o10.good := by decide +kernel
theorem o10_0 : o10.Hd [0] [(0, 0, 8)] :=
  piece_ok o10_good (s := 0x4080000000000000000000000000000000001ff000004050000) (by decide +kernel)
theorem o10_ok : o10.OK 0 0 :=
  ok_zero o10_good (P := [([0], [(0, 0, 8)])])
    (fa o10_0 <| fa_nil) (by decide +kernel)
theorem o10_win : Win1 117 129 919 141572 o10 := ⟨⟨o10_good, rfl, rfl, o10_ok, by decide +kernel⟩, rfl, ⟨_, rfl⟩, by decide +kernel, by norm_num⟩

def o11 : Task := ⟨false, false, [.n], [.n],
  [0], [(129, 155, 8)], m1, 115898400⟩
theorem o11_good : o11.good := by decide +kernel
theorem o11_0 : o11.Hd [0] [(0, 0, 8)] :=
  piece_ok o11_good (s := 0x408000004080000000408000000000000000000000f000000040500000000) (by decide +kernel)
theorem o11_ok : o11.OK 0 0 :=
  ok_zero o11_good (P := [([0], [(0, 0, 8)])])
    (fa o11_0 <| fa_nil) (by decide +kernel)
theorem o11_win : Win1 129 155 664 147300 o11 := ⟨⟨o11_good, rfl, rfl, o11_ok, by decide +kernel⟩, rfl, ⟨_, rfl⟩, by decide +kernel, by norm_num⟩

def o12 : Task := ⟨false, false, [.n], [.n],
  [0], [(155, 192, 8)], m1, 123265056⟩
theorem o12_good : o12.good := by decide +kernel
theorem o12_0 : o12.Hd [0] [(0, 0, 8)] :=
  piece_ok o12_good (s := 0x1ff00000004050000) (by decide +kernel)
theorem o12_ok : o12.OK 0 0 :=
  ok_zero o12_good (P := [([0], [(0, 0, 8)])])
    (fa o12_0 <| fa_nil) (by decide +kernel)
theorem o12_win : Win1 155 192 237 156892 o12 := ⟨⟨o12_good, rfl, rfl, o12_ok, by decide +kernel⟩, rfl, ⟨_, rfl⟩, by decide +kernel, by norm_num⟩

/-- The windows cover the angles from 0 to 45 degrees. -/
theorem exists_win1 {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 192) : ∃ lo hi red cap t, Win1 lo hi red cap t ∧ (lo : ℝ) ≤ y ∧ y ≤ hi := by
  rcases le_total y 52 with h2 | h2
  · exact ⟨_, _, _, _, _, o0_win, by simpa using h0, by exact_mod_cast h2⟩
  rcases le_total y 66 with h3 | h3
  · exact ⟨_, _, _, _, _, o1_win, by exact_mod_cast h2, by exact_mod_cast h3⟩
  rcases le_total y 75 with h4 | h4
  · exact ⟨_, _, _, _, _, o2_win, by exact_mod_cast h3, by exact_mod_cast h4⟩
  rcases le_total y 82 with h5 | h5
  · exact ⟨_, _, _, _, _, o3_win, by exact_mod_cast h4, by exact_mod_cast h5⟩
  rcases le_total y 88 with h6 | h6
  · exact ⟨_, _, _, _, _, o4_win, by exact_mod_cast h5, by exact_mod_cast h6⟩
  rcases le_total y 93 with h7 | h7
  · exact ⟨_, _, _, _, _, o5_win, by exact_mod_cast h6, by exact_mod_cast h7⟩
  rcases le_total y 98 with h8 | h8
  · exact ⟨_, _, _, _, _, o6_win, by exact_mod_cast h7, by exact_mod_cast h8⟩
  rcases le_total y 103 with h9 | h9
  · exact ⟨_, _, _, _, _, o7_win, by exact_mod_cast h8, by exact_mod_cast h9⟩
  rcases le_total y 109 with h10 | h10
  · exact ⟨_, _, _, _, _, o8_win, by exact_mod_cast h9, by exact_mod_cast h10⟩
  rcases le_total y 117 with h11 | h11
  · exact ⟨_, _, _, _, _, o9_win, by exact_mod_cast h10, by exact_mod_cast h11⟩
  rcases le_total y 129 with h12 | h12
  · exact ⟨_, _, _, _, _, o10_win, by exact_mod_cast h11, by exact_mod_cast h12⟩
  rcases le_total y 155 with h13 | h13
  · exact ⟨_, _, _, _, _, o11_win, by exact_mod_cast h12, by exact_mod_cast h13⟩
  exact ⟨_, _, _, _, _, o12_win, by exact_mod_cast h13, by exact_mod_cast h1⟩

end VirtualContact
