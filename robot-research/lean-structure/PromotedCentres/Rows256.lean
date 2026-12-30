import PromotedCentres.Rows256a
import PromotedCentres.Rows256b
import PromotedCentres.Rows256c
import PromotedCentres.Rows256d
import PromotedCentres.Rows256e

/-! All distances for 256 steps -/

namespace PromotedCentres

open WeightedWinners

set_option maxRecDepth 100000

theorem s_all : ∀ d ≤ 64, ∃ r, row1 256 4498750 3 fM256 (fM256.drop (128 - d)) fA256 r = true := by
  intro d hd
  interval_cases d
  · exact ⟨_, s0_ok⟩
  · exact ⟨_, s1_ok⟩
  · exact ⟨_, s2_ok⟩
  · exact ⟨_, s3_ok⟩
  · exact ⟨_, s4_ok⟩
  · exact ⟨_, s5_ok⟩
  · exact ⟨_, s6_ok⟩
  · exact ⟨_, s7_ok⟩
  · exact ⟨_, s8_ok⟩
  · exact ⟨_, s9_ok⟩
  · exact ⟨_, s10_ok⟩
  · exact ⟨_, s11_ok⟩
  · exact ⟨_, s12_ok⟩
  · exact ⟨_, s13_ok⟩
  · exact ⟨_, s14_ok⟩
  · exact ⟨_, s15_ok⟩
  · exact ⟨_, s16_ok⟩
  · exact ⟨_, s17_ok⟩
  · exact ⟨_, s18_ok⟩
  · exact ⟨_, s19_ok⟩
  · exact ⟨_, s20_ok⟩
  · exact ⟨_, s21_ok⟩
  · exact ⟨_, s22_ok⟩
  · exact ⟨_, s23_ok⟩
  · exact ⟨_, s24_ok⟩
  · exact ⟨_, s25_ok⟩
  · exact ⟨_, s26_ok⟩
  · exact ⟨_, s27_ok⟩
  · exact ⟨_, s28_ok⟩
  · exact ⟨_, s29_ok⟩
  · exact ⟨_, s30_ok⟩
  · exact ⟨_, s31_ok⟩
  · exact ⟨_, s32_ok⟩
  · exact ⟨_, s33_ok⟩
  · exact ⟨_, s34_ok⟩
  · exact ⟨_, s35_ok⟩
  · exact ⟨_, s36_ok⟩
  · exact ⟨_, s37_ok⟩
  · exact ⟨_, s38_ok⟩
  · exact ⟨_, s39_ok⟩
  · exact ⟨_, s40_ok⟩
  · exact ⟨_, s41_ok⟩
  · exact ⟨_, s42_ok⟩
  · exact ⟨_, s43_ok⟩
  · exact ⟨_, s44_ok⟩
  · exact ⟨_, s45_ok⟩
  · exact ⟨_, s46_ok⟩
  · exact ⟨_, s47_ok⟩
  · exact ⟨_, s48_ok⟩
  · exact ⟨_, s49_ok⟩
  · exact ⟨_, s50_ok⟩
  · exact ⟨_, s51_ok⟩
  · exact ⟨_, s52_ok⟩
  · exact ⟨_, s53_ok⟩
  · exact ⟨_, s54_ok⟩
  · exact ⟨_, s55_ok⟩
  · exact ⟨_, s56_ok⟩
  · exact ⟨_, s57_ok⟩
  · exact ⟨_, s58_ok⟩
  · exact ⟨_, s59_ok⟩
  · exact ⟨_, s60_ok⟩
  · exact ⟨_, s61_ok⟩
  · exact ⟨_, s62_ok⟩
  · exact ⟨_, s63_ok⟩
  · exact ⟨_, s64_ok⟩

end PromotedCentres
