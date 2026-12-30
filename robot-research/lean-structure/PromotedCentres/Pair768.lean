import PromotedCentres.Chunk
import PromotedCentres.Net768

/-! Two ordinary blockers at a wing: the certificate `w2` for the 385 positions. -/

namespace PromotedCentres

open WeightedWinners

set_option maxRecDepth 100000

theorem pair_0 : tails w2.1 w2.2 55 ((fB768.drop 384).drop (55 * 0)) = true := by decide +kernel

theorem pair_1 : tails w2.1 w2.2 55 ((fB768.drop 384).drop (55 * 1)) = true := by decide +kernel

theorem pair_2 : tails w2.1 w2.2 55 ((fB768.drop 384).drop (55 * 2)) = true := by decide +kernel

theorem pair_3 : tails w2.1 w2.2 55 ((fB768.drop 384).drop (55 * 3)) = true := by decide +kernel

theorem pair_4 : tails w2.1 w2.2 55 ((fB768.drop 384).drop (55 * 4)) = true := by decide +kernel

theorem pair_5 : tails w2.1 w2.2 55 ((fB768.drop 384).drop (55 * 5)) = true := by decide +kernel

theorem pair_6 : tails w2.1 w2.2 55 ((fB768.drop 384).drop (55 * 6)) = true := by decide +kernel

theorem pair : tails w2.1 w2.2 385 (fB768.drop 384) = true := by
  refine tails_chunks (g := 55) 7 _ _ (by norm_num) fun c hc => ?_
  interval_cases c
  · exact pair_0
  · exact pair_1
  · exact pair_2
  · exact pair_3
  · exact pair_4
  · exact pair_5
  · exact pair_6

end PromotedCentres
