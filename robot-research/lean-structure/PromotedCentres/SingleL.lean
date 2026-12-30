import PromotedCentres.Chunk
import PromotedCentres.Net1536

/-! A loose ray and one centre as blocker, 769 distances -/

namespace PromotedCentres

open WeightedWinners

set_option maxRecDepth 100000

theorem singleL_0 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 0)) (((List.replicate 769 0).reverse.drop (48 * 0)).take 48) = true := by decide +kernel

theorem singleL_1 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 1)) (((List.replicate 769 0).reverse.drop (48 * 1)).take 48) = true := by decide +kernel

theorem singleL_2 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 2)) (((List.replicate 769 0).reverse.drop (48 * 2)).take 48) = true := by decide +kernel

theorem singleL_3 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 3)) (((List.replicate 769 0).reverse.drop (48 * 3)).take 48) = true := by decide +kernel

theorem singleL_4 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 4)) (((List.replicate 769 0).reverse.drop (48 * 4)).take 48) = true := by decide +kernel

theorem singleL_5 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 5)) (((List.replicate 769 0).reverse.drop (48 * 5)).take 48) = true := by decide +kernel

theorem singleL_6 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 6)) (((List.replicate 769 0).reverse.drop (48 * 6)).take 48) = true := by decide +kernel

theorem singleL_7 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 7)) (((List.replicate 769 0).reverse.drop (48 * 7)).take 48) = true := by decide +kernel

theorem singleL_8 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 8)) (((List.replicate 769 0).reverse.drop (48 * 8)).take 48) = true := by decide +kernel

theorem singleL_9 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 9)) (((List.replicate 769 0).reverse.drop (48 * 9)).take 48) = true := by decide +kernel

theorem singleL_10 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 10)) (((List.replicate 769 0).reverse.drop (48 * 10)).take 48) = true := by decide +kernel

theorem singleL_11 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 11)) (((List.replicate 769 0).reverse.drop (48 * 11)).take 48) = true := by decide +kernel

theorem singleL_12 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 12)) (((List.replicate 769 0).reverse.drop (48 * 12)).take 48) = true := by decide +kernel

theorem singleL_13 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 13)) (((List.replicate 769 0).reverse.drop (48 * 13)).take 48) = true := by decide +kernel

theorem singleL_14 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 14)) (((List.replicate 769 0).reverse.drop (48 * 14)).take 48) = true := by decide +kernel

theorem singleL_15 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 15)) (((List.replicate 769 0).reverse.drop (48 * 15)).take 48) = true := by decide +kernel

theorem singleL_16 : singles 1536 2462420 fL1536 ((fC1536.drop 768).drop (48 * 16)) (((List.replicate 769 0).reverse.drop (48 * 16)).take 48) = true := by decide +kernel

theorem singleL : singles 1536 2462420 fL1536 (fC1536.drop 768) (List.replicate 769 0).reverse = true := by
  refine singles_chunks (g := 48) 17 _ _ (by decide +kernel) fun c hc => ?_
  interval_cases c
  · exact singleL_0
  · exact singleL_1
  · exact singleL_2
  · exact singleL_3
  · exact singleL_4
  · exact singleL_5
  · exact singleL_6
  · exact singleL_7
  · exact singleL_8
  · exact singleL_9
  · exact singleL_10
  · exact singleL_11
  · exact singleL_12
  · exact singleL_13
  · exact singleL_14
  · exact singleL_15
  · exact singleL_16

end PromotedCentres
