import PromotedCentres.Chunk
import PromotedCentres.Net1536

/-! A wing and one centre as blocker, 769 distances -/

namespace PromotedCentres

open WeightedWinners

set_option maxRecDepth 100000

theorem singleC_0 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 0)) ((penC.reverse.drop (48 * 0)).take 48) = true := by decide +kernel

theorem singleC_1 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 1)) ((penC.reverse.drop (48 * 1)).take 48) = true := by decide +kernel

theorem singleC_2 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 2)) ((penC.reverse.drop (48 * 2)).take 48) = true := by decide +kernel

theorem singleC_3 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 3)) ((penC.reverse.drop (48 * 3)).take 48) = true := by decide +kernel

theorem singleC_4 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 4)) ((penC.reverse.drop (48 * 4)).take 48) = true := by decide +kernel

theorem singleC_5 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 5)) ((penC.reverse.drop (48 * 5)).take 48) = true := by decide +kernel

theorem singleC_6 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 6)) ((penC.reverse.drop (48 * 6)).take 48) = true := by decide +kernel

theorem singleC_7 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 7)) ((penC.reverse.drop (48 * 7)).take 48) = true := by decide +kernel

theorem singleC_8 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 8)) ((penC.reverse.drop (48 * 8)).take 48) = true := by decide +kernel

theorem singleC_9 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 9)) ((penC.reverse.drop (48 * 9)).take 48) = true := by decide +kernel

theorem singleC_10 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 10)) ((penC.reverse.drop (48 * 10)).take 48) = true := by decide +kernel

theorem singleC_11 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 11)) ((penC.reverse.drop (48 * 11)).take 48) = true := by decide +kernel

theorem singleC_12 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 12)) ((penC.reverse.drop (48 * 12)).take 48) = true := by decide +kernel

theorem singleC_13 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 13)) ((penC.reverse.drop (48 * 13)).take 48) = true := by decide +kernel

theorem singleC_14 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 14)) ((penC.reverse.drop (48 * 14)).take 48) = true := by decide +kernel

theorem singleC_15 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 15)) ((penC.reverse.drop (48 * 15)).take 48) = true := by decide +kernel

theorem singleC_16 : singles 1536 2155905 fW1536 ((fC1536.drop 768).drop (48 * 16)) ((penC.reverse.drop (48 * 16)).take 48) = true := by decide +kernel

theorem singleC : singles 1536 2155905 fW1536 (fC1536.drop 768) penC.reverse = true := by
  refine singles_chunks (g := 48) 17 _ _ (by decide +kernel) fun c hc => ?_
  interval_cases c
  · exact singleC_0
  · exact singleC_1
  · exact singleC_2
  · exact singleC_3
  · exact singleC_4
  · exact singleC_5
  · exact singleC_6
  · exact singleC_7
  · exact singleC_8
  · exact singleC_9
  · exact singleC_10
  · exact singleC_11
  · exact singleC_12
  · exact singleC_13
  · exact singleC_14
  · exact singleC_15
  · exact singleC_16

end PromotedCentres
