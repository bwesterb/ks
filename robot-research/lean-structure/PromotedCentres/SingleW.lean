import PromotedCentres.Chunk
import PromotedCentres.Net1536

/-! A wing and one ordinary blocker, 769 distances -/

namespace PromotedCentres

open WeightedWinners

set_option maxRecDepth 100000

theorem singleW_0 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 0)) ((penW.reverse.drop (48 * 0)).take 48) = true := by decide +kernel

theorem singleW_1 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 1)) ((penW.reverse.drop (48 * 1)).take 48) = true := by decide +kernel

theorem singleW_2 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 2)) ((penW.reverse.drop (48 * 2)).take 48) = true := by decide +kernel

theorem singleW_3 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 3)) ((penW.reverse.drop (48 * 3)).take 48) = true := by decide +kernel

theorem singleW_4 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 4)) ((penW.reverse.drop (48 * 4)).take 48) = true := by decide +kernel

theorem singleW_5 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 5)) ((penW.reverse.drop (48 * 5)).take 48) = true := by decide +kernel

theorem singleW_6 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 6)) ((penW.reverse.drop (48 * 6)).take 48) = true := by decide +kernel

theorem singleW_7 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 7)) ((penW.reverse.drop (48 * 7)).take 48) = true := by decide +kernel

theorem singleW_8 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 8)) ((penW.reverse.drop (48 * 8)).take 48) = true := by decide +kernel

theorem singleW_9 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 9)) ((penW.reverse.drop (48 * 9)).take 48) = true := by decide +kernel

theorem singleW_10 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 10)) ((penW.reverse.drop (48 * 10)).take 48) = true := by decide +kernel

theorem singleW_11 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 11)) ((penW.reverse.drop (48 * 11)).take 48) = true := by decide +kernel

theorem singleW_12 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 12)) ((penW.reverse.drop (48 * 12)).take 48) = true := by decide +kernel

theorem singleW_13 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 13)) ((penW.reverse.drop (48 * 13)).take 48) = true := by decide +kernel

theorem singleW_14 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 14)) ((penW.reverse.drop (48 * 14)).take 48) = true := by decide +kernel

theorem singleW_15 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 15)) ((penW.reverse.drop (48 * 15)).take 48) = true := by decide +kernel

theorem singleW_16 : singles 1536 1312085 fW1536 ((fB1536.drop 768).drop (48 * 16)) ((penW.reverse.drop (48 * 16)).take 48) = true := by decide +kernel

theorem singleW : singles 1536 1312085 fW1536 (fB1536.drop 768) penW.reverse = true := by
  refine singles_chunks (g := 48) 17 _ _ (by decide +kernel) fun c hc => ?_
  interval_cases c
  · exact singleW_0
  · exact singleW_1
  · exact singleW_2
  · exact singleW_3
  · exact singleW_4
  · exact singleW_5
  · exact singleW_6
  · exact singleW_7
  · exact singleW_8
  · exact singleW_9
  · exact singleW_10
  · exact singleW_11
  · exact singleW_12
  · exact singleW_13
  · exact singleW_14
  · exact singleW_15
  · exact singleW_16

end PromotedCentres
