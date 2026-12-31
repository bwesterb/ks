import SmallCuts.Equal
import ThreeTerminals.Data.T6

/-! Written by num/sep.py. -/

set_option maxRecDepth 100000

namespace SmallCuts
open ThreeTerminals

def e6_0 : List (List ℕ × List ℕ) := [
  ([], []),
  ([], []),
  ([], []),
  ([7, 56], [33, 34, 36, 9]),
  ([7, 56], [33, 34, 36, 10])]

theorem s6_0 : sepList t6 3 6 0 e6_0 = true := by decide +kernel

end SmallCuts
