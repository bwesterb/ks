import SmallCuts.Equal
import ThreeTerminals.Data.T5

/-! Written by num/sep.py. -/

set_option maxRecDepth 100000

namespace SmallCuts
open ThreeTerminals

def e5_0 : List (List ℕ × List ℕ) := [
  ([], []),
  ([], []),
  ([7, 25], [10, 12, 1])]

theorem s5_0 : sepList t5 2 5 0 e5_0 = true := by decide +kernel

end SmallCuts
