import SmallCuts.Equal
import ThreeTerminals.Data.T3

/-! Written by num/sep.py. -/

set_option maxRecDepth 100000

namespace SmallCuts
open ThreeTerminals

def e3_0 : List (List ℕ × List ℕ) := [
  ([], []),
  ([7], [1, 2])]

theorem s3_0 : sepList t3 1 3 0 e3_0 = true := by decide +kernel

end SmallCuts
