import SmallCuts.Equal
import ThreeTerminals.Data.T7

/-! Written by num/sep.py. -/

set_option maxRecDepth 100000

namespace SmallCuts
open ThreeTerminals

def e7_0 : List (List ℕ × List ℕ) := [
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([7, 25, 97], [42, 76, 82]),
  ([7, 25, 98], [44, 84, 65, 33])]

theorem s7_0 : sepList t7 3 7 0 e7_0 = true := by decide +kernel

end SmallCuts
