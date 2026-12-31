import SmallCuts.Equal
import ThreeTerminals.Data.T8

/-! Written by num/sep.py. -/

set_option maxRecDepth 100000

namespace SmallCuts
open ThreeTerminals

def e8_0 : List (List ℕ × List ℕ) := [
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([], []),
  ([7, 25, 224], [42, 76, 82, 65]),
  ([7, 25, 224], [42, 76, 82, 65]),
  ([7, 25, 224], [74, 44, 84, 65]),
  ([7, 25, 224], [138, 44, 148, 33])]

theorem s8_0 : sepList t8 4 8 0 e8_0 = true := by decide +kernel

end SmallCuts
