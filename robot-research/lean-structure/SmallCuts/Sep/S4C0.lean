import SmallCuts.Equal
import ThreeTerminals.Data.T4

/-! Written by num/sep.py. -/

set_option maxRecDepth 100000

namespace SmallCuts
open ThreeTerminals

def e4_0 : List (List ℕ × List ℕ) := [
  ([], []),
  ([], [])]

theorem s4_0 : sepList t4 1 4 0 e4_0 = true := by decide +kernel

end SmallCuts
