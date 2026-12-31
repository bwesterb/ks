import ThreeTerminals.Data.T3

set_option maxRecDepth 100000

namespace ThreeTerminals

def d3_0 : List (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ)) := [
  ([0x10000000000000210], [], [], []),
  ([], [7], [], [])]

theorem c3_0 : listOK t3 1 2 3 0 d3_0 = true := by decide +kernel

end ThreeTerminals
