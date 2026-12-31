import ThreeTerminals.Data.T2

set_option maxRecDepth 100000

namespace ThreeTerminals

def d2_0 : List (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ)) := [
  ([], [], [], [])]

theorem c2_0 : listOK t2 0 1 2 0 d2_0 = true := by decide +kernel

end ThreeTerminals
