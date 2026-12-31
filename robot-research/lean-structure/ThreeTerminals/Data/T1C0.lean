import ThreeTerminals.Data.T1

set_option maxRecDepth 100000

namespace ThreeTerminals

def d1_0 : List (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ)) := [
  ([], [], [], [])]

theorem c1_0 : listOK t1 0 1 1 0 d1_0 = true := by decide +kernel

end ThreeTerminals
