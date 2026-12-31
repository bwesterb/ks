import ThreeTerminals.Data.T4

set_option maxRecDepth 100000

namespace ThreeTerminals

def d4_0 : List (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ)) := [
  ([0x10000000000001320, 0x10000000000002310, 0x10000000000003210], [], [], []),
  ([], [], [], [])]

theorem c4_0 : listOK t4 1 2 4 0 d4_0 = true := by decide +kernel

end ThreeTerminals
