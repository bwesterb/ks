import ThreeTerminals.Data.T5

set_option maxRecDepth 100000

namespace ThreeTerminals

def d5_0 : List (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ)) := [
  ([0x10000000000021430, 0x10000000000031420, 0x10000000000032410, 0x10000000000041320, 0x10000000000042310, 0x10000000000043210], [], [], []),
  ([0x20000000000043102, 0x20000000000043201, 0x20000000000043210], [], [], []),
  ([], [7, 25], [], [])]

theorem c5_0 : listOK t5 2 3 5 0 d5_0 = true := by decide +kernel

end ThreeTerminals
