import FourLoose.Tab1
import FourLoose.Generic

/-! The checks of the rows of part I at the root of `u³ - u - 1`. -/

set_option maxRecDepth 100000

namespace FourLoose

/-- The two types that belong to part II. -/
def banP : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(2, 1, 4, 9, 14), (2, 0, 3, 12, 13)]

theorem rows1_ok : rowsB (sure [(15, 16)]) (refB datP.P banP) R1 hit1 sel1 tt1 lt1 = true := by decide +kernel

end FourLoose
