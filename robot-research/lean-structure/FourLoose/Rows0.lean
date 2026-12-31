import FourLoose.Tab0
import FourLoose.Generic

/-! The checks of the rows of part I for `u³ - u - 1 ≠ 0`. -/

set_option maxRecDepth 100000

namespace FourLoose

theorem rows0_ok : rowsB (fun i k => Nat.testBit (am i) k) refG R0 hit0 sel0 tt0 lt0 = true := by decide +kernel

end FourLoose
