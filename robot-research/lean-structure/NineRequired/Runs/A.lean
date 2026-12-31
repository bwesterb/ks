import NineRequired.SignCheck

/-! # Row A of 027c, by kernel computation -/

set_option maxRecDepth 100000

namespace NineRequired

theorem rowA_ok : rowA = true := by decide +kernel

end NineRequired
