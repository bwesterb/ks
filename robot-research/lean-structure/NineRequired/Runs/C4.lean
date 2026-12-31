import NineRequired.SignCheck

/-! # Row C of 027c, by kernel computation: the first two pairs have matrix 4 -/

set_option maxRecDepth 100000

namespace NineRequired

theorem rowC_ok400 : rowC 4 0 0 = true := by decide +kernel
theorem rowC_ok402 : rowC 4 0 2 = true := by decide +kernel
theorem rowC_ok410 : rowC 4 1 0 = true := by decide +kernel
theorem rowC_ok412 : rowC 4 1 2 = true := by decide +kernel

end NineRequired
