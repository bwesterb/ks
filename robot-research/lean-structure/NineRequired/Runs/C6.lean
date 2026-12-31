import NineRequired.SignCheck

/-! # Row C of 027c, by kernel computation: the first two pairs have matrix 6 -/

set_option maxRecDepth 100000

namespace NineRequired

theorem rowC_ok600 : rowC 6 0 0 = true := by decide +kernel
theorem rowC_ok602 : rowC 6 0 2 = true := by decide +kernel
theorem rowC_ok610 : rowC 6 1 0 = true := by decide +kernel
theorem rowC_ok612 : rowC 6 1 2 = true := by decide +kernel

end NineRequired
