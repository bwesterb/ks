import NineRequired.SignCheck

/-! # Row C of 027c, by kernel computation: the first two pairs have matrix 5 -/

set_option maxRecDepth 100000

namespace NineRequired

theorem rowC_ok500 : rowC 5 0 0 = true := by decide +kernel
theorem rowC_ok502 : rowC 5 0 2 = true := by decide +kernel
theorem rowC_ok510 : rowC 5 1 0 = true := by decide +kernel
theorem rowC_ok512 : rowC 5 1 2 = true := by decide +kernel

end NineRequired
