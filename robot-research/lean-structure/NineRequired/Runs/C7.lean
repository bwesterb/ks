import NineRequired.SignCheck

/-! # Row C of 027c, by kernel computation: the first two pairs have matrix 7 -/

set_option maxRecDepth 100000

namespace NineRequired

theorem rowC_ok700 : rowC 7 0 0 = true := by decide +kernel
theorem rowC_ok702 : rowC 7 0 2 = true := by decide +kernel
theorem rowC_ok710 : rowC 7 1 0 = true := by decide +kernel
theorem rowC_ok712 : rowC 7 1 2 = true := by decide +kernel

end NineRequired
