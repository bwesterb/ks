import NineRequired.SignCheck

/-! # Row C of 027c, by kernel computation: the first two pairs have matrix 8 -/

set_option maxRecDepth 100000

namespace NineRequired

theorem rowC_ok800 : rowC 8 0 0 = true := by decide +kernel
theorem rowC_ok802 : rowC 8 0 2 = true := by decide +kernel
theorem rowC_ok810 : rowC 8 1 0 = true := by decide +kernel
theorem rowC_ok812 : rowC 8 1 2 = true := by decide +kernel

end NineRequired
