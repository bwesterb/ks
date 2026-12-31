import NineRequired.SignCheck

/-! # Row B of 027c, by kernel computation -/

set_option maxRecDepth 100000

namespace NineRequired

theorem rowB_ok4 : rowB 4 = true := by decide +kernel
theorem rowB_ok5 : rowB 5 = true := by decide +kernel
theorem rowB_ok6 : rowB 6 = true := by decide +kernel
theorem rowB_ok7 : rowB 7 = true := by decide +kernel
theorem rowB_ok8 : rowB 8 = true := by decide +kernel

end NineRequired
