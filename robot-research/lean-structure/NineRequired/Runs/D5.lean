import NineRequired.SignCheck

/-! # Row D of 027c, by kernel computation: the first two pairs have matrix 5 -/

set_option maxRecDepth 100000

namespace NineRequired

theorem rowD_ok5400 : rowD 5 4 0 0 = true := by decide +kernel
theorem rowD_ok5402 : rowD 5 4 0 2 = true := by decide +kernel
theorem rowD_ok5410 : rowD 5 4 1 0 = true := by decide +kernel
theorem rowD_ok5412 : rowD 5 4 1 2 = true := by decide +kernel
theorem rowD_ok5500 : rowD 5 5 0 0 = true := by decide +kernel
theorem rowD_ok5502 : rowD 5 5 0 2 = true := by decide +kernel
theorem rowD_ok5510 : rowD 5 5 1 0 = true := by decide +kernel
theorem rowD_ok5512 : rowD 5 5 1 2 = true := by decide +kernel
theorem rowD_ok5600 : rowD 5 6 0 0 = true := by decide +kernel
theorem rowD_ok5602 : rowD 5 6 0 2 = true := by decide +kernel
theorem rowD_ok5610 : rowD 5 6 1 0 = true := by decide +kernel
theorem rowD_ok5612 : rowD 5 6 1 2 = true := by decide +kernel
theorem rowD_ok5700 : rowD 5 7 0 0 = true := by decide +kernel
theorem rowD_ok5702 : rowD 5 7 0 2 = true := by decide +kernel
theorem rowD_ok5710 : rowD 5 7 1 0 = true := by decide +kernel
theorem rowD_ok5712 : rowD 5 7 1 2 = true := by decide +kernel
theorem rowD_ok5800 : rowD 5 8 0 0 = true := by decide +kernel
theorem rowD_ok5802 : rowD 5 8 0 2 = true := by decide +kernel
theorem rowD_ok5810 : rowD 5 8 1 0 = true := by decide +kernel
theorem rowD_ok5812 : rowD 5 8 1 2 = true := by decide +kernel

end NineRequired
