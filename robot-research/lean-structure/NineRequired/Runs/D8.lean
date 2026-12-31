import NineRequired.SignCheck

/-! # Row D of 027c, by kernel computation: the first two pairs have matrix 8 -/

set_option maxRecDepth 100000

namespace NineRequired

theorem rowD_ok8400 : rowD 8 4 0 0 = true := by decide +kernel
theorem rowD_ok8402 : rowD 8 4 0 2 = true := by decide +kernel
theorem rowD_ok8410 : rowD 8 4 1 0 = true := by decide +kernel
theorem rowD_ok8412 : rowD 8 4 1 2 = true := by decide +kernel
theorem rowD_ok8500 : rowD 8 5 0 0 = true := by decide +kernel
theorem rowD_ok8502 : rowD 8 5 0 2 = true := by decide +kernel
theorem rowD_ok8510 : rowD 8 5 1 0 = true := by decide +kernel
theorem rowD_ok8512 : rowD 8 5 1 2 = true := by decide +kernel
theorem rowD_ok8600 : rowD 8 6 0 0 = true := by decide +kernel
theorem rowD_ok8602 : rowD 8 6 0 2 = true := by decide +kernel
theorem rowD_ok8610 : rowD 8 6 1 0 = true := by decide +kernel
theorem rowD_ok8612 : rowD 8 6 1 2 = true := by decide +kernel
theorem rowD_ok8700 : rowD 8 7 0 0 = true := by decide +kernel
theorem rowD_ok8702 : rowD 8 7 0 2 = true := by decide +kernel
theorem rowD_ok8710 : rowD 8 7 1 0 = true := by decide +kernel
theorem rowD_ok8712 : rowD 8 7 1 2 = true := by decide +kernel
theorem rowD_ok8800 : rowD 8 8 0 0 = true := by decide +kernel
theorem rowD_ok8802 : rowD 8 8 0 2 = true := by decide +kernel
theorem rowD_ok8810 : rowD 8 8 1 0 = true := by decide +kernel
theorem rowD_ok8812 : rowD 8 8 1 2 = true := by decide +kernel

end NineRequired
