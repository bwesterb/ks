import NineRequired.SignCheck

/-! # Row D of 027c, by kernel computation: the first two pairs have matrix 4 -/

set_option maxRecDepth 100000

namespace NineRequired

theorem rowD_ok4400 : rowD 4 4 0 0 = true := by decide +kernel
theorem rowD_ok4402 : rowD 4 4 0 2 = true := by decide +kernel
theorem rowD_ok4410 : rowD 4 4 1 0 = true := by decide +kernel
theorem rowD_ok4412 : rowD 4 4 1 2 = true := by decide +kernel
theorem rowD_ok4500 : rowD 4 5 0 0 = true := by decide +kernel
theorem rowD_ok4502 : rowD 4 5 0 2 = true := by decide +kernel
theorem rowD_ok4510 : rowD 4 5 1 0 = true := by decide +kernel
theorem rowD_ok4512 : rowD 4 5 1 2 = true := by decide +kernel
theorem rowD_ok4600 : rowD 4 6 0 0 = true := by decide +kernel
theorem rowD_ok4602 : rowD 4 6 0 2 = true := by decide +kernel
theorem rowD_ok4610 : rowD 4 6 1 0 = true := by decide +kernel
theorem rowD_ok4612 : rowD 4 6 1 2 = true := by decide +kernel
theorem rowD_ok4700 : rowD 4 7 0 0 = true := by decide +kernel
theorem rowD_ok4702 : rowD 4 7 0 2 = true := by decide +kernel
theorem rowD_ok4710 : rowD 4 7 1 0 = true := by decide +kernel
theorem rowD_ok4712 : rowD 4 7 1 2 = true := by decide +kernel
theorem rowD_ok4800 : rowD 4 8 0 0 = true := by decide +kernel
theorem rowD_ok4802 : rowD 4 8 0 2 = true := by decide +kernel
theorem rowD_ok4810 : rowD 4 8 1 0 = true := by decide +kernel
theorem rowD_ok4812 : rowD 4 8 1 2 = true := by decide +kernel

end NineRequired
