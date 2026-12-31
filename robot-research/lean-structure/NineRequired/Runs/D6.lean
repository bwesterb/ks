import NineRequired.SignCheck

/-! # Row D of 027c, by kernel computation: the first two pairs have matrix 6 -/

set_option maxRecDepth 100000

namespace NineRequired

theorem rowD_ok6400 : rowD 6 4 0 0 = true := by decide +kernel
theorem rowD_ok6402 : rowD 6 4 0 2 = true := by decide +kernel
theorem rowD_ok6410 : rowD 6 4 1 0 = true := by decide +kernel
theorem rowD_ok6412 : rowD 6 4 1 2 = true := by decide +kernel
theorem rowD_ok6500 : rowD 6 5 0 0 = true := by decide +kernel
theorem rowD_ok6502 : rowD 6 5 0 2 = true := by decide +kernel
theorem rowD_ok6510 : rowD 6 5 1 0 = true := by decide +kernel
theorem rowD_ok6512 : rowD 6 5 1 2 = true := by decide +kernel
theorem rowD_ok6600 : rowD 6 6 0 0 = true := by decide +kernel
theorem rowD_ok6602 : rowD 6 6 0 2 = true := by decide +kernel
theorem rowD_ok6610 : rowD 6 6 1 0 = true := by decide +kernel
theorem rowD_ok6612 : rowD 6 6 1 2 = true := by decide +kernel
theorem rowD_ok6700 : rowD 6 7 0 0 = true := by decide +kernel
theorem rowD_ok6702 : rowD 6 7 0 2 = true := by decide +kernel
theorem rowD_ok6710 : rowD 6 7 1 0 = true := by decide +kernel
theorem rowD_ok6712 : rowD 6 7 1 2 = true := by decide +kernel
theorem rowD_ok6800 : rowD 6 8 0 0 = true := by decide +kernel
theorem rowD_ok6802 : rowD 6 8 0 2 = true := by decide +kernel
theorem rowD_ok6810 : rowD 6 8 1 0 = true := by decide +kernel
theorem rowD_ok6812 : rowD 6 8 1 2 = true := by decide +kernel

end NineRequired
