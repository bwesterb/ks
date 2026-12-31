import NineRequired.SignCheck

/-! # Row D of 027c, by kernel computation: the first two pairs have matrix 7 -/

set_option maxRecDepth 100000

namespace NineRequired

theorem rowD_ok7400 : rowD 7 4 0 0 = true := by decide +kernel
theorem rowD_ok7402 : rowD 7 4 0 2 = true := by decide +kernel
theorem rowD_ok7410 : rowD 7 4 1 0 = true := by decide +kernel
theorem rowD_ok7412 : rowD 7 4 1 2 = true := by decide +kernel
theorem rowD_ok7500 : rowD 7 5 0 0 = true := by decide +kernel
theorem rowD_ok7502 : rowD 7 5 0 2 = true := by decide +kernel
theorem rowD_ok7510 : rowD 7 5 1 0 = true := by decide +kernel
theorem rowD_ok7512 : rowD 7 5 1 2 = true := by decide +kernel
theorem rowD_ok7600 : rowD 7 6 0 0 = true := by decide +kernel
theorem rowD_ok7602 : rowD 7 6 0 2 = true := by decide +kernel
theorem rowD_ok7610 : rowD 7 6 1 0 = true := by decide +kernel
theorem rowD_ok7612 : rowD 7 6 1 2 = true := by decide +kernel
theorem rowD_ok7700 : rowD 7 7 0 0 = true := by decide +kernel
theorem rowD_ok7702 : rowD 7 7 0 2 = true := by decide +kernel
theorem rowD_ok7710 : rowD 7 7 1 0 = true := by decide +kernel
theorem rowD_ok7712 : rowD 7 7 1 2 = true := by decide +kernel
theorem rowD_ok7800 : rowD 7 8 0 0 = true := by decide +kernel
theorem rowD_ok7802 : rowD 7 8 0 2 = true := by decide +kernel
theorem rowD_ok7810 : rowD 7 8 1 0 = true := by decide +kernel
theorem rowD_ok7812 : rowD 7 8 1 2 = true := by decide +kernel

end NineRequired
