import AtMost36.Data38

/-! Kernel checks of the certificates in `Data38.lean`. -/

namespace AtMost36

theorem c2b_fits : c2b.Fits 1 := by decide +kernel
theorem c2b_full : c2b.Full 1 noCC := by decide +kernel
theorem c2b_check : ∀ j < 11, c2b.checkBase high (c2b.cl.getD j 0) = true := by decide +kernel
theorem c2b_total : c2b.total 1 < 2 * c2b.R.h * 39 := by decide +kernel

theorem c2c_fits : c2c.Fits 1 := by decide +kernel
theorem c2c_full : c2c.Full 1 oneCC := by decide +kernel
theorem c2c_check : ∀ j < 11, c2c.checkBase oneQ (c2c.cl.getD j 0) = true := by decide +kernel
theorem c2c_total : c2c.total 1 < 2 * c2c.R.h * 39 := by decide +kernel

end AtMost36
