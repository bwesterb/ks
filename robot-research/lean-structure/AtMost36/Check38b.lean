import AtMost36.Data38

/-! Kernel checks of the certificates in `Data38.lean`. -/

namespace AtMost36

theorem c5_fits : c5.Fits 4 := by decide +kernel
theorem c5_full : c5.Full 4 free := by decide +kernel
theorem c5_check : ∀ j < 11, c5.checkBase freeEx (c5.cl.getD j 0) = true := by decide +kernel
theorem c5_total : c5.total 4 < 2 * c5.R.h * 39 := by decide +kernel

theorem c2a_fits : c2a.Fits 1 := by decide +kernel
theorem c2a_full : c2a.Full 1 noCC := by decide +kernel
theorem c2a_check : ∀ j < 11, c2a.checkBase low (c2a.cl.getD j 0) = true := by decide +kernel
theorem c2a_total : c2a.total 1 < 2 * c2a.R.h * 39 := by decide +kernel

end AtMost36
