import AtMost36.Data38

/-! Kernel checks of the certificates in `Data38.lean`. -/

namespace AtMost36

theorem c1_fits : c1.Fits 0 := by decide +kernel
theorem c1_full : c1.Full 0 free := by decide +kernel
theorem c1_check : ∀ j < 11, c1.checkBase freeEx (c1.cl.getD j 0) = true := by decide +kernel
theorem c1_total : c1.total 0 < 2 * c1.R.h * 39 := by decide +kernel

theorem c3_fits : c3.Fits 2 := by decide +kernel
theorem c3_full : c3.Full 2 free := by decide +kernel
theorem c3_check : ∀ j < 11, c3.checkBase freeEx (c3.cl.getD j 0) = true := by decide +kernel
theorem c3_total : c3.total 2 < 2 * c3.R.h * 39 := by decide +kernel

theorem c4_fits : c4.Fits 3 := by decide +kernel
theorem c4_full : c4.Full 3 free := by decide +kernel
theorem c4_check : ∀ j < 11, c4.checkBase freeEx (c4.cl.getD j 0) = true := by decide +kernel
theorem c4_total : c4.total 3 < 2 * c4.R.h * 39 := by decide +kernel

end AtMost36
