import FourLoose.TypesDef

/-! The check of the certificates, part 0. -/

namespace FourLoose

theorem cr_ok0 : crB (0, 3) cr0 = true := by decide +kernel
theorem cr_ok1 : crB (0, 4) cr1 = true := by decide +kernel
theorem cr_ok2 : crB (0, 8) cr2 = true := by decide +kernel
theorem cr_ok3 : crB (0, 14) cr3 = true := by decide +kernel
theorem cr_ok4 : crB (1, 4) cr4 = true := by decide +kernel
theorem cr_ok5 : crB (1, 10) cr5 = true := by decide +kernel
theorem cr_ok6 : crB (1, 13) cr6 = true := by decide +kernel
theorem cr_ok7 : crB (1, 15) cr7 = true := by decide +kernel
theorem cr_ok8 : crB (2, 9) cr8 = true := by decide +kernel

end FourLoose
