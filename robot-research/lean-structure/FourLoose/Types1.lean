import FourLoose.TypesDef

/-! The check of the certificates, part 1. -/

namespace FourLoose

theorem cr_ok9 : crB (2, 12) cr9 = true := by decide +kernel
theorem cr_ok10 : crB (2, 15) cr10 = true := by decide +kernel
theorem cr_ok11 : crB (2, 16) cr11 = true := by decide +kernel
theorem cr_ok12 : crB (3, 11) cr12 = true := by decide +kernel
theorem cr_ok13 : crB (3, 14) cr13 = true := by decide +kernel
theorem cr_ok14 : crB (3, 16) cr14 = true := by decide +kernel
theorem cr_ok15 : crB (4, 5) cr15 = true := by decide +kernel
theorem cr_ok16 : crB (4, 13) cr16 = true := by decide +kernel
theorem cr_ok17 : crB (5, 7) cr17 = true := by decide +kernel

end FourLoose
