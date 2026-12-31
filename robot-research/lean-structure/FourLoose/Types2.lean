import FourLoose.TypesDef

/-! The check of the certificates, part 2. -/

namespace FourLoose

theorem cr_ok18 : crB (5, 8) cr18 = true := by decide +kernel
theorem cr_ok19 : crB (5, 12) cr19 = true := by decide +kernel
theorem cr_ok20 : crB (5, 14) cr20 = true := by decide +kernel
theorem cr_ok21 : crB (5, 16) cr21 = true := by decide +kernel
theorem cr_ok22 : crB (6, 8) cr22 = true := by decide +kernel
theorem cr_ok23 : crB (6, 11) cr23 = true := by decide +kernel
theorem cr_ok24 : crB (6, 12) cr24 = true := by decide +kernel
theorem cr_ok25 : crB (6, 14) cr25 = true := by decide +kernel
theorem cr_ok26 : crB (6, 15) cr26 = true := by decide +kernel

end FourLoose
