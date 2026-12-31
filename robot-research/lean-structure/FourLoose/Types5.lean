import FourLoose.TypesDef

/-! The check of the certificates, part 5. -/

namespace FourLoose

theorem cr_ok45 : crB (11, 15) cr45 = true := by decide +kernel
theorem cr_ok46 : crB (12, 13) cr46 = true := by decide +kernel
theorem cr_ok47 : crB (12, 15) cr47 = true := by decide +kernel
theorem cr_ok48 : crB (13, 14) cr48 = true := by decide +kernel
theorem cr_ok49 : crB (13, 15) cr49 = true := by decide +kernel
theorem cr_ok50 : crB (13, 16) cr50 = true := by decide +kernel
theorem cr_ok51 : crB (14, 15) cr51 = true := by decide +kernel
theorem cr_ok52 : crB (14, 16) cr52 = true := by decide +kernel
theorem cr_ok53 : crB (15, 16) cr53 = true := by decide +kernel

end FourLoose
