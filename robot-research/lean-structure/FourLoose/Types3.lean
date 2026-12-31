import FourLoose.TypesDef

/-! The check of the certificates, part 3. -/

namespace FourLoose

theorem cr_ok27 : crB (6, 16) cr27 = true := by decide +kernel
theorem cr_ok28 : crB (7, 9) cr28 = true := by decide +kernel
theorem cr_ok29 : crB (7, 10) cr29 = true := by decide +kernel
theorem cr_ok30 : crB (7, 13) cr30 = true := by decide +kernel
theorem cr_ok31 : crB (7, 15) cr31 = true := by decide +kernel
theorem cr_ok32 : crB (7, 16) cr32 = true := by decide +kernel
theorem cr_ok33 : crB (8, 9) cr33 = true := by decide +kernel
theorem cr_ok34 : crB (8, 13) cr34 = true := by decide +kernel
theorem cr_ok35 : crB (8, 15) cr35 = true := by decide +kernel

end FourLoose
