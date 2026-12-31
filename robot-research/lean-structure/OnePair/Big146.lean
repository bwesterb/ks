import OnePair.Data
import OnePair.Sound

/-! Written by `num/dat.py`: the kernel checks all graphs with eight points. -/

set_option maxRecDepth 100000
set_option linter.all false
namespace OnePair.Mach
open OneSide.Machine

def D146 : Dat := getD' (nthD 146 dat8)
theorem d146 : okD 8 (entry (gD 8) 146) D146 = true := by decide +kernel
theorem p146_0 : okP 8 4 4 0 5 D146 = true := by decide +kernel
theorem p146_5 : okP 8 4 4 5 5 D146 = true := by decide +kernel
theorem p146_10 : okP 8 4 4 10 5 D146 = true := by decide +kernel
theorem p146_15 : okP 8 4 4 15 5 D146 = true := by decide +kernel
theorem p146_20 : okP 8 4 4 20 5 D146 = true := by decide +kernel
theorem p146_25 : okP 8 4 4 25 5 D146 = true := by decide +kernel
theorem e146 : okE 8 4 4 30 D146 = true := by decide +kernel
theorem H146 : Pass 8 (entry (gD 8) 146) := pass_of_okE d146 rfl (part p146_0 (part p146_5 (part p146_10 (part p146_15 (part p146_20 (part p146_25 e146))))))

end OnePair.Mach
