import OnePair.Data
import OnePair.Sound

/-! Written by `num/dat.py`: the kernel checks all graphs with eight points. -/

set_option maxRecDepth 100000
set_option linter.all false
namespace OnePair.Mach
open OneSide.Machine

def D212 : Dat := getD' (nthD 212 dat8)
theorem d212 : okD 8 (entry (gD 8) 212) D212 = true := by decide +kernel
theorem p212_0 : okP 8 4 4 0 4 D212 = true := by decide +kernel
theorem p212_4 : okP 8 4 4 4 4 D212 = true := by decide +kernel
theorem p212_8 : okP 8 4 4 8 4 D212 = true := by decide +kernel
theorem p212_12 : okP 8 4 4 12 4 D212 = true := by decide +kernel
theorem p212_16 : okP 8 4 4 16 4 D212 = true := by decide +kernel
theorem e212 : okE 8 4 4 20 D212 = true := by decide +kernel
theorem H212 : Pass 8 (entry (gD 8) 212) := pass_of_okE d212 rfl (part p212_0 (part p212_4 (part p212_8 (part p212_12 (part p212_16 e212)))))

end OnePair.Mach
