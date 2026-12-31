import OnePair.Data
import OnePair.Sound

/-! Written by `num/dat.py`: the kernel checks all graphs with eight points. -/

set_option maxRecDepth 100000
set_option linter.all false
namespace OnePair.Mach
open OneSide.Machine

def D278 : Dat := getD' (nthD 278 dat8)
theorem d278 : okD 8 (entry (gD 8) 278) D278 = true := by decide +kernel
theorem p278_0 : okP 8 4 4 0 6 D278 = true := by decide +kernel
theorem p278_6 : okP 8 4 4 6 6 D278 = true := by decide +kernel
theorem p278_12 : okP 8 4 4 12 6 D278 = true := by decide +kernel
theorem e278 : okE 8 4 4 18 D278 = true := by decide +kernel
theorem H278 : Pass 8 (entry (gD 8) 278) := pass_of_okE d278 rfl (part p278_0 (part p278_6 (part p278_12 e278)))

end OnePair.Mach
