import OnePair.Data
import OnePair.Sound

/-! Written by `num/dat.py`: the kernel checks all graphs with eight points. -/

set_option maxRecDepth 100000
set_option linter.all false
namespace OnePair.Mach
open OneSide.Machine

def D207 : Dat := getD' (nthD 207 dat8)
theorem d207 : okD 8 (entry (gD 8) 207) D207 = true := by decide +kernel
theorem p207_0 : okP 8 5 3 0 3 D207 = true := by decide +kernel
theorem p207_3 : okP 8 5 3 3 3 D207 = true := by decide +kernel
theorem p207_6 : okP 8 5 3 6 3 D207 = true := by decide +kernel
theorem p207_9 : okP 8 5 3 9 3 D207 = true := by decide +kernel
theorem p207_12 : okP 8 5 3 12 3 D207 = true := by decide +kernel
theorem p207_15 : okP 8 5 3 15 3 D207 = true := by decide +kernel
theorem p207_18 : okP 8 5 3 18 3 D207 = true := by decide +kernel
theorem p207_21 : okP 8 5 3 21 3 D207 = true := by decide +kernel
theorem p207_24 : okP 8 5 3 24 3 D207 = true := by decide +kernel
theorem p207_27 : okP 8 5 3 27 3 D207 = true := by decide +kernel
theorem p207_30 : okP 8 5 3 30 3 D207 = true := by decide +kernel
theorem p207_33 : okP 8 5 3 33 3 D207 = true := by decide +kernel
theorem p207_36 : okP 8 5 3 36 3 D207 = true := by decide +kernel
theorem e207 : okE 8 5 3 39 D207 = true := by decide +kernel
theorem H207 : Pass 8 (entry (gD 8) 207) := pass_of_okE d207 rfl (part p207_0 (part p207_3 (part p207_6 (part p207_9 (part p207_12 (part p207_15 (part p207_18 (part p207_21 (part p207_24 (part p207_27 (part p207_30 (part p207_33 (part p207_36 e207)))))))))))))

end OnePair.Mach
