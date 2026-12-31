import OnePair.Data
import OnePair.Sound

/-! Written by `num/dat.py`: the kernel checks all graphs with at most eight points. -/

set_option maxRecDepth 100000
set_option linter.all false
namespace OnePair.Mach
open OneSide.Machine

theorem r1_0 : okR 1 dat1 0 1 = true := by decide +kernel
theorem r2_0 : okR 2 dat2 0 2 = true := by decide +kernel
theorem r3_0 : okR 3 dat3 0 4 = true := by decide +kernel
theorem r4_0 : okR 4 dat4 0 8 = true := by decide +kernel
theorem r5_0 : okR 5 dat5 0 18 = true := by decide +kernel
theorem r6_0 : okR 6 dat6 0 44 = true := by decide +kernel
theorem r7_0 : okR 7 dat7 0 60 = true := by decide +kernel
theorem r7_60 : okR 7 dat7 60 57 = true := by decide +kernel
theorem r8_0 : okR 8 dat8 0 60 = true := by decide +kernel
theorem r8_60 : okR 8 dat8 60 7 = true := by decide +kernel
theorem r8_67 : okR 8 dat8 67 6 = true := by decide +kernel
theorem r8_73 : okR 8 dat8 73 51 = true := by decide +kernel
theorem r8_124 : okR 8 dat8 124 22 = true := by decide +kernel
theorem r8_147 : okR 8 dat8 147 12 = true := by decide +kernel
theorem r8_159 : okR 8 dat8 159 48 = true := by decide +kernel
theorem r8_208 : okR 8 dat8 208 4 = true := by decide +kernel
theorem r8_213 : okR 8 dat8 213 60 = true := by decide +kernel
theorem r8_273 : okR 8 dat8 273 5 = true := by decide +kernel
theorem r8_279 : okR 8 dat8 279 60 = true := by decide +kernel
theorem r8_339 : okR 8 dat8 339 12 = true := by decide +kernel

end OnePair.Mach
