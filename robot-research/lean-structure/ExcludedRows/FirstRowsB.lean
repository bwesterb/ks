import ExcludedRows.FirstRows

/-!
# The rows of line 1
-/

namespace ExcludedRows

open Classical TriangleRules SinksCandidates BlockedCandidates TwentyFiveExtra
open NoFourfold (Covered Shared through)
open FlatBudget
open ReflectedRepairs (surplus ex)
open ElevenThrough28 (deg dec gr lv6 lv7)

set_option maxRecDepth 100000

theorem part_6_1_0 : rowPart line1 ps1 rs1 6 1 (exc1 6 1) 226103 234809 (os1 3) 462 0 = true := by decide +kernel
theorem part_6_1_1 : rowPart line1 ps1 rs1 6 1 (exc1 6 1) 226103 234809 (os1 3) 462 1 = true := by decide +kernel
theorem row_6_1 : rowOk line1 ps1 rs1 6 1 (exc1 6 1) (os1 3) = true := row_of (m1 := 226103) (m2 := 234809) 462 2 (by decide +kernel) fun k hk => by
  interval_cases k
  exacts [part_6_1_0, part_6_1_1]

theorem part_7_0_0 : rowPart line1 ps1 rs1 7 0 (exc1 7 0) 226103 234809 (os1 3) 215 0 = true := by decide +kernel
theorem part_7_0_1 : rowPart line1 ps1 rs1 7 0 (exc1 7 0) 226103 234809 (os1 3) 215 1 = true := by decide +kernel
theorem part_7_0_2 : rowPart line1 ps1 rs1 7 0 (exc1 7 0) 226103 234809 (os1 3) 215 2 = true := by decide +kernel
theorem part_7_0_3 : rowPart line1 ps1 rs1 7 0 (exc1 7 0) 226103 234809 (os1 3) 215 3 = true := by decide +kernel
theorem part_7_0_4 : rowPart line1 ps1 rs1 7 0 (exc1 7 0) 226103 234809 (os1 3) 215 4 = true := by decide +kernel
theorem part_7_0_5 : rowPart line1 ps1 rs1 7 0 (exc1 7 0) 226103 234809 (os1 3) 215 5 = true := by decide +kernel
theorem part_7_0_6 : rowPart line1 ps1 rs1 7 0 (exc1 7 0) 226103 234809 (os1 3) 215 6 = true := by decide +kernel
theorem part_7_0_7 : rowPart line1 ps1 rs1 7 0 (exc1 7 0) 226103 234809 (os1 3) 215 7 = true := by decide +kernel
theorem row_7_0 : rowOk line1 ps1 rs1 7 0 (exc1 7 0) (os1 3) = true := row_of (m1 := 226103) (m2 := 234809) 215 8 (by decide +kernel) fun k hk => by
  interval_cases k
  exacts [part_7_0_0, part_7_0_1, part_7_0_2, part_7_0_3, part_7_0_4, part_7_0_5, part_7_0_6, part_7_0_7]

theorem part_8_0_0 : rowPart line1 ps1 rs1 8 0 (exc1 8 0) 358130 355030 (os1 4) 3003 0 = true := by decide +kernel
theorem row_8_0 : rowOk line1 ps1 rs1 8 0 (exc1 8 0) (os1 4) = true := row_of (m1 := 358130) (m2 := 355030) 3003 1 (by decide +kernel) fun k hk => by
  interval_cases k
  exacts [part_8_0_0]

end ExcludedRows
