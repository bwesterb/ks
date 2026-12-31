import ExcludedRows.FirstChecks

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

theorem part_3_1_0 : rowPart line1 ps1 rs1 3 1 (exc1 3 1) 0 0 (os1 0) 84 0 = true := by decide +kernel
theorem row_3_1 : rowOk line1 ps1 rs1 3 1 (exc1 3 1) (os1 0) = true := row_of (m1 := 0) (m2 := 0) 84 1 (by decide +kernel) fun k hk => by
  interval_cases k
  exacts [part_3_1_0]

theorem part_4_0_0 : rowPart line1 ps1 rs1 4 0 (exc1 4 0) 0 0 (os1 0) 210 0 = true := by decide +kernel
theorem row_4_0 : rowOk line1 ps1 rs1 4 0 (exc1 4 0) (os1 0) = true := row_of (m1 := 0) (m2 := 0) 210 1 (by decide +kernel) fun k hk => by
  interval_cases k
  exacts [part_4_0_0]

theorem part_4_1_0 : rowPart line1 ps1 rs1 4 1 (exc1 4 1) 132027 120221 (os1 1) 210 0 = true := by decide +kernel
theorem row_4_1 : rowOk line1 ps1 rs1 4 1 (exc1 4 1) (os1 1) = true := row_of (m1 := 132027) (m2 := 120221) 210 1 (by decide +kernel) fun k hk => by
  interval_cases k
  exacts [part_4_1_0]

theorem part_5_0_0 : rowPart line1 ps1 rs1 5 0 (exc1 5 0) 132027 120221 (os1 1) 231 0 = true := by decide +kernel
theorem part_5_0_1 : rowPart line1 ps1 rs1 5 0 (exc1 5 0) 132027 120221 (os1 1) 231 1 = true := by decide +kernel
theorem row_5_0 : rowOk line1 ps1 rs1 5 0 (exc1 5 0) (os1 1) = true := row_of (m1 := 132027) (m2 := 120221) 231 2 (by decide +kernel) fun k hk => by
  interval_cases k
  exacts [part_5_0_0, part_5_0_1]

theorem part_5_1_0 : rowPart line1 ps1 rs1 5 1 (exc1 5 1) 215703 216050 (os1 2) 462 0 = true := by decide +kernel
theorem row_5_1 : rowOk line1 ps1 rs1 5 1 (exc1 5 1) (os1 2) = true := row_of (m1 := 215703) (m2 := 216050) 462 1 (by decide +kernel) fun k hk => by
  interval_cases k
  exacts [part_5_1_0]

theorem part_6_0_0 : rowPart line1 ps1 rs1 6 0 (exc1 6 0) 215703 216050 (os1 2) 154 0 = true := by decide +kernel
theorem part_6_0_1 : rowPart line1 ps1 rs1 6 0 (exc1 6 0) 215703 216050 (os1 2) 154 1 = true := by decide +kernel
theorem part_6_0_2 : rowPart line1 ps1 rs1 6 0 (exc1 6 0) 215703 216050 (os1 2) 154 2 = true := by decide +kernel
theorem part_6_0_3 : rowPart line1 ps1 rs1 6 0 (exc1 6 0) 215703 216050 (os1 2) 154 3 = true := by decide +kernel
theorem part_6_0_4 : rowPart line1 ps1 rs1 6 0 (exc1 6 0) 215703 216050 (os1 2) 154 4 = true := by decide +kernel
theorem part_6_0_5 : rowPart line1 ps1 rs1 6 0 (exc1 6 0) 215703 216050 (os1 2) 154 5 = true := by decide +kernel
theorem row_6_0 : rowOk line1 ps1 rs1 6 0 (exc1 6 0) (os1 2) = true := row_of (m1 := 215703) (m2 := 216050) 154 6 (by decide +kernel) fun k hk => by
  interval_cases k
  exacts [part_6_0_0, part_6_0_1, part_6_0_2, part_6_0_3, part_6_0_4, part_6_0_5]

end ExcludedRows
