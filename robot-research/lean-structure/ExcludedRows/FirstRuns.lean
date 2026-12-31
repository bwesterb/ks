import ExcludedRows.Runs8

/-!
# The checks on the square for line 1
-/

namespace ExcludedRows

open Classical TriangleRules SinksCandidates BlockedCandidates TwentyFiveExtra
open NoFourfold (Covered Shared through)
open FlatBudget
open ReflectedRepairs (surplus ex)
open ElevenThrough28 (deg dec gr lv6 lv7)

set_option maxRecDepth 100000

theorem run1 : ∀ r ∈ rs1, run ch1 r 11 0 0 0 = true := fun r hr => by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hr
  have hi' : i < 64 := hi
  have e' : rw1 i = r := by unfold rw1; rw [List.getD_eq_getElem _ _ hi, e]
  rw [← e', ← runS_eq]
  clear e e' hi hr
  interval_cases i
  exacts [q0_0_0_0, q1_0_0_0, q2_0_0_0, q3_0_0_0, q4_0_0_0, q5_0_0_0, q6_0_0_0, q7_0_0_0, q8_0_0_0, q9_0_0_0, q10_0_0_0, q11_0_0_0, q12_0_0_0, q13_0_0_0, q14_0_0_0, q15_0_0_0, q16_0_0_0, q17_0_0_0, q18_0_0_0, q19_0_0_0, q20_0_0_0, q21_0_0_0, q22_0_0_0, q23_0_0_0, q24_0_0_0, q25_0_0_0, q26_0_0_0, q27_0_0_0, q28_0_0_0, q29_0_0_0, q30_0_0_0, q31_0_0_0, q32_0_0_0, q33_0_0_0, q34_0_0_0, q35_0_0_0, q36_0_0_0, q37_0_0_0, q38_0_0_0, q39_0_0_0, q40_0_0_0, q41_0_0_0, q42_0_0_0, q43_0_0_0, q44_0_0_0, q45_0_0_0, q46_0_0_0, q47_0_0_0, q48_0_0_0, q49_0_0_0, q50_0_0_0, q51_0_0_0, q52_0_0_0, q53_0_0_0, q54_0_0_0, q55_0_0_0, q56_0_0_0, q57_0_0_0, q58_0_0_0, q59_0_0_0, q60_0_0_0, q61_0_0_0, q62_0_0_0, q63_0_0_0]

end ExcludedRows
