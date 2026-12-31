import SavingsProof.Statement
import SavingsProof.Table
import BlockedCandidates.Examples

/-!
# Main theorems

`savings_table` is in `Table.lean`.  No hypothesis: `savings_table`, `first_inequality`, `second_inequality_zero`, `high_main`.  The others keep the hypotheses named in `Statement.lean`.
-/

namespace SavingsProof

open BlockedCandidates

/-- **The table of 046f, section 3**, for rays in at most two bases. -/
theorem main_table : SavingsTable := savings_table
/-- 056r, (1), any number of bases and rays: no hypothesis left. -/
theorem first_inequality : FirstInequality := main_first savings_table
/-- 056r, (2), without the rebate: no hypothesis left. -/
theorem second_inequality_zero : SecondInequality 0 := second_of savings_table Examples.paired_weak (by norm_num)
/-- 056r, (2). -/
theorem second_inequality : Second57 := main_second savings_table
/-- 056r, theorem, 29 rays. -/
theorem rays_29 : Rays29 := main_29 savings_table
/-- 056r, theorem, 30 rays. -/
theorem rays_30 : Rays30 := main_30 savings_table
/-- 30 rays, the ring of six bases as a third exception. -/
theorem rays_30_six : Rays30Six := main_30_six savings_table

open HighMultiplicity in
/-- 046f and 046g. -/
theorem high_main : HighMain :=
  ⟨raw_inequality, paid_inequality, sharper_inequality, branching_charge, joint_raw_inequality, joint_paid_inequality, joint_sharper_inequality, mates_theorem, path_theorem, six_bases,
    universal_bound, high_table, high_table_critical, more_rows⟩

end SavingsProof
