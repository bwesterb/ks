import FiveUntouched.TwoShared
import FiveUntouched.ProofA
import FiveUntouched.ProofB

/-!
# Main theorems (math-model 024b, 024c, 024d)
-/

namespace FiveUntouched

/-- 024d, first section: four untouched bases form one orbit. -/
theorem single_orbit : SingleOrbit := singleOrbit

/-- 024b: with exactly four untouched bases, two of the three bases through `v` have all rays shared. -/
theorem two_shared : TwoShared := twoShared

/-- 024c for a ray in at most three bases (kernel computation `checkA` only). -/
theorem fiveUntouched_three : FiveUntouchedThree := five_three_of_check Chk.checkA

/-- **024d**: on at most 30 rays every ray leaves at least five bases untouched. -/
theorem fiveUntouched30 : FiveUntouched30 := five_of_checks Chk.checkA Chk.checkB

end FiveUntouched
