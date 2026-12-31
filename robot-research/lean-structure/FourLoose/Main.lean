import FourLoose.Need
import FourLoose.Reduce
import FourLoose.CaseAll
import FourLoose.CertAll

/-!
# Main theorems of 046d

Statements in `Statement.lean`.
-/

namespace FourLoose

/-- **The theorem of 046d**, from the covering test. -/
theorem the_theorem_of (cover : CoverTest) : TheTheorem := from_cover cover

/-- **At most three loose bases and `W ≤ 21`**, from the covering test. -/
theorem at_most_three_of (cover : CoverTest) : AtMostThree := bound_of (from_cover cover)

/-- **The covering test holds** (the step that 046d does with a list of quadruples). -/
theorem cover_test : CoverTest := cover_test_of all_cases root_cases trees0 trees1

/-- **The theorem of 046d.** -/
theorem the_theorem : TheTheorem := the_theorem_of cover_test

/-- **At most three loose bases and `W ≤ 21`.** -/
theorem at_most_three : AtMostThree := at_most_three_of cover_test

end FourLoose
