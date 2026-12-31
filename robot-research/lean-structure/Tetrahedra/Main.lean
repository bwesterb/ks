import Tetrahedra.Colour

/-!
# Five or six separated rays: the theorems (math-model 057zzbk)

READ THIS.  The statements are in `Statement.lean`; nothing is assumed.
-/

namespace Tetrahedra

/-- **The theorem**: two incidence patterns. -/
theorem two_patterns : TwoPatterns := twoPatterns
/-- **The reduction** for any boundary of size five. -/
theorem size_five_reduces : Reduction := reduction
/-- **Section 2**: all placements with five terminals. -/
theorem all_placements : Placements := placements
theorem conditions_exclusive : Exclusive := exclusive
theorem one_extra : OneExtra := oneExtra
theorem separator_consequence : Separator := separator
/-- **Section 3**: the colourings with five terminals. -/
theorem colourings_five : Colourings5 := colourings5
/-- **Section 4**: six terminals. -/
theorem colourings_six : Colourings6 := colourings6
theorem whole_examples : WholeExamples := wholeExamples

end Tetrahedra
