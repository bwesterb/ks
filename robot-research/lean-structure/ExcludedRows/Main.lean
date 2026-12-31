import ExcludedRows.Rows
import TwentyFiveExtra.Main

/-!
# Main theorems

No hypothesis: `line_two`, `only_rest`.  One hypothesis, `RestExcluded` (two kinds of rows on line 1): `rows_excluded`.  One hypothesis, `ThreeWinners jText` (056r, section 3):
`twenty_five_or_rest`.  Both: `twenty_five`.
-/

namespace ExcludedRows

open TwentyFiveExtra
open BlockedCandidates (ThreeWinners jText)

/-- Line 2 of `flat12.txt` does not occur with `E = 24` and one of its three rows. -/
theorem line_two : LineTwoExcluded := line_two_of SavingsProof.savings_table paired_marks

/-- With `E = 24` only the rows of `Rest` are left on the lines 1 and 2. -/
theorem only_rest : OnlyRest := only_rest_of SavingsProof.savings_table paired_marks

/-- `RowsExcluded` from the hypothesis on the rest. -/
theorem rows_excluded (h : RestExcluded) : RowsExcluded := fun x G T S hE r => h x G T S hE (only_rest x G T S hE r)

/-- 25 extra right angles, or 24 and one of the rows of `Rest`. -/
theorem twenty_five_or_rest (h : ThreeWinners jText) : TwentyFiveOrRest := by
  intro V _ x G T S
  rcases twenty_five_or_row h x G T S with g | ⟨g, r⟩
  · exact Or.inl g
  · exact Or.inr ⟨g, only_rest x G T S g r⟩

/-- **056t**: at least 25 extra right angles and 61 in all. -/
theorem twenty_five (h : ThreeWinners jText) (h' : RestExcluded) : TwentyFive := TwentyFiveExtra.twenty_five h (rows_excluded h')

end ExcludedRows
