import TwentyFiveExtra.RingCost
import TwentyFiveExtra.MarkTab
import TwentyFiveExtra.Rows
import SavingsProof.General

/-!
# Main theorems

No hypothesis: `section_four`, `paired_marks` (in `MarkTab.lean`), `second_with_rings`, `second_inequality`, `unconditional`.  One hypothesis, `ThreeWinners jText` (056r, section 3):
`twenty_nine`, `twenty_five_or_row`, `thirty_six`.  Two hypotheses, `ThreeWinners jText` and `RowsExcluded`: `twenty_five`.
-/

namespace TwentyFiveExtra

open BlockedCandidates

/-- **056t, section 4.** -/
theorem section_four : FiveInCap := five_in_cap

/-- (2) with the rebate `57000` and the new cost of the rings of five rays. -/
theorem second_with_rings : SecondWithRings 57000 := second_rings SavingsProof.savings_table paired_marks (by norm_num)

/-- 056r, (2). -/
theorem second_inequality : SecondInequality 57000 := SavingsProof.second_inequality paired_marks

/-- Twelve bases on 29 rays, no hypothesis: 25 extra right angles, or 24 and one of 16 rows. -/
theorem unconditional : Unconditional := or_row_free SavingsProof.savings_table paired_marks

/-- 056r, theorem, 29 rays. -/
theorem twenty_nine (h : ThreeWinners jText) : TwentyNine := SavingsProof.rays_29 paired_marks h
/-- 056r, theorem, 30 rays, the ring of six bases as a third exception. -/
theorem thirty_six (h : ThreeWinners jText) : ThirtySix := SavingsProof.rays_30_six paired_marks h

/-- 25 extra right angles, or 24 and one of 12 rows. -/
theorem twenty_five_or_row (h : ThreeWinners jText) : TwentyFiveOrRow := or_row SavingsProof.savings_table paired_marks h j_text

/-- **056t**: at least 25 extra right angles and 61 in all. -/
theorem twenty_five (h : ThreeWinners jText) (hR : RowsExcluded) : TwentyFive := by
  intro V _ x G T S
  have e : 25 ≤ FlatBudget.numExtra G T := by
    rcases twenty_five_or_row h x G T S with g | ⟨g, r⟩
    · exact g
    · exact (hR x G T S g r).elim
  have := all_right S.emb S.tri
  rw [S.twelve] at this
  exact ⟨e, by omega⟩

end TwentyFiveExtra
