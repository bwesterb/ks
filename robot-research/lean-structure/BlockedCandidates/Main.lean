import BlockedCandidates.SixRing

/-!
# Main theorems

Hypotheses, all about real numbers of the sphere: `SavingsTable` (the table of 046f, section 3), `PairedMarks 131713` (inequality (3), section 2), `MarkTurn` (section 5, only for 30 rays),
`ThreeWinners jText` (section 3).  `main_unconditional` has none.
-/

namespace BlockedCandidates

/-- 056r, theorem, 29 rays. -/
theorem main_29 (hS : SavingsTable) (hB : PairedMarks 131713) (hJ : ThreeWinners jText) : TwentyNine := twenty_nine hS hB hJ
/-- 056r, theorem, 30 rays. -/
theorem main_30 (hS : SavingsTable) (hB : PairedMarks 131713) (hM : MarkTurn) (hJ : ThreeWinners jText) : Thirty := thirty hS hB hM hJ
/-- 30 rays without section 5: the ring of six bases is a third exception. -/
theorem main_30_six (hS : SavingsTable) (hB : PairedMarks 131713) (hJ : ThreeWinners jText) : ThirtySix := thirty_six hS hB hJ
/-- Without any hypothesis: three more exceptions at 29 rays, two more at 30 rays. -/
theorem main_unconditional : Unconditional := unconditional
/-- 056r, (1), any number of bases. -/
theorem main_first (hS : SavingsTable) : FirstInequality := first_of hS
/-- 056r, (2), any number of bases. -/
theorem main_second (hS : SavingsTable) (hB : PairedMarks 131713) : SecondInequality 57000 := second_of hS hB (by norm_num)
/-- 056r, (5), any number of bases. -/
theorem main_deleted (hJ : ThreeWinners jText) : DeletedBase 490000 := fun _ _ _ _ hx hT hF unc hB hl h1 h2 _ _ hab =>
  deleted hJ (fun k hk => by have := j_text k hk; push_cast; linarith) hx hT hF unc hB hl h1 h2 hab

end BlockedCandidates
