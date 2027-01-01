import LowLines.Main

/-! # Controls -/

open OrdinaryInteriors (line)

namespace LowLines.Examples

/-- **The data of section 2**: in line 21 the base `{3, 7, 8}` meets three others (degree three), in line 22 two; `{0, 3, 4}` contains one of the ordinary interiors. -/
theorem degrees : cnt (line 21) 8 = 2 ∧ cnt (line 22) 8 = 1 ∧ cnt (line 22) 11 = 2 ∧ cnt (line 21) 4 = 1 ∧ cnt (line 22) 4 = 1 := by decide +kernel

/-- Of the 33 lines exactly five have a bound below 26 in the table of 056r, three of them without a base of three ordinary rays. -/
theorem below : (table.filter fun q => q.2 < 26).map Prod.fst = [5, 8, 17, 21, 22] ∧ table.map Prod.fst = OrdinaryInteriors.remaining := by decide

/-- In the lines 21, 22 the three rays of the frame are in two bases each. -/
theorem full_bases : ∀ v ∈ ({1, 5, 6} : Finset (Fin 29)), cnt (line 21) v = 2 ∧ cnt (line 22) v = 2 := by
  intro v hv
  rw [(count21 v).2.2, (count22 v).2.2]
  revert v; decide

end LowLines.Examples
