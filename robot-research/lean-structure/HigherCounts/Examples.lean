import HigherCounts.Main

/-!
# Controls

What the check needs: with the proved prices alone it fails on four lines; without section 3 it fails on line 52, even with all prices of the text; one step higher it fails on every line.
-/

namespace HigherCounts

set_option maxRecDepth 100000

/-! ### The sharper prices are needed on lines 41, 45, 51, 52 -/

theorem need41 : check proved [none] (line 41) 27 = false := by decide +kernel
theorem need45 : check proved [none] (line 45) 28 = false := by decide +kernel
theorem need51 : check proved [none] (line 51) 27 = false := by decide +kernel
theorem need52 : check proved [some false, some true] (line 52) 28 = false := by decide +kernel

/-! ### Section 3 is needed on line 52, with all prices of the text -/

/-- Without the conditions of section 3. -/
theorem need_section3 : check text [none] (line 52) 28 = false := by decide +kernel

/-- The row of the special edge: `m = 1, 1, 2` at the code 20 (in the order of the rays) and `m = 2` at the code 00. -/
theorem need_special : cond (some true) (codesOf (line 52)) [1, 1, 2, 2, 2, 2, 2] [1, 0, 0, 2, 2, 2, 1] = true ∧
    upper text (codesOf (line 52)) [1, 1, 2, 2, 2, 2, 2] [1, 0, 0, 2, 2, 2, 1] 0 =
      20000000 + lower (codesOf (line 52)) [1, 1, 2, 2, 2, 2, 2] [1, 0, 0, 2, 2, 2, 1] 28 0 + 2 * 6400 := by decide +kernel

/-! ### The case `a = 7` of section 3 does occur in the finite problem -/

theorem seven_occurs : (nb true false false 1, nb true true false 0, nb false true true 0, nb false false true 0) = (2, 2, 2, 1) := by decide

end HigherCounts
