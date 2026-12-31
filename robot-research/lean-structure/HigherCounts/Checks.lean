import HigherCounts.Rows

/-!
# The checks for the seven lines, with the prices that are proved in Lean and as few of the sharper prices of the text as possible
-/

namespace HigherCounts

/-- The prices proved in `ManyMates` (040d, 042c), after the transfers: 43400 for each private extra neighbour if `k ≤ 3`, `-3100` if `k = 4`. -/
def proved (c m q : ℕ) : ℕ := match c, m, q with
  | 0, 2, 0 => 437800 | 0, 2, 1 => 449400 | 0, 2, 2 => 467500 | 0, 3, 0 => 543800 | 0, 3, 1 => 575300 | 0, 4, 0 => 627600
  | 10, 1, 0 => 374400 | 10, 1, 1 => 396000 | 10, 2, 0 => 532000 | 10, 2, 1 => 562400 | 10, 3, 0 => 597860
  | 11, 0, 0 => 307000 | 11, 1, 0 => 528400 | 11, 1, 1 => 540000 | 11, 2, 0 => 590700
  | 20, 1, 0 => 468750 | 20, 1, 1 => 474000 | 20, 2, 0 => 601980
  | _, _, _ => 0

/-- Line 41: two prices of 066c and 040d. -/
def t41 (c m q : ℕ) : ℕ := if c = 10 ∧ m = 1 ∧ q = 1 then 388500 else if c = 11 ∧ m = 1 ∧ q = 0 then 517900 else proved c m q
/-- Lines 45 and 51: one of the new prices of 066h. -/
def t45 (c m q : ℕ) : ℕ := if c = 0 ∧ m = 2 ∧ q = 2 then 461000 else proved c m q
/-- Line 52: two of the new prices, and two prices at the code 20. -/
def t52 (c m q : ℕ) : ℕ := if c = 0 ∧ m = 2 ∧ q = 1 then 446000 else if c = 0 ∧ m = 2 ∧ q = 2 then 461000 else
  if c = 20 ∧ m = 1 ∧ q = 0 then 461900 else if c = 20 ∧ m = 1 ∧ q = 1 then 470000 else proved c m q

set_option maxRecDepth 100000
theorem check33_24 : check proved [none] (line 33) 24 = true := by decide +kernel
theorem check33_25 : check proved [none] (line 33) 25 = true := by decide +kernel
theorem check33_26 : check proved [none] (line 33) 26 = true := by decide +kernel
theorem check33_27 : check proved [none] (line 33) 27 = true := by decide +kernel
theorem check33 : ∀ E, 24 ≤ E → E ≤ 27 → check proved [none] (line 33) E = true := fun E h1 h2 => by
  interval_cases E
  exacts [check33_24, check33_25, check33_26, check33_27]

theorem check44_24 : check proved [none] (line 44) 24 = true := by decide +kernel
theorem check44_25 : check proved [none] (line 44) 25 = true := by decide +kernel
theorem check44_26 : check proved [none] (line 44) 26 = true := by decide +kernel
theorem check44_27 : check proved [none] (line 44) 27 = true := by decide +kernel
theorem check44 : ∀ E, 24 ≤ E → E ≤ 27 → check proved [none] (line 44) E = true := fun E h1 h2 => by
  interval_cases E
  exacts [check44_24, check44_25, check44_26, check44_27]

theorem check53_24 : check proved [none] (line 53) 24 = true := by decide +kernel
theorem check53_25 : check proved [none] (line 53) 25 = true := by decide +kernel
theorem check53_26 : check proved [none] (line 53) 26 = true := by decide +kernel
theorem check53_27 : check proved [none] (line 53) 27 = true := by decide +kernel
theorem check53_28 : check proved [none] (line 53) 28 = true := by decide +kernel
theorem check53 : ∀ E, 24 ≤ E → E ≤ 28 → check proved [none] (line 53) E = true := fun E h1 h2 => by
  interval_cases E
  exacts [check53_24, check53_25, check53_26, check53_27, check53_28]

theorem check41_24 : check t41 [none] (line 41) 24 = true := by decide +kernel
theorem check41_25 : check t41 [none] (line 41) 25 = true := by decide +kernel
theorem check41_26 : check t41 [none] (line 41) 26 = true := by decide +kernel
theorem check41_27 : check t41 [none] (line 41) 27 = true := by decide +kernel
theorem check41 : ∀ E, 24 ≤ E → E ≤ 27 → check t41 [none] (line 41) E = true := fun E h1 h2 => by
  interval_cases E
  exacts [check41_24, check41_25, check41_26, check41_27]

theorem check45_24 : check t45 [none] (line 45) 24 = true := by decide +kernel
theorem check45_25 : check t45 [none] (line 45) 25 = true := by decide +kernel
theorem check45_26 : check t45 [none] (line 45) 26 = true := by decide +kernel
theorem check45_27 : check t45 [none] (line 45) 27 = true := by decide +kernel
theorem check45_28 : check t45 [none] (line 45) 28 = true := by decide +kernel
theorem check45 : ∀ E, 24 ≤ E → E ≤ 28 → check t45 [none] (line 45) E = true := fun E h1 h2 => by
  interval_cases E
  exacts [check45_24, check45_25, check45_26, check45_27, check45_28]

theorem check51_24 : check t45 [none] (line 51) 24 = true := by decide +kernel
theorem check51_25 : check t45 [none] (line 51) 25 = true := by decide +kernel
theorem check51_26 : check t45 [none] (line 51) 26 = true := by decide +kernel
theorem check51_27 : check t45 [none] (line 51) 27 = true := by decide +kernel
theorem check51 : ∀ E, 24 ≤ E → E ≤ 27 → check t45 [none] (line 51) E = true := fun E h1 h2 => by
  interval_cases E
  exacts [check51_24, check51_25, check51_26, check51_27]

theorem check52_24 : check t52 [some false, some true] (line 52) 24 = true := by decide +kernel
theorem check52_25 : check t52 [some false, some true] (line 52) 25 = true := by decide +kernel
theorem check52_26 : check t52 [some false, some true] (line 52) 26 = true := by decide +kernel
theorem check52_27 : check t52 [some false, some true] (line 52) 27 = true := by decide +kernel
theorem check52_28 : check t52 [some false, some true] (line 52) 28 = true := by decide +kernel
theorem check52 : ∀ E, 24 ≤ E → E ≤ 28 → check t52 [some false, some true] (line 52) E = true := fun E h1 h2 => by
  interval_cases E
  exacts [check52_24, check52_25, check52_26, check52_27, check52_28]

/-- Twice the slack that is left. -/
theorem left_over : slack proved [none] (line 33) 27 = 2 * 33090 ∧ slack proved [none] (line 44) 27 = 2 * 94630 ∧ slack proved [none] (line 53) 28 = 2 * 19990 ∧
    slack t41 [none] (line 41) 27 = 2 * 3540 ∧ slack t45 [none] (line 45) 28 = 2 * 8490 ∧ slack t45 [none] (line 51) 27 = 2 * 5090 ∧
    slack t52 [some false, some true] (line 52) 28 = 2 * 350 := by decide +kernel

end HigherCounts
