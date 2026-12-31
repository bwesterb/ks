import LineFifty.Main

/-!
# Controls: the table of the text, what happens without 066i, and the next number
-/

namespace LineFifty

open HigherCounts hiding lo mlists check text proved rows slack Good Codes

/-- The pattern is that of the text. -/
example : line 50 = [{0, 1, 2}, {0, 3, 4}, {5, 6, 7}, {5, 8, 9}, {10, 11, 12}, {10, 13, 14}, {1, 15, 16}, {17, 18, 19}, {17, 20, 21}, {2, 22, 23}, {3, 24, 25}, {26, 27, 28}] := rfl
/-- The centres and their codes. -/
example : (cen (line 50)).map (fun v => (v, code (line 50) v)) = [(0, 21), (1, 20), (2, 20), (3, 10), (5, 0), (10, 0), (17, 0)] := by decide +kernel
/-- The code 21 is outside the library `HigherCounts`. -/
example : ¬HigherCounts.Good (line 50) := fun h => absurd (h.codes 0 (by decide +kernel)) (by decide +kernel)

/-- For a row: `m` at the centres `0 1 2 3 5 10 17`, `H`, `D`, the sum `S` of the text (all `q = 0`), and `10⁷ - S - Pairs`. -/
def entry (r : List ℕ × ℕ) : List ℕ × ℕ × ℕ × ℤ × ℤ :=
  (r.1, r.2, 44 + r.2 + r.1.sum - 54, 10000000 - slack (fun _ _ q => Nat.beq q.sum 0) text (line 50) 27 r / 2, slack ends text (line 50) 27 r / 2)

set_option maxRecDepth 100000 in
/-- **The table of section 3 of the text**, computed from 056r and the prices of the text: 16 rows, the smallest margin is 36580. -/
theorem table : (rows (line 50) 27).map entry = [
    ([0, 1, 1, 1, 2, 2, 2], 1, 0, 9892010, 89590), ([0, 1, 1, 1, 2, 2, 3], 0, 0, 9907140, 82610), ([0, 1, 1, 2, 2, 2, 2], 0, 0, 9955270, 36580), ([0, 1, 1, 2, 2, 2, 3], 0, 1, 9914380, 77470),
    ([0, 1, 1, 3, 2, 2, 2], 0, 1, 9870210, 121640), ([0, 1, 2, 1, 2, 2, 2], 0, 0, 9937900, 43700), ([0, 1, 2, 1, 2, 2, 3], 0, 1, 9897010, 92740), ([0, 1, 2, 2, 2, 2, 2], 0, 1, 9945140, 46710),
    ([0, 2, 2, 1, 2, 2, 2], 0, 1, 9927770, 53830), ([0, 2, 2, 2, 2, 2, 2], 0, 2, 9935010, 56840), ([1, 1, 1, 1, 2, 2, 2], 0, 0, 9936720, 44880), ([1, 1, 1, 1, 2, 2, 3], 0, 1, 9895830, 93920),
    ([1, 1, 1, 2, 2, 2, 2], 0, 1, 9943960, 47890), ([1, 1, 2, 1, 2, 2, 2], 0, 1, 9926590, 55010), ([1, 1, 2, 2, 2, 2, 2], 0, 2, 9933830, 58020), ([1, 2, 2, 1, 2, 2, 2], 0, 2, 9916460, 65140)] := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The margins are exact halves, and the smallest margin with the prices that are theorems is 18430 instead of 36580. -/
theorem margins : ((rows (line 50) 27).map (slack ends text (line 50) 27)).foldl min 20000000 = 2 * 36580 ∧ ((rows (line 50) 27).map (slack ends proved (line 50) 27)).foldl min 20000000 = 2 * 18430 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **Without 066i**, with 066g and the prices of the text, three rows stay open, by at most 12020. -/
theorem without_matching : ((rows (line 50) 27).map fun r => (r, slack fits text (line 50) 27 r)).filter (fun p => decide (p.2 ≤ 0)) =
    [(([0, 1, 1, 2, 2, 2, 2], 0), -(2 * 12020)), (([0, 1, 2, 2, 2, 2, 2], 0), -(2 * 1890)), (([1, 1, 1, 2, 2, 2, 2], 0), -(2 * 710))] := by decide +kernel

set_option maxRecDepth 100000 in
/-- No row is left for 24, 25, 26 extra pairs (056r); for 28 the check fails, also with the prices of the text, so the argument stops here. -/
theorem other_numbers : [24, 25, 26].map (fun E => (rows (line 50) E).length) = [0, 0, 0] ∧ (rows (line 50) 28).length = 171 ∧ check ends text (line 50) 28 = false := by decide +kernel

end LineFifty
