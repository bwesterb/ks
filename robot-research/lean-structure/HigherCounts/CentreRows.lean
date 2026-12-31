import HigherCounts.Prices
import HigherCounts.Split
import HigherCounts.RunQq
import HigherCounts.RunQ
import HigherCounts.RunQp
import AngleTables.Centres
import ManyMates.Local

/-!
# Three rows for the centres, proved: 461000 and 402600 (066h, new) and 388500 (066c)

The checker of `AngleTables` proves the bound without the correction of 040d, which only lowers the cost.
-/

open Classical TriangleRules

namespace HigherCounts

open AngleTables
open TurnsHarmonic (cnt)

/-- From a finished run to a row. -/
theorem row_of_run {a m q C : ℕ} {t : Task} (hm : 1 ≤ m) (ha : a ≤ 1) (g : t.good) (h : ∀ d, 0 ≤ d → d < 192 → t.OK d (d + 1))
    (d : t.cen = true ∧ t.z = decide (a = 1) ∧ (∀ v ∈ t.win, v.1 = 0 ∧ v.2.1 = 768) ∧ (∀ l ∈ t.sl, l.res = 0) ∧
      (t.cap : ℤ) = 768 * (C : ℤ) + 2772000 * (a + 2 * (t.sl.map fun l => (l.mu : ℤ)).sum))
    (dec : ∀ s : Fin m → Bool, (∑ i, if s i then 1 else 0) = q → (List.ofFn fun i => labC (a + m + q) (s i)).Perm t.sl) {sat : Bool}
    (hs : sat = decide (a + m + q = 4)) (hk : a + m + q ≤ 4) : Row a 0 m q sat C := by
  intro s hq
  have h1 := price_iff.1 (ManyMates.centre_of_marked ha (centre_rows hm ha (ct g h d) dec s hq))
  rw [show decide (a + 0 + m + cnt s = 4) = sat by rw [hs, hq]; rfl] at h1
  convert h1 using 2
  · rename_i i
    by_cases hi : s i = true
    · simp [hi]
    · by_cases h4 : a + m + q = 4
      · simp [hi, hs, h4, MarkedComparisons.cratio]
      · have : a + m + q ≤ 3 := by omega
        simp only [hi, hs, h4, decide_false, MarkedComparisons.cratio, this, ite_true, Bool.false_eq_true, ite_false]; norm_num

/-- **Code 00, `m = q = 2`** (066h, bold). -/
theorem row_zero_two : Row 0 0 2 2 true 461000 := by
  exact_mod_cast row_of_run (C := 461000) (by norm_num) (by norm_num) rQq_good rQq_ok (by decide +kernel) (by decide +kernel) (by decide) (by norm_num)
/-- **Code 00, `m = 2`, `q = 1`** (066h, bold: `446000 - 43400`). -/
theorem row_zero_one : Row 0 0 2 1 false 402600 := by
  exact_mod_cast row_of_run (C := 402600) (by norm_num) (by norm_num) rQp_good rQp_ok (by decide +kernel) (by decide +kernel) (by decide) (by norm_num)
/-- **Code 10, `m = q = 1`** (066c). -/
theorem row_ten : Row 1 0 1 1 false 388500 := by
  exact_mod_cast row_of_run (C := 388500) (by norm_num) (by norm_num) rQ_good rQ_ok (by decide +kernel) (by decide +kernel) (by decide) (by norm_num)

end HigherCounts
