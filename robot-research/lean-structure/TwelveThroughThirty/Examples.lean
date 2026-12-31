import TwelveThroughThirty.General

/-!
# Controls

The margins of the three budgets with the prices that are proved, the sign test, and cases in which a hypothesis is necessary.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace TwelveThroughThirty

open EndPrices

/-! ### 1. The margins -/

/-- 056l at `U = 10`: `E + m(a) + m(b) + m(y) = 41`, `m = 2, 2, 2`, no extra pair of centres, two misses too many: 155 are missing. -/
example : 8715585 + 73990 * ((35 : ℤ) - 33) + (price 1 2 0 + price 1 2 0 + price 0 2 0) = 9999845 := by norm_num [price]

/-- The same place with `U = 9` is possible, so the bound `U ≤ 9` is all that (2) gives. -/
example : (10 : ℤ) ^ 7 ≤ 8715585 + 73990 * ((36 : ℤ) - 33) + (price 1 2 0 + price 1 2 0 + price 0 2 0) := by norm_num [price]

/-- With the values of the text the margin is 555. -/
example : 8715585 + 73990 * ((35 : ℤ) - 33) + (409810 + 409810 + 316260) = 9999445 := by norm_num

/-- 056k at `E + M = 38` is not possible (`m(a) = m(d) = 2`, `m(b) = 1`)... -/
example : 8731435 - 7925 * 4 + 73990 * ((33 : ℤ) - 33) + (price 1 2 0 + price 2 1 0 + price 1 2 0) < 10 ^ 7 := by norm_num [price]

/-- ... and possible at `39`. -/
example : (10 : ℤ) ^ 7 ≤ 8731435 - 7925 * 4 + 73990 * ((34 : ℤ) - 33) + (price 1 2 0 + price 2 1 0 + price 1 2 0) := by norm_num [price]

/-- 056m: `U = 8` is possible, `U = 9` is not (three centres with `m = 2`, `E = 46 - U`). -/
example : (10 : ℤ) ^ 7 ≤ 8731435 + 73990 * ((38 : ℤ) - 33) + 3 * price 0 2 0 + 5720 * 3 ∧
    8731435 + 73990 * ((37 : ℤ) - 33) + 3 * price 0 2 0 + 5720 * 3 < 10 ^ 7 := by norm_num [price]

/-! ### 2. The sign test -/

example : least 3 3 2 = 0 ∧ least 1 3 3 = 2 ∧ least 1 1 3 = 3 ∧ least 0 3 3 = 4 := by decide

/-! ### 3. Hypotheses -/

/-- Without "uncolourable" the claim is false: one ray has no base. -/
example : ∃ (V : Type) (_ : Fintype V) (x : V → E), (∀ v, x v ≠ 0) ∧ Fintype.card V ≤ 30 ∧ ¬12 ≤ (bases (orthGraph x)).card := by
  refine ⟨Unit, inferInstance, fun _ => EuclideanSpace.single 0 1, fun _ h => ?_, by simp, ?_⟩
  · have := congrArg (fun v : E => v 0) h
    simp at this
  · rw [Finset.card_eq_zero.2]
    · omega
    · refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
      have h3 := (mem_bases.1 ht).card_eq
      have := Finset.card_le_univ t
      rw [h3] at this
      simp at this

end TwelveThroughThirty
