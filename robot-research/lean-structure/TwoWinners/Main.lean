import TwoWinners.Select
import TwoWinners.Count
import TwoWinners.Angular
import TwoWinners.SharpEnd

/-!
# Two winners are necessary: main theorems (math-model 044)

No hypothesis is left open.  Proofs of the combinatorial part: `Select.lean`; of the angular theorem:
`Angular.lean` (with `Gap`, `Tetra`, `Corner`, `Lost`, `Cert`, `Final`); of its sharpness:
`SharpEnd.lean` (with `ConeUpper`, `Sharp`); of the count: `Count.lean`.
-/

open Real TriangleRules
open scoped InnerProductSpace
open Classical

namespace TwoWinners

/-! ### 1. The combinatorial theorem -/

/-- **The combinatorial theorem** (math-model 044). -/
theorem selection_theorem : SelectionTheorem := selection

/-- **With the converse** (math-model 044): colourable if and only if some order has no such pair. -/
theorem selection_theorem_iff : SelectionIff := selection_iff

/-- **With one ray fixed to 1** (math-model 044). -/
theorem fixed_one_theorem : FixedOne := fixed_one

/-! ### 2. The angular theorem -/

/-- **The angular theorem (1)** (math-model 044), with the constants `A₀` and `K` of the text. -/
theorem angular_theorem : AngularTheorem := angular

/-- **`A₀` and `K` are sharp** (math-model 044). -/
theorem sharp_theorem : SharpTheorem := sharp

/-- `K` in closed form: `(13 √2 - 18) / (4 π (5 - 2 √2)^(3/2))`. -/
theorem KK_closed : KK = (13 * √2 - 18) / (4 * (π * √(5 - 2 * √2) ^ 3)) := by
  have h := KK_eq
  have := rm_pos
  have := pi_pos
  change 4 * KK = (13 * √2 - 18) / (π * rm ^ 3) at h
  change KK = (13 * √2 - 18) / (4 * (π * rm ^ 3))
  rw [eq_div_iff (by positivity)] at h ⊢; linarith

/-- `g` in closed form: `(3 √2 - 4) / (π (5 - 2 √2)^(3/2))`. -/
theorem gg_closed : gg = (3 * √2 - 4) / (π * √(5 - 2 * √2) ^ 3) := gg_eq

theorem A0_le : A0 ≤ 155525 / 10 ^ 7 := by
  have hπ := pi_pos
  have s : √2 / 2 * (√2 / 2) = 1 / 2 := by linear_combination q2 / 4
  have h := WeightedWinners.arccos_add WeightedWinners.single_one (c := √2 / 2) (s := √2 / 2) (by positivity)
    (by positivity) (by rw [pow_two]; linarith)
  have n4 : √(2 * (1 + (1:ℝ) ^ 2)) = 2 := by
    rw [show 2 * (1 + (1:ℝ) ^ 2) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have e : (1 - 2 * (√2 / 2) ^ 2) = 0 := by rw [pow_two, s]; norm_num
  rw [n4, one_mul, e] at h
  have a3 : gf (π / 2) = π / 3 := by
    unfold gf; rw [cos_pi_div_two, add_zero, ← cos_pi_div_three]; exact arccos_cos (by positivity) (by linarith)
  have a4 : gf (π / 4) = arccos ((1 + √2 / 2) / 2) := by unfold gf; rw [cos_pi_div_four]
  rw [A0, gf_eq (by positivity) (by linarith), gf_eq (by positivity) (by linarith), a3, a4]
  have e1 : 2 * (arccos ((1 + √2 / 2) / 2) / π) - π / 3 / π =
      (arccos ((1 + √2 / 2) / 2) + arccos ((1 + √2 / 2) / 2) - π / 3) / π := by ring
  rw [e1, div_le_iff₀ hπ]
  norm_num at h ⊢
  linarith

theorem KK_gt : (9568 : ℝ) / 10 ^ 6 < KK := by
  have h := KK_eq
  have hπ := pi_pos
  have r0 := rm_pos
  have g1 : (1.41421356 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have r1 : rm < 1.473627 := by
    unfold rm; rw [Real.sqrt_lt' (by norm_num)]; linarith
  have r3 : rm ^ 3 < 1.473627 ^ 3 := pow_lt_pow_left₀ r1 r0.le (by norm_num)
  have w : π * rm ^ 3 < 3.141593 * 1.473627 ^ 3 := mul_lt_mul'' pi_lt_d6 r3 hπ.le (by positivity)
  have : 4 * ((9568 : ℝ) / 10 ^ 6) < 4 * KK := by
    rw [h, lt_div_iff₀ (by positivity)]
    refine (mul_lt_mul_of_pos_left w (by norm_num)).trans ?_
    norm_num; linarith
  linarith

/-! ### 3. The count of contacts -/

/-- **Inequality (2)** (math-model 044): `1 ≤ 2 A₀ N - K D`. -/
theorem count_theorem : CountTheorem A0 KK := count angular

/-- **At least 33 contacts; with exactly 33, `D < 2.766`** (math-model 044). -/
theorem thirty_three : ThirtyThree := by
  intro V _ x T hx hT hu
  have h := count_theorem x T hx hT hu
  have a := A0_le
  have k := KK_gt
  have D0 : 0 ≤ turnSum x T := Finset.sum_nonneg fun q _ =>
    div_nonneg (Finset.sum_nonneg fun u _ => sq_nonneg _) zero_le_two
  have kd : 9568 / 10 ^ 6 * turnSum x T ≤ KK * turnSum x T := mul_le_mul_of_nonneg_right k.le D0
  have an : A0 * numContacts x T ≤ 155525 / 10 ^ 7 * numContacts x T :=
    mul_le_mul_of_nonneg_right a (Nat.cast_nonneg _)
  constructor
  · by_contra hn
    have hn : numContacts x T ≤ 32 := by omega
    have : (numContacts x T : ℝ) ≤ 32 := by exact_mod_cast hn
    linarith
  · intro hn
    rw [hn] at an h
    push_cast at an h
    linarith

/-- The same for a Kochen-Specker system with all its bases. -/
theorem thirty_three_ks : ThirtyThreeKS := by
  intro V _ x h
  refine thirty_three x _ ⟨h.ne_zero, h.not_parallel⟩ (fun B hB => SimpleGraph.mem_cliqueFinset_iff.1 hB) ?_
  convert h.uncol

end TwoWinners
