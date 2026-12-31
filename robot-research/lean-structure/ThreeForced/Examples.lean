import ThreeForced.Main

/-!
# Controls

* `three_ok`: the hypotheses of `three_winners` can be met: three rays at pairwise `cos = 1/2`, all pointing to `(1, 1, 1)`.
* `third_sharp`: the sign rule `coord_pos` is false at `cos = 1/3`: the bound 1/3 of 057d is exactly what section 2 needs.
* `sum_shared`, `sum_private`: the sums of the table in the kernel, and that the limits are not far away.
* `two_not_enough`: the numbers of section 4 leave no contradiction at two centres of the type 00 without the seven-base theorem.
* No Kochen-Specker system with exactly eleven bases is known, so no example can show that the hypotheses of `NoCubicBase` can be met.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open Polygon (Frame)

namespace ThreeForced

/-- A vector by its coordinates. -/
noncomputable def vec (a b c : ℝ) : E := WithLp.toLp 2 ![a, b, c]

theorem inner_vec (a b c a' b' c' : ℝ) : ⟪vec a b c, vec a' b' c'⟫_ℝ = a * a' + b * b' + c * c' := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem norm_vec {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : ‖vec a b c‖ = 1 := by
  have : ‖vec a b c‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_vec]; linarith
  nlinarith [norm_nonneg (vec a b c)]

theorem frame_vec : Frame (vec 1 0 0) (vec 0 1 0) (vec 0 0 1) :=
  ⟨norm_vec (by norm_num), norm_vec (by norm_num), norm_vec (by norm_num), by rw [inner_vec]; norm_num, by rw [inner_vec]; norm_num,
    by rw [inner_vec]; norm_num⟩

theorem norm_sq_vec (a b c : ℝ) : ‖vec a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner_vec]; ring

/-- The hypotheses of `three_winners` can be met, with a direction at which all three win. -/
theorem three_ok : ∃ y₁ y₂ y₃ p : E, ‖y₁‖ = 1 ∧ ‖y₂‖ = 1 ∧ ‖y₃‖ = 1 ∧ ⟪y₁, vec 1 0 0⟫_ℝ = 0 ∧ ⟪y₂, vec 0 1 0⟫_ℝ = 0 ∧ ⟪y₃, vec 0 0 1⟫_ℝ = 0 ∧
    1 / 3 < |⟪y₁, y₂⟫_ℝ| ∧ 1 / 3 < |⟪y₁, y₃⟫_ℝ| ∧ 1 / 3 < |⟪y₂, y₃⟫_ℝ| ∧ Up y₁ p ∧ Up y₂ p ∧ Up y₃ p := by
  have h : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √(1 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  set r := √(1 / 2 : ℝ)
  refine ⟨vec 0 r r, vec r 0 r, vec r r 0, vec 1 1 1, norm_vec (by linarith), norm_vec (by linarith), norm_vec (by linarith), ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals simp only [inner_vec, norm_sq_vec]
  · ring
  · ring
  · ring
  · refine lt_of_lt_of_le ?_ (le_abs_self _); nlinarith
  · refine lt_of_lt_of_le ?_ (le_abs_self _); nlinarith
  · refine lt_of_lt_of_le ?_ (le_abs_self _); nlinarith
  all_goals nlinarith

/-- **1/3 is sharp in the sign rule**: with `cos = 1/3` exactly the first coordinate of `p` can be 0. -/
theorem third_sharp : ∃ u v p : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, vec 0 1 0⟫_ℝ = 0 ∧ ⟪v, vec 0 0 1⟫_ℝ = 0 ∧ 0 < ⟪u, vec 1 0 0⟫_ℝ ∧ 0 < ⟪u, vec 0 0 1⟫_ℝ ∧
    0 < ⟪v, vec 1 0 0⟫_ℝ ∧ 0 < ⟪v, vec 0 1 0⟫_ℝ ∧ ⟪u, v⟫_ℝ = 1 / 3 ∧ Up u p ∧ Up v p ∧ ⟪p, vec 1 0 0⟫_ℝ = 0 := by
  have h : √(1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √(1 / 3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have k : √(2 / 3 : ℝ) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have k0 : 0 < √(2 / 3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  set r := √(1 / 3 : ℝ)
  set s := √(2 / 3 : ℝ)
  refine ⟨vec r 0 s, vec r s 0, vec 0 1 1, norm_vec (by linarith), norm_vec (by linarith), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  all_goals simp only [inner_vec, norm_sq_vec]
  all_goals nlinarith

set_option maxRecDepth 100000 in
theorem sum_shared : ∑ i ∈ Finset.range 121, wS i = 9974 := by decide +kernel

set_option maxRecDepth 100000 in
theorem sum_private : (∀ k < 16, ∑ i ∈ Finset.range 121, wP k i ≤ 6714) ∧ ∃ k < 16, ∑ i ∈ Finset.range 121, wP k i = 6714 := by decide +kernel

/-- At `w = 2`, `U = 2` two centres of the type 00 may cost enough: 055f needs `m ≥ 3`. -/
theorem two_not_enough : (338410 : ℝ) + 73990 * 2 ≤ 2 * 265440 ∧ (2 : ℝ) * (139520 + 80000) < 338410 + 73990 * 2 := by norm_num

end ThreeForced
