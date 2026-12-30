import Independent.Same

/-!
# One incidence with two neighbours (note 001, "The exact one-incidence problem")

`a, b, c` a frame, `u, v` two unit vectors orthogonal to `a`: the directions nearer to `a` than to `b, c, u, v` have at
least the share `Q*(2) + 0.015 cos²(u,v) - 0.000437`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace Independent

open TriangleRules (E)
open StarBases Polygon CapRule

/-- The gain at one incidence. -/
noncomputable def gain (y : ℝ) : ℝ := 0.015 * y - 0.000437

/-- `sh_polygon` for four lines at `0 ≤ x ≤ y ≤ z ≤ π`. -/
lemma sh_four {a b c : E} (h : Frame a b c) {x y z : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ Real.pi) :
    1 - 2 / Real.pi * (th x + th (y - x) + th (z - y) + th (Real.pi - z)) ≤
      sh {p | ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ (Real.cos x * ⟪p, b⟫_ℝ + Real.sin x * ⟪p, c⟫_ℝ) ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧
        (Real.cos y * ⟪p, b⟫_ℝ + Real.sin y * ⟪p, c⟫_ℝ) ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧
        (Real.cos z * ⟪p, b⟫_ℝ + Real.sin z * ⟪p, c⟫_ℝ) ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
  let ψ : ℕ → ℝ := fun k => if k = 0 then 0 else if k = 1 then x else if k = 2 then y else if k = 3 then z else Real.pi
  have := sh_polygon h (n := 4) (by norm_num) ψ (by intro j hj; interval_cases j <;> simp [ψ] <;> linarith) (by simp [ψ])
  have e : ∑ j ∈ Finset.range 4, ft (ψ (j + 1) - ψ j) =
      2 / Real.pi * (th x + th (y - x) + th (z - y) + th (Real.pi - z)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ft]
    norm_num [ψ]; ring
  rw [e] at this
  refine this.trans (sh_mono fun p hp => ?_)
  have k0 := hp 0 (by norm_num)
  have k1 := hp 1 (by norm_num)
  have k2 := hp 2 (by norm_num)
  have k3 := hp 3 (by norm_num)
  norm_num [ψ] at k0 k1 k2 k3
  exact ⟨k0, k1, k2, k3⟩

lemma gap_diff {α β : ℝ} (a0 : 0 ≤ α) (a1 : α ≤ Real.pi / 2) (b0 : 0 ≤ β) (b1 : β ≤ Real.pi / 2) :
    th α + th (Real.pi / 2 - α) + th β + th (Real.pi / 2 - β) + Real.pi / 2 * (0.015 * Real.sin (β - α) ^ 2) ≤
      4 * th (Real.pi / 4) + Real.pi / 2 * 0.000437 := by
  have hπ := Real.pi_pos
  have h1 := th_mid a0 (by linarith) (by linarith : 0 ≤ Real.pi / 2 - β) (by linarith)
  have h2 := th_mid (by linarith : 0 ≤ Real.pi / 2 - α) (by linarith) b0 (by linarith)
  have h3 := diff_quarters (D := β - α) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [show (α + (Real.pi / 2 - β)) / 2 = Real.pi / 4 - (β - α) / 2 by ring] at h1
  rw [show (Real.pi / 2 - α + β) / 2 = Real.pi / 4 + (β - α) / 2 by ring] at h2
  linarith

lemma gap_same {α β : ℝ} (a0 : 0 ≤ α) (ab : α ≤ β) (b1 : β ≤ Real.pi / 2) :
    th α + th (β - α) + th (Real.pi / 2 - β) + th (Real.pi / 2) + Real.pi / 2 * (0.015 * Real.cos (β - α) ^ 2) ≤
      4 * th (Real.pi / 4) + Real.pi / 2 * 0.000437 := by
  have hπ := Real.pi_pos
  have h1 := th_mid a0 (by linarith) (by linarith : 0 ≤ Real.pi / 2 - β) (by linarith)
  have h3 := same_quarter (e := β - α) (by linarith) (by linarith)
  rw [show (α + (Real.pi / 2 - β)) / 2 = Real.pi / 4 - (β - α) / 2 by ring] at h1
  linarith

lemma conv {S y : ℝ} (h : S + Real.pi / 2 * (0.015 * y) ≤ 4 * th (Real.pi / 4) + Real.pi / 2 * 0.000437) :
    1 - 8 / Real.pi * th (Real.pi / 4) + gain y ≤ 1 - 2 / Real.pi * S := by
  have hπ := Real.pi_pos
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / Real.pi)
  have e : ∀ z : ℝ, 2 / Real.pi * (Real.pi / 2 * z) = z := fun z => by field_simp
  rw [mul_add, mul_add, e, e] at this
  unfold gain
  rw [show 8 / Real.pi * th (Real.pi / 4) = 2 / Real.pi * (4 * th (Real.pi / 4)) by ring]
  linarith

/-- The polygon for two lines at the angles `α ≤ β`. -/
lemma sh_angles {a b c : E} (h : Frame a b c) {α β : ℝ} (a0 : 0 ≤ α) (ab : α ≤ β) (b1 : β ≤ Real.pi) :
    1 - 8 / Real.pi * th (Real.pi / 4) + gain (Real.cos (β - α) ^ 2) ≤
      sh {p | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
        (Real.cos α * ⟪p, b⟫_ℝ + Real.sin α * ⟪p, c⟫_ℝ) ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧
        (Real.cos β * ⟪p, b⟫_ℝ + Real.sin β * ⟪p, c⟫_ℝ) ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
  have hπ := Real.pi_pos
  rcases le_total β (Real.pi / 2) with hb | hb
  · have g := gap_same a0 ab hb
    have := sh_four h a0 ab hb (by linarith)
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at this
    refine (conv g).trans (this.trans (sh_mono ?_))
    rintro p ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, by simpa using h4⟩, h2, h3⟩
  · rcases le_total α (Real.pi / 2) with ha | ha
    · have g := gap_diff a0 ha (by linarith : 0 ≤ β - Real.pi / 2) (by linarith)
      rw [show Real.pi / 2 - (β - Real.pi / 2) = Real.pi - β by ring,
        show β - Real.pi / 2 - α = (β - α) - Real.pi / 2 by ring, Real.sin_sub_pi_div_two, neg_sq] at g
      refine (conv g).trans ((sh_four h a0 ha hb b1).trans (sh_mono ?_))
      rintro p ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, by simpa using h3⟩, h2, h4⟩
    · have g := gap_same (by linarith : 0 ≤ α - Real.pi / 2) (by linarith : α - Real.pi / 2 ≤ β - Real.pi / 2) (by linarith)
      rw [show Real.pi / 2 - (β - Real.pi / 2) = Real.pi - β by ring,
        show β - Real.pi / 2 - (α - Real.pi / 2) = β - α by ring] at g
      have := sh_four h (by linarith : 0 ≤ Real.pi / 2) ha ab b1
      refine (conv (y := Real.cos (β - α) ^ 2) (S := th (Real.pi / 2) + th (α - Real.pi / 2) + th (β - α) +
        th (Real.pi - β)) (by linarith)).trans (this.trans (sh_mono ?_))
      rintro p ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, by simpa using h2⟩, h3, h4⟩

lemma frame_inner {a b c : E} (h : Frame a b c) (p q : E) :
    ⟪p, q⟫_ℝ = ⟪p, a⟫_ℝ * ⟪q, a⟫_ℝ + ⟪p, b⟫_ℝ * ⟪q, b⟫_ℝ + ⟪p, c⟫_ℝ * ⟪q, c⟫_ℝ := by
  have h1 := h.norm_sq p
  have h2 := h.norm_sq q
  have h3 := h.norm_sq (p + q)
  have h4 := norm_add_sq_real p q
  simp only [inner_add_left] at h3
  linarith

/-- Coordinates of a line orthogonal to `a`. -/
lemma line_angle {a b c : E} (h : Frame a b c) {u : E} (nu : ‖u‖ = 1) (au : ⟪a, u⟫_ℝ = 0) :
    ∃ α, 0 ≤ α ∧ α ≤ Real.pi ∧ ∃ s : ℝ, s ^ 2 = 1 ∧ ⟪u, b⟫_ℝ = s * Real.cos α ∧ ⟪u, c⟫_ℝ = s * Real.sin α := by
  have n := h.norm_sq u
  rw [nu, real_inner_comm, au] at n
  have key : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → 0 ≤ y → Real.cos (Real.arccos x) = x ∧ Real.sin (Real.arccos x) = y := by
    intro x y e hy
    refine ⟨Real.cos_arccos (by nlinarith) (by nlinarith), ?_⟩
    rw [Real.sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq hy]
  rcases le_total 0 ⟪u, c⟫_ℝ with hc | hc
  · obtain ⟨k1, k2⟩ := key ⟪u, b⟫_ℝ ⟪u, c⟫_ℝ (by linarith) hc
    exact ⟨_, Real.arccos_nonneg _, Real.arccos_le_pi _, 1, by norm_num, by rw [k1, one_mul], by rw [k2, one_mul]⟩
  · obtain ⟨k1, k2⟩ := key (-⟪u, b⟫_ℝ) (-⟪u, c⟫_ℝ) (by linarith [neg_sq ⟪u, b⟫_ℝ, neg_sq ⟪u, c⟫_ℝ]) (by linarith)
    exact ⟨_, Real.arccos_nonneg _, Real.arccos_le_pi _, -1, by norm_num, by rw [k1]; ring, by rw [k2]; ring⟩

/-- **One incidence.** -/
theorem incidence {a b c u v : E} (h : Frame a b c) (nu : ‖u‖ = 1) (nv : ‖v‖ = 1) (au : ⟪a, u⟫_ℝ = 0)
    (av : ⟪a, v⟫_ℝ = 0) :
    1 - 8 / Real.pi * th (Real.pi / 4) + gain (⟪u, v⟫_ℝ ^ 2) ≤
      sh {p | (⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2) ∧
        ⟪p, u⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, v⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2} := by
  obtain ⟨α, a0, a1, s, hs, u1, u2⟩ := line_angle h nu au
  obtain ⟨β, b0, b1, t, ht, v1, v2⟩ := line_angle h nv av
  rw [real_inner_comm] at au av
  have eu : ∀ p : E, ⟪p, u⟫_ℝ ^ 2 = (Real.cos α * ⟪p, b⟫_ℝ + Real.sin α * ⟪p, c⟫_ℝ) ^ 2 := fun p => by
    rw [frame_inner h p u, au, u1, u2]; linear_combination (Real.cos α * ⟪p, b⟫_ℝ + Real.sin α * ⟪p, c⟫_ℝ) ^ 2 * hs
  have ev : ∀ p : E, ⟪p, v⟫_ℝ ^ 2 = (Real.cos β * ⟪p, b⟫_ℝ + Real.sin β * ⟪p, c⟫_ℝ) ^ 2 := fun p => by
    rw [frame_inner h p v, av, v1, v2]; linear_combination (Real.cos β * ⟪p, b⟫_ℝ + Real.sin β * ⟪p, c⟫_ℝ) ^ 2 * ht
  have euv : ⟪u, v⟫_ℝ ^ 2 = Real.cos (β - α) ^ 2 := by
    rw [ev u, u1, u2, Real.cos_sub]
    linear_combination (Real.cos β * Real.cos α + Real.sin β * Real.sin α) ^ 2 * hs
  rw [euv]
  simp only [eu, ev]
  rcases le_total α β with hab | hab
  · exact sh_angles h a0 hab b1
  · have := sh_angles h b0 hab a1
    rw [show α - β = -(β - α) by ring, Real.cos_neg] at this
    refine this.trans (sh_mono ?_)
    rintro p ⟨k1, k2, k3⟩
    exact ⟨k1, k3, k2⟩

/-- The number `best` through `th (π/4)`. -/
lemma best_eq : best = 24 / Real.pi * th (Real.pi / 4) - 2 := by
  rw [← two_q]
  unfold Polygon.q th
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, show Real.pi / (2 * ((4:ℕ):ℝ)) = Real.pi / 4 / 2 by push_cast; ring]
  have := Real.pi_pos
  push_cast; field_simp; ring

lemma best_lt : 11 * best < 1.026459 := by
  have h := th_quarter.2
  have p := Real.pi_gt_d20
  have hπ := Real.pi_pos
  rw [best_eq]
  have : 24 / Real.pi * th (Real.pi / 4) ≤ 2.09331444 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ]; linarith
  linarith

end Independent
