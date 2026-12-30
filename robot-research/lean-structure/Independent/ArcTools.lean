import Independent.Two
import Independent.Series

/-!
# Two arcs with a common point (note 007, "Arcs")

`key`: `K + L log(sin u) < u` for `0 < u ≤ π/2` (the text: the tangent of the convex function
`arcsin(e^{-t})` with slope `-L`).  `arcs_meet`: planar vectors of lengths `R`, `S` whose directions
differ by at most `B + B'` satisfy `RS(1 - cos δ) < 2`.
-/

open scoped InnerProductSpace

namespace Independent

/-- The rational check: `K < arctan L + (L/2) log(1 + 1/L²)`. -/
lemma K_lt : 1.18577 + 47 / 40 * Real.log (47 / √3809) < Real.arctan (47 / 40) := by
  have h1 : Real.arctan (47 / 40) = Real.pi / 4 + Real.arctan (7 / 87) := by
    rw [← Real.arctan_one, Real.arctan_add (by norm_num)]; norm_num
  have h2 : (0.0802868:ℝ) ≤ Real.arctan (7 / 87) :=
    le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 4) (by decide) (by norm_num))
  have h3 : Real.log (47 / √3809) = -(1 / 2) * Real.log (3809 / 2209) := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_sqrt (by norm_num),
      Real.log_div (by norm_num) (by norm_num), show (2209:ℝ) = 47 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have h4 : (0.5448266:ℝ) ≤ Real.log (3809 / 2209) := by
    have := Real.sum_range_le_log_div (x := 800 / 3009) (by norm_num) (by norm_num) 6
    rw [show (1 + 800 / 3009) / (1 - 800 / 3009) = (3809 / 2209 : ℝ) by norm_num] at this
    refine le_trans ?_ (by linarith : 2 * ∑ i ∈ Finset.range 6, ((800:ℝ) / 3009) ^ (2 * i + 1) / (2 * i + 1) ≤ _)
    norm_num [Finset.sum_range_succ]
  have := Real.pi_gt_d20
  rw [h1, h3]; linarith

/-- `K + L log(sin u) < u`. -/
lemma key {u : ℝ} (h0 : 0 < u) (h1 : u ≤ Real.pi / 2) : 1.18577 + 47 / 40 * Real.log (Real.sin u) < u := by
  have hπ := Real.pi_pos
  set u0 := Real.arctan (47 / 40) with hu0
  have p0 : 0 < u0 := Real.arctan_pos.2 (by norm_num)
  have p1 : u0 < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have ss : ∀ y, 0 < y → y ≤ Real.pi / 2 → 0 < Real.sin y := fun y a b => Real.sin_pos_of_pos_of_lt_pi a (by linarith)
  have s0 : Real.sin u0 = 47 / √3809 := by
    rw [hu0, Real.sin_arctan, show (1:ℝ) + (47 / 40) ^ 2 = 3809 / 40 ^ 2 by norm_num,
      Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
    field_simp
  have t0 : Real.sin u0 = 47 / 40 * Real.cos u0 := by
    have := Real.tan_arctan (47 / 40)
    rwa [← hu0, Real.tan_eq_sin_div_cos, div_eq_iff (Real.cos_pos_of_mem_Ioo ⟨by linarith, p1⟩).ne'] at this
  let ψ : ℝ → ℝ := fun y => y - 47 / 40 * Real.log (Real.sin y)
  have d : ∀ y, 0 < y → y ≤ Real.pi / 2 → HasDerivAt ψ (1 - 47 / 40 * (Real.cos y / Real.sin y)) y := by
    intro y a b
    exact (hasDerivAt_id y).sub (((Real.hasDerivAt_sin y).log (ss y a b).ne').const_mul _)
  -- the sign of the derivative: `sin (y - u0)`
  have sg : ∀ y, 0 < y → y ≤ Real.pi / 2 →
      1 - 47 / 40 * (Real.cos y / Real.sin y) = Real.sin (y - u0) / (Real.sin y * Real.cos u0) := by
    intro y a b
    have := ss y a b
    have c := Real.cos_pos_of_mem_Ioo ⟨by linarith, p1⟩
    rw [Real.sin_sub, t0]; field_simp
  have mn : ψ u0 ≤ ψ u := by
    rcases le_total u u0 with h | h
    · have hs : ∀ y ∈ Set.Icc u u0, 0 < y ∧ y ≤ Real.pi / 2 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
      refine antitoneOn_of_deriv_nonpos (convex_Icc u u0)
        (fun y hy => (d y (hs y hy).1 (hs y hy).2).continuousAt.continuousWithinAt)
        (fun y hy => ?_) (fun y hy => ?_) ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
      · have := hs y (interior_subset hy)
        exact (d y this.1 this.2).differentiableAt.differentiableWithinAt
      · have hy' := interior_subset hy
        have := hs y hy'
        rw [(d y this.1 this.2).deriv, sg y this.1 this.2]
        exact div_nonpos_of_nonpos_of_nonneg
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hy'.2]) (by linarith))
          (mul_nonneg (ss y this.1 this.2).le (Real.cos_pos_of_mem_Ioo ⟨by linarith, p1⟩).le)
    · have hs : ∀ y ∈ Set.Icc u0 u, 0 < y ∧ y ≤ Real.pi / 2 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
      refine monotoneOn_of_deriv_nonneg (convex_Icc u0 u)
        (fun y hy => (d y (hs y hy).1 (hs y hy).2).continuousAt.continuousWithinAt)
        (fun y hy => ?_) (fun y hy => ?_) ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
      · have := hs y (interior_subset hy)
        exact (d y this.1 this.2).differentiableAt.differentiableWithinAt
      · have hy' := interior_subset hy
        have := hs y hy'
        rw [(d y this.1 this.2).deriv, sg y this.1 this.2]
        exact div_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hy'.1]) (by linarith))
          (mul_nonneg (ss y this.1 this.2).le (Real.cos_pos_of_mem_Ioo ⟨by linarith, p1⟩).le)
  have := K_lt
  rw [← s0, ← hu0] at this
  simp only [ψ] at mn
  linarith

/-- **Two arcs with a common point.** -/
lemma arcs_meet {R S δ : ℝ} (hR : 0 < R) (hS : 0 < S) (h0 : 0 ≤ δ) (h1 : δ ≤ Real.pi)
    (h : δ ≤ (1.18577 - 47 / 40 * Real.log R) + (1.18577 - 47 / 40 * Real.log S)) :
    R * S * (1 - Real.cos δ) < 2 := by
  have p : 0 < R * S := mul_pos hR hS
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have e : 1 - Real.cos δ = 2 * Real.sin (δ / 2) ^ 2 := by
    have := Real.cos_two_mul (δ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    have := Real.sin_sq_add_cos_sq (δ / 2)
    linarith
  have s : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have k := key (u := δ / 2) (by linarith) (by linarith)
  have l : Real.log (R * S * Real.sin (δ / 2) ^ 2) < 0 := by
    rw [Real.log_mul p.ne' (by positivity), Real.log_mul hR.ne' hS.ne', Real.log_pow]
    push_cast; linarith
  have := (Real.log_neg_iff (by positivity)).1 l
  rw [e]; linarith

end Independent
