import SecondInterior.Signs

/-! # Type 3: `x < 0`, `1 + b²x > 0` (064zi, sections 3, 6, 7), and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack

namespace SecondInterior

/-- **Section 3, negative `V`.** -/
theorem Sq.three {B C v x y : ℝ} (h : Sq B C (-v) x y) (v0 : 0 < v) (x0 : x < 0) (d0 : 0 < 1 + B * x) : False := by
  obtain ⟨W, l, n, CW, Cy, yx, -, -, -⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have BC := n.BC; have l0 := n.l0; have eV := n.eV
  have W0 : 0 < W := by linarith
  have H0 : 0 < 1 + B := by linarith
  have J0 : 0 < 1 + C := by linarith
  have BC' := mul_pos B0 C0
  have X0 : 0 < 1 - x := by linarith
  have X2 : 0 < (x - 1) ^ 2 := by have := pow_pos X0 2; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 + B * x := ⟨_, rfl⟩
  have Bx := mul_pos B0 (neg_pos.2 x0)
  have δ1 : δ < 1 := by rw [hδ]; linarith
  rw [← hδ] at d0
  have y1 : y < 1 := by rw [yx]; have := mul_pos (by linarith : 0 < W - 1) (neg_pos.2 x0); linarith
  have N0 : 0 < 1 + B + C * (-v) ^ 2 := by have : 0 < C * v ^ 2 := by positivity
                                           linarith
  have CHy : C * (1 + B) * -y = B * (1 - x) - δ * ((1 + B) * (1 + C) - 1) := by rw [hδ]; linear_combination (-(1 + B)) * Cy
  -- (4)
  have four : 4 * (C * (C * W) * δ) < 1 ∧ C * v < 1 := by
    have pass : ∀ p : ℝ, 0 ≤ p → -y ≤ p * (1 - x) → p * (C * (1 + B)) < B → (1 + B + v) * ((1 + B) * p) * C < B * (1 + B + C * (-v) ^ 2) → False := fun p p0 h1 h2 h3 => by
      have g1 := mul_le_mul_of_nonneg_right h1 X0.le
      have g2 : 0 ≤ (1 - x) * (1 - x - y) := mul_nonneg X0.le (by linarith)
      have g3 := mul_le_mul_of_nonneg_left h1 H0.le
      have g4 := mul_le_mul_of_nonneg_right g3 X0.le
      have g5 := mul_pos (mul_pos v0 d0) X0
      have g6 : 0 ≤ ((1 + B) * (1 - x - y) + v * (1 - x - δ)) * (1 - x) := mul_nonneg (add_nonneg (mul_nonneg H0.le (by linarith)) (mul_nonneg v0.le (by linarith))) X0.le
      have g7 : 1 * ((1 + B) * p) * (C * (1 + B)) < B * (1 + B + C * (-v) ^ 2) := by
        have := mul_lt_mul_of_pos_left h2 H0; have : 0 < B * (C * v ^ 2) := by positivity
        linarith
      rw [hδ] at g5 g6
      obtain ⟨b, c, hB, hC, h⟩ := h
      subst hB hC
      exact h.bd (by linarith) p 1 ((1 + b ^ 2) * p) (1 + b ^ 2 + v) p0 (by positivity) le_rfl (by have : 0 ≤ (1 + b ^ 2) * p := by positivity
                                                                                                   linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) h3 g7 (by linarith)
    have y0 : y < 0 := by
      by_contra q; exact pass 0 le_rfl (by linarith) (by linarith) (by have := mul_pos B0 N0; linarith)
    have pX : -y / (1 - x) * (1 - x) = -y := div_mul_cancel₀ _ X0.ne'
    have HJ : 0 < (1 + B) * (1 + C) - 1 := by linarith
    have c11 : -y / (1 - x) * (C * (1 + B)) < B := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ X0]; have := mul_pos d0 HJ; linarith
    have f : B * (1 + B + C * (-v) ^ 2) * (1 - x) ≤ (1 + B + v) * (C * (1 + B) * -y) := by
      by_contra q; push Not at q
      refine pass (-y / (1 - x)) (div_nonneg (by linarith) X0.le) pX.ge c11 ?_
      refine lt_of_mul_lt_mul_right (?_ : _ * (1 - x) < _ * (1 - x)) X0.le
      have e : (1 + B + v) * ((1 + B) * (-y / (1 - x))) * C * (1 - x) = (1 + B + v) * (1 + B) * C * (-y / (1 - x) * (1 - x)) := by ring
      rw [e, pX]; linarith
    rw [CHy] at f
    have g1 : δ * ((1 + B) * (1 + C) - 1) * (1 + B + v) ≤ B * (1 - x) * (v - C * v ^ 2) := by linarith
    have g2 : 0 < δ * ((1 + B) * (1 + C) - 1) * (1 + B + v) := by positivity
    have BX := mul_pos B0 X0
    have g3 : 0 < v - C * v ^ 2 := (mul_pos_iff_of_pos_left BX).1 (by linarith)
    have g4 : C * v < 1 := by refine lt_of_mul_lt_mul_left (?_ : v * _ < v * _) v0.le; linarith
    refine ⟨?_, g4⟩
    -- `4 C (v - C v²) ≤ 1`, `B (1-x) < 1 + B`
    have g5 : 4 * C * (v - C * v ^ 2) ≤ 1 := by have := sq_nonneg (2 * (C * v) - 1); linarith
    have g6 := mul_le_mul_of_nonneg_left g5 BX.le
    have g7 := mul_le_mul_of_nonneg_left g1 (by linarith : 0 ≤ 4 * C)
    have g8 : B * (1 - x) < 1 + B := by linarith
    have e : (1 + B) * (1 + C) - 1 = C * W := by linarith
    rw [e] at g7 g2
    have g9 : 0 < 4 * (C * (C * W) * δ) * v := by positivity
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + B) < _ * (1 + B)) H0.le; linarith
  obtain ⟨f1, f2⟩ := four
  have CWJ : 4 * (1 + C) ≤ C * (C * W) := by
    rw [CW]; have := mul_le_mul_of_nonneg_right BC J0.le; have : 0 < C * C := mul_pos C0 C0; linarith
  rcases lt_or_ge C 1 with C1 | C1
  · have sm : 16 * ((1 + C) * δ) ≤ 1 := by have := mul_le_mul_of_nonneg_right CWJ d0.le; linarith
    obtain ⟨b, c, hB, hC, h⟩ := h
    subst hB hC
    have h' : Thr b c (-v) (-(-x)) (-(-y)) := by rw [neg_neg, neg_neg]; exact h
    exact h'.ace_near d0 (by rw [hδ]; ring) (by rw [hδ]; linarith) v0 C1 f2.le sm
  · -- drop `C, E`
    obtain ⟨k, hk⟩ : ∃ k, k = W * -x / ((1 + C) * δ) := ⟨_, rfl⟩
    have Jδ := mul_pos J0 d0
    have kD : k * ((1 + C) * δ) = W * -x := by rw [hk]; exact div_mul_cancel₀ _ Jδ.ne'
    have k0 : 0 < k := by rw [hk]; have := neg_pos.2 x0; positivity
    have kC : W < C * k := by
      refine lt_of_mul_lt_mul_right (?_ : _ * ((1 + C) * δ) < _ * ((1 + C) * δ)) Jδ.le
      have e : C * k * ((1 + C) * δ) = W * (C * -x) := by linear_combination C * kD
      rw [e]; refine mul_lt_mul_of_pos_left ?_ W0
      refine lt_of_mul_lt_mul_left (?_ : B * _ < B * _) B0.le
      have i1 : B * (C * -x) = C * (1 - δ) := by rw [hδ]; ring
      rw [i1]
      have i2 := mul_le_mul_of_nonneg_right C1 (mul_pos (mul_pos C0 W0) d0).le
      have i3 : C * W * δ = (B + C + B * C) * δ := by rw [CW]
      linarith
    have c12 : 1 * k * (W - 1) * W < W + B * (1 + C) * k ^ 2 := by
      have e : B * (1 + C) = C * (W - 1) := by linarith
      rw [e]; have := mul_lt_mul_of_pos_left kC (mul_pos k0 (by linarith : 0 < W - 1)); linarith
    have R0 : 0 < W + B * (1 + C) * k ^ 2 := by positivity
    have kW : k ≤ k * W := by have := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ W) k0.le; linarith
    have kCv : 0 < k * (C * v) := by positivity
    have kCv' := mul_le_mul_of_nonneg_left f2.le k0.le
    have kv := mul_pos k0 v0
    rw [hδ] at kD
    obtain ⟨b, c, hB, hC, h⟩ := h
    subst hB hC
    exact h.ce W (-k) CW (by linarith) (by linarith) 0 1 k 1 le_rfl k0.le le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [mul_zero, zero_mul]; exact one_pos) (by rw [neg_sq]; exact c12) (by rw [neg_sq]; exact c12) (by rw [mul_zero, zero_mul, zero_mul, neg_sq]; exact R0)

/-- **(5)**: failure at `B, D` for positive `V`. -/
theorem Sq.five {B C V x y : ℝ} (h : Sq B C V x y) (V0 : 0 < V) (x0 : x < 0) (d0 : 0 < 1 + B * x) : B * (1 + B + C * V ^ 2) ≤ (1 + B) * V * C := by
  obtain ⟨W, l, n, CW, Cy, yx, -, -, -⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have BC := n.BC; have l0 := n.l0; have eV := n.eV; have lC := n.lC
  have W0 : 0 < W := by linarith
  have H0 : 0 < 1 + B := by linarith
  have J0 : 0 < 1 + C := by linarith
  have BC' := mul_pos B0 C0
  have X0 : 0 < 1 - x := by linarith
  have Bx := mul_pos B0 (neg_pos.2 x0)
  have y1 : y < 1 := by rw [yx]; have := mul_pos (by linarith : 0 < W - 1) (neg_pos.2 x0); linarith
  by_contra q; push Not at q
  have N0 : 0 < B * (C * V ^ 2) := by positivity
  have pX : -y / (1 - x) * (1 - x) = -y := div_mul_cancel₀ _ X0.ne'
  have HJ : 0 < (1 + B) * (1 + C) - 1 := by linarith
  have CHy : C * (1 + B) * -y = B * (1 - x) - (1 + B * x) * ((1 + B) * (1 + C) - 1) := by linear_combination (-(1 + B)) * Cy
  have p1 := le_max_left 0 (-y / (1 - x)); have p2 := le_max_right 0 (-y / (1 - x))
  have c11 : 1 * max 0 (-y / (1 - x)) * (C * (1 + B)) < B := by
    rcases max_choice 0 (-y / (1 - x)) with w | w <;> rw [w]
    · linarith
    · rw [one_mul, div_mul_eq_mul_div, div_lt_iff₀ X0]; have := mul_pos d0 HJ; linarith
  have g1 : -y ≤ max 0 (-y / (1 - x)) * (1 - x) := by have := mul_le_mul_of_nonneg_right p2 X0.le; rwa [pX] at this
  have g1' := mul_le_mul_of_nonneg_right g1 X0.le
  have r1 := le_max_left V l; have r2 := le_max_right V l
  have c12 : 1 * max V l * (C * (1 + B)) < B * (1 + B + C * V ^ 2) := by
    rcases max_choice V l with w | w <;> rw [w]
    · linarith
    · have : 1 * l * (C * (1 + B)) = B * (1 + B) := by rw [← lC]; ring
      rw [this]; linarith
  have g2 : 0 ≤ (1 - x) * (1 - x - y) := mul_nonneg X0.le (by linarith)
  have g3 : 0 ≤ ((1 + B) * (1 - x - y) + V * (1 + B * x)) * (1 - x) := mul_nonneg (add_nonneg (mul_nonneg H0.le (by linarith)) (mul_nonneg V0.le d0.le)) X0.le
  have g4 : V * (1 + B * x) - (1 + B) * y ≤ max V l * (1 - x) := by
    have e : V * (1 + B * x) - (1 + B) * y = (V - W) * (1 + B * x) + l * (1 - x) := by rw [yx, eV]; ring
    rw [e]
    rcases le_total V W with w | w
    · have := mul_nonneg (sub_nonneg.2 w) d0.le; have := mul_le_mul_of_nonneg_right r2 X0.le; linarith
    · have i1 := mul_le_mul_of_nonneg_left (by linarith : 1 + B * x ≤ 1 - x) (sub_nonneg.2 w)
      have i2 := mul_le_mul_of_nonneg_right (by linarith : V - W + l ≤ V) X0.le
      have i3 := mul_le_mul_of_nonneg_right r1 X0.le
      linarith
  have g5 := mul_le_mul_of_nonneg_right g4 X0.le
  have c21 : (1 + B) * max 0 (-y / (1 - x)) * (C * (1 + B)) < B * (1 + B + C * V ^ 2) := by have := mul_lt_mul_of_pos_left c11 H0; linarith
  obtain ⟨b, c, hB, hC, h⟩ := h
  subst hB hC
  exact h.bd (by linarith) _ 1 _ (1 + b ^ 2) p1 (V0.le.trans r1) le_rfl r1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) c11 (by linarith) c12 c21

/-- **(8)**, for `V < 1`, without denominators; `ρ = -b²x`, `Λ = V₀ - 1`. -/
theorem Sq.eight {B C V x y W ρ : ℝ} (h : Sq B C V x y) (CW : C * W = B + C + B * C) (V0 : 0 < V) (V1 : V < 1) (hρ : ρ = -(B * x)) (ρ0 : 0 < ρ) (ρ1 : ρ < 1) (L4 : W - 1 < 4 * C) :
    (W - 1) * (1 - ρ) * (C * (1 - ρ) - ρ) + W * ρ ^ 2 ≤ V * (C * (W - 1) * (1 - ρ) + ρ ^ 2) := by
  obtain ⟨W', l, n, CW', Cy, yx, -, -, -⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have BC := n.BC
  have : W' = W := mul_left_cancel₀ C0.ne' (by rw [CW', CW])
  subst this
  have l0 := n.l0; have eV := n.eV
  have W0 : 0 < W' := by linarith
  have L0 : 0 < W' - 1 := by linarith
  have J0 : 0 < 1 + C := by linarith
  have VW : 0 < W' - V := by linarith
  have δ0 : 0 < 1 - ρ := by linarith
  have BJ : B * (1 + C) = C * (W' - 1) := by linarith
  have CL := mul_pos C0 L0
  by_contra q; push Not at q
  obtain ⟨k, hk⟩ : ∃ k, k = W' * ρ / (C * (W' - 1) * (1 - ρ)) := ⟨_, rfl⟩
  have kD : k * (C * (W' - 1) * (1 - ρ)) = W' * ρ := by rw [hk]; exact div_mul_cancel₀ _ (by positivity)
  have k0 : 0 < k := by rw [hk]; positivity
  have a0 : V / (W' - V) * (W' - V) = V := div_mul_cancel₀ _ VW.ne'
  have a1 : 0 < V / (W' - V) := by positivity
  obtain ⟨z, hz⟩ : ∃ z, z = (V + k * (1 + C * V)) / (W' - V) := ⟨_, rfl⟩
  have zW : z * (W' - V) = V + k * (1 + C * V) := by rw [hz]; exact div_mul_cancel₀ _ VW.ne'
  have z0 : 0 < z := by rw [hz]; positivity
  have r1 := le_max_left (k - 1) z; have r2 := le_max_right (k - 1) z
  have c11 : 1 * (V / (W' - V)) * (W' - 1) < 1 := by rw [one_mul, div_mul_eq_mul_div, div_lt_one VW]; have := mul_lt_mul_of_pos_left V1 W0; linarith
  have c12 : 1 * max (k - 1) z * (W' - 1) * W' < W' + C * (W' - 1) * k ^ 2 := by
    rcases max_choice (k - 1) z with w | w <;> rw [w]
    · -- a negative discriminant
      refine lt_of_mul_lt_mul_left (?_ : (4 * C) * _ < (4 * C) * _) (by linarith)
      have i1 := mul_nonneg L0.le (sq_nonneg (2 * C * k - W'))
      have i2 := mul_lt_mul_of_pos_left L4 (mul_pos W0 W0)
      have i3 := mul_lt_mul_of_pos_left L4 W0
      linarith
    · refine lt_of_mul_lt_mul_right (?_ : _ * ((W' - V) * (C * (W' - 1) * (1 - ρ) ^ 2)) < _ * ((W' - V) * (C * (W' - 1) * (1 - ρ) ^ 2))) (by positivity)
      have e1 : 1 * z * (W' - 1) * W' * ((W' - V) * (C * (W' - 1) * (1 - ρ) ^ 2)) = W' * (W' - 1) * (V * (C * (W' - 1) * (1 - ρ) ^ 2) + W' * ρ * (1 - ρ) * (1 + C * V)) := by
        linear_combination (W' * (W' - 1) * (C * (W' - 1) * (1 - ρ) ^ 2)) * zW + (W' * (W' - 1) * (1 - ρ) * (1 + C * V)) * kD
      have e2 : (W' + C * (W' - 1) * k ^ 2) * ((W' - V) * (C * (W' - 1) * (1 - ρ) ^ 2)) = W' * (C * (W' - 1) * (1 - ρ) ^ 2 + W' * ρ ^ 2) * (W' - V) := by
        linear_combination ((W' - V) * (k * (C * (W' - 1) * (1 - ρ)) + W' * ρ)) * kD
      rw [e1, e2]
      have := mul_lt_mul_of_pos_left q (mul_pos W0 W0); linarith
  rw [← BJ] at c12
  have R2 : 0 < B * (1 + C) * k ^ 2 := by positivity
  have c21 : 1 * (V / (W' - V)) * (W' - 1) * W' < W' + B * (1 + C) * k ^ 2 := by have := mul_lt_mul_of_pos_right c11 W0; linarith
  have mD : -k * ((1 + C) * (1 + B * x)) = W' * x := by
    refine mul_left_cancel₀ B0.ne' ?_
    have e : 1 + B * x = 1 - ρ := by rw [hρ]; ring
    rw [e]; have e' : B * (W' * x) = -(W' * ρ) := by rw [hρ]; ring
    rw [e', ← kD, ← BJ]; ring
  have kW : k ≤ z * W' := by
    refine le_of_mul_le_mul_right (?_ : _ * (W' - V) ≤ _ * (W' - V)) VW
    have e : z * W' * (W' - V) = W' * (V + k * (1 + C * V)) := by rw [← zW]; ring
    rw [e]; have : 0 < W' * V + W' * k * (C * V) + k * V := by positivity
    linarith
  have kW' : k ≤ max (k - 1) z * W' := kW.trans (mul_le_mul_of_nonneg_right r2 W0.le)
  have zz : V + k * (1 + C * V) ≤ max (k - 1) z * (W' - V) := by rw [← zW]; exact mul_le_mul_of_nonneg_right r2 VW.le
  have kCV : 0 < k * (1 + C * V) := by positivity
  obtain ⟨b, c, hB, hC, h⟩ := h
  subst hB hC
  exact h.ce W' (-k) CW mD (by linarith) (V / (W' - V)) 1 (max (k - 1) z) 1 a1.le (z0.le.trans r2) le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) a0.ge (by linarith) (by linarith) c11 (by rw [neg_sq]; exact c12) (by rw [neg_sq]; exact c12) (by rw [neg_sq]; exact c21)

end SecondInterior
