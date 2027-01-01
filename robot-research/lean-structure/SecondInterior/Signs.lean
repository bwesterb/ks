import SecondInterior.Inner

/-! # Type 3: the sign cases (064zi, sections 2 and 3), in `B = b²`, `C = c²`, `W = V₀ = 1 + λ + B` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack

namespace SecondInterior

def Sq (B C V x y : ℝ) : Prop := ∃ b c : ℝ, B = b ^ 2 ∧ C = c ^ 2 ∧ Thr b c V x y

theorem Sq.nu {B C V x y : ℝ} (h : Sq B C V x y) : ∃ W l, Nu B C W l ∧ C * W = B + C + B * C ∧ C * y = C + B * (1 + C) * x ∧ y = 1 + (W - 1) * x ∧ V ≠ 0 ∧ x ≠ 0 ∧ 1 + B * x ≠ 0 := by
  obtain ⟨b, c, rfl, rfl, h⟩ := h
  obtain ⟨two, h1, h2, h3⟩ := h.bc
  obtain ⟨hb, hc, hy, -⟩ := h
  have c2 := pow_pos hc 2; have b2 := pow_pos hb 2
  have e : c ^ 2 * (1 + b ^ 2 / c ^ 2 + b ^ 2) = b ^ 2 + c ^ 2 + b ^ 2 * c ^ 2 := by field_simp; ring
  refine ⟨1 + b ^ 2 / c ^ 2 + b ^ 2, b ^ 2 / c ^ 2, ⟨b2, c2, by positivity, ?_, by field_simp, rfl⟩, e, hy, ?_, h1, h2, h3⟩
  · have := pow_le_pow_left₀ zero_le_two two 2; linarith
  · refine mul_left_cancel₀ c2.ne' ?_; linear_combination hy - x * e

/-- **Section 2, positive `V`**: failure at `A, B` gives `V ≤ λ/H`. -/
theorem Sq.small {B C V x y : ℝ} (h : Sq B C V x y) (V0 : 0 < V) (s : 0 < x ∨ 1 + B * x < 0) : C * (1 + B) * V ≤ B := by
  obtain ⟨W, m, n, CW, Cy, yx, -, -, -⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have BC := n.BC
  have H0 : 0 < 1 + B := by linarith
  have BC' := mul_pos B0 C0
  by_contra q; push Not at q
  have y2 : ∀ u : ℝ, y ≠ 0 → u / y * y ^ 2 = u * y := fun u h => by field_simp
  have iV : 1 / V * V ^ 2 = V := by field_simp
  have i0 : 0 < 1 / V := by positivity
  rcases s with x0 | d0
  · have Bx := mul_pos B0 x0
    have y1 : 1 < y := by have : C * 1 < C * y := by rw [Cy]; have := mul_pos Bx C0; linarith
                          exact lt_of_mul_lt_mul_left this C0.le
    have y0 : 0 < y := by linarith
    have xy := mul_pos x0 y0
    have l1 := le_max_left (1 / V) (x / y); have l2 := le_max_right (1 / V) (x / y)
    have g1 : B * x < C * (1 + B) * y := by have := mul_pos Bx C0; have := mul_pos BC' y0; linarith
    have g2 : 1 * max (1 / V) (x / y) * B < C * (1 + B) := by
      rcases max_choice (1 / V) (x / y) with w | w <;> rw [w]
      · rw [one_mul, div_mul_eq_mul_div, div_lt_iff₀ V0]; linarith
      · rw [one_mul, div_mul_eq_mul_div, div_lt_iff₀ y0]; linarith
    have g3 := mul_le_mul_of_nonneg_right l1 (sq_nonneg V); have g4 := mul_le_mul_of_nonneg_right l2 (sq_nonneg y)
    rw [iV] at g3; rw [y2 _ y0.ne'] at g4
    have yy := mul_pos y0 y0
    obtain ⟨b, c, hB, hC, h⟩ := h
    subst hB hC
    exact h.ab y0.ne' _ 0 _ 1 (i0.le.trans l1) (i0.le.trans l1) le_rfl le_rfl (by linarith) g3 (by linarith) g4 (by have := mul_pos (by linarith : 0 < y - 1) y0; linarith) (by linarith) (by rw [zero_mul, zero_mul]; exact C0) g2 (by rw [zero_mul, zero_mul]; positivity) g2
  · -- `x = -X`, `y = -Y`
    have Bx : 1 < B * -x := by linarith
    have X0 : 0 < -x := (mul_pos_iff_of_pos_left B0).1 (by linarith)
    have CY : C * -y = B * (1 + C) * -x - C := by linarith
    have Y0 : 0 < -y := (mul_pos_iff_of_pos_left C0).1 (by rw [CY]; have := mul_lt_mul_of_pos_right Bx C0; linarith)
    have y0 : y ≠ 0 := by linarith
    have l1 := le_max_left (1 / V) (x / y); have l2 := le_max_right (1 / V) (x / y)
    have g0 : B * (1 - x) < C * (1 + B) * -y := by
      have e : C * (1 + B) * -y = (1 + B) * (B * (1 + C) * -x - C) := by rw [← CY]; ring
      rw [e]; have := mul_pos (by linarith : 0 < (1 + B) * (1 + C) - 1) (by linarith : 0 < B * -x - 1); linarith
    have e1 : x / y = -x / -y := by rw [neg_div_neg_eq]
    have e2 : (x - 1) / y = (1 - x) / -y := by rw [← neg_div_neg_eq]; ring_nf
    have g2 : 1 * max (1 / V) (x / y) * B < C * (1 + B) := by
      rcases max_choice (1 / V) (x / y) with w | w <;> rw [w]
      · rw [one_mul, div_mul_eq_mul_div, div_lt_iff₀ V0]; linarith
      · rw [one_mul, e1, div_mul_eq_mul_div, div_lt_iff₀ Y0]; linarith
    have g3 := mul_le_mul_of_nonneg_right l1 (sq_nonneg V); have g4 := mul_le_mul_of_nonneg_right l2 (sq_nonneg y)
    rw [iV] at g3; rw [y2 _ y0] at g4
    have g5 := y2 (x - 1) y0
    have g6 : 1 * ((x - 1) / y) * B < C * (1 + B) := by rw [one_mul, e2, div_mul_eq_mul_div, div_lt_iff₀ Y0]; linarith
    have g7 : 0 ≤ (x - 1) / y := by rw [e2]; exact div_nonneg (by linarith) Y0.le
    have xy := mul_pos X0 Y0
    have yy := mul_pos Y0 Y0
    obtain ⟨b, c, hB, hC, h⟩ := h
    subst hB hC
    exact h.ab y0 _ 0 _ 1 (i0.le.trans l1) g7 le_rfl le_rfl (by linarith) g3 (by linarith) g4 (by linarith) g5.ge (by rw [zero_mul, zero_mul]; exact C0) g6 (by rw [zero_mul, zero_mul]; positivity) g2

/-- `T (1+c²) = (1+c²y)² + b²(1+c²) V₀ x²`. -/
theorem tee {B C W x y : ℝ} (CW : C * W = B + C + B * C) (Cy : C * y = C + B * (1 + C) * x) (C0 : 0 < C) : (1 + C) * (1 + B * x ^ 2 + C * y ^ 2) = ((1 + C) * (1 + B * x)) ^ 2 + B * (1 + C) * W * x ^ 2 := by
  have e1 : y = (C + B * (1 + C) * x) / C := by field_simp; linarith
  have e2 : W = (B + C + B * C) / C := by field_simp; linarith
  rw [e1, e2]; field_simp; ring

/-- **Section 2**: for `0 < V < 1` the test `C, E` works if `T(1-V) > Λ x V`. -/
theorem Sq.ce_pos {B C V x y W : ℝ} (h : Sq B C V x y) (CW : C * W = B + C + B * C) (V0 : 0 < V) (V1 : V < 1) (s : 0 < x ∨ 1 + B * x < 0) (key : (W - 1) * x * V < (1 + B * x ^ 2 + C * y ^ 2) * (1 - V)) : False := by
  obtain ⟨W', l, n, CW', Cy, yx, -, -, d0⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have BC := n.BC
  have : W' = W := mul_left_cancel₀ C0.ne' (by rw [CW', CW])
  subst this
  have l0 := n.l0; have eV := n.eV; have lC := n.lC
  have W0 : 0 < W' := by linarith
  have J0 : 0 < 1 + C := by linarith
  have VW : 0 < W' - V := by linarith
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + C) * (1 + B * x) := ⟨_, rfl⟩
  have D0 : D ≠ 0 := by rw [hD]; exact mul_ne_zero J0.ne' d0
  have D2 : 0 < D ^ 2 := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = W' * x / D := ⟨_, rfl⟩
  have mD : m * D = W' * x := by rw [hm]; exact div_mul_cancel₀ _ D0
  have m0 : 0 < m := by
    have : 0 < m * D ^ 2 := by
      have e : m * D ^ 2 = W' * (x * D) := by linear_combination D * mD
      rw [e]; refine mul_pos W0 ?_
      rcases s with s | s
      · have : 0 < D := by rw [hD]; have := mul_pos B0 s; positivity
        exact mul_pos s this
      · have : 0 < -D := by rw [hD]; have := mul_pos J0 (neg_pos.2 s); linarith
        have x0 : 0 < -x := (mul_pos_iff_of_pos_left B0).1 (by linarith)
        have := mul_pos x0 this; linarith
    exact (mul_pos_iff_of_pos_right D2).1 this
  have VL : V ≤ W' - 1 := by
    have := mul_lt_mul_of_pos_left V1 B0
    have g := h.small V0 s
    have : V ≤ l := by refine le_of_mul_le_mul_left (?_ : C * _ ≤ C * _) C0; have := mul_pos (mul_pos C0 B0) V0; linarith
    linarith
  have a0 : V / (W' - V) * (W' - V) = V := div_mul_cancel₀ _ VW.ne'
  have a1 : 0 < V / (W' - V) := by positivity
  have mCV : 0 < m * (C * V) := by positivity
  have c11 : 1 * (V / (W' - V)) * (W' - 1) < 1 := by rw [one_mul, div_mul_eq_mul_div, div_lt_one VW]; have := mul_lt_mul_of_pos_left V1 W0; linarith
  have c22 : (1 + m) * (V / (W' - V)) * (W' - 1) * W' < W' + B * (1 + C) * m ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * ((W' - V) * D ^ 2) < _ * ((W' - V) * D ^ 2)) (by positivity)
    have t := tee CW Cy C0
    rw [← hD] at t
    have e1 : (1 + m) * (V / (W' - V)) * (W' - 1) * W' * ((W' - V) * D ^ 2) = W' * ((D ^ 2 + W' * x * D) * V * (W' - 1)) := by linear_combination ((1 + m) * (W' - 1) * W' * D ^ 2) * a0 + (V * (W' - 1) * W' * D) * mD
    have e2 : (W' + B * (1 + C) * m ^ 2) * ((W' - V) * D ^ 2) = W' * (((1 + C) * (1 + B * x ^ 2 + C * y ^ 2)) * (W' - V)) := by rw [t]; linear_combination (B * (1 + C) * (W' - V) * (m * D + W' * x)) * mD
    rw [e1, e2]
    refine mul_lt_mul_of_pos_left ?_ W0
    have e3 : D ^ 2 + W' * x * D = (1 + C) * (1 + B * x ^ 2 + C * y ^ 2 + W' * x) := by
      have : (1 + C) * (1 + B * x ^ 2 + C * y ^ 2 + W' * x) = D ^ 2 + B * (1 + C) * W' * x ^ 2 + (1 + C) * (W' * x) := by rw [← t]; ring
      rw [this, hD]; ring
    have g1 := mul_lt_mul_of_pos_left key (mul_pos J0 W0)
    rw [e3]; linarith
  have c12 : 1 * (V / (W' - V)) * (W' - 1) * W' < W' + B * (1 + C) * m ^ 2 := by
    refine lt_of_le_of_lt ?_ c22
    have : 0 ≤ m * (V / (W' - V)) * (W' - 1) * W' := by have : 0 < W' - 1 := by linarith
                                                        positivity
    linarith
  have d3 : -(1 + m) * (W' - V) ≤ V - m * (1 + C * V) := by
    -- `W - 1 - V(1+C) ≥ 0`
    have g := h.small V0 s
    have g1 : V * (1 + C) ≤ W' - 1 := by
      refine le_of_mul_le_mul_left (?_ : C * _ ≤ C * _) C0
      have i3 := mul_pos (mul_pos C0 B0) V0
      have i2 := mul_le_mul_of_nonneg_right (by linarith : C * V ≤ B) J0.le
      have i4 : C * (W' - 1) = B + B * C := by linarith
      rw [i4]; linarith
    have := mul_le_mul_of_nonneg_left g1 m0.le; linarith
  have mW : m ≤ (1 + m) * W' := by have := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ W') m0.le; linarith
  have c21 : (1 + m) * (V / (W' - V)) * (W' - 1) * W' < W' + B * (1 + C) * m ^ 2 := c22
  rw [hD] at mD
  obtain ⟨b, c, hB, hC, h⟩ := h
  subst hB hC
  exact h.ce W' m CW mD (by linarith) (V / (W' - V)) 1 (V / (W' - V)) (1 + m) a1.le a1.le le_rfl (by linarith) le_rfl (by linarith) mW (by have := mul_pos a1 W0; linarith) (by linarith) a0.ge d3 (by rw [a0]; linarith) c11 c22 c12 c21

/-- **Section 2, positive `V`** complete. -/
theorem Sq.one {B C V x y : ℝ} (h : Sq B C V x y) (V0 : 0 < V) (s : 0 < x ∨ 1 + B * x < 0) : False := by
  have sm := h.small V0 s
  obtain ⟨W, l, n, CW, Cy, yx, -, -, d0⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have BC := n.BC; have l0 := n.l0; have eV := n.eV
  have CV1 : C * V < 1 := by refine lt_of_mul_lt_mul_left (?_ : (1 + B) * _ < (1 + B) * _) (by linarith); linarith
  have ce := fun V1 : V < 1 => h.ce_pos CW V0 V1 s
  rcases s with x0 | d1
  · rcases le_or_gt C (5 / 4) with C5 | C5
    · obtain ⟨b, c, hB, hC, h⟩ := h
      subst hB hC
      exact h.ace_pos x0 V0 C5 sm
    · have V45 : V < 4 / 5 := by by_contra q; have := mul_le_mul C5.le (not_lt.1 q) (by norm_num) C0.le; linarith
      refine ce (by linarith) ?_
      have e : (W - 1) * x = y - 1 := by linarith
      rw [e]
      have y1 : 0 < y - 1 := by rw [← e]; exact mul_pos (by linarith) x0
      have g1 := mul_lt_mul_of_pos_left V45 y1
      have g2 : 4 * (y - 1) < 1 + B * x ^ 2 + C * y ^ 2 := by
        have i1 := mul_le_mul_of_nonneg_right C5.le (sq_nonneg y); have i2 := sq_nonneg (5 * y - 8); have : 0 < B * x ^ 2 := by positivity
        linarith
      have g3 := mul_lt_mul_of_pos_left (by linarith : 1 / 5 < 1 - V) (by linarith : 0 < 1 + B * x ^ 2 + C * y ^ 2)
      linarith
  · have x0 : 0 < -x := (mul_pos_iff_of_pos_left B0).1 (by linarith)
    rcases lt_or_ge V 1 with V1 | V1
    · refine ce V1 ?_
      have g1 := mul_pos (mul_pos (by linarith : 0 < W - 1) x0) V0
      have g2 : 0 < (1 + B * x ^ 2 + C * y ^ 2) * (1 - V) := mul_pos (by positivity) (by linarith)
      linarith
    · have C1 : C < 1 := by have := mul_le_mul_of_nonneg_left V1 C0.le; linarith
      obtain ⟨b, c, hB, hC, h⟩ := h
      subst hB hC
      have h' : Thr b c V (-(-x)) (-(-y)) := by rw [neg_neg, neg_neg]; exact h
      exact h'.ace_mid (η := -(1 + b ^ 2 * x)) (by linarith) (by ring) (by linarith) V0 C1 sm

/-- **Section 2, negative `V`**. -/
theorem Sq.two {B C v x y : ℝ} (h : Sq B C (-v) x y) (v0 : 0 < v) (s : 0 < x ∨ 1 + B * x < 0) : False := by
  obtain ⟨W, l, n, CW, Cy, yx, -, -, d0⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have BC := n.BC; have l0 := n.l0; have eV := n.eV
  have W0 : 0 < W := by linarith
  have H0 : 0 < 1 + B := by linarith
  have J0 : 0 < 1 + C := by linarith
  have BC' := mul_pos B0 C0
  have VW : 0 < W - -v := by linarith
  have v2 : 0 < (-v) ^ 2 := by have := pow_pos v0 2; linarith
  have iv : 1 / v * (-v) ^ 2 = v := by field_simp
  have i0 : 0 < 1 / v := by positivity
  have y2 : ∀ u : ℝ, y ≠ 0 → u / y * y ^ 2 = u * y := fun u h => by field_simp
  obtain ⟨D, hD⟩ : ∃ D, D = (1 + C) * (1 + B * x) := ⟨_, rfl⟩
  have D0 : D ≠ 0 := by rw [hD]; exact mul_ne_zero J0.ne' d0
  have D2 : 0 < D ^ 2 := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = W * x / D := ⟨_, rfl⟩
  have mD : m * D = W * x := by rw [hm]; exact div_mul_cancel₀ _ D0
  have m0 : 0 < m := by
    have : 0 < m * D ^ 2 := by
      have e : m * D ^ 2 = W * (x * D) := by linear_combination D * mD
      rw [e]; refine mul_pos W0 ?_
      rcases s with s | s
      · have : 0 < D := by rw [hD]; have := mul_pos B0 s; positivity
        exact mul_pos s this
      · have : 0 < -D := by rw [hD]; have := mul_pos J0 (neg_pos.2 s); linarith
        have x0 : 0 < -x := (mul_pos_iff_of_pos_left B0).1 (by linarith)
        have := mul_pos x0 this; linarith
    exact (mul_pos_iff_of_pos_right D2).1 this
  have mW : m ≤ (1 + m) * W := by have := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ W) m0.le; linarith
  -- the test `C, E` with an upper bound `l` for the second slope of `D`
  have ce : ∀ p : ℝ, 0 ≤ p → -v - m * (1 + C * -v) ≤ p * (W - -v) → (1 + m) * p * (W - 1) * W < W + B * (1 + C) * m ^ 2 → False := fun p p0 h1 h2 => by
    have c12 : 1 * p * (W - 1) * W < W + B * (1 + C) * m ^ 2 := by
      refine lt_of_le_of_lt ?_ h2
      have : 0 ≤ m * p * (W - 1) * W := by have : 0 < W - 1 := by linarith
                                           positivity
      linarith
    have R0 : 0 < W + B * (1 + C) * m ^ 2 := by positivity
    have mCv : 0 < m * (C * v) := by positivity
    have mm := mul_pos m0 (by linarith : 0 < W - 1)
    have mv := mul_pos m0 v0
    rw [hD] at mD
    obtain ⟨b, c, hB, hC, h⟩ := h
    subst hB hC
    exact h.ce W m CW mD (by linarith) 0 1 p (1 + m) le_rfl p0 le_rfl (by linarith) le_rfl (by linarith) mW (by have := mul_nonneg p0 W0.le; linarith) (by linarith) (by linarith) (by linarith) h1 (by rw [mul_zero, zero_mul]; exact one_pos) h2 c12 (by rw [mul_zero, zero_mul, zero_mul]; exact R0)
  rcases s with x0 | d1
  · have Bx := mul_pos B0 x0
    have y1 : 1 < y := by have : C * 1 < C * y := by rw [Cy]; have := mul_pos Bx C0; linarith
                          exact lt_of_mul_lt_mul_left this C0.le
    have y0 : 0 < y := by linarith
    have xy := mul_pos x0 y0
    rcases le_or_gt (C * y * v) (B * x) with g | g
    · have Cv : C * v ≤ 1 := by
        refine le_of_mul_le_mul_right (?_ : _ * y ≤ _ * y) y0
        refine le_of_mul_le_mul_left (?_ : C * _ ≤ C * _) C0
        have := mul_pos Bx C0
        have i1 := mul_le_mul_of_nonneg_left g C0.le; linarith
      have R0 : 0 < W + B * (1 + C) * m ^ 2 := by positivity
      exact ce 0 le_rfl (by have := mul_le_mul_of_nonneg_left Cv m0.le; linarith) (by rw [mul_zero, zero_mul, zero_mul]; exact R0)
    · have g1 : B * x < C * (1 + B) * y := by have := mul_pos Bx C0; have := mul_pos BC' y0; linarith
      have iy : 0 ≤ x / y := by positivity
      have c12 : 1 / v * (x / y) * B < C := by rw [show 1 / v * (x / y) * B = B * x / (y * v) by field_simp, div_lt_iff₀ (by positivity)]; linarith
      have c22 : 1 * (x / y) * B < C * (1 + B) := by rw [one_mul, div_mul_eq_mul_div, div_lt_iff₀ y0]; linarith
      obtain ⟨b, c, hB, hC, h⟩ := h
      subst hB hC
      exact h.ab y0.ne' (x / y) (1 / v) (x / y) 1 iy iy i0.le le_rfl (by rw [neg_mul, iv]) (by have := mul_nonneg iy v2.le; linarith) (by have := mul_pos i0 (pow_pos y0 2); linarith) (y2 _ y0.ne').ge
        (by have := mul_pos (by linarith : 0 < y - 1) y0; linarith) (by rw [y2 _ y0.ne']; linarith) c12 c22 (by have := mul_pos C0 B0; linarith) c22
  · have Bx : 1 < B * -x := by linarith
    have X0 : 0 < -x := (mul_pos_iff_of_pos_left B0).1 (by linarith)
    have CY : C * -y = B * (1 + C) * -x - C := by linarith
    have Y0 : 0 < -y := (mul_pos_iff_of_pos_left C0).1 (by rw [CY]; have := mul_lt_mul_of_pos_right Bx C0; linarith)
    have y0 : y ≠ 0 := by linarith
    have g0 : B * (1 - x) < C * (1 + B) * -y := by
      have e : C * (1 + B) * -y = (1 + B) * (B * (1 + C) * -x - C) := by rw [← CY]; ring
      rw [e]; have := mul_pos (by linarith : 0 < (1 + B) * (1 + C) - 1) (by linarith : 0 < B * -x - 1); linarith
    -- (2)
    have two : B * x * (x - 1) + C * y ^ 2 ≤ C * -v * y := by
      by_contra q; push Not at q
      obtain ⟨z, hz⟩ : ∃ z, z = (-v - m * (1 + C * -v)) / (W - -v) := ⟨_, rfl⟩
      have zW : z * (W - -v) = -v - m * (1 + C * -v) := by rw [hz]; exact div_mul_cancel₀ _ VW.ne'
      have R0 : 0 < W + B * (1 + C) * m ^ 2 := by positivity
      rcases le_total z 0 with z0 | z0
      · exact ce 0 le_rfl (by rw [← zW]; exact mul_le_mul_of_nonneg_right z0 VW.le) (by rw [mul_zero, zero_mul, zero_mul]; exact R0)
      · refine ce z z0 zW.ge ?_
        refine lt_of_mul_lt_mul_right (?_ : _ * (C * ((W - -v) * D ^ 2)) < _ * (C * ((W - -v) * D ^ 2))) (by positivity)
        have key : (W + B * (1 + C) * m ^ 2) * (C * ((W - -v) * D ^ 2)) - (1 + m) * z * (W - 1) * W * (C * ((W - -v) * D ^ 2)) = (1 + C) ^ 2 * W ^ 2 * (B * x * (x - 1) + C * y ^ 2 - C * -v * y) := by
          have e1 : (1 + m) * z * (W - 1) * W * (C * ((W - -v) * D ^ 2)) = C * ((D + W * x) * (-v * D - W * x * (1 + C * -v)) * (W - 1) * W) := by
            have : (1 + m) * z * (W - 1) * W * (C * ((W - -v) * D ^ 2)) = C * (((1 + m) * D) * ((z * (W - -v)) * D) * (W - 1) * W) := by ring
            rw [this, zW, show (1 + m) * D = D + W * x by linear_combination mD, show (-v - m * (1 + C * -v)) * D = -v * D - W * x * (1 + C * -v) by linear_combination (-(1 + C * -v)) * mD]
          have e2 : (W + B * (1 + C) * m ^ 2) * (C * ((W - -v) * D ^ 2)) = C * ((W * D ^ 2 + B * (1 + C) * (W * x) ^ 2) * (W - -v)) := by linear_combination (C * B * (1 + C) * (W - -v) * (m * D + W * x)) * mD
          have ey : y = (C + B * (1 + C) * x) / C := by field_simp; linarith
          have eW : W = (B + C + B * C) / C := by field_simp; linarith
          rw [e1, e2, hD, ey, eW]; field_simp; ring
        have := mul_pos (by positivity : 0 < (1 + C) ^ 2 * W ^ 2) (sub_pos.2 q); linarith
    have XX : 0 < B * (x * x) := mul_pos B0 (by have := mul_pos X0 X0; linarith)
    have YY := mul_pos C0 (mul_pos Y0 Y0)
    have e1 : x / y = -x / -y := by rw [neg_div_neg_eq]
    have e2 : (x - 1) / y = (1 - x) / -y := by rw [← neg_div_neg_eq]; ring_nf
    have iy : 0 ≤ x / y := by rw [e1]; positivity
    have iy' : 0 ≤ (x - 1) / y := by rw [e2]; exact div_nonneg (by linarith) Y0.le
    have xy := mul_pos X0 Y0
    have c11 : 1 / v * (x / y) * B < C := by rw [e1, show 1 / v * (-x / -y) * B = B * -x / (-y * v) by field_simp, div_lt_iff₀ (by positivity)]; linarith
    have c12 : 1 / v * ((x - 1) / y) * B < C * (1 + B) := by
      have Y' := Y0.ne'
      rw [e2, show 1 / v * ((1 - x) / -y) * B = B * (1 - x) / (-y * v) by field_simp, div_lt_iff₀ (by positivity)]
      have i1 := mul_le_mul_of_nonneg_left two H0.le
      have i2 := mul_lt_mul_of_pos_left Bx B0
      have i3 := mul_lt_mul_of_pos_left Bx (mul_pos B0 X0)
      have i4 := mul_pos B0 YY
      have i5 := mul_pos B0 XX
      linarith
    have c22 : 1 * ((x - 1) / y) * B < C * (1 + B) := by rw [one_mul, e2, div_mul_eq_mul_div, div_lt_iff₀ Y0]; linarith
    have c21 : 1 * (x / y) * B < C * (1 + B) := by rw [one_mul, e1, div_mul_eq_mul_div, div_lt_iff₀ Y0]; linarith
    have y20 : 0 < y ^ 2 := by positivity
    obtain ⟨b, c, hB, hC, h⟩ := h
    subst hB hC
    exact h.ab y0 (x / y) (1 / v) ((x - 1) / y) 1 iy iy' i0.le le_rfl (by rw [neg_mul, iv]) (by have := mul_nonneg iy v2.le; linarith) (by have := mul_pos i0 y20; linarith) (y2 _ y0).ge
      (by linarith) (y2 _ y0).ge c11 c22 c12 c21

end SecondInterior
