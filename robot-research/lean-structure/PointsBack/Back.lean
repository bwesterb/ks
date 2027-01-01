import PointsBack.Signs

/-! # Type 2, `x = -r < 0` (064zg, sections 4 and 5), and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes

namespace PointsBack

/-- **Section 4**, the reductions (8), (9). -/
theorem Sq.nine {B C V r y : ℝ} (h : Sq B C V (-r) y) (r0 : 0 < r) :
    (0 < y → C * V * y ≤ 1) ∧ -(C * (1 + B) * y) < B * (1 + r) ∧ 1 - y ≤ (V - 1) * r ∧ y ≤ 1 - B * r ∨ (0 < y → C * V * y ≤ 1) ∧ -(C * (1 + B) * y) < B * (1 + r) ∧ 1 - y ≤ (V - 1) * r ∧ B * r < 1 := by
  obtain ⟨m, n⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have m0 := n.l0; have eV := n.eV; have BC := n.BC; have lC := n.lC
  have V0 : 0 < V := by linarith
  have H0 : 0 < 1 + B := by linarith
  have J0 : 0 < 1 + C := by linarith
  have HJ : 0 < (1 + B) * (1 + C) := by positivity
  have CV : C * V = C + B + B * C := by rw [eV]; linear_combination lC
  have Br := mul_pos B0 r0
  -- (8)
  have e1 : 0 < y → C * V * y ≤ B * r ∨ C * V * ((1 + B) * y) ≤ B * (1 + r) := fun y0 => by
    by_contra q; push Not at q
    obtain ⟨q1, q2⟩ := q
    have ry := mul_pos r0 y0
    have l1 := le_max_left (r / y) ((1 + r) / ((1 + B) * y)); have l2 := le_max_right (r / y) ((1 + r) / ((1 + B) * y))
    have y2 : 0 ≤ y ^ 2 := sq_nonneg y
    refine h.ab y0.ne' 0 (max (r / y) ((1 + r) / ((1 + B) * y))) le_rfl ((by positivity : 0 ≤ r / y).trans l1) (by linarith) (by linarith) ?_ ?_ (by rw [zero_mul, mul_zero]; exact C0) ?_ (by rw [mul_zero]; positivity)
    · have := mul_le_mul_of_nonneg_right l1 y2; rw [show r / y * y ^ 2 = r * y by field_simp] at this; linarith
    · have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l2 y2) H0.le; rw [show (1 + B) * ((1 + r) / ((1 + B) * y) * y ^ 2) = (1 + r) * y by field_simp] at this; linarith
    · rcases max_choice (r / y) ((1 + r) / ((1 + B) * y)) with q | q <;> rw [q]
      · rw [← mul_div_assoc, div_lt_iff₀ y0]; exact q1
      · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; exact q2
  have e2 : -(C * (1 + B) * y) < B * (1 + r) := by
    by_contra q; push Not at q
    have y0 : y < 0 := by
      by_contra r'; have := mul_nonneg (mul_pos C0 H0).le (not_lt.1 r'); linarith
    have y0' : 0 < -y := by linarith
    rcases eq_or_lt_of_le q with q | q
    · obtain ⟨b, c, rfl, rfl, h⟩ := h
      exact h.five (by linarith)
    have e : (1 + r) / -y * y ^ 2 = (1 + r) * -y := by field_simp [y0.ne]
    have a1 := mul_pos r0 y0'
    refine h.ab y0.ne ((1 + r) / -y) 0 (by positivity) le_rfl ?_ ?_ ?_ ?_ (by rw [mul_zero, mul_zero]; exact C0) (by rw [mul_zero]; positivity) ?_
    · rw [e]; linarith
    · rw [e]; linarith
    · linarith
    · have := mul_pos (by linarith : 0 < 1 + r) y0'; linarith
    · rw [← mul_div_assoc, div_lt_iff₀ y0']; linarith
  have Vr := mul_pos V0 r0
  have mr := mul_pos m0 r0
  -- (9)
  have e3 : 1 - y ≤ (V - 1) * r := by
    by_contra q; push Not at q
    have : 0 ≤ (V - 1) * r := by rw [eV]; have := Br; linarith
    exact h.cd0 (by linarith) (by linarith) (by have := mul_pos HJ r0; linarith)
  have V1r : (V - 1) * r = m * r + B * r := by rw [eV]; ring
  have e4 : 1 ≤ B * r → y ≤ 1 - B * r := fun b1 => by
    by_contra q; push Not at q
    have Cy : C * y ≤ r := by
      rcases le_or_gt y 0 with y0 | y0
      · have := mul_nonneg C0.le (neg_nonneg.2 y0); linarith
      refine le_of_mul_le_mul_left (?_ : V * _ ≤ V * _) V0
      have : B * r ≤ V * r := mul_le_mul_of_nonneg_right (by linarith) r0.le
      rcases e1 y0 with g | g
      · linarith
      · refine le_trans ?_ this
        refine le_of_mul_le_mul_left (?_ : (1 + B) * _ ≤ (1 + B) * _) H0
        have := mul_le_mul_of_nonneg_left b1 B0.le; linarith
    have Hy : V * (1 + B * -r) < (1 + B) * y := by
      have a1 := mul_lt_mul_of_pos_left q H0
      have a2 := mul_nonneg (by linarith : 0 ≤ V - (1 + B)) (by linarith : 0 ≤ B * r - 1)
      linarith
    have Vy : 1 < V * r + y := by rw [eV]; linarith
    refine h.acd (-1) (by norm_num) (by linarith) (by linarith) (by linarith) (by have := mul_pos C0 r0; linarith) (by linarith) (by linarith) ?_ ?_
    · have := mul_pos (mul_pos C0 V0) (by linarith : 0 < V * r + y); linarith
    · have := mul_nonneg (sq_nonneg ((1 + B) * (1 + C))) (by linarith : 0 ≤ 1 + r); have := mul_nonneg B0.le (by linarith : 0 ≤ (V - 1) * r + y - 1); linarith
  have small : B * r < 1 → 0 < y → C * V * y ≤ 1 := fun b1 y0 => by
    rcases e1 y0 with g | g
    · linarith
    · refine le_of_mul_le_mul_left (?_ : (1 + B) * _ ≤ (1 + B) * _) H0; linarith
  rcases lt_or_ge (B * r) 1 with b1 | b1
  · exact Or.inr ⟨small b1, e2, e3, b1⟩
  · have := e4 b1
    exact Or.inl ⟨fun y0 => by linarith, e2, e3, this⟩

/-- **Section 4**, `b ≥ 1`. -/
theorem Sq.wide {B C V r y : ℝ} (h : Sq B C V (-r) y) (r0 : 0 < r) (B1 : 1 ≤ B) : False := by
  have N := h.nine r0
  obtain ⟨m, n⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have m0 := n.l0; have eV := n.eV; have BC := n.BC; have lC := n.lC
  have V0 : 0 < V := by linarith
  have H0 : 0 < 1 + B := by linarith
  have CV : C * V = C + B + B * C := by rw [eV]; linear_combination lC
  have Br := mul_pos B0 r0
  have small : 0 < y → C * V * y ≤ 1 := by rcases N with N | N <;> exact N.1
  have e2 : -(C * (1 + B) * y) < B * (1 + r) := by rcases N with N | N <;> exact N.2.1
  have e3 : 1 - y ≤ (V - 1) * r := by rcases N with N | N <;> exact N.2.2.1
  have R : 0 < 1 + r := by linarith
  have R2 := pow_pos R 2
  have VH : 0 < V - (1 + B) := by linarith
  have V2 := pow_pos V0 2
  have K0 : 0 < 1 + B + C * V ^ 2 := by positivity
  have BV : 1 + B < B * V := by have := mul_le_mul_of_nonneg_right B1 V0.le; linarith
  have c12 : 1 * V * (C * (1 + B)) < B * (1 + B + C * V ^ 2) := by have := mul_lt_mul_of_pos_left BV (mul_pos C0 V0); have := mul_pos B0 H0; linarith
  have xe : (-r - 1) ^ 2 = (1 + r) ^ 2 := by ring
  rcases le_or_gt 0 y with y0 | y0
  · have y4 : y ≤ 1 / 4 := by
      rcases eq_or_lt_of_le y0 with q | q
      · linarith
      · have := mul_lt_mul_of_pos_right (by rw [CV]; linarith : 4 < C * V) q; have := small q; linarith
    have Br1 : B * r ≤ 1 := by rcases N with N | N <;> [linarith [N.2.2.2]; exact N.2.2.2.le]
    have a1 := mul_nonneg V0.le (by linarith : 0 ≤ 1 - B * r)
    have a2 := mul_le_mul_of_nonneg_left y4 H0.le
    have a3 := mul_nonneg y0 R.le
    have a4 := mul_nonneg H0.le y0
    have g1 : -(1 + B) * (1 + r) ^ 2 ≤ ((1 + B) * y - V * (1 + B * -r)) * (-r - 1) := by
      have := mul_le_mul_of_nonneg_right (by have := mul_pos H0 r0; linarith : (1 + B) * y - V * (1 - B * r) ≤ (1 + B) * (1 + r)) R.le; linarith
    have g2 : ((1 + B) * y - V * (1 + B * -r)) * (-r - 1) ≤ V * (1 + r) ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by have := mul_pos V0 r0; have := mul_pos V0 Br; linarith : V * (1 - B * r) - (1 + B) * y ≤ V * (1 + r)) R.le; linarith
    have g3 : -1 * (1 + r) ^ 2 ≤ y * (-r - 1) := by have := mul_le_mul_of_nonneg_right (by linarith : y ≤ 1 + r) R.le; linarith
    obtain ⟨b, c, hB, hC, h⟩ := h
    subst hB hC
    exact h.bd (by linarith) 0 1 V (1 + b ^ 2) le_rfl le_rfl le_rfl (by linarith) (by rw [xe]; exact g3) (by rw [xe]; linarith) (by rw [xe]; exact g1) (by rw [xe]; exact g2)
      (by rw [mul_zero, zero_mul]; exact B0) (by linarith) c12 (by rw [mul_zero, zero_mul]; positivity)
  · have y0' : 0 < -y := by linarith
    have yB : y ≤ 1 - B * r := by rcases N with N | N <;> [exact N.2.2.2; linarith [N.2.2.2]]
    obtain ⟨l, hl⟩ : ∃ l, l = -y / (1 + r) := ⟨_, rfl⟩
    have lR : l * (1 + r) = -y := by rw [hl]; exact div_mul_cancel₀ _ R.ne'
    have l0 : 0 < l := by rw [hl]; positivity
    have lb : l * (C * (1 + B)) < B := by refine lt_of_mul_lt_mul_right (?_ : _ * (1 + r) < _ * (1 + r)) R.le; have : l * (C * (1 + B)) * (1 + r) = C * (1 + B) * (l * (1 + r)) := by ring
                                          rw [this, lR]; linarith
    have lm : l * (1 + B) < m := by refine lt_of_mul_lt_mul_right (?_ : _ * C < _ * C) C0.le; rw [lC]; linarith
    obtain ⟨n₂, hn⟩ : ∃ n₂, n₂ = B + m ^ 2 / (1 + B) := ⟨_, rfl⟩
    have nH : n₂ * (1 + B) = B * (1 + B) + m ^ 2 := by rw [hn]; field_simp
    have n2B : B ≤ n₂ := by rw [hn]; have : 0 < m ^ 2 / (1 + B) := by positivity
                            linarith
    have n20 : 0 < n₂ := by linarith
    have mV : m ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ m0.le (by linarith) 2
    have CH4 : 4 < C * (1 + B) := by linarith
    have nK : n₂ < 1 + B + C * V ^ 2 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (1 + B) < _ * (1 + B)) H0.le; rw [nH]
      have := mul_lt_mul_of_pos_right CH4 V2; linarith
    have c21 : n₂ * l * (C * (1 + B)) < B * (1 + B + C * V ^ 2) := by
      have a1 := mul_lt_mul_of_pos_left lb n20; have a2 := mul_lt_mul_of_pos_left nK B0; linarith
    have c22 : n₂ * V * C < B * (1 + B + C * V ^ 2) := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (1 + B) < _ * (1 + B)) H0.le
      have e : n₂ * V * C * (1 + B) = B * ((1 + B) * (V * C) + m * V) := by linear_combination (V * C) * nH + (m * V) * lC
      rw [e]
      have a1 := mul_lt_mul_of_pos_right CH4 V2
      have a2 : m * V ≤ V ^ 2 := by have := mul_le_mul_of_nonneg_right (by linarith : m ≤ V) V0.le; linarith
      have a3 := mul_pos (mul_pos (mul_pos C0 H0) V0) (by linarith : 0 < V - 2)
      have a4 : (1 + B) * (V * C) + m * V < (1 + B + C * V ^ 2) * (1 + B) := by have := mul_pos H0 H0; linarith
      have := mul_lt_mul_of_pos_left a4 B0; linarith
    have g1 : -n₂ * (1 + r) ^ 2 ≤ ((1 + B) * y - V * (1 + B * -r)) * (-r - 1) := by
      have a1 : -(n₂ * (1 + r)) ≤ V * (1 - B * r) - (1 + B) * y := by
        refine le_of_mul_le_mul_left (?_ : (1 + B) * _ ≤ (1 + B) * _) H0
        have b1 := mul_le_mul_of_nonneg_left yB V0.le
        have b2 : (V - (1 + B)) = m := by rw [eV]; ring
        have b3 : (1 + B) * (m * y) ≤ (1 + B) * (V * (1 - B * r) - (1 + B) * y) := mul_le_mul_of_nonneg_left (by rw [← b2]; linarith) H0.le
        have b4 : (1 + B) * (m * -y) ≤ m ^ 2 * (1 + r) := by
          have := mul_le_mul_of_nonneg_right lm.le (mul_pos m0 R).le
          have e : l * (1 + B) * (m * (1 + r)) = (1 + B) * (m * (l * (1 + r))) := by ring
          rw [e, lR] at this; linarith
        have b5 : (1 + B) * -(n₂ * (1 + r)) = -((n₂ * (1 + B)) * (1 + r)) := by ring
        rw [b5, nH]; have := mul_pos (mul_pos B0 H0) R; linarith
      have := mul_le_mul_of_nonneg_right a1 R.le; linarith
    have g2 : ((1 + B) * y - V * (1 + B * -r)) * (-r - 1) ≤ V * (1 + r) ^ 2 := by
      have a1 := mul_le_mul_of_nonneg_left e3 H0.le
      have := mul_le_mul_of_nonneg_right (by have := mul_pos H0 r0; linarith : V * (1 - B * r) - (1 + B) * y ≤ V * (1 + r)) R.le; linarith
    have g3 : y * (-r - 1) = l * (1 + r) ^ 2 := by linear_combination (-(1 + r)) * lR
    have lR2 := mul_pos l0 R2
    obtain ⟨b, c, hB, hC, h⟩ := h
    subst hB hC
    exact h.bd (by linarith) l 1 V n₂ l0.le le_rfl le_rfl n2B (by rw [xe, g3]; linarith) (by rw [xe, g3]) (by rw [xe]; exact g1) (by rw [xe]; exact g2)
      (by rw [one_mul]; exact lb) c22 c12 c21

end PointsBack
