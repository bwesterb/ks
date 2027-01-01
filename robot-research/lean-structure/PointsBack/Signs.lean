import PointsBack.Three

/-! # Type 2, `x ≥ 0` and the first reductions for `x < 0` (064zg, sections 3 and 4), in `B = b²`, `C = c²` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes

namespace PointsBack

def Sq (B C V x y : ℝ) : Prop := ∃ b c : ℝ, B = b ^ 2 ∧ C = c ^ 2 ∧ Two b c V x y

/-- The numbers `B`, `C`, `V`, `λ = B/C`. -/
structure Nu (B C V l : ℝ) : Prop where
  B0 : 0 < B
  C0 : 0 < C
  l0 : 0 < l
  BC : 4 ≤ B * C
  lC : l * C = B
  eV : V = 1 + l + B

theorem Sq.nu {B C V x y : ℝ} (h : Sq B C V x y) : ∃ l, Nu B C V l := by
  obtain ⟨b, c, rfl, rfl, h⟩ := h
  have two := h.bc
  obtain ⟨hb, hc, hV, -⟩ := h
  have c2 := pow_pos hc 2; have b2 := pow_pos hb 2
  refine ⟨b ^ 2 / c ^ 2, b2, c2, by positivity, ?_, by field_simp, ?_⟩
  · have := pow_le_pow_left₀ zero_le_two two 2; linarith
  · field_simp; linarith

/-- The first test, with the bounds `1/V`, `1/H` built in. -/
theorem Sq.ab {B C V x y : ℝ} (h : Sq B C V x y) (f0 : y ≠ 0) (p l : ℝ) (p0 : 0 ≤ p) (l0 : 0 ≤ l)
    (h3 : x * y ≤ p * y ^ 2) (h4 : (x - 1) * y ≤ p * y ^ 2) (h5 : -l * y ^ 2 ≤ x * y) (h6 : -((1 + B) * l) * y ^ 2 ≤ (x - 1) * y)
    (pl : B * (p * l) < C) (g1 : B * l < C * V) (g2 : B * p < C * (1 + B)) : False := by
  obtain ⟨m, n⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have m0 := n.l0; have eV := n.eV; have BC := n.BC; have lC := n.lC
  have V0 : 0 < V := by linarith
  have H0 : 0 < 1 + B := by linarith
  obtain ⟨b, c, hB, hC, h⟩ := h
  have y2 : 0 ≤ y ^ 2 := sq_nonneg y
  have p1 := le_max_right (1 / V) p; have p2 := le_max_left (1 / V) p; have l1 := le_max_right (1 / (1 + B)) l; have l2 := le_max_left (1 / (1 + B)) l
  have g3 : B < C * V * (1 + B) := by
    have a1 := mul_pos (mul_pos C0 V0) B0; have a2 : C * V = C + B + B * C := by rw [eV]; linear_combination lC
    rw [a2] at a1 ⊢; linarith
  refine h.ab f0 (max (1 / V) p) (max (1 / (1 + B)) l) (p0.trans p1) (l0.trans l1) ?_ ?_ ?_ (h3.trans (mul_le_mul_of_nonneg_right p1 y2)) (h4.trans (mul_le_mul_of_nonneg_right p1 y2)) ?_ ?_
  · rw [← hB, ← hC]
    rcases max_choice (1 / V) p with q | q <;> rcases max_choice (1 / (1 + B)) l with q' | q' <;> rw [q, q']
    · rw [show B * (1 / V * (1 / (1 + B))) = B / (V * (1 + B)) by field_simp, div_lt_iff₀ (by positivity)]; linarith
    · rw [show B * (1 / V * l) = B * l / V by field_simp, div_lt_iff₀ V0]; exact g1
    · rw [show B * (p * (1 / (1 + B))) = B * p / (1 + B) by field_simp, div_lt_iff₀ H0]; exact g2
    · exact pl
  · have := mul_le_mul_of_nonneg_right p2 V0.le; rwa [one_div_mul_cancel V0.ne'] at this
  · rw [← hB]; have := mul_le_mul_of_nonneg_right l2 H0.le; rwa [one_div_mul_cancel H0.ne'] at this
  · have := mul_le_mul_of_nonneg_right l1 y2; linarith
  · rw [← hB]; have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l1 y2) H0.le; linarith

/-- The second test when both slopes of `E` are at most zero. -/
theorem Sq.cd0 {B C V x y : ℝ} (h : Sq B C V x y) (S0 : 0 < 1 + (V - 1) * x - y) (h1 : x + y ≤ 1) (h2 : (1 + B) * (1 + C) * x + y ≤ (1 + B) * (1 + C) + V) : False := by
  obtain ⟨m, n⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have m0 := n.l0; have eV := n.eV
  have V0 : 0 < V := by linarith
  have HJ : 0 < (1 + B) * (1 + C) := by positivity
  have K : 0 < 1 + B + C * V ^ 2 := by positivity
  obtain ⟨b, c, hB, hC, h⟩ := h
  subst hB hC
  have a1 : 0 ≤ (1 - x - y) / (1 + (V - 1) * x - y) := div_nonneg (by linarith) S0.le
  have a2 : 0 ≤ ((1 + b ^ 2) * (1 + c ^ 2) + V - (1 + b ^ 2) * (1 + c ^ 2) * x - y) / (1 + (V - 1) * x - y) := div_nonneg (by linarith) S0.le
  have b1 : (1 - x - y) / (1 + (V - 1) * x - y) * (1 + (V - 1) * x - y) = 1 - x - y := div_mul_cancel₀ _ S0.ne'
  have b2 : ((1 + b ^ 2) * (1 + c ^ 2) + V - (1 + b ^ 2) * (1 + c ^ 2) * x - y) / (1 + (V - 1) * x - y) * (1 + (V - 1) * x - y) = (1 + b ^ 2) * (1 + c ^ 2) + V - (1 + b ^ 2) * (1 + c ^ 2) * x - y := div_mul_cancel₀ _ S0.ne'
  have WS := mul_pos (by linarith : 0 < (1 + b ^ 2) * (1 + c ^ 2) + V) S0
  refine h.cd S0 (1 + (1 - x - y) / (1 + (V - 1) * x - y)) ((1 + b ^ 2) * (1 + c ^ 2) + V + ((1 + b ^ 2) * (1 + c ^ 2) + V - (1 + b ^ 2) * (1 + c ^ 2) * x - y) / (1 + (V - 1) * x - y)) 0 le_rfl (by linarith) (by linarith) ?_ (by linarith) ?_ (by linarith)
    (by rw [mul_zero, zero_mul]; exact one_pos) (by rw [mul_zero, zero_mul]; exact K) (by rw [mul_zero, zero_mul]; exact K)
  · rw [neg_mul, add_mul, b1]; linarith
  · rw [neg_mul, add_mul, b2]; linarith

theorem Sq.acd {B C V x y : ℝ} (h : Sq B C V x y) (σ : ℝ) (σ2 : σ ^ 2 = 1) (x0 : 0 < σ * x) (h1 : -(σ * x) ≤ C * (σ * y)) (h2 : σ * y < B * (σ * x)) (h3 : -((1 + C) * (σ * x)) ≤ C * (σ * (y - 1))) (h4 : σ * (y - 1) < B * (σ * x))
    (h5 : σ * ((1 + B) * y - V * (1 + B * x)) < 0) (h6 : 0 < σ * (x - 1 + C * V * (V * x - y))) (h7 : 0 ≤ σ * (((1 + B) * (1 + C)) ^ 2 * (x - 1) + B * (1 + (V - 1) * x - y))) : False := by
  obtain ⟨b, c, rfl, rfl, h⟩ := h
  exact h.acd σ σ2 x0 h1 h2 h3 h4 h5 h6 h7

/-- **Section 3**, `x ≥ 1`. -/
theorem Sq.big {B C V x y : ℝ} (h : Sq B C V x y) (x1 : 1 ≤ x) : False := by
  obtain ⟨m, n⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have m0 := n.l0; have eV := n.eV; have BC := n.BC; have lC := n.lC
  have V0 : 0 < V := by linarith
  have H0 : 0 < 1 + B := by linarith
  have x0 : 0 < x := by linarith
  have CV : C * V = C + B + B * C := by rw [eV]; linear_combination lC
  have y1 : C * (1 + B) * y ≤ B * x := by
    by_contra q; push Not at q
    have y0 : 0 < y := by
      by_contra r; have := mul_nonneg (mul_pos C0 H0).le (neg_nonneg.2 (not_lt.1 r)); have := mul_pos B0 x0; linarith
    refine h.ab y0.ne' (x / y) 0 (by positivity) le_rfl ?_ ?_ ?_ ?_ (by rw [mul_zero, mul_zero]; exact C0) (by rw [mul_zero]; positivity) ?_
    · rw [show x / y * y ^ 2 = x * y by field_simp]
    · rw [show x / y * y ^ 2 = x * y by field_simp]; linarith
    · have := mul_pos x0 y0; linarith
    · have := mul_nonneg (by linarith : 0 ≤ x - 1) y0.le; linarith
    · rw [← mul_div_assoc, div_lt_iff₀ y0]; linarith
  have y2 : -(B * x) ≤ C * V * y := by
    by_contra q; push Not at q
    have y0 : y < 0 := by
      by_contra r; have := mul_nonneg (mul_pos C0 V0).le (not_lt.1 r); have := mul_pos B0 x0; linarith
    have y0' : 0 < -y := by linarith
    have yy : 0 ≤ x * -y := by positivity
    have e : x / -y * y ^ 2 = x * -y := by field_simp [y0.ne]
    have e2 := mul_nonneg B0.le yy
    refine h.ab y0.ne 0 (x / -y) le_rfl (by positivity) ?_ ?_ ?_ ?_ (by rw [zero_mul, mul_zero]; exact C0) ?_ (by rw [mul_zero]; positivity)
    · linarith
    · have := mul_nonneg (by linarith : 0 ≤ x - 1) y0'.le; linarith
    · rw [neg_mul, e]; linarith
    · rw [neg_mul, mul_assoc, e]; linarith
    · rw [← mul_div_assoc, div_lt_iff₀ y0']; linarith
  have Bx := mul_pos B0 x0
  have Cy : -x ≤ C * y := by
    refine le_of_mul_le_mul_left (?_ : V * _ ≤ V * _) V0; have := mul_pos (by linarith : 0 < V - B) x0; linarith
  have yB : y < B * x := by
    refine lt_of_mul_lt_mul_left (?_ : C * (1 + B) * _ < C * (1 + B) * _) (by positivity); have := mul_pos (by linarith : 0 < C * B + C - 1) Bx; linarith
  have mx := mul_pos m0 x0
  have Hy : (1 + B) * y ≤ m * x := by
    refine le_of_mul_le_mul_left (?_ : C * _ ≤ C * _) C0; have : C * (m * x) = B * x := by rw [← lC]; ring
    linarith
  have VB : m * x < V * (B * x) := by
    refine lt_of_mul_lt_mul_left (?_ : C * _ < C * _) C0.le; have e : C * (m * x) = B * x := by rw [← lC]; ring
    have e' : C * (V * (B * x)) = (C + B + B * C) * (B * x) := by rw [← CV]; ring
    rw [e, e']; have := mul_pos (by linarith : 0 < C + B + B * C - 1) Bx; linarith
  have Vx : 0 < V * x - y := by have := mul_pos (by linarith : 0 < V - B) x0; linarith
  have S0 : 0 < 1 + (V - 1) * x - y := by rw [eV]; linarith
  refine h.acd 1 (by norm_num) (by linarith) (by linarith) (by linarith) ?_ (by linarith) (by linarith) ?_ ?_
  · have := mul_nonneg C0.le (by linarith : 0 ≤ x - 1); linarith
  · have := mul_pos (mul_pos C0 V0) Vx; linarith
  · have := mul_nonneg (sq_nonneg ((1 + B) * (1 + C))) (by linarith : 0 ≤ x - 1); have := mul_pos B0 S0; linarith

/-- **Section 3**, `0 ≤ x < 1`. -/
theorem Sq.small {B C V x y : ℝ} (h : Sq B C V x y) (x0 : 0 ≤ x) (x1 : x < 1) : False := by
  obtain ⟨m, n⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have m0 := n.l0; have eV := n.eV; have BC := n.BC; have lC := n.lC
  have V0 : 0 < V := by linarith
  have H0 : 0 < 1 + B := by linarith
  have J0 : 0 < 1 + C := by linarith
  have HJ : 0 < (1 + B) * (1 + C) := by positivity
  have CV : C * V = C + B + B * C := by rw [eV]; linear_combination lC
  have Vx' : 0 ≤ (V - 1) * x := mul_nonneg (by linarith) x0
  have HJx := mul_le_mul_of_nonneg_left x1.le HJ.le
  rcases le_or_gt y 0 with y0 | y0
  · exact h.cd0 (by linarith) (by linarith) (by linarith)
  rcases le_or_gt y (1 - x) with q | q
  · have : 0 ≤ ((1 + B) * (1 + C) - 1) * y := mul_nonneg (by have := mul_pos B0 C0; linarith) y0.le
    have := mul_le_mul_of_nonneg_left q HJ.le
    rcases eq_or_lt_of_le Vx' with r | r
    · have : x = 0 := by
        rcases mul_eq_zero.1 r.symm with s | s
        · linarith
        · exact s
      subst this
      by_cases s : y = 1
      · -- `S = 0` cannot be tested here; use the first test
        subst s
        have bB : B < C * V * (1 + B) := by rw [CV]; have := mul_pos B0 C0; have := mul_pos B0 B0; have := mul_pos this C0; linarith
        refine h.ab one_ne_zero 0 (1 / (1 + B)) le_rfl (by positivity) (by norm_num) (by norm_num) (by rw [neg_mul]; have : 0 < 1 / (1 + B) := by positivity
                                                                                                       linarith) (by rw [mul_one_div_cancel H0.ne']; norm_num) (by rw [zero_mul, mul_zero]; exact C0) (by rw [← mul_div_assoc, mul_one, div_lt_iff₀ H0]; exact bB) (by rw [mul_zero]; positivity)
      · have : y < 1 := lt_of_le_of_ne (by linarith) s
        exact h.cd0 (by linarith) (by linarith) (by linarith)
    · exact h.cd0 (by linarith) (by linarith) (by linarith)
  -- `y > 1 - x`
  have y1 : C * (1 + B) * y ≤ B * x := by
    by_contra q'; push Not at q'
    have CHy : 0 < C * (1 + B) * y := by positivity
    refine h.ab y0.ne' (x / y) ((1 - x) / ((1 + B) * y)) (by positivity) (div_nonneg (by linarith) (by positivity)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [show x / y * y ^ 2 = x * y by field_simp]
    · rw [show x / y * y ^ 2 = x * y by field_simp]; linarith
    · rw [neg_mul]; have : 0 ≤ (1 - x) / ((1 + B) * y) * y ^ 2 := mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg y)
      have := mul_nonneg x0 y0.le; linarith
    · rw [show -((1 + B) * ((1 - x) / ((1 + B) * y))) * y ^ 2 = (x - 1) * y by field_simp; ring]
    · rw [show B * (x / y * ((1 - x) / ((1 + B) * y))) = B * x * (1 - x) / ((1 + B) * y ^ 2) by field_simp, div_lt_iff₀ (by positivity)]
      have a1 := mul_lt_mul_of_pos_right q' (by linarith : 0 < 1 - x); have a2 := mul_lt_mul_of_pos_left q CHy; linarith
    · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      have a1 := mul_lt_mul_of_pos_left q B0
      have a2 : C * V * ((1 + B) * y) = (C + B + B * C) * ((1 + B) * y) := by rw [CV]
      have a3 : 0 < C * ((1 + B) * y) := by positivity
      have a4 : 0 < B * C * ((1 + B) * y) := by positivity
      have a5 : 0 < B * (B * y) := by positivity
      rw [a2]; linarith
    · rw [← mul_div_assoc, div_lt_iff₀ y0]; linarith
  have x0 : 0 < x := by
    rcases eq_or_lt_of_le x0 with r | r
    · rw [← r, mul_zero] at y1; have : 0 < C * (1 + B) * y := by positivity
      linarith
    · exact r
  have Bx := mul_pos B0 x0
  have yB : y < B * x := by
    refine lt_of_mul_lt_mul_left (?_ : C * (1 + B) * _ < C * (1 + B) * _) (by positivity); have := mul_pos (by linarith : 0 < C * B + C - 1) Bx; linarith
  have mx := mul_pos m0 x0
  have Hy : (1 + B) * y ≤ m * x := by
    refine le_of_mul_le_mul_left (?_ : C * _ ≤ C * _) C0; have : C * (m * x) = B * x := by rw [← lC]; ring
    linarith
  have S0 : 0 < 1 + (V - 1) * x - y := by rw [eV]; linarith
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + (V - 1) * x - y := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = (1 + B) * (1 + C) + V := ⟨_, rfl⟩
  have W0 : 0 < W := by linarith
  have HW := mul_pos H0 W0
  have VW : V < W := by linarith
  have WHW : W < (1 + B) * W := by have := mul_pos B0 W0; linarith
  have NK : 1 + B + C * V ^ 2 = (1 + B) * W - V := by
    have e : C * V ^ 2 = (C + B + B * C) * V := by rw [← CV]; ring
    rw [e, hW]; rw [eV]; linear_combination (1 + B) * lC
  -- (6)
  have six : ((1 + B) * W - 1) * (1 - y) ≤ (V - 1) * x := by
    by_contra r; push Not at r
    have r' : S < (1 + B) * W * (1 - y) := by rw [hS]; linarith
    obtain ⟨l, hl⟩ : ∃ l, l = (x + y - 1) / S := ⟨_, rfl⟩
    have S0' : 0 < S := by rw [hS]; exact S0
    have lS : l * S = x + y - 1 := by rw [hl]; exact div_mul_cancel₀ _ S0'.ne'
    have l0 : 0 ≤ l := by rw [hl]; exact div_nonneg (by linarith) S0'.le
    have key : W * l * ((1 + B) * (V - 1)) < 1 + B + C * V ^ 2 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * S < _ * S) S0'.le
      have e : W * l * ((1 + B) * (V - 1)) * S = (1 + B) * W * (S - V * (1 - y)) := by
        have : W * l * ((1 + B) * (V - 1)) * S = W * ((1 + B) * (V - 1)) * (l * S) := by ring
        rw [this, lS, hS]; ring
      rw [e, NK]; have := mul_lt_mul_of_pos_left r' V0; linarith
    have lV : 0 ≤ l * (V - 1) := mul_nonneg l0 (by linarith)
    have VS : (1 : ℝ) * l * (V - 1) < 1 := by
      refine lt_of_mul_lt_mul_left (?_ : (1 + B) * W * _ < (1 + B) * W * _) HW.le
      rw [NK] at key; linarith
    have c12 : 1 * l * ((1 + B) ^ 2 * (1 + C) * (V - 1)) < 1 + B + C * V ^ 2 := by
      refine lt_of_le_of_lt ?_ key
      have := mul_nonneg (mul_nonneg lV H0.le) (by linarith : 0 ≤ W - (1 + B) * (1 + C)); linarith
    have yV : y ≤ (V - 1) * x := by rw [eV]; linarith
    have e3 : -W * S ≤ (1 + B) * (1 + C) * x + y - W := by
      have a1 := mul_le_mul_of_nonneg_left yV W0.le; have a2 := mul_pos HJ x0; rw [hS]; linarith
    have e1 : -1 * S ≤ x + y - 1 := by rw [hS]; have := mul_pos V0 x0; linarith
    have e4 : (1 + B) * (1 + C) * x + y - W ≤ (1 + B) * (1 + C) * l * S := by
      rw [mul_assoc ((1 + B) * (1 + C)) l S, lS, hW]; have := mul_pos (by have := mul_pos B0 C0; linarith : 0 < (1 + B) * (1 + C) - 1) y0; linarith
    subst hS hW
    obtain ⟨b, c, hB, hC, h⟩ := h
    subst hB hC
    exact h.cd S0 1 _ l l0 le_rfl le_rfl e1 lS.ge e3 e4 VS key c12
  have W1 : 0 < (1 + B) * W - 1 := by linarith
  have xy : C * (1 - y) ≤ C * x := by
    refine mul_le_mul_of_nonneg_left (by linarith) C0.le
  have my : y ≤ m * x := by have := mul_pos B0 y0; linarith
  have V1x : 1 < V * x := by rw [eV]; linarith
  rcases le_or_gt 0 (1 * (((1 + B) * (1 + C)) ^ 2 * (x - 1) + B * (1 + (V - 1) * x - y))) with g | g
  · have VB : m * x < V * (B * x) := by
      refine lt_of_mul_lt_mul_left (?_ : C * _ < C * _) C0.le; have e : C * (m * x) = B * x := by rw [← lC]; ring
      have e' : C * (V * (B * x)) = (C + B + B * C) * (B * x) := by rw [← CV]; ring
      rw [e, e']; have := mul_pos (by linarith : 0 < C + B + B * C - 1) Bx; linarith
    have Cy := mul_pos C0 y0
    refine h.acd 1 (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_ g
    have a1 : (1 + B) * x ≤ V * x - y := by rw [eV]; linarith
    have a2 := mul_le_mul_of_nonneg_left a1 (mul_pos C0 V0).le
    have a3 := mul_lt_mul_of_pos_left V1x (mul_pos C0 H0)
    linarith
  -- (7)
  rw [one_mul] at g
  obtain ⟨R, hR⟩ : ∃ R, R = ((1 + B) * (1 + C)) ^ 2 := ⟨_, rfl⟩
  rw [← hR] at g
  have RB : B < R := by rw [hR]; have a1 := mul_pos B0 C0; have a2 : 0 < ((1 + B) * (1 + C) - 1) * ((1 + B) * (1 + C)) := mul_pos (by linarith) HJ; linarith
  have R0 : 0 < R := by linarith
  have bra : (1 + B) * ((R + B * (V - 1)) * ((1 + B) * W - 1) - (R - B) * (V - 1)) - m * (R * ((1 + B) * W - 1)) < 0 := by
    by_contra r; push Not at r
    have a1 := mul_nonneg r x0.le
    have a2 := mul_lt_mul_of_pos_left g (mul_pos H0 W1)
    have a3 := mul_le_mul_of_nonneg_left six (mul_pos H0 (by linarith : 0 < R - B)).le
    have a4 := mul_le_mul_of_nonneg_left Hy (mul_pos R0 W1).le
    linarith
  have poly : (1 + B) ^ 3 * C ^ 2 * (1 + C) ^ 2 < B ^ 2 * ((1 + C) ^ 2 + C ^ 2) + B * C * (1 + C) := by
    by_contra r; push Not at r
    have e : C ^ 2 * ((1 + B) * ((R + B * (V - 1)) * ((1 + B) * W - 1) - (R - B) * (V - 1)) - m * (R * ((1 + B) * W - 1))) = (1 + B) * ((1 + B) * (1 + C)) * ((1 + B) ^ 3 * C ^ 2 * (1 + C) ^ 2 - (B ^ 2 * ((1 + C) ^ 2 + C ^ 2) + B * C * (1 + C))) := by
      have : m = B / C := by field_simp; exact lC
      rw [hR, hW, eV, this]; field_simp; ring
    have := mul_nonneg (mul_pos H0 HJ).le (sub_nonneg.2 r); have := mul_lt_mul_of_pos_left bra (pow_pos C0 2); linarith
  have B2 := pow_pos B0 2
  have C2 := pow_pos C0 2
  have J2 := pow_pos J0 2
  have BC2 : B * C ^ 2 < 1 := by
    by_contra r; push Not at r
    have a0 : 0 < B ^ 2 * (1 + C) ^ 2 := by positivity
    -- `(B+3) C² B² J² < B²(J² + C²) + BCJ`
    have a1 : 0 < (3 * B + 1) * (C ^ 2 * (1 + C) ^ 2) := by positivity
    have a2 := mul_le_mul_of_nonneg_right r a0.le
    have a3 : 4 * (B * C * (1 + C)) ≤ B * C * (B * C * (1 + C)) := mul_le_mul_of_nonneg_right BC (by positivity)
    have a4 : B * C * (B * C * (1 + C)) ≤ B ^ 2 * C ^ 2 * (1 + C) ^ 2 := by have : 0 ≤ B ^ 2 * C ^ 2 * (1 + C) * C := by positivity
                                                                            linarith
    have a5 : B ^ 2 * C ^ 2 ≤ B ^ 2 * C ^ 2 * (1 + C) ^ 2 := by have : 0 ≤ B ^ 2 * C ^ 2 * (2 * C + C ^ 2) := by positivity
                                                                linarith
    have a6 : 0 < B ^ 2 * C ^ 2 * (1 + C) ^ 2 := by positivity
    linarith
  have C4 : C < 1 / 4 := by have := mul_le_mul_of_nonneg_right BC C0.le; linarith
  have B16 : 16 < B := by
    by_contra r; have := mul_le_mul_of_nonneg_right (not_lt.1 r) C0.le; linarith
  have x3 : x < 1 / 3 := by
    by_contra r; push Not at r
    -- `B S C < R C (1-x)`
    have a1 := mul_lt_mul_of_pos_right g C0
    have a2 : R ≤ 1.77 * B ^ 2 := by
      have b1 : (1 + B) * (1 + C) ≤ 1.33 * B := by have := mul_le_mul_of_nonneg_left C4.le H0.le; linarith
      have := pow_le_pow_left₀ HJ.le b1 2; rw [hR]; linarith
    have a3 := mul_le_mul_of_nonneg_right a2 (mul_nonneg C0.le (by linarith : 0 ≤ 1 - x))
    have a4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right C4.le (by linarith : 0 ≤ 1 - x)) B2.le
    -- `C S ≥ B x (1 + C) - B x / H`
    have a5 : 16 * (B * x) ≤ 17 * (C * S) := by
      have c1 : C * ((V - 1) * x) = B * x + B * C * x := by rw [eV]; linear_combination x * lC
      have c2 : 17 * (C * y) ≤ C * (1 + B) * y := by have := mul_pos (mul_pos C0 y0) (by linarith : 0 < B - 16); linarith
      have := mul_pos (mul_pos B0 C0) x0
      rw [hS]; linarith
    have a6 := mul_le_mul_of_nonneg_left a5 B0.le
    rw [← hS] at a1
    have a7 := mul_le_mul_of_nonneg_left r B2.le
    linarith
  -- drop `B`, `D`
  have X : 0 < 1 - x := by linarith
  have hx : x ≤ (1 - x) / 2 := by linarith
  have m2 : 2 * (1 + B) ≤ m := by
    refine le_of_mul_le_mul_right (?_ : _ * C ≤ _ * C) C0; rw [lC]
    have := mul_le_mul_of_nonneg_left C4.le H0.le; linarith
  have e0 : 1 ≤ m / (2 * (1 + B)) := by rw [le_div_iff₀ (by linarith)]; linarith
  have e1 : y ≤ m / (2 * (1 + B)) * (1 - x) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; have := mul_le_mul_of_nonneg_left hx m0.le; linarith
  have yX := mul_pos y0 X
  have X2 : 0 < (x - 1) ^ 2 := by have : x - 1 ≠ 0 := by linarith
                                  positivity
  have K0 : 0 < 1 + B + C * V ^ 2 := by positivity
  have VH : 0 < V - (1 + B) := by linarith
  have CVV : (1 + B) / 2 < C * V := by rw [CV]; linarith
  have Gn : (1 + B) * y ≤ V * (1 + B * x) := by
    have := mul_le_mul_of_nonneg_right (by linarith : m ≤ V) x0.le; have := mul_le_mul_of_nonneg_left (by linarith : x ≤ 1) V0.le; have := mul_pos V0 Bx; linarith
  have G1 := mul_nonneg (sub_nonneg.2 Gn) X.le
  have G2 : V * (1 + B * x) - (1 + B) * y ≤ V * (1 + B) * (1 - x) := by
    have b1 := mul_nonneg V0.le (mul_nonneg B0.le (by linarith : 0 ≤ 1 / 3 - x)); have b2 := mul_pos H0 y0
    have b3 := mul_nonneg (mul_pos V0 H0).le (by linarith : 0 ≤ 1 / 3 - x); have b4 := mul_pos V0 (by linarith : 0 < B - 16); linarith
  have G3 := mul_le_mul_of_nonneg_right G2 X.le
  have VH1 : V ≤ V * (1 + B) := by have := mul_pos V0 B0; linarith
  have c22 : B * (V * (1 + B)) * C < B * (1 + B + C * V ^ 2) := by
    have := mul_pos (mul_pos (mul_pos B0 C0) V0) VH; have := mul_pos B0 H0; linarith
  have c12 : m / (2 * (1 + B)) * (V * (1 + B)) * (C * (1 + B)) < B * (1 + B + C * V ^ 2) := by
    have e : m / (2 * (1 + B)) * (V * (1 + B)) * (C * (1 + B)) = B * (V * ((1 + B) / 2)) := by rw [← lC]; field_simp
    rw [e]; have := mul_lt_mul_of_pos_left CVV (mul_pos B0 V0); have := mul_pos B0 H0; linarith
  have e1' := mul_le_mul_of_nonneg_right e1 X.le
  obtain ⟨b, c, hB, hC, h⟩ := h
  subst hB hC
  refine h.bd x1.ne 0 (m / (2 * (1 + b ^ 2))) (V * (1 + b ^ 2)) (b ^ 2) le_rfl e0 VH1 le_rfl (by linarith) (by linarith) (by have := mul_pos B0 X2; linarith) (by linarith) (by rw [mul_zero, zero_mul]; exact B0) c22 c12 (by rw [mul_zero, zero_mul]; positivity)

end PointsBack
