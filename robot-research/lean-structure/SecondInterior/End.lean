import SecondInterior.Last

/-! # Type 3: positive `V`, `-1 < b²x < 0` (064zi, sections 6 and 7), and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PointsBack

namespace SecondInterior

/-- Failure at `A, B` for `0 < V`, `0 < y < 1`, `-1 < b²x < 0`. -/
theorem Sq.ten {B C V x y : ℝ} (h : Sq B C V x y) (V0 : 0 < V) (x0 : x < 0) (d0 : 0 < 1 + B * x) (y0 : 0 < y) : C * (1 + B) * y * V ≤ B * (1 - x) := by
  obtain ⟨W, l, n, CW, Cy, yx, -, -, -⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have l0 := n.l0; have eV := n.eV
  have y1 : y < 1 := by rw [yx]; have := mul_pos (by linarith : 0 < W - 1) (neg_pos.2 x0); linarith
  have iV : 1 / V * V ^ 2 = V := by field_simp
  have i0 : 0 < 1 / V := by positivity
  have y2 : ∀ u : ℝ, u / y * y ^ 2 = u * y := fun u => by field_simp
  by_contra q; push Not at q
  have xy := mul_pos (neg_pos.2 x0) y0
  have h1 : 0 ≤ -x / y := div_nonneg (by linarith) y0.le
  have h2 : 1 ≤ (1 - x) / y := by rw [le_div_iff₀ y0]; linarith
  have c11 : -x / y * (1 / V) * B < C := by
    rw [show -x / y * (1 / V) * B = B * -x / (y * V) by field_simp, div_lt_iff₀ (by positivity)]
    refine lt_of_mul_lt_mul_left (?_ : (1 + B) * _ < (1 + B) * _) (by linarith); have := mul_pos B0 d0; linarith
  have c21 : (1 - x) / y * (1 / V) * B < C * (1 + B) := by
    rw [show (1 - x) / y * (1 / V) * B = B * (1 - x) / (y * V) by field_simp, div_lt_iff₀ (by positivity)]; linarith
  have CH : 0 < C * (1 + B) := by positivity
  have g1 := y2 (-x); have g2 := y2 (1 - x)
  have yy : 0 < y ^ 2 := by positivity
  obtain ⟨b, c, hB, hC, h⟩ := h
  subst hB hC
  exact h.ab y0.ne' (1 / V) (-x / y) 0 ((1 - x) / y) i0.le le_rfl h1 h2 (by have := mul_nonneg h1 (sq_nonneg V); linarith) iV.ge (by rw [neg_mul, g1]; linarith) (by have := mul_pos i0 yy; linarith) (by rw [neg_mul, g2]; linarith) (by have := mul_pos (by linarith : 0 < 1 - x) y0; linarith)
    c11 (by rw [mul_zero, zero_mul]; exact CH) (by rw [mul_zero, zero_mul]; exact CH) c21

/-- The consequences of (5). -/
theorem after_five {B C V W : ℝ} (B0 : 0 < B) (C0 : 0 < C) (BC : 4 ≤ B * C) (CW : C * W = B + C + B * C) (f : B * (1 + B + C * V ^ 2) ≤ (1 + B) * V * C) :
    4 * B ^ 2 ≤ C * (1 + B) ∧ 3 < C ∧ B < 3 * C ∧ W - 1 < 4 * C := by
  have H0 : 0 < 1 + B := by linarith
  have g1 : 4 * B ^ 2 ≤ C * (1 + B) := by
    refine le_of_mul_le_mul_right (?_ : _ * (1 + B) ≤ _ * (1 + B)) H0
    have i1 := mul_le_mul_of_nonneg_left f (by linarith : 0 ≤ 4 * B); have i2 := mul_nonneg C0.le (sq_nonneg (2 * B * V - (1 + B))); linarith
  have g2 : 3 < C := by
    by_contra q; push Not at q
    have i1 := mul_le_mul_of_nonneg_left q B0.le
    have i2 := mul_le_mul_of_nonneg_right q H0.le
    have i3 := mul_nonneg (by linarith : 0 ≤ B - 4 / 3) B0.le
    linarith
  have g3 : B < 3 * C := by
    by_contra q; push Not at q
    have i1 := mul_le_mul_of_nonneg_right q H0.le
    have i2 := mul_le_mul_of_nonneg_left (by linarith : 9 ≤ B) B0.le
    linarith
  refine ⟨g1, g2, g3, ?_⟩
  refine lt_of_mul_lt_mul_left (?_ : C * _ < C * _) C0.le
  have i1 := mul_lt_mul_of_pos_right g3 C0; have i2 := mul_lt_mul_of_pos_right g2 C0; linarith

/-- The last scalar contradiction of section 6. -/
theorem scalar {B C : ℝ} (B0 : 0 < B) (C3 : 3 < C) (BC : 4 ≤ B * C) (i : C ^ 2 * (1 + B) - B * (1 + C) < 2 * B * (1 + 2 * C)) (ii : 2 * (1 + B) * (C ^ 2 * (1 + B) - B * (1 + C)) < C * (2 + B) * (1 + 2 * C)) : False := by
  rcases le_or_gt 4 C with C4 | C4
  · have g1 := mul_nonneg (by linarith : 0 ≤ C - 4) (by linarith : 0 ≤ C - 1)
    have g2 := mul_nonneg B0.le g1
    have g3 := mul_nonneg (by linarith : 0 ≤ C - 4) (by linarith : 0 ≤ C + 4)
    have B2 : 2 < B := by linarith
    have g4 := mul_pos B0 (by linarith : 0 < B - 2)
    have g5 : 0 ≤ (2 * B ^ 2 + 2 * B - 2) * (C * (C - 4)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have g6 : 0 ≤ (6 * B ^ 2 + 5 * B - 10) * (C - 4) := mul_nonneg (by linarith) (by linarith)
    linarith
  · obtain ⟨s, hs⟩ : ∃ s, s = B * C := ⟨_, rfl⟩
    rw [← hs] at BC
    have C0 : 0 < C := by linarith
    have a1 : 0 < 2 * C ^ 2 - 2 * C - 2 := by have := mul_pos C0 (by linarith : 0 < C - 3); linarith
    have a2 : 0 < (2 * C ^ 2 - 3 * C - 2) * C := mul_pos (by have := mul_pos C0 (by linarith : 0 < C - 3); linarith) C0
    have a3 : 0 < C ^ 3 + C ^ 2 - 6 * C - 4 := by have := mul_pos C0 (by linarith : 0 < C - 3); have := mul_pos C0 this; linarith
    have a4 := mul_pos (by linarith : 0 < 4 - C) a3
    have a5 := mul_nonneg a1.le (mul_nonneg (by linarith : 0 ≤ s - 4) (by linarith : 0 ≤ s + 4))
    have a6 := mul_nonneg a2.le (by linarith : 0 ≤ s - 4)
    have a7 := mul_lt_mul_of_pos_left ii (pow_pos C0 2)
    have e : C ^ 2 * (2 * (1 + B) * (C ^ 2 * (1 + B) - B * (1 + C))) - C ^ 2 * (C * (2 + B) * (1 + 2 * C)) = (2 * C ^ 2 - 2 * C - 2) * s ^ 2 + (2 * C ^ 2 - 3 * C - 2) * C * s - 2 * C ^ 4 - 2 * C ^ 3 := by rw [hs]; ring
    linarith

/-- **(9)**: `ρ > Λ/(H+Λ)`. -/
theorem Sq.nine {B C V x y W ρ : ℝ} (h : Sq B C V x y) (CW : C * W = B + C + B * C) (V0 : 0 < V) (hρ : ρ = -(B * x)) (ρ0 : 0 < ρ) (ρ1 : ρ < 1) : (W - 1) * (1 - ρ) < (1 + B) * ρ := by
  obtain ⟨W', l, n, CW', Cy, yx, -, -, -⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have BC := n.BC
  have : W' = W := mul_left_cancel₀ C0.ne' (by rw [CW', CW])
  subst this
  have l0 := n.l0; have eV := n.eV
  have H0 : 0 < 1 + B := by linarith
  have x0 : x < 0 := by by_contra q; have := mul_nonneg B0.le (not_lt.1 q); linarith
  have d0 : 0 < 1 + B * x := by linarith
  have f := h.five V0 x0 d0
  obtain ⟨f1, C3, B3, L4⟩ := after_five B0 C0 BC CW f
  have L0 : 0 < W' - 1 := by linarith
  have CL : C * (W' - 1) = B * (1 + C) := by linarith
  have Cy' : C * y = C - (1 + C) * ρ := by rw [Cy, hρ]; ring
  by_contra q; push Not at q
  have CC := mul_pos C0 (by linarith : 0 < C - 3)
  have gK : ρ * (C * (1 + B) + B * (1 + C)) ≤ B * (1 + C) := by have := mul_le_mul_of_nonneg_left q C0.le; rw [← CL]; linarith
  obtain ⟨K, hK⟩ : ∃ K, K = C * (1 + B) + B * (1 + C) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have E1 : 0 < C ^ 2 * (1 + B) - B * (1 + C) := by have := mul_pos B0 (by linarith : 0 < C ^ 2 - C - 1); have := pow_pos C0 2; linarith
  rw [← hK] at gK
  have y0 : 0 < y := by
    refine (mul_pos_iff_of_pos_left (mul_pos C0 K0)).1 ?_
    have e : C * K * y = K * (C * y) := by ring
    rw [e, Cy']; have := mul_le_mul_of_nonneg_left gK (by linarith : 0 ≤ 1 + C); rw [hK] at *; linarith
  have half : 1 / 2 < V := by
    by_contra v; push Not at v
    have e8 := h.eight CW V0 (by linarith) hρ ρ0 ρ1 L4
    have den : 0 ≤ C * (W' - 1) * (1 - ρ) + ρ ^ 2 := add_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
    have g1 := mul_le_mul_of_nonneg_right v den
    obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = W' - 1 := ⟨_, rfl⟩
    have eW : W' = Λ + 1 := by linarith
    obtain ⟨u, hu⟩ : ∃ u, u = Λ * (1 - ρ) - (1 + B) * ρ := ⟨_, rfl⟩
    rw [← hΛ] at e8 g1 q L0 CL L4
    rw [eW] at e8
    have u0 : 0 ≤ u := by rw [hu]; linarith
    have a1 : 0 ≤ 2 * C * (1 + B) - (C + 2) * Λ := by
      refine (mul_nonneg_iff_of_pos_left C0).1 ?_
      have e : C * (2 * C * (1 + B) - (C + 2) * Λ) = 2 * C ^ 2 * (1 + B) - (C + 2) * (B * (1 + C)) := by rw [← CL]; ring
      have i1 := mul_pos B0 CC; have i2 := mul_lt_mul_of_pos_right B3 C0; rw [e]; linarith
    have a2 : 0 < C * (1 + B) ^ 2 - (C + 2) * Λ * (1 + B) + (2 * Λ + 1) * Λ := by
      refine (mul_pos_iff_of_pos_left (pow_pos C0 2)).1 ?_
      have e : C ^ 2 * (C * (1 + B) ^ 2 - (C + 2) * Λ * (1 + B) + (2 * Λ + 1) * Λ) = C ^ 3 * (1 + B) - C ^ 2 * (2 * B + B ^ 2) + C * (2 * B ^ 2 - B) + 2 * B ^ 2 := by
        have : Λ = B * (1 + C) / C := by field_simp; linarith
        rw [this]; field_simp; ring
      have i1 := mul_le_mul_of_nonneg_left f1 (sq_nonneg C)
      have i2 := mul_pos (mul_pos CC C0) H0
      have i3 : 0 ≤ C ^ 2 * (B - 1) ^ 2 := by positivity
      have i4 := mul_pos (mul_pos C0 C0) B0
      have i5 := mul_pos CC B0
      have i6 : 0 < C * B ^ 2 := by positivity
      have i7 := pow_pos B0 2
      rw [e]; linarith
    have a3 := mul_nonneg (mul_nonneg u0 ρ0.le) a1
    have a4 := mul_pos (pow_pos ρ0 2) a2
    have a5 := mul_nonneg C0.le (sq_nonneg u)
    have a6 := mul_le_mul_of_nonneg_left (e8.trans g1) L0.le
    rw [hu] at a3 a5; linarith
  have t := h.ten V0 x0 d0 y0
  have t1 : V * (C ^ 2 * (1 + B) - B * (1 + C)) ≤ B * (1 + 2 * C) := by
    refine le_of_mul_le_mul_left (?_ : (1 + B) * _ ≤ (1 + B) * _) H0
    have i1 := mul_le_mul_of_nonneg_right t K0.le
    have i2 := mul_le_mul_of_nonneg_left gK (by positivity : 0 ≤ (1 + B) * V * (1 + C))
    have e1 : C * (1 + B) * y * V * K = (1 + B) * V * K * (C * y) := by ring
    have e2 : B * (1 - x) = B + ρ := by rw [hρ]; ring
    rw [e1, e2, Cy'] at i1
    have i3 : (1 + B) * V * (C * K - B * (1 + C) ^ 2) ≤ B * K + B * (1 + C) := by linarith
    rw [hK] at i3; linarith
  have i : C ^ 2 * (1 + B) - B * (1 + C) < 2 * B * (1 + 2 * C) := by have := mul_lt_mul_of_pos_right half E1; linarith
  have ii : 2 * (1 + B) * (C ^ 2 * (1 + B) - B * (1 + C)) < C * (2 + B) * (1 + 2 * C) := by
    have j1 : 2 * B * (1 + B) < C * V * (2 + B) := by have := mul_pos (mul_pos (mul_pos B0 C0) V0) (by linarith : 0 < V - 1 / 2); linarith
    have j2 := mul_lt_mul_of_pos_right j1 E1
    have j3 := mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ C * (2 + B))
    refine lt_of_mul_lt_mul_left (?_ : B * _ < B * _) B0.le; linarith
  exact scalar B0 C3 BC i ii

/-- The upper bound for the slope of `D` (section 7): `S(V) > 0`. -/
theorem slope_D {B C V W ρ y : ℝ} (B0 : 0 < B) (C3 : 3 < C) (CW : C * W = B + C + B * C) (ρ0 : 0 < ρ) (ρ1 : ρ < 1) (Cy : C * y = C - (1 + C) * ρ) (n : (W - 1) * (1 - ρ) < (1 + B) * ρ)
    (e8 : V < 1 → (W - 1) * (1 - ρ) * (C * (1 - ρ) - ρ) + W * ρ ^ 2 ≤ V * (C * (W - 1) * (1 - ρ) + ρ ^ 2)) :
    B * ((1 + B) * (C * y * (1 - ρ)) + B * (1 + C * y ^ 2) + ρ) < V * (B * ((1 + B) * C - ρ * (C * y)) + (1 + B) * C * ρ ^ 2) ∧ y * (1 - ρ) < V := by
  have C0 : 0 < C := by linarith
  have H0 : 0 < 1 + B := by linarith
  have BC := mul_pos B0 C0
  have L0 : 0 < W - 1 := by refine (mul_pos_iff_of_pos_left C0).1 ?_; linarith
  have den : 0 < C * (W - 1) * (1 - ρ) + ρ ^ 2 := by have := mul_pos (mul_pos C0 L0) (by linarith : 0 < 1 - ρ); have := pow_pos ρ0 2; linarith
  have y1 : y < 1 := by refine lt_of_mul_lt_mul_left (?_ : C * _ < C * _) C0.le; rw [Cy]; have := mul_pos C0 ρ0; linarith
  have yρ : ρ * (C * y) ≤ C := by
    have : C * y ≤ C := by have := mul_lt_mul_of_pos_left y1 C0; linarith
    have i1 := mul_le_mul_of_nonneg_left this ρ0.le; have i2 := mul_lt_mul_of_pos_right ρ1 C0; linarith
  have κ0 : 0 < B * ((1 + B) * C - ρ * (C * y)) + (1 + B) * C * ρ ^ 2 := by
    have : 0 < (1 + B) * C * ρ ^ 2 := by positivity
    have := mul_nonneg B0.le (by have := mul_pos B0 C0; linarith : 0 ≤ (1 + B) * C - ρ * (C * y)); linarith
  have main : (W - 1) * (1 - ρ) * (C * (1 - ρ) - ρ) + W * ρ ^ 2 ≤ V * (C * (W - 1) * (1 - ρ) + ρ ^ 2) → B * ((1 + B) * (C * y * (1 - ρ)) + B * (1 + C * y ^ 2) + ρ) < V * (B * ((1 + B) * C - ρ * (C * y)) + (1 + B) * C * ρ ^ 2) ∧ y * (1 - ρ) < V := fun e => by
    refine ⟨?_, ?_⟩
    · refine lt_of_mul_lt_mul_right (?_ : _ * (C * (W - 1) * (1 - ρ) + ρ ^ 2) < _ * (C * (W - 1) * (1 - ρ) + ρ ^ 2)) den.le
      have i1 := mul_le_mul_of_nonneg_left e κ0.le
      have i2 : 0 < (B + ρ) * ((1 + B) * ρ - (W - 1) * (1 - ρ)) * (B * (C - (1 + C) * ρ) ^ 2 + B * C + C * ρ ^ 2) := mul_pos (mul_pos (by linarith) (by linarith)) (by positivity)
      have id : (B * ((1 + B) * C - ρ * (C * y)) + (1 + B) * C * ρ ^ 2) * ((W - 1) * (1 - ρ) * (C * (1 - ρ) - ρ) + W * ρ ^ 2) - B * ((1 + B) * (C * y * (1 - ρ)) + B * (1 + C * y ^ 2) + ρ) * (C * (W - 1) * (1 - ρ) + ρ ^ 2) =
          (B + ρ) * ((1 + B) * ρ - (W - 1) * (1 - ρ)) * (B * (C - (1 + C) * ρ) ^ 2 + B * C + C * ρ ^ 2) := by
        have ey : y = (C - (1 + C) * ρ) / C := by field_simp; linarith
        have eW : W = (B + C + B * C) / C := by field_simp; linarith
        rw [ey, eW]; field_simp; ring
      linarith
    · refine lt_of_mul_lt_mul_right (?_ : _ * (C * (W - 1) * (1 - ρ) + ρ ^ 2) < _ * (C * (W - 1) * (1 - ρ) + ρ ^ 2)) den.le
      refine lt_of_lt_of_le ?_ e
      have e1 : C * (1 - ρ) - ρ = C * y := by rw [Cy]; ring
      rw [e1]
      have i0 : 0 < (W - 1) * (1 - ρ) := mul_pos L0 (by linarith)
      have i1 := pow_pos ρ0 2
      rcases le_total 0 y with s | s
      · have j1 := mul_nonneg (mul_nonneg (mul_nonneg i0.le C0.le) s) ρ0.le
        have j2 := mul_le_mul_of_nonneg_right (by have := mul_nonneg s ρ0.le; linarith : y * (1 - ρ) ≤ 1) i1.le
        have j3 := mul_pos L0 i1; linarith
      · have j1 := mul_nonneg (mul_nonneg i0.le C0.le) (neg_nonneg.2 s)
        have j2 : (1 - ρ) * ((W - 1) * (1 - ρ) * C * -y) ≤ 1 * ((W - 1) * (1 - ρ) * C * -y) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have j3 := mul_pos L0 i1
        -- `Λδ·C y + Wρ² > y δ (CΛδ + ρ²)`
        have j4 : 0 ≤ -y * (1 - ρ) * ρ ^ 2 := by have : 0 ≤ 1 - ρ := by linarith
                                                 have := neg_nonneg.2 s; positivity
        have e2 : C * (1 - ρ) * (W - 1) * (1 - ρ) - ρ * (W - 1) * (1 - ρ) = (W - 1) * (1 - ρ) * (C * y) := by rw [← e1]; ring
        -- `ρ ≤ 1`: `-C y ≤ ρ`
        have j5 : C * -y ≤ ρ := by have := mul_pos C0 (by linarith : 0 < 1 - ρ); linarith
        have j6 := mul_le_mul_of_nonneg_left j5 (mul_nonneg i0.le ρ0.le)
        have j7 : (W - 1) * (1 - ρ) * ρ * ρ ≤ (W - 1) * ρ ^ 2 := by have := mul_pos (mul_pos L0 i1) ρ0; linarith
        linarith
  rcases lt_or_ge V 1 with V1 | V1
  · exact main (e8 V1)
  rcases le_or_gt ((W - 1) * (1 - ρ) * (C * (1 - ρ) - ρ) + W * ρ ^ 2) (C * (W - 1) * (1 - ρ) + ρ ^ 2) with r | r
  · exact main (r.trans (by have := mul_le_mul_of_nonneg_right V1 den.le; linarith))
  have g1 : (1 + C) * (1 - ρ) < ρ := by
    have : 0 < (W - 1) * ρ * (ρ - (1 + C) * (1 - ρ)) := by linarith
    have := (mul_pos_iff_of_pos_left (mul_pos L0 ρ0)).1 this; linarith
  have g2 : C * y < 0 := by rw [Cy]; linarith
  have y0 : y < 0 := by by_contra q; have := mul_nonneg C0.le (not_lt.1 q); linarith
  have g3 : -1 < C * y := by rw [Cy]; have := mul_pos C0 (by linarith : 0 < 1 - ρ); linarith
  have g4 : 3 * (C * y ^ 2) ≤ 1 := by
    have i1 : 0 ≤ (1 + C * y) * (1 - C * y) := mul_nonneg (by linarith) (by linarith)
    have i2 := mul_nonneg (by linarith : 0 ≤ C - 3) (by positivity : 0 ≤ C * y ^ 2); linarith
  refine ⟨?_, by have := mul_pos (neg_pos.2 y0) (by linarith : 0 < 1 - ρ); linarith⟩
  refine lt_of_lt_of_le ?_ (by have := mul_le_mul_of_nonneg_right V1 κ0.le; linarith : B * ((1 + B) * C - ρ * (C * y)) + (1 + B) * C * ρ ^ 2 ≤ _)
  have j1 := mul_le_mul_of_nonneg_left g4 (mul_pos B0 B0).le
  have j2 := mul_pos (mul_pos B0 H0) (mul_pos (neg_pos.2 g2) (by linarith : 0 < 1 - ρ))
  have j3 := mul_pos B0 (mul_pos ρ0 (neg_pos.2 g2))
  have j4 : 0 < (1 + B) * C * ρ ^ 2 := by positivity
  have j5 := mul_pos (mul_pos B0 H0) (by linarith : 0 < C - 3)
  have j6 := mul_pos B0 (by linarith : 0 < 1 - ρ)
  have j7 := mul_pos B0 B0
  linarith

/-- The conditions for a kept ray from the slope in the plane of `E`. -/
theorem okc {b a f M Q α β γ T K p : ℝ} (ρ0 : 0 < b * a) (ρ1 : b * a < 1) (hp : f = a * p) (M0 : 0 ≤ M) (p1 : -M ≤ p) (p2 : p ≤ Q) (c0 : 0 < γ) (i1 : -M * γ ≤ β) (i2 : β ≤ Q * γ)
    (j1 : -M * (1 + b ^ 2) * γ ≤ β - b * α) (j2 : β - b * α ≤ Q * γ) (hT : T = (1 + a ^ 2) * γ - f * α + f * a * β) (hK : K = (1 + f ^ 2) * β + a * α + a * f * γ) (T0 : 0 < T) (k1 : -M * T ≤ K) (k2 : K ≤ Q * T) :
    Ok b (-a) f M Q α β γ := by
  have t : (1 + (-a) ^ 2) * γ - f * α - f * -a * β = T := by rw [hT]; ring
  have t1 : (1 + f ^ 2) * β - -a * α - -a * f * γ = K := by rw [hK]; ring
  have t2 : (1 + f ^ 2 + b * -a) * β - (-a + b * ((-a) ^ 2 + f ^ 2)) * α - (-a - b) * f * γ = (1 - b * a) * K + b * a * (p * T) := by
    rw [show b * a * (p * T) = b * (a * p) * T by ring, ← hp, hK, hT]; ring
  have g1 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 1 - b * a); have g2 := mul_le_mul_of_nonneg_left k2 (by linarith : 0 ≤ 1 - b * a)
  have g3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p1 T0.le) ρ0.le; have g4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p2 T0.le) ρ0.le
  have g5 := mul_nonneg (mul_nonneg M0 (sq_nonneg b)) T0.le
  exact ⟨c0, i1, i2, j1, j2, by rw [t]; exact T0, by rw [t, t1]; exact k1, by rw [t, t1]; exact k2, by rw [t, t2]; linarith, by rw [t, t2]; linarith⟩

set_option maxHeartbeats 1000000 in
/-- **Section 7.** -/
theorem Sq.seven {B C V x y : ℝ} (h : Sq B C V x y) (V0 : 0 < V) (x0 : x < 0) (d0 : 0 < 1 + B * x) : False := by
  obtain ⟨W, l, n, CW, Cy, yx, -, -, -⟩ := h.nu
  have B0 := n.B0; have C0 := n.C0; have BC := n.BC
  have H0 : 0 < 1 + B := by linarith
  have f5 := h.five V0 x0 d0
  obtain ⟨-, C3, -, L4⟩ := after_five B0 C0 BC CW f5
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = -(B * x) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; have := mul_pos B0 (neg_pos.2 x0); linarith
  have ρ1 : ρ < 1 := by linarith
  have n9 := h.nine CW V0 hρ ρ0 ρ1
  have Cy' : C * y = C - (1 + C) * ρ := by rw [Cy, hρ]; ring
  obtain ⟨SD, yV⟩ := slope_D (V := V) B0 C3 CW ρ0 ρ1 Cy' n9 (fun V1 => h.eight CW V0 V1 hρ ρ0 ρ1 L4)
  have CVB : B < C * V := by
    refine lt_of_mul_lt_mul_left (?_ : (1 + B) * _ < (1 + B) * _) H0.le; have : 0 < B * (C * V ^ 2) := by positivity
    linarith
  have n9' : B * (1 + C) * (1 - ρ) < C * (1 + B) * ρ := by
    have := mul_lt_mul_of_pos_left n9 C0; have e : C * (W - 1) = B * (1 + C) := by linarith
    rw [← e]; linarith
  obtain ⟨b, c, hB, hC, h⟩ := h
  obtain ⟨hb, hc, hy, Y, u, F, t₀, z, ax, k, y0, y1, y2, y3, y4⟩ := h
  obtain ⟨t, t0, tt, ⟨κ, κ0, fA⟩, ⟨κ', κ0', fB⟩, -⟩ := axes k hb hc y0 y1 y2
  obtain ⟨a, ha⟩ : ∃ a, a = ρ / b := ⟨_, rfl⟩
  have ba : b * a = ρ := by rw [ha]; field_simp
  have a0 : 0 < a := by rw [ha]; positivity
  have Ba : B * a = b * ρ := by rw [← ba, hB]; ring
  have Ba2 : B * a ^ 2 = ρ ^ 2 := by rw [← ba, hB]; ring
  obtain ⟨f, hf⟩ : ∃ f, f = c * y := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = c * V := ⟨_, rfl⟩
  have d0' : 0 < d := by rw [hd]; positivity
  have cf : c * f = C * y := by rw [hf, hC]; ring
  have cd : c * d = C * V := by rw [hd, hC]; ring
  have bx : b * x = -a := by refine mul_left_cancel₀ hb.ne' ?_; have : b * (b * x) = -ρ := by rw [hρ, hB]; ring
                             rw [this, ← ba]; ring
  have y4' : u (z 4) = !₂[1, -a, f] := by rw [y4, bx, hf]
  -- `X`, `Y`, and the numerators of the slopes
  obtain ⟨X, hX⟩ : ∃ X, X = (1 + a ^ 2) * c - f * 1 + f * a * 0 := ⟨_, rfl⟩
  obtain ⟨kC, hkC⟩ : ∃ kC, kC = (1 + f ^ 2) * 0 + a * 1 + a * f * c := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (1 + a ^ 2) * d - f * 1 + f * a * b := ⟨_, rfl⟩
  obtain ⟨kD, hkD⟩ : ∃ kD, kD = (1 + f ^ 2) * b + a * 1 + a * f * d := ⟨_, rfl⟩
  have a2 := pow_pos a0 2
  have Cf : 1 + c * f = (1 + C) * (1 - ρ) := by rw [cf, Cy']; ring
  have cf' : c * f = C - (1 + C) * ρ := by rw [cf, Cy']
  have cX : c * X = C * a ^ 2 + (1 + C) * ρ := by rw [hX]; linear_combination (-1 : ℝ) * cf' - (1 + a ^ 2) * hC
  have Jρ : 0 < (1 + C) * ρ := by positivity
  have X0 : 0 < X := (mul_pos_iff_of_pos_left hc).1 (by rw [cX]; positivity)
  have T0 : 0 < T := by
    have e : T = c * (V - y * (1 - ρ)) + a ^ 2 * d := by rw [hT, hf, hd, ← ba]; ring
    rw [e]; have := mul_pos hc (by linarith : 0 < V - y * (1 - ρ)); have := mul_pos a2 d0'; linarith
  have kC0 : 0 < kC := by rw [hkC]; have : (1 + f ^ 2) * 0 + a * 1 + a * f * c = a * ((1 + C) * (1 - ρ)) := by rw [← Cf]; ring
                          rw [this]; have : 0 < 1 - ρ := by linarith
                          positivity
  have sC : b * kC < c * (1 + B) * X := by
    have e1 : b * kC = ρ * ((1 + C) * (1 - ρ)) := by rw [hkC, ← Cf, ← ba]; ring
    have e2 : c * (1 + B) * X = (1 + B) * (C * a ^ 2 + (1 + C) * ρ) := by rw [← cX]; ring
    rw [e1, e2]; have := mul_pos C0 a2; have := mul_pos B0 this; have := mul_pos B0 Jρ; have := mul_pos Jρ ρ0; linarith
  have sD : b * kD < c * (1 + B) * T := by
    refine lt_of_mul_lt_mul_left (?_ : B * _ < B * _) B0.le
    have e1 : b * kD = B * (1 + C * y ^ 2) + ρ * (1 + C * V * y) := by rw [hkD, hf, hd, ← ba, hB, hC]; ring
    have e2 : B * (c * (1 + B) * T) = (1 + B) * (C * V * (B + ρ ^ 2) - B * (C * y * (1 - ρ))) := by rw [hT, hf, hd, ← Ba2, ← ba, hC]; ring
    rw [e1, e2]; linarith
  -- `-C y < ρ`
  have yρ : -(C * y) < ρ := by rw [Cy']; have := mul_pos C0 (by linarith : 0 < 1 - ρ); linarith
  have adbf : 0 < a * d + b * f := by
    refine (mul_pos_iff_of_pos_left (mul_pos hb hc)).1 ?_
    have e : b * c * (a * d + b * f) = ρ * (C * V) + B * (C * y) := by rw [← ba, hf, hd, hC, hB]; ring
    rw [e]; have i1 := mul_lt_mul_of_pos_left CVB ρ0; have i2 := mul_lt_mul_of_pos_left yρ B0; linarith
  have fC : 0 < a * X + f * kC := by have e : a * X + f * kC = a * c * (1 + a ^ 2 + f ^ 2) := by rw [hX, hkC]; ring
                                     rw [e]; positivity
  have fD : 0 < a * T + f * kD := by have e : a * T + f * kD = (a * d + b * f) * (1 + a ^ 2 + f ^ 2) := by rw [hT, hkD]; ring
                                     rw [e]; positivity
  have cH : 0 < c * (1 + B) := by positivity
  have sf : b * f < c * (1 + B) * a := by
    refine lt_of_mul_lt_mul_left (?_ : (b * c) * _ < (b * c) * _) (by positivity)
    have e1 : b * c * (b * f) = B * (C * y) := by rw [hf, hB, hC]; ring
    have e2 : b * c * (c * (1 + B) * a) = C * (1 + B) * ρ := by rw [← ba, hC]; ring
    rw [e1, e2, Cy']; linarith
  have sd : b * b < c * (1 + B) * d := by
    have e : c * (1 + B) * d = (1 + B) * (C * V) := by rw [← cd]; ring
    have e' : b * b = B := by rw [hB]; ring
    rw [e, e']; have := mul_pos B0 (mul_pos C0 V0); linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (max (b / d) (f / a)) (max (kC / X) (kD / T)) := ⟨_, rfl⟩
  have Q1 : b ≤ Q * d := by rw [← div_le_iff₀ d0', hQ]; exact (le_max_left _ _).trans (le_max_left _ _)
  have Q2 : f / a ≤ Q := by rw [hQ]; exact (le_max_right _ _).trans (le_max_left _ _)
  have Q3 : kC ≤ Q * X := by rw [← div_le_iff₀ X0, hQ]; exact (le_max_left _ _).trans (le_max_right _ _)
  have Q4 : kD ≤ Q * T := by rw [← div_le_iff₀ T0, hQ]; exact (le_max_right _ _).trans (le_max_right _ _)
  have Q0 : 0 < Q := by by_contra q; have := mul_nonneg (by linarith : 0 ≤ -Q) d0'.le; linarith
  obtain ⟨M₀, hM⟩ : ∃ M₀, M₀ = max (b / (c * (1 + B))) (-f / a) := ⟨_, rfl⟩
  have MQ₀ : M₀ * Q < 1 := by
    have r : ∀ p q r s : ℝ, 0 < q → 0 < s → p * r < q * s → p / q * (r / s) < 1 := fun p q r s h1 h2 h3 => by rw [div_mul_div_comm, div_lt_one (by positivity)]; exact h3
    rw [hM, hQ]
    rcases max_choice (b / (c * (1 + B))) (-f / a) with w | w <;> rcases max_choice (max (b / d) (f / a)) (max (kC / X) (kD / T)) with w' | w' <;> rw [w, w']
    · rcases max_choice (b / d) (f / a) with v | v <;> rw [v]
      exacts [r _ _ _ _ cH d0' sd, r _ _ _ _ cH a0 sf]
    · rcases max_choice (kC / X) (kD / T) with v | v <;> rw [v]
      exacts [r _ _ _ _ cH X0 sC, r _ _ _ _ cH T0 sD]
    · rcases max_choice (b / d) (f / a) with v | v <;> rw [v]
      exacts [r _ _ _ _ a0 d0' (by linarith), r _ _ _ _ a0 a0 (by have := sq_nonneg f; have := mul_pos a0 a0; linarith)]
    · rcases max_choice (kC / X) (kD / T) with v | v <;> rw [v]
      exacts [r _ _ _ _ a0 X0 (by linarith), r _ _ _ _ a0 T0 (by linarith)]
  have M1' : b / (c * (1 + B)) ≤ M₀ := by rw [hM]; exact le_max_left _ _
  have M2' : -f / a ≤ M₀ := by rw [hM]; exact le_max_right _ _
  obtain ⟨M, MM, MQ, r, j, hj, hr, hfj⟩ : ∃ M : ℝ, M₀ ≤ M ∧ M * Q < 1 ∧ ∃ r : ℝ, ∃ j : Fin 3, (∀ p : Fin 5, p ≠ 0 → p ≠ 1 → p ≠ 4 → single p ≠ some j) ∧
      (-M ≤ r ∧ ((r ≤ Q ∧ ∃ κ : ℝ, κ ≠ 0 ∧ u (ax j) = κ • !₂[0, r, 1]) ∨ ((1 + b ^ 2) * r ≤ Q ∧ ∃ κ : ℝ, κ ≠ 0 ∧ u (ax j) = κ • !₂[-(b * r), r, 1]))) := by
    have i0 : 0 < 1 / t := by positivity
    have M0 : 0 < M₀ := lt_of_lt_of_le (by positivity) M1'
    rcases le_or_gt t Q with q | q
    · exact ⟨M₀, le_rfl, MQ₀, t, 0, by decide, by linarith, Or.inl ⟨q, κ, κ0, fA⟩⟩
    · refine ⟨max M₀ (1 / t), le_max_left _ _, ?_, -(1 / t), 1, by decide, neg_le_neg (le_max_right _ _), Or.inr ⟨by have := mul_pos (by positivity : 0 < 1 + b ^ 2) i0; linarith, κ' * t, by positivity, ?_⟩⟩
      · rcases max_choice M₀ (1 / t) with w | w <;> rw [w]
        · exact MQ₀
        · rw [one_div_mul_eq_div, div_lt_one t0]; exact q
      · rw [fB, smv, smv]; exact PairTypes.v3 (by field_simp) (by field_simp) (by ring)
  have M1 : b ≤ M * (c * (1 + B)) := by rw [← div_le_iff₀ cH]; exact M1'.trans MM
  have M2 : -f ≤ M * a := by rw [← div_le_iff₀ a0]; exact M2'.trans MM
  have M0 : 0 < M := by by_contra q; have := mul_nonneg (by linarith : 0 ≤ -M) cH.le; linarith
  have p1 : -M ≤ f / a := by rw [le_div_iff₀ a0]; linarith
  have fa : f ≤ Q * a := by rw [← div_le_iff₀ a0]; exact Q2
  have hp : f = a * (f / a) := by field_simp
  have hH : (1 + b ^ 2) * f ≤ Q * (a + b) := by
    rcases le_total f 0 with s | s
    · have := mul_nonneg (by positivity : 0 ≤ 1 + b ^ 2) (neg_nonneg.2 s); have : 0 < Q * (a + b) := by positivity
      linarith
    · have i1 := mul_le_mul_of_nonneg_left fa (by positivity : 0 ≤ 1 + b ^ 2)
      have i2 : b ^ 2 * a ≤ b := by rw [← hB, Ba]; have := mul_lt_mul_of_pos_left ρ1 hb; linarith
      have i3 := mul_le_mul_of_nonneg_left i2 Q0.le; linarith
  have Mc := mul_pos M0 hc; have Qc := mul_pos Q0 hc; have Md := mul_pos M0 d0'; have MX := mul_pos M0 X0; have MT := mul_pos M0 T0
  have okC : Ok b (-a) f M Q 1 0 c := okc (by rw [ba]; exact ρ0) (by rw [ba]; exact ρ1) hp M0.le p1 Q2 hc (by linarith) (by linarith) (by rw [hB] at M1; linarith) (by linarith) hX hkC X0 (by linarith) Q3
  have kDl : -M * T ≤ kD := by
    rcases le_total f 0 with s | s
    · -- `q_D ≥ p`
      refine le_trans ?_ (by
        refine le_of_mul_le_mul_left (?_ : a * (f / a * T) ≤ a * kD) a0
        have e : a * kD - a * (f / a * T) = a * (a + b) + f ^ 2 - d * f := by rw [show a * (f / a * T) = (a * (f / a)) * T by ring, ← hp, hkD, hT]; ring
        have := mul_nonneg d0'.le (neg_nonneg.2 s); have : 0 < a * (a + b) + f ^ 2 := by positivity
        linarith : f / a * T ≤ kD)
      exact mul_le_mul_of_nonneg_right p1 T0.le
    · have : 0 ≤ kD := by rw [hkD]; positivity
      linarith
  have okD : Ok b (-a) f M Q 1 b d := okc (by rw [ba]; exact ρ0) (by rw [ba]; exact ρ1) hp M0.le p1 Q2 d0' (by linarith) Q1 (by have := mul_nonneg Md.le (sq_nonneg b); linarith) (by have := mul_pos Q0 d0'; linarith) hT hkD T0 kDl Q4
  refine near_test k (m := 0) (n := 1) (o := 4) (by decide) (by decide) (by decide) hj y0 y1 y4' hb a0 (by linarith) M0.le Q0.le MQ M2 fa hH r hr hfj
    (fun _ => 1) (fun _ => 1) (fun p => if p = 3 then b else 0) (fun p => if p = 3 then d else c) (fun _ => one_ne_zero) (fun p p0 p1 p4 => ?_) (fun p p0 p1 p4 => ?_) (fun p q p0 p1 p4 q0 q1 q4 pq => ?_)
  all_goals have three : ∀ p : Fin 5, p ≠ 0 → p ≠ 1 → p ≠ 4 → p = 2 ∨ p = 3 := by decide
  · rcases three p p0 p1 p4 with rfl | rfl
    · simp only [show ¬(2 : Fin 5) = 3 by decide, if_false]; rw [y2, one_smul]
    · simp only [if_true]; rw [y3, one_smul, hd]
  · rcases three p p0 p1 p4 with rfl | rfl
    · simp only [show ¬(2 : Fin 5) = 3 by decide, if_false]; exact okC
    · simp only [if_true]; exact okD
  · rcases three p p0 p1 p4 with rfl | rfl <;> rcases three q q0 q1 q4 with rfl | rfl
    · exact (lt_irrefl _ pq).elim
    · simp only [show ¬(2 : Fin 5) = 3 by decide, if_true, if_false]
      have e : (1 + (-a) ^ 2 + f ^ 2) * (1 * 1 + 0 * b + c * d) - (1 + -a * 0 + f * c) * (1 + -a * b + f * d) = (1 + a ^ 2 + f ^ 2) * (1 + c * d) - (1 + c * f) * (1 - b * a + d * f) := by ring
      rw [e]
      -- `= d X + (a² + f² + ...)`: with `1 + cf = (1+C)δ`
      have e2 : (1 + a ^ 2 + f ^ 2) * (1 + c * d) - (1 + c * f) * (1 - b * a + d * f) = d * X + (1 + a ^ 2 + f ^ 2 - (1 + c * f) * (1 - b * a)) := by rw [hX]; ring
      rw [e2]
      have i1 := mul_pos d0' X0
      have i2 : (1 + c * f) * (1 - b * a) ≤ 1 + f ^ 2 := by
        -- `(1+C) δ² ≤ 1 + f²` by Cauchy
        rw [Cf, ba]
        refine le_of_mul_le_mul_left (?_ : (1 + C) * _ ≤ (1 + C) * _) (by linarith)
        have j1 : (1 + C) * ((1 + C) * (1 - ρ) * (1 - ρ)) = (1 + c * f) ^ 2 := by rw [Cf]; ring
        have j2 : (1 + c * f) ^ 2 + (c - f) ^ 2 = (1 + C) * (1 + f ^ 2) := by rw [hC]; ring
        rw [j1, ← j2]; have := sq_nonneg (c - f); linarith
      linarith
    · exact absurd pq (by decide)
    · exact (lt_irrefl _ pq).elim

/-- **Type 3 is impossible**, in coordinates. -/
theorem Thr.false {b c V x y : ℝ} (h : Thr b c V x y) : False := by
  have h' : Sq (b ^ 2) (c ^ 2) V x y := ⟨b, c, rfl, rfl, h⟩
  obtain ⟨-, V0, x0, d0⟩ := h.bc
  have split : (0 < x ∨ 1 + b ^ 2 * x < 0) ∨ (x < 0 ∧ 0 < 1 + b ^ 2 * x) := by
    rcases lt_or_gt_of_ne x0 with q | q
    · rcases lt_or_gt_of_ne d0 with s | s
      · exact Or.inl (Or.inr s)
      · exact Or.inr ⟨q, s⟩
    · exact Or.inl (Or.inl q)
  rcases lt_or_gt_of_ne V0 with v | v
  · have h2 : Sq (b ^ 2) (c ^ 2) (-(-V)) x y := by rw [neg_neg]; exact h'
    rcases split with s | ⟨s, s'⟩
    · exact h2.two (by linarith) s
    · exact h2.three (by linarith) s s'
  · rcases split with s | ⟨s, s'⟩
    · exact h'.one v s
    · exact h'.seven v s s'

/-- **064zi: type 3 is impossible.** -/
theorem type_three {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 2)) (rB : R x (z 1) (z 0) (z 3)) (rC : R x (z 2) (z 1) (z 4)) : False := by
  obtain ⟨y, l, b, c, s, hb, hc, y0, y1, y2, one, -⟩ := normal k.sys.rays (k.non 0 1 (by decide)) (k.non 0 2 (by decide)) (k.inj 0 1 (by decide)) (k.inj 0 2 (by decide)) rA
  have y3 := second_coordinate hb y0 y1 (one _ (k.non 0 3 (by decide))) (s.R.2 rB)
  have rC' := s.R.2 rC
  have e0 := one _ (k.non 0 4 (by decide))
  obtain ⟨d, hd⟩ : ∃ d, d = y (z 3) 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = y (z 4) 1 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = y (z 4) 2 := ⟨_, rfl⟩
  have y4 : y (z 4) = !₂[1, e, f] := by rw [eta (y (z 4)), e0, he, hf]
  rw [← hd] at y3
  unfold R at rC'
  rw [y1, y2, y4, ip3, ip3, ip3, ip3] at rC'
  refine Thr.false (b := b) (c := c) (V := d / c) (x := e / b) (y := f / c) ⟨hb, hc, by field_simp; linarith, V, y, F, t₀, z, ax, k.same s, y0, y1, y2, ?_, ?_⟩
  · rw [y3]; exact PairTypes.v3 rfl rfl (by field_simp)
  · rw [y4]; exact PairTypes.v3 rfl (by field_simp) (by field_simp)

end SecondInterior
