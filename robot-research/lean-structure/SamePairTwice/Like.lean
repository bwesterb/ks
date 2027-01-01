import SamePairTwice.Negative

/-! # Type 15 (064zs): like signs, and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SamePairTwice

variable {t v w d e a c : ℝ}

/-- Both slopes negative: the stars B, E. -/
theorem Pa.minus (h : Pa t v w d e a c) (t0 : t < 0) (v0 : v < 0) : False := by
  obtain ⟨a0, c0, X0, -⟩ := h.basic
  obtain ⟨d0, e0, -⟩ := id h
  have w0 : w < 0 := by
    by_contra n; have n := not_lt.1 n
    have := mul_pos (by linarith : 0 < w - t) (by linarith : 0 < w - v); linarith
  have i1 := div_pos e0 a0
  have i2 := div_pos e0 c0
  have i3 := div_pos e0 d0
  have W0 : 0 < 1 + e ^ 2 := by positivity
  exact h.be 0 (-t - v - w) 0 (-t - v - w + e / a + e / c + e / d) le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [mul_zero]; norm_num) (by rw [mul_zero]; exact W0) (by rw [mul_zero]; exact W0) (by rw [mul_zero]; exact W0)

/-- Both slopes positive (064zs, section 2). -/
theorem Pa.plus (h : Pa t v w d e a c) (v0 : 0 < v) (vt : v < t) : False := by
  obtain ⟨a0, c0, X0, -⟩ := h.basic
  obtain ⟨d0, e0, -⟩ := id h
  have X1 : 0 < t - w := by
    by_contra n; have n := not_lt.1 n; have := mul_nonneg (neg_nonneg.2 n) (by linarith : 0 ≤ w - v); linarith
  have X2 : 0 < w - v := (mul_pos_iff_of_pos_left X1).1 X0
  have w0 : 0 < w := by linarith
  have t0 : 0 < t := by linarith
  have T : 0 < t - v := by linarith
  have V0 : 0 < 1 + d ^ 2 := by positivity
  rcases lt_or_ge (v * e) d with q | q
  · have De : 0 < d - v * e := by linarith
    have g1 : 0 < (1 + c * d) / t := by positivity
    have g2 : 0 < (1 + d ^ 2 + t * v) / (t - v) := by positivity
    have g3 : 0 < (1 + c * d) * e / (d - v * e) := by positivity
    have g4 : 0 < (v * d + (1 + d ^ 2) * e) / (d - v * e) := by positivity
    have g5 : 0 < (1 + v * w) / (w - v) := by positivity
    have s1 := add_pos (add_pos g1 g3) g5
    have s2 := add_pos (add_pos g2 g4) g5
    refine h.cd De.ne' _ 0 (v + ((1 + d ^ 2 + t * v) / (t - v) + (v * d + (1 + d ^ 2) * e) / (d - v * e) + (1 + v * w) / (w - v))) 0 s1.le (by linarith) le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first | linarith | (rw [zero_mul]; positivity)
  · by_cases s : t < v * (1 + d ^ 2)
    · have de : d / e ≤ v := by rw [div_le_iff₀ e0]; exact q
      have de0 := div_pos d0 e0
      have i1 : 1 / t ≤ 1 / v := one_div_le_one_div_of_le v0 vt.le
      have i2 : 1 / w ≤ 1 / v := one_div_le_one_div_of_le v0 (by linarith)
      have j1 : 0 < 1 / t := by positivity
      have j2 : 0 < 1 / w := by positivity
      have j3 : t * (1 / v) < 1 + d ^ 2 := by rw [mul_one_div, div_lt_iff₀ v0]; linarith
      refine h.bd (1 / v) 0 (1 / w) t (by positivity) j2.le le_rfl (by linarith) i1 le_rfl (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) i2 (by linarith) le_rfl
        (by rw [zero_mul]; norm_num) (by have := mul_le_mul_of_nonneg_left i2 t0.le; linarith) (by rw [zero_mul]; exact V0) j3
    · exact h.bae v0 (by linarith) (by linarith) q (not_lt.1 s)

/-- Opposite signs. -/
theorem Pa.mixed (h : Pa t v w d e a c) (v0 : v < 0) (t0 : 0 < t) : False := by
  have o := h.op v0 t0
  have n := h.basic.2.2.2
  rw [← neg_neg v] at h
  rcases lt_or_gt_of_ne (fun q : c * -v * e = 1 => n (by linarith)) with q | q
  exacts [h.ebc o q, h.dae o q]

theorem Pa.false (h : Pa t v w d e a c) : False := by
  have X0 := h.basic.2.2.1
  obtain ⟨-, -, -, -, -, ⟨t0, v0, -⟩, -⟩ := id h
  rcases lt_or_gt_of_ne t0 with q | q <;> rcases lt_or_gt_of_ne v0 with s | s
  · exact h.minus q s
  · exact h.swap.mixed q s
  · exact h.mixed s q
  · rcases lt_trichotomy v t with i | i | i
    · exact h.plus s i
    · rw [i] at X0; have := sq_nonneg (t - w); linarith
    · exact h.swap.plus q i

/-- **064zs: type 15 is impossible.** -/
theorem type_fifteen {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 3)) (rB : R x (z 1) (z 3) (z 4)) (rC : R x (z 2) (z 1) (z 3)) : False := by
  obtain ⟨y, l, d, e, s, hd, he, y1, y3, y4, one, -⟩ := normal k.sys.rays (k.non 1 3 (by decide)) (k.non 1 4 (by decide)) (k.inj 1 3 (by decide)) (k.inj 1 4 (by decide)) rB
  have a1 := one _ (k.non 1 0 (by decide))
  have c1 := one _ (k.non 1 2 (by decide))
  have k' := k.same s
  have rA' := s.R.2 rA
  have rC' := s.R.2 rC
  have y0 : y (z 0) = !₂[1, y (z 0) 1, y (z 0) 2] := by conv_lhs => rw [StarFilling.eta (y (z 0)), a1]
  have y2 : y (z 2) = !₂[1, y (z 2) 1, y (z 2) 2] := by conv_lhs => rw [StarFilling.eta (y (z 2)), c1]
  generalize y (z 0) 1 = a at y0; generalize y (z 0) 2 = a' at y0; generalize y (z 2) 1 = c at y2; generalize y (z 2) 2 = c' at y2
  have hx := k'.sys.rays
  have key : ∀ (n : Fin 5) (p q : ℝ), n ≠ 1 → n ≠ 3 → R y (z n) (z 1) (z 3) → y (z n) = !₂[1, p, q] → ∃ t, t ≠ 0 ∧ q = p * t ∧ p * (1 + t ^ 2) = d := fun n p q n1 n3 r yn => by
    unfold R at r; rw [yn, y1, y3, ip3, ip3, ip3, ip3] at r
    have r' : p ^ 2 + q ^ 2 = d * p := by linarith
    have p0 : p ≠ 0 := by
      rintro rfl
      have q0 : q = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith : q ^ 2 = 0)
      exact hx.not_parallel (z 1) (z n) (k'.inj _ _ n1.symm) 1 (by rw [y1, yn, q0, one_smul])
    refine ⟨q / p, div_ne_zero ?_ p0, by field_simp, by field_simp; linarith⟩
    rintro rfl
    have : p = d := mul_left_cancel₀ p0 (by linarith)
    exact hx.not_parallel (z 3) (z n) (k'.inj _ _ n3.symm) 1 (by rw [y3, yn, this, one_smul])
  obtain ⟨t, t0, rfl, ha⟩ := key 0 a a' (by decide) (by decide) rA' y0
  obtain ⟨v, v0, rfl, hc⟩ := key 2 c c' (by decide) (by decide) rC' y2
  have B1 := (k'.block 1 1).2 rfl
  have A0 := (k'.block 0 0).2 rfl
  have C2 := (k'.block 2 2).2 rfl
  have D1 : ⟪y (z 3), y (ax 1)⟫_ℝ ≠ 0 := fun h => by have := (k'.block 3 1).1 h; revert this; decide
  have E1 : ⟪y (z 4), y (ax 1)⟫_ℝ ≠ 0 := fun h => by have := (k'.block 4 1).1 h; revert this; decide
  have p10 := k'.perp 1 0 (by decide); have p12 := k'.perp 1 2 (by decide); have p02 := k'.perp 0 2 (by decide)
  have n0 := hx.ne_zero (ax 0); have n2 := hx.ne_zero (ax 2)
  have F1 := StarFilling.eta (y (ax 1)); have F0 := StarFilling.eta (y (ax 0)); have F2 := StarFilling.eta (y (ax 2))
  rw [F1] at B1 D1 E1 p10 p12; rw [F0] at A0 p10 p02 n0; rw [F2] at C2 p12 p02 n2
  generalize y (ax 1) 0 = g0 at *; generalize y (ax 1) 1 = g1 at *; generalize y (ax 1) 2 = g2 at *
  generalize y (ax 0) 0 = f0 at *; generalize y (ax 0) 1 = f1 at *; generalize y (ax 0) 2 = f2 at *
  generalize y (ax 2) 0 = h0 at *; generalize y (ax 2) 1 = h1 at *; generalize y (ax 2) 2 = h2 at *
  rw [y1, ip3] at B1; rw [y3, ip3] at D1; rw [y4, ip3] at E1; rw [y0, ip3] at A0; rw [y2, ip3] at C2; rw [ip3] at p10 p12 p02
  have g00 : g0 = 0 := by linarith
  subst g00
  have g1n : g1 ≠ 0 := fun h => D1 (by rw [h]; ring)
  have g2n : g2 ≠ 0 := fun h => E1 (by rw [h]; ring)
  obtain ⟨w, hw⟩ : ∃ w, w = g2 / g1 := ⟨_, rfl⟩
  have w0 : w ≠ 0 := by rw [hw]; exact div_ne_zero g2n g1n
  have gw : g2 = g1 * w := by rw [hw]; field_simp
  have f1w : f1 = -(w * f2) := mul_left_cancel₀ g1n (by rw [gw] at p10; linarith)
  have h1w : h1 = -(w * h2) := mul_left_cancel₀ g1n (by rw [gw] at p12; linarith)
  have f0w : f0 = -(a * (t - w) * f2) := by rw [f1w] at A0; linarith
  have h0w : h0 = -(c * (v - w) * h2) := by rw [h1w] at C2; linarith
  have f2n : f2 ≠ 0 := fun h => n0 (by rw [f0w, f1w, h]; ext i; fin_cases i <;> simp)
  have h2n : h2 ≠ 0 := fun h => n2 (by rw [h0w, h1w, h]; ext i; fin_cases i <;> simp)
  have hX : a * c * ((t - w) * (w - v)) = 1 + w ^ 2 := by
    refine mul_left_cancel₀ (mul_ne_zero f2n h2n) ?_; rw [f0w, f1w, h0w, h1w] at p02; linarith
  refine Pa.false (t := t) (v := v) (w := w) (d := d) (e := e) (a := a) (c := c) ⟨hd, he, ha, hc, hX, ⟨t0, v0, w0⟩, V, y, F, t₀, z, ax, k', y0, y1, y2, y3, y4, ⟨-f2, neg_ne_zero.2 f2n, ?_⟩, ⟨g1, g1n, ?_⟩, ⟨-h2, neg_ne_zero.2 h2n, ?_⟩⟩
  · rw [F0, f0w, f1w, smv]; exact v3 (by ring) (by ring) (by ring)
  · rw [F1, gw, smv]; exact v3 (by ring) (by ring) (by ring)
  · rw [F2, h0w, h1w, smv]; exact v3 (by ring) (by ring) (by ring)

end SamePairTwice
