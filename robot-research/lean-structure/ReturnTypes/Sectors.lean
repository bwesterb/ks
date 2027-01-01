import ReturnTypes.Eight

/-! # Type 8 (064zl): three stars at B, E, D with unequal intervals (064zu); this replaces A, B, C of section 5 -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace ReturnTypes

theorem ad3 (a b c a' b' c' : ℝ) : (!₂[a, b, c] : E) + !₂[a', b', c'] = !₂[a + a', b + b', c + c'] := by ext i; fin_cases i <;> simp

/-- A ray with slopes `r`, `r'` in the two planes. -/
theorem inF {e₁ e₂ e₃ v : E} {σ a b c d : ℝ} (r r' : ℝ) (h0 : ⟪v, e₂⟫_ℝ ≠ 0) (g1 : ⟪v, e₃⟫_ℝ = r * ⟪v, e₂⟫_ℝ) (g2 : ⟪v, e₃⟫_ℝ - σ * ⟪v, e₁⟫_ℝ = r' * ⟪v, e₂⟫_ℝ) (i1 : -a ≤ r) (i2 : r ≤ c) (i3 : -b ≤ r') (i4 : r' ≤ d) :
    UnequalIntervals.InF e₁ e₂ e₃ σ a b c d v := by
  have M : 0 ≤ ⟪v, e₂⟫_ℝ ^ 2 := sq_nonneg _
  have j1 := mul_le_mul_of_nonneg_right i1 M; have j2 := mul_le_mul_of_nonneg_right i2 M; have j3 := mul_le_mul_of_nonneg_right i3 M; have j4 := mul_le_mul_of_nonneg_right i4 M
  unfold UnequalIntervals.InF; rw [g2, g1]; refine ⟨h0, ?_, ?_, ?_, ?_⟩ <;> linarith

variable {b u a t m z : ℝ}

/-- **Drop B, E, D** and prescribe the axis of `B`. -/
theorem Ret.bed (h : Ret b u a t m z) (u0 : 0 < u) (t0 : 0 < t) (m0 : 0 < m) (z0 : 0 < z) (H J U : ℝ) (hH : H = 1 + b ^ 2) (hJ : J = b ^ 2 * t + u) (hU : U = 1 + b ^ 2 * m ^ 2) (zH : z < H * m)
    (A B C D : ℝ) (A0 : 0 ≤ A) (C0 : 0 ≤ C) (D0 : 0 ≤ D) (B1 : z / H ≤ B) (c1 : 1 / J ≤ C) (c2 : -B ≤ (H + b ^ 2 * z * (u - t)) / (H * J)) (c3 : (H + b ^ 2 * z * (u - t)) / (H * J) ≤ D)
    (a1 : 1 / (b ^ 2 * m) ≤ A) (a2 : 1 / (b ^ 2 * m) + z / H ≤ B) (d1 : u / (U + b ^ 2 * m * u) ≤ A) (d2 : -B ≤ (b ^ 2 * z * (U - m * u) - u * H) / (H * (U + b ^ 2 * m * u))) (d3 : (b ^ 2 * z * (U - m * u) - u * H) / (H * (U + b ^ 2 * m * u)) ≤ D)
    (f1 : a / H ≤ A) (f2 : -a / H ≤ C) (hb' : H + b ^ 2 * z ^ 2 ≤ B * H * (H * m - z))
    (ac : A * C * H < 1) (ad : A * D * H < 1 + b ^ 2 * z ^ 2 / H) (bc : B * C * H < 1 + b ^ 2 * z ^ 2 / H) (bd : B * D * H < 1 + b ^ 2 * z ^ 2 / H) : False := by
  obtain ⟨hb, a0, ht, hm, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, ⟨κ, κ0, fB⟩, -⟩ := h
  have b2 : 0 < b ^ 2 := by positivity
  have H0 : 0 < H := by rw [hH]; positivity
  have J0 : 0 < J := by rw [hJ]; positivity
  have U0 : 0 < U := by rw [hU]; positivity
  have V0 : 0 < U + b ^ 2 * m * u := by positivity
  have bm : 0 < b * m := by positivity
  have e11 : (1 : ℝ) * 1 + b * b + 0 * 0 = H := by rw [hH]; ring
  have e22 : b * b + -1 * -1 + (0 : ℝ) * 0 = H := by rw [hH]; ring
  have three : ∀ p : Fin 5, p ≠ 1 → p ≠ 4 → p ≠ 3 → p = 0 ∨ p = 2 := by decide
  have p0 : pj (!₂[1 / (b * m), 0, -1] : E) (y (q 0)) = (1 / (b ^ 2 * m ^ 2)) • !₂[b ^ 2 * m ^ 2, 0, b * m] := by
    rw [y0, pj3, smv]; exact v3 (by field_simp; ring) (by ring) (by field_simp; ring)
  have p2 : pj (!₂[1 / (b * m), 0, -1] : E) (y (q 2)) = (u / (b ^ 2 * m ^ 2)) • !₂[-(b * m * u), U, -u] := by
    rw [y2, pj3, smv]
    have e : b ^ 2 * m * t - 1 = u ^ 2 := by linarith
    refine v3 ?_ (by rw [hU]; field_simp; ring) ?_
    · field_simp; linear_combination (-m) * hm
    · field_simp; linear_combination (-1 : ℝ) * hm
  refine UnequalIntervals.unequal k (m := 1) (n := 4) (o := 3) (by decide) (by decide) (by decide) (j := 1) (by decide) (e₁ := !₂[1, b, 0]) (e₂ := !₂[b, -1, 0]) (e₃ := !₂[0, 0, -1])
    (nz (Or.inl one_ne_zero)) (nz (Or.inl hb.ne')) (nz (Or.inr (Or.inr (by norm_num)))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1) (γ₃ := b * m) (s := b * z) (t := 1 / (H * (b * m))) (h := 1 / (H * m)) (σ := b * z / H) (a := A) (b := B) (c := C) (d := D) one_ne_zero one_ne_zero bm.ne'
    (by rw [y1, one_smul]) (by rw [y4, one_smul, smv, ad3]; exact v3 (by ring) (by ring) (by ring)) (g := !₂[1 / (b * m), 0, -1]) ?_ (by rw [y3, smv]; exact v3 (by field_simp) (by ring) (by ring))
    (by rw [ip3, ip3, e11]; field_simp; ring) (by positivity) (by positivity) (by positivity) ?_ A0 C0 D0 ?_ (by rw [ip3, ip3, e22]; linarith) ?_ ?_ ?_ !₂[b, -1, a] ⟨κ, κ0, fB⟩ (by rw [ip3]; intro e; apply H0.ne'; rw [hH]; linarith)
    (Or.inl ⟨by rw [ip3]; ring, ?_, ?_⟩) (fun p h1 h4 h3 => ?_) fun p r h1 h4 h3 r1 r4 r3 pr => ?_
  · rw [smv, smv, ad3, ad3]; exact v3 (by field_simp; rw [hH]; ring) (by field_simp; ring) (by ring)
  · rw [show b * z * (1 / (H * (b * m))) = z / (H * m) by field_simp, div_lt_one (by positivity)]; exact zH
  · rw [show b * z * (1 / (H * (b * m))) = z / (H * m) by field_simp]
    have e : 1 / (H * m) * (1 + b * z * (b * z / H)) = (H + b ^ 2 * z ^ 2) / (H * (H * m)) := by field_simp
    have e' : B * (1 - z / (H * m)) = B * H * (H * m - z) / (H * (H * m)) := by field_simp
    rw [e, e']; exact div_le_div_of_nonneg_right hb' (by positivity)
  all_goals have sσ : b * z * (b * z / H) = b ^ 2 * z ^ 2 / H := by field_simp
  · rw [ip3, ip3, e22, sσ]; linarith
  · rw [ip3, ip3, e22, sσ]; linarith
  · rw [ip3, ip3, e22, sσ]; linarith
  · rw [ip3, ip3, show b * b + -1 * -1 + a * 0 = H by rw [hH]; ring]
    have := mul_le_mul_of_nonneg_right f1 (mul_pos H0 H0).le
    rw [show a / H * (H * H) = a * H by field_simp] at this; linarith
  · rw [ip3, ip3, show b * b + -1 * -1 + a * 0 = H by rw [hH]; ring]
    have := mul_le_mul_of_nonneg_right f2 (mul_pos H0 H0).le
    rw [show -a / H * (H * H) = -a * H by field_simp] at this; linarith
  · have zB : 0 ≤ z / H := by positivity
    have B0 : 0 ≤ B := zB.trans B1
    have i0 : 0 ≤ 1 / (b ^ 2 * m) := by positivity
    have i1 : 0 ≤ 1 / J := by positivity
    have i2 : 0 ≤ u / (U + b ^ 2 * m * u) := by positivity
    rcases three p h1 h4 h3 with rfl | rfl
    · rw [p0, y0]
      constructor
      · refine inF 0 (-(z / H)) ?_ ?_ ?_ (by linarith) C0 (by linarith) (by linarith) <;> simp only [ip3]
        · intro e; apply hb.ne'; linarith
        · ring
        · field_simp; ring
      · refine inF (-(1 / (b ^ 2 * m))) (-(1 / (b ^ 2 * m) + z / H)) ?_ ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) <;> simp only [smv, ip3]
        · have : 0 < b := hb; intro e; have : 1 / (b ^ 2 * m ^ 2) * (b ^ 2 * m ^ 2) * b = 0 := by linarith
          rw [one_div_mul_cancel (by positivity), one_mul] at this; exact hb.ne' this
        · field_simp; ring
        · field_simp; ring
    · rw [p2, y2]
      have cc : b ^ 2 * m * (b ^ 2 * t) = b ^ 2 * (1 + u ^ 2) := by linear_combination b ^ 2 * hm
      constructor
      · refine inF (1 / J) ((H + b ^ 2 * z * (u - t)) / (H * J)) ?_ ?_ ?_ (by linarith) c1 c2 c3 <;> simp only [ip3]
        · intro e; apply J0.ne'; rw [hJ]; linarith
        · field_simp; rw [hJ]; ring
        · field_simp; rw [hJ]; ring
      · refine inF (-(u / (U + b ^ 2 * m * u))) ((b ^ 2 * z * (U - m * u) - u * H) / (H * (U + b ^ 2 * m * u))) ?_ ?_ ?_ (by linarith) (by linarith) d2 d3 <;> simp only [smv, ip3]
        · have : 0 < u / (b ^ 2 * m ^ 2) * (U + b ^ 2 * m * u) := by positivity
          intro e; linarith
        · field_simp; ring
        · field_simp; ring
  · rcases three p h1 h4 h3 with rfl | rfl <;> rcases three r r1 r4 r3 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [p0, p2, y2]; simp only [smv, ip3]
      have i1 : 0 < 1 / (b ^ 2 * m ^ 2) := by positivity
      have i2 : 0 < u / (b ^ 2 * m ^ 2) := by positivity
      have i3 : 0 < (1 / (b ^ 2 * m ^ 2)) ^ 2 * (u / (b ^ 2 * m ^ 2)) * (b ^ 2 * m ^ 2 * b) * (U + b ^ 2 * m * u) * (b * m * u ^ 2) := by positivity
      refine lt_of_lt_of_eq i3 ?_
      generalize 1 / (b ^ 2 * m ^ 2) = P; generalize u / (b ^ 2 * m ^ 2) = Q
      linear_combination -(P ^ 2 * Q) * (b ^ 2 * m ^ 2 * b) * (U + b ^ 2 * m * u) * (b * m) * hm
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim

end ReturnTypes
