import SameBlocker.Third

/-! # Type 16: opposite signs (064zw1 sections 3 and 4), and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace SameBlocker

variable {t v w z d e a c r s h : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Drop D, A, E** (064zw1, section 4). -/
theorem Sb.dae (k : Sb t (-r) w z d e a c) (t0 : 0 < t) (r0 : 0 < r) (zt : z ≤ t) (wt : w - t ≠ 0) (f0 : 0 ≤ (1 + t * w) / (w - t)) (f1 : (1 + t * w) / (w - t) < d * e + t)
    (P1 : 1 + r * t ≤ t * (z * (1 + r ^ 2) + r - t)) (P2 : (1 + d ^ 2 + t ^ 2) / (z * (1 + r ^ 2) + r - t) < d * e) : False := by
  obtain ⟨a0, c0, z0, X0, hM, dM, aM, eM, cM, uX⟩ := k.basic
  obtain ⟨U0, UV⟩ := k.uv
  obtain ⟨d0, e0, ha, hc, hz, hw, -, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, fA, -⟩ := k
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + d ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = 1 + a * d := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + e ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = z * (1 + r ^ 2) + r - t := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = d * e + t := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = (1 + t * w) / (w - t) := ⟨_, rfl⟩
  rw [← hU] at U0 UV; rw [← hV] at UV P2; rw [← hP] at P1 P2; rw [← hφ] at f0 f1; rw [← hH] at f1
  have V0 := U0.trans UV
  have V1 : 1 < V := by rw [hV]; have := pow_pos d0 2; linarith
  have W0 : 0 < W := by rw [hW]; positivity
  have H0 : 0 < H := by rw [hH]; positivity
  have P0 : 0 < P := by
    have : 0 < t * P := lt_of_lt_of_le (by positivity) P1
    exact pos_of_mul_pos_right this t0.le
  have n0 : 0 < 1 + t ^ 2 := by positivity
  have VM : V = 1 + d * e * z := by rw [hV, dM]
  have MtV : V - d * e * t ≤ 1 := by rw [VM]; have := mul_le_mul_of_nonneg_left zt (mul_pos d0 e0).le; linarith
  have Un : U * (1 + t ^ 2) = V + t ^ 2 := by rw [hU, hV]; linear_combination d * ha
  have UtH : U * t < H := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + t ^ 2) < _ * (1 + t ^ 2)) n0.le
    have e1 : U * t * (1 + t ^ 2) = t * (1 + d * e * z + t ^ 2) := by rw [← VM, ← Un]; ring
    have := mul_le_mul_of_nonneg_left zt (by positivity : 0 ≤ d * e * t)
    have : 0 < d * e := by positivity
    rw [e1, hH]; linarith
  have Ut : 0 < U * t := by positivity
  have U1 : 1 < U := by rw [hU]; have := mul_pos a0 d0; linarith
  have tU : t < U * t := by have := mul_lt_mul_of_pos_right U1 t0; linarith
  obtain ⟨α, hα⟩ : ∃ α, α = max (U * t) φ := ⟨_, rfl⟩
  have αu : U * t ≤ α := by rw [hα]; exact le_max_left _ _
  have αφ : φ ≤ α := by rw [hα]; exact le_max_right _ _
  have αH : α < H := by rw [hα]; exact max_lt UtH f1
  have α0 : 0 < α := Ut.trans_le αu
  obtain ⟨T, hT⟩ : ∃ T, T = d * t + V * e := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  obtain ⟨κ₀, hκ⟩ : ∃ κ₀, κ₀ = V * (V + t ^ 2) / T := ⟨_, rfl⟩
  have κ00 : 0 < κ₀ := by rw [hκ]; positivity
  have gE : (!₂[κ₀, 0, κ₀ * e] : E) = κ₀ • !₂[1, 0, e] := by rw [smv]; exact v3 (by ring) (by ring) (by ring)
  have pB : pj (!₂[κ₀, 0, κ₀ * e] : E) (y (q 1)) = (κ₀ ^ 2 * e) • !₂[e, 0, -1] := by
    rw [gE, UnequalIntervals.pjs, y1, pj3, smv, smv]; exact v3 (by ring) (by ring) (by ring)
  have pC : pj (!₂[κ₀, 0, κ₀ * e] : E) (y (q 2)) = (κ₀ ^ 2 * (c * r)) • !₂[e * r, -W, -r] := by
    rw [gE, UnequalIntervals.pjs, y2, pj3, smv, smv, hW]; refine v3 ?_ (by ring) ?_
    · linear_combination (-(κ₀ ^ 2 * e)) * hc
    · linear_combination κ₀ ^ 2 * hc
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : E, e₂ = !₂[-d, 1, t] := ⟨_, rfl⟩
  have two : ∀ p : Fin 5, p ≠ 3 → p ≠ 0 → p ≠ 4 → p = 1 ∨ p = 2 := by decide
  have VU : 0 < V / U := by positivity
  have B0 : 0 < V / U * α := by positivity
  have iH : 0 < 1 / H := by positivity
  have VH : 0 < V / H := by positivity
  have D2 : 0 < r * H + W := by positivity
  have cP : d + c * r - c * t = c * P := by rw [hP]; linear_combination hz - z * hc
  have inn : ∀ p, p ≠ 3 → p ≠ 0 → p ≠ 4 → UnequalIntervals.InF !₂[1, d, 0] e₂ !₂[d * t, -t, V] (d * t) H (V / U * α) (1 / H) (V / H) (y (q p)) ∧ UnequalIntervals.InF !₂[1, d, 0] e₂ !₂[d * t, -t, V] (d * t) H (V / U * α) (1 / H) (V / H) (pj !₂[κ₀, 0, κ₀ * e] (y (q p))) := fun p h1 h2 h3 => by
    rw [he₂]
    rcases two p h1 h2 h3 with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y1]
        exact inF' (-d) 1 (-t) (-(1 / d)) (-t) 0 (neg_ne_zero.2 d0.ne') one_ne_zero (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; field_simp; ring) (by ring) (by field_simp; ring) (by linarith) (by linarith) (by linarith) VH.le
      · rw [pB]
        refine inF' (-(κ₀ ^ 2 * e)) H (-(d * e * t - V)) (-e) (-((d * e * t - V) / H)) (V / H) (neg_ne_zero.2 (by positivity : 0 < κ₀ ^ 2 * e).ne') H0.ne' (by rw [smv, ip3, hH]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by field_simp; ring) ?_ ?_ (by linarith) le_rfl
        · rw [neg_le_neg_iff, div_le_iff₀ H0]
          have := mul_pos H0 H0; rw [hH] at *; have := mul_pos t0 t0; have := mul_pos d0 e0; have := mul_pos this this; have := mul_pos (mul_pos d0 e0) t0; linarith
        · rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) H0.le
    · refine ⟨?_, ?_⟩
      · rw [y2]
        have q1 : 0 < (V + t ^ 2) / P := by positivity
        have q2 : 0 < (1 + r * t) / P := by positivity
        refine inF' (-c) P (-(t * P + (V + t ^ 2))) (-((1 - c * r * d) / c)) (-(t + (V + t ^ 2) / P)) (-(V * ((1 + r * t) / P))) (neg_ne_zero.2 c0.ne') P0.ne' (by rw [ip3]; linear_combination (-1 : ℝ) * cP) (by rw [ip3]; linear_combination t * cP) (by rw [ip3]; field_simp; ring) (by field_simp) ?_ (by linarith) (by linarith) ?_ ?_
        · refine mul_left_cancel₀ c0.ne' ?_; rw [hV]; field_simp; linear_combination t * cP
        · rw [neg_le_neg_iff, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ P0 U0]
          have i1 := mul_le_mul_of_nonneg_left P1 (mul_pos V0 U0).le
          have i2 := mul_le_mul_of_nonneg_left αu (mul_pos V0 P0).le
          linarith
        · have : 0 < V * ((1 + r * t) / P) := by positivity
          linarith
      · rw [pC]
        refine inF' (-(κ₀ ^ 2 * (c * r))) (r * H + W) (-(r * (d * e * t - V) + t * W)) (-(e * r - d * W)) (-((r * (d * e * t - V) + t * W) / (r * H + W))) (-(V * ((t * W - r) / (r * H + W)))) (neg_ne_zero.2 (by positivity : 0 < κ₀ ^ 2 * (c * r)).ne') D2.ne' (by rw [smv, ip3, hH]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by field_simp; rw [hV]; ring) ?_ ?_ ?_ ?_
        · rw [neg_le_neg_iff, div_le_iff₀ D2]
          have tH : t < H := by linarith
          have i1 : d * e * t - V ≤ H * H := by rw [hH]; have := mul_pos t0 t0; have := mul_pos d0 e0; have := mul_pos this this; have := mul_pos (mul_pos d0 e0) t0; linarith
          have i2 := mul_le_mul_of_nonneg_left i1 r0.le
          have i3 := mul_lt_mul_of_pos_right tH W0
          linarith
        · rw [← neg_div, div_le_div_iff₀ D2 H0]
          have i1 := mul_le_mul_of_nonneg_left MtV (mul_pos r0 H0).le
          have : 0 < t * W * H := by positivity
          linarith
        · rw [neg_le_neg_iff, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ D2 U0]
          have i1 : t * W - r ≤ t * (r * H + W) := by have : 0 < t * (r * H) := (by positivity); linarith
          have i2 := mul_le_mul_of_nonneg_left i1 (mul_pos V0 U0).le
          have i3 := mul_le_mul_of_nonneg_left αu (mul_pos V0 D2).le
          linarith
        · rw [← mul_neg, ← mul_one_div V H]; refine mul_le_mul_of_nonneg_left ?_ V0.le
          rw [← neg_div, div_le_div_iff₀ D2 H0]; have : 0 < t * W * H := by positivity
          linarith
  have sgn : ∀ p s, p ≠ 3 → p ≠ 0 → p ≠ 4 → s ≠ 3 → s ≠ 0 → s ≠ 4 → p < s → 0 < ⟪pj !₂[κ₀, 0, κ₀ * e] (y (q p)), e₂⟫_ℝ * ⟪pj !₂[κ₀, 0, κ₀ * e] (y (q s)), e₂⟫_ℝ * ⟪pj !₂[κ₀, 0, κ₀ * e] (y (q p)), y (q s)⟫_ℝ := fun p s h1 h2 h3 r1 r2 r3 pr => by
    rcases two p h1 h2 h3 with rfl | rfl <;> rcases two s r1 r2 r3 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [he₂, pB, pC, y2]; simp only [smv, ip3]
      have ce : 0 < e - c := by rw [← hc]; have : 0 < c * r ^ 2 := by positivity
                                linarith
      have i3 : 0 < (κ₀ ^ 2 * e) ^ 2 * (κ₀ ^ 2 * (c * r)) * (H * (r * H + W)) * (e - c) := by positivity
      refine lt_of_lt_of_eq i3 (by rw [hH]; ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim
  have E2 : ⟪e₂, e₂⟫_ℝ = V + t ^ 2 := by rw [he₂, ip3, hV]; ring
  have E3 : ⟪(!₂[d * t, -t, V] : E), !₂[d * t, -t, V]⟫_ℝ = V * (V + t ^ 2) := by rw [ip3, hV]; ring
  have M0 : 0 < V + t ^ 2 := by positivity
  have s1 : 1 + a * t / U * (d * t) = V / U := by field_simp; rw [hU, hV]; linear_combination d * ha
  have e20 : e₂ ≠ 0 := by rw [he₂]; exact nz (Or.inr (Or.inl one_ne_zero))
  have o12 : ⟪(!₂[1, d, 0] : E), e₂⟫_ℝ = 0 := by rw [he₂, ip3]; ring
  have o23 : ⟪e₂, (!₂[d * t, -t, V] : E)⟫_ℝ = 0 := by rw [he₂, ip3, hV]; ring
  have hsT : a * t / U * ((V + t ^ 2) / T) = d * t / T := by rw [← Un]; field_simp; linear_combination ha
  have h1T : 1 - a * t / U * ((V + t ^ 2) / T) = V * e / T := by rw [hsT, hT]; field_simp; ring
  have tz0 : 0 ≤ t * e - d := by rw [hz]; have := mul_le_mul_of_nonneg_right zt e0.le; linarith
  have gg : (!₂[κ₀, 0, κ₀ * e] : E) = ((V + t ^ 2) / T) • !₂[1, d, 0] + (V * (t * e - d) / T) • e₂ + !₂[d * t, -t, V] := by
    rw [he₂, smv, smv, ad3, ad3, hκ]
    refine v3 ?_ ?_ ?_
    · field_simp; rw [hT, hV]; ring
    · field_simp; rw [hT, hV]; ring
    · field_simp; rw [hT, hV]; ring
  have fe : ⟪(!₂[a * (t - w), w, -1] : E), e₂⟫_ℝ = (w - t) * U := by rw [he₂, ip3, hU]; ring
  have fe' : ⟪(!₂[a * (t - w), w, -1] : E), !₂[1, d, 0]⟫_ℝ + a * t / U * ⟪(!₂[a * (t - w), w, -1] : E), !₂[d * t, -t, V]⟫_ℝ = 0 := by
    rw [ip3, ip3]; field_simp; rw [hU, hV]; linear_combination (-w + a * d * t - a * d * w) * ha
  have hφ' : φ * (w - t) = 1 + t * w := by rw [hφ]; field_simp
  have fe2 : ⟪(!₂[a * (t - w), w, -1] : E), !₂[d * t, -t, V]⟫_ℝ - d * t * ⟪(!₂[a * (t - w), w, -1] : E), !₂[1, d, 0]⟫_ℝ = -(V / U * φ) * ((w - t) * U) := by
    have : V / U * φ * ((w - t) * U) = V * (φ * (w - t)) := by field_simp
    rw [neg_mul, this, hφ', ip3, ip3, hV]; ring
  have F2 : (w - t) * U ≠ 0 := mul_ne_zero wt U0.ne'
  have f5 : -(V / U * α) * ((w - t) * U) ^ 2 ≤ -(V / U * φ) * ((w - t) * U) * ((w - t) * U) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left αφ VU.le) (sq_nonneg ((w - t) * U)); linarith
  have f6 : -(V / U * φ) * ((w - t) * U) * ((w - t) * U) ≤ V / H * ((w - t) * U) ^ 2 := by
    have : 0 ≤ V / U * φ * ((w - t) * U) ^ 2 := by positivity
    have : 0 ≤ V / H * ((w - t) * U) ^ 2 := by positivity
    linarith
  have VV : V < V / U * V := by rw [div_mul_eq_mul_div, lt_div_iff₀ U0]; exact mul_lt_mul_of_pos_left UV V0
  refine UnequalIntervals.unequal k (m := 3) (n := 0) (o := 4) (by decide) (by decide) (by decide) (j := 0) (by decide) (nz (Or.inl one_ne_zero)) e20 (nz (Or.inr (Or.inr V0.ne'))) o12 (by rw [ip3]; ring) o23
    (γ₁ := 1) (γ₂ := U / V) (γ₃ := 1 / κ₀) one_ne_zero (by positivity) (by positivity) (s := a * t / U) (by rw [y3, one_smul]) ?_ gg (by rw [y4, smv]; exact v3 (by field_simp) (by ring) (by field_simp)) ?_ (by positivity) (by positivity) (by positivity) ?_ H0.le iH.le VH.le ?_ ?_ ?_ ?_ ?_
    !₂[a * (t - w), w, -1] fA (by rw [fe]; exact F2) (Or.inr ⟨fe', by rw [fe2, fe]; exact f5, by rw [fe2, fe]; exact f6⟩) inn sgn
  · rw [y0, smv, ad3, smv]; refine v3 ?_ ?_ ?_
    · field_simp; rw [hU, hV]; linear_combination (-d) * ha
    · field_simp; rw [hU, hV]; linear_combination ha
    · field_simp; ring
  · rw [E3, ip3, ← Un]; field_simp; rw [hV]; linear_combination (-(1 + d ^ 2)) * ha
  · rw [hsT, div_lt_one T0, hT]; have := mul_pos V0 e0; linarith
  · rw [h1T, s1]
    have e1 : V * (t * e - d) / T * (V / U) = V / U * ((t * e - d) * V / T) := by ring
    have e2 : V / U * α * (V * e / T) = V / U * (α * e * V / T) := by ring
    rw [e1, e2]; refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ V0.le) T0.le) VU.le
    have := mul_le_mul_of_nonneg_right (tU.le.trans αu) e0.le; linarith
  · rw [E2, E3, mul_one_div, div_self H0.ne']; exact mul_lt_mul_of_pos_right V1 M0
  · rw [E2, E3, s1, mul_div_cancel₀ _ H0.ne', ← mul_assoc]; exact mul_lt_mul_of_pos_right VV M0
  · rw [E2, E3, s1, ← mul_assoc]; refine mul_lt_mul_of_pos_right ?_ M0
    have : α * (1 / H) < V := by rw [mul_one_div, div_lt_iff₀ H0]; have := mul_lt_mul_of_pos_right V1 H0; linarith
    rw [mul_assoc]; exact mul_lt_mul_of_pos_left this VU
  · rw [E2, E3, s1, ← mul_assoc]; refine mul_lt_mul_of_pos_right ?_ M0
    have : α * (V / H) < V := by rw [mul_div_assoc', div_lt_iff₀ H0]; have := mul_lt_mul_of_pos_right αH V0; linarith
    rw [mul_assoc]; exact mul_lt_mul_of_pos_left this VU

/-- Opposite signs, `z ≤ t` and no negative slope of `f_A` (064zw1, section 3). -/
theorem Sb.opposite_low (k : Sb t (-r) w z d e a c) (t0 : 0 < t) (r0 : 0 < r) (zt : z ≤ t) (hs : t < w ∨ ∃ h, w = -h ∧ 0 < h ∧ 1 < r * h ∧ 1 ≤ t * h) : False := by
  obtain ⟨a0, c0, z0, X0, hM, dM, aM, eM, cM, uX⟩ := k.basic
  obtain ⟨G0, GW⟩ := k.swap.uv
  have W0 := G0.trans GW
  have d0 := k.1
  have e0 := k.2.1
  obtain ⟨M, hMM⟩ : ∃ M, M = d * e := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hMM]; positivity
  rw [← hMM] at hM dM eM
  have n0 : 0 < 1 + t ^ 2 := by positivity
  have m0 : 0 < 1 + r ^ 2 := by positivity
  have h0 : 0 < 1 + w ^ 2 := by positivity
  have rt0 := mul_pos r0 t0
  have W1 : 1 + e ^ 2 = 1 + M / z := by rw [← eM]; field_simp
  have i0 : t + 1 / t ≤ (1 + t ^ 2) / z := by
    have e1 : t + 1 / t = (1 + t ^ 2) / t := by field_simp; ring
    rw [e1]; exact div_le_div_of_nonneg_left n0.le z0 zt
  have it : 0 < 1 / t := by positivity
  have X1 : (t - w) * (-r * w - 1) = (w - t) * (1 + r * w) := by ring
  rw [X1] at X0 hM
  by_cases two : r * ((1 + c * e) * (1 + r * t)) < (1 + e ^ 2) * ((1 + t ^ 2) / z + r - t)
  · rcases hs with q | ⟨h, rfl, h0', rh, th⟩
    · have w0 := t0.trans q
      have D : 0 < 1 + r * w := by positivity
      refine k.ce t0 r0 (by linarith) ?_ ?_ ?_ two
      · rw [le_div_iff₀ D]; have : 0 < r * (r * w) := by positivity
        linarith
      · have : r * ((w - r) / (1 + r * w)) < 1 := by rw [mul_div_assoc', div_lt_one D]; have := mul_pos r0 r0; linarith
        have := pow_pos e0 2; linarith
      · have i1 : -((w - r) / (1 + r * w)) * t < 1 := by rw [← neg_div, div_mul_eq_mul_div, div_lt_one D]; have := mul_lt_mul_of_pos_left q r0; have := mul_pos t0 w0; linarith
        have i2 := mul_lt_mul_of_pos_left i1 r0
        have i3 : -((w - r) / (1 + r * w)) < 1 / t := by rw [lt_div_iff₀ t0]; exact i1
        linarith
    · have D : 0 < r * h - 1 := by linarith
      have eX : (-h - r) / (1 + r * -h) = (h + r) / (r * h - 1) := by rw [← neg_div_neg_eq]; congr 1 <;> ring
      have Xp : 0 < (h + r) / (r * h - 1) := by positivity
      refine k.ce t0 r0 (by linarith) (by rw [eX]; linarith) ?_ ?_ two
      · rw [eX, W1]
        have e1 : r * ((h + r) / (r * h - 1)) = 1 + (1 + r ^ 2) / (r * h - 1) := by field_simp; ring
        have i1 : (1 + r ^ 2) / (r * h - 1) < M / z := by
          rw [div_lt_div_iff₀ D z0]
          refine lt_of_mul_lt_mul_right (?_ : _ * (t + h) < _ * (t + h)) (by positivity)
          have i2 := mul_le_mul_of_nonneg_left zt (by positivity : 0 ≤ (1 + r ^ 2) * (t + h))
          have i3 : t * (t + h) < (1 + h ^ 2) * (1 + t ^ 2) := by have := sq_nonneg (t * h - 1); have := mul_pos t0 h0'; have := pow_pos h0' 2; linarith
          have i4 := mul_lt_mul_of_pos_left i3 m0
          linarith
        rw [e1]; linarith
      · rw [eX]; have := mul_pos Xp (by linarith : 0 < 1 + r * t); linarith
  have two := not_lt.1 two
  -- (3)
  have P3 : (1 + t ^ 2) / z + r - t < r * (1 + r * t) := by
    refine lt_of_mul_lt_mul_left (?_ : (1 + e ^ 2) * _ < (1 + e ^ 2) * _) W0.le
    have := mul_lt_mul_of_pos_right GW (by positivity : 0 < r * (1 + r * t)); linarith
  have rt : 1 < r * t := by
    have i1 : 1 / t < r * (r * t) := by linarith
    rw [div_lt_iff₀ t0] at i1
    by_contra con; have := mul_le_mul (not_lt.1 con) (not_lt.1 con) rt0.le zero_le_one; linarith
  have zn : (1 + t ^ 2) < z * (t * (1 + r ^ 2)) := by
    have : (1 + t ^ 2) / z < t * (1 + r ^ 2) := by linarith
    rw [div_lt_iff₀ z0] at this; linarith
  by_cases tr : r < t
  · -- B, D
    have t1 : 1 < t := by by_contra con; have := mul_le_mul (not_lt.1 con) (not_lt.1 con) t0.le zero_le_one; have := mul_lt_mul_of_pos_right tr t0; linarith
    have key : (1 + r ^ 2) < t * M := by
      refine lt_of_mul_lt_mul_right (?_ : _ * ((w - t) * (1 + r * w)) < _ * ((w - t) * (1 + r * w))) X0.le
      have e1 : t * M * ((w - t) * (1 + r * w)) = (1 + r ^ 2) * (t * ((1 + w ^ 2) * (1 + t ^ 2))) := by linear_combination t * hM
      rw [e1]; refine mul_lt_mul_of_pos_left ?_ m0
      rcases hs with q | ⟨h, rfl, h0', rh, th⟩
      · have w0 := t0.trans q
        have i1 := mul_lt_mul_of_pos_right tr (pow_pos w0 2)
        have i2 := mul_lt_mul_of_pos_right t1 h0
        have i3 := sq_nonneg (w - 1)
        have : 0 < t * (r * w) := by positivity
        have i4 := mul_lt_mul_of_pos_right t1 t0
        have i5 := mul_lt_mul_of_pos_left i4 (by positivity : 0 < t * (1 + w ^ 2))
        have i6 := mul_lt_mul_of_pos_right t1 (by positivity : 0 < t * (1 + w ^ 2))
        have i7 := mul_lt_mul_of_pos_right (one_lt_pow₀ t1 three_ne_zero) h0
        have : 0 < t * (1 + w ^ 2) := by positivity
        linarith
      · have i1 := mul_lt_mul_of_pos_right tr (by positivity : 0 < h ^ 2 + t * h)
        have i2 : 0 ≤ t * (t * h - 1) ^ 2 := by positivity
        have : 0 < t ^ 3 + t + t * (t * h) := by positivity
        linarith
    have fw : -r ≤ 1 / w ∧ 1 / w ≤ 1 / t := by
      rcases hs with q | ⟨h, rfl, h0', rh, th⟩
      · have w0 := t0.trans q
        have : 0 < 1 / w := by positivity
        exact ⟨by linarith, one_div_le_one_div_of_le t0 q.le⟩
      · have e1 : 1 / -h = -(1 / h) := by rw [div_neg]
        have : 0 < 1 / h := by positivity
        have i1 : 1 / h ≤ r := by rw [div_le_iff₀ h0']; exact rh.le
        rw [e1]; exact ⟨by linarith, by linarith⟩
    obtain ⟨N, hN⟩ : ∃ N, N = max t (r + z * (1 + r ^ 2)) := ⟨_, rfl⟩
    have N1 : t ≤ N := by rw [hN]; exact le_max_left _ _
    have N2 : r + z * (1 + r ^ 2) ≤ N := by rw [hN]; exact le_max_right _ _
    have V1 : 1 + d ^ 2 = 1 + M * z := by rw [dM]
    have Mz := mul_pos M0 z0
    have zr : 0 < z * r ^ 2 := by positivity
    have p1 : N * (1 / t) < 1 + d ^ 2 := by
      rw [V1, mul_one_div, div_lt_iff₀ t0, hN]; refine max_lt ?_ ?_
      · have := mul_pos Mz t0; linarith
      · have := mul_lt_mul_of_pos_left key z0; linarith
    have p2 : r * (1 / t) < 1 := by rw [mul_one_div, div_lt_one t0]; exact tr
    have p3 : r * (1 / t) < 1 + d ^ 2 := by rw [V1]; linarith
    have e3 : -r - z * (1 + (-r) ^ 2) = -(r + z * (1 + r ^ 2)) := by ring
    refine k.bd (1 / t) r (1 / t) N it.le it.le r0.le ?_ le_rfl ?_ ?_ le_rfl ?_ ?_ ?_ ?_ ?_ fw.1 fw.2 ?_ fw.2 p2 p1 p3 p1 <;> (try rw [e3]) <;> linarith [fw.1]
  · have tr := not_lt.1 tr
    have r1 : 1 < r := by by_contra con; have := mul_le_mul (not_lt.1 con) (not_lt.1 con) r0.le zero_le_one; have := mul_le_mul_of_nonneg_left tr r0.le; linarith
    have rM : (1 + r ^ 2) < r * M := by
      refine lt_of_mul_lt_mul_right (?_ : _ * ((w - t) * (1 + r * w)) < _ * ((w - t) * (1 + r * w))) X0.le
      have e1 : r * M * ((w - t) * (1 + r * w)) = (1 + r ^ 2) * (r * ((1 + w ^ 2) * (1 + t ^ 2))) := by linear_combination r * hM
      rw [e1]; refine mul_lt_mul_of_pos_left ?_ m0
      rcases hs with q | ⟨h, rfl, h0', rh, th⟩
      · have w0 := t0.trans q
        have i1 := mul_lt_mul_of_pos_right rt w0
        have : 0 < r * (1 + t ^ 2 + w ^ 2 * t ^ 2) + t := by positivity
        linarith
      · have i2 : 0 ≤ r * (t * h - 1) ^ 2 := by positivity
        have : 0 < r * (t ^ 2 + t * h) + h + t := by positivity
        linarith
    have iP : r + 1 / t < z * (1 + r ^ 2) + r - t := by
      have : t + 1 / t < z * (1 + r ^ 2) := by
        have e1 : t + 1 / t = (1 + t ^ 2) / t := by field_simp; ring
        rw [e1, div_lt_iff₀ t0]; linarith
      linarith
    have P0 : 0 < z * (1 + r ^ 2) + r - t := by linarith
    refine k.dae t0 r0 zt ?_ ?_ ?_ ?_ ?_
    · rcases hs with q | ⟨h, rfl, h0', rh, th⟩
      · intro e; linarith
      · intro e; linarith
    · rcases hs with q | ⟨h, rfl, h0', rh, th⟩
      · have := mul_pos t0 (t0.trans q); exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · rw [← hMM]
      rcases hs with q | ⟨h, rfl, h0', rh, th⟩
      · have q' : 0 < w - t := by linarith
        have w0 := t0.trans q
        rw [div_lt_iff₀ q']
        have : (1 + t ^ 2) < M * (w - t) := by
          refine lt_of_mul_lt_mul_right (?_ : _ * (1 + r * w) < _ * (1 + r * w)) (by positivity)
          have e1 : M * (w - t) * (1 + r * w) = (1 + t ^ 2) * ((1 + w ^ 2) * (1 + r ^ 2)) := by linear_combination hM
          rw [e1]; refine mul_lt_mul_of_pos_left ?_ n0
          have := sq_nonneg (w * r - 1); have := mul_pos w0 r0; have := mul_lt_mul_of_pos_left r1 r0; have := pow_pos w0 2; linarith
        linarith
      · have e1 : (1 + t * -h) / (-h - t) = (t * h - 1) / (h + t) := by rw [← neg_div_neg_eq]; congr 1 <;> ring
        have : (t * h - 1) / (h + t) < t := by rw [div_lt_iff₀ (by positivity)]; have := mul_pos t0 t0; linarith
        rw [e1]; linarith
    · have := mul_lt_mul_of_pos_left iP t0
      have e1 : t * (r + 1 / t) = r * t + 1 := by field_simp
      linarith
    · rw [← hMM, div_lt_iff₀ P0, dM]
      -- `n < t z m`, `r < M r²/m`
      have i1 : t * (1 + r ^ 2) ≤ M * r ^ 2 := by
        have := mul_lt_mul_of_pos_right rM r0; have := mul_le_mul_of_nonneg_right tr m0.le; linarith
      have i2 := mul_le_mul_of_nonneg_left i1 z0.le
      have i3 := mul_nonneg M0.le (by linarith : 0 ≤ r - t)
      linarith

/-- All signs. -/
theorem Sb.false (k : Sb t v w z d e a c) : False := by
  obtain ⟨t0, v0, w0⟩ := k.2.2.2.2.2.2.1
  have opp : ∀ {t v w z d e a c : ℝ}, Sb t v w z d e a c → 0 < t → v < 0 → False := fun {t v w z d e a c} k t0 v0 => by
    obtain ⟨r, rfl⟩ : ∃ r, v = -r := ⟨-v, by ring⟩
    have r0 : 0 < r := by linarith
    have X0 := k.basic.2.2.2.1
    have z0 := k.basic.2.2.1
    have w0 := k.2.2.2.2.2.2.1.2.2
    have cases : t < w ∨ ∃ h, w = -h ∧ 0 < h ∧ 1 < r * h := by
      rcases lt_or_gt_of_ne w0 with q | q
      · refine Or.inr ⟨-w, by ring, by linarith, ?_⟩
        rcases mul_pos_iff.1 X0 with ⟨i, j⟩ | ⟨i, j⟩ <;> linarith
      · left; have := mul_pos r0 q
        rcases mul_pos_iff.1 X0 with ⟨i, j⟩ | ⟨i, j⟩ <;> linarith
    have step : 0 ≤ (1 + t * w) / (w - t) → z ≤ t := fun f => by
      by_contra con
      have Q0 : 0 < z - t := by linarith [not_le.1 con]
      refine k.ad_nonneg t0 ?_ Q0 (by have := mul_pos t0 r0; linarith) f
      have : 0 < z * r ^ 2 := by positivity
      linarith
    rcases cases with q | ⟨h, rfl, h0, rh⟩
    · exact k.opposite_low t0 r0 (step (div_nonneg (by have := mul_pos t0 (t0.trans q); linarith) (by linarith))) (Or.inl q)
    · by_cases th : t * h < 1
      · exact k.opposite_mid t0 r0 h0 rh th
      · have th := not_lt.1 th
        exact k.opposite_low t0 r0 (step (div_nonneg_of_nonpos (by linarith) (by linarith))) (Or.inr ⟨h, rfl, h0, rh, th⟩)
  have pos : ∀ {t v w z d e a c : ℝ}, Sb t v w z d e a c → 0 < v → 0 < w → w < t → 1 < v * w → 1 ≤ z → False := fun {t v w z d e a c} k v0 w0 wt vw z1 => by
    by_cases Mv : d * e < (1 + v ^ 2) * v
    · exact k.bcd w0 wt v0 vw z1 Mv
    have Mv := not_lt.1 Mv
    obtain ⟨a0, c0, z0, X0, hM, dM, -⟩ := k.basic
    have t0 := w0.trans wt
    have tv := mul_pos t0 v0
    have M0 : 0 < d * e := mul_pos k.1 k.2.1
    have Mt : t * v < d * e := by
      refine lt_of_mul_lt_mul_right (?_ : _ * ((t - w) * (v * w - 1)) < _ * ((t - w) * (v * w - 1))) X0.le
      have : 0 < (1 - w) ^ 2 * (t ^ 2 * v ^ 2) + (1 + w ^ 2) * (1 + t ^ 2 + v ^ 2) + t * v * (w * (v * w)) + t * v * (t - w) + t ^ 2 * v ^ 2 * w := by
        have := mul_pos tv (by linarith : 0 < t - w); positivity
      rw [hM]; linarith
    have V1 : 1 + d ^ 2 = 1 + d * e * z := by rw [dM]
    have Mz := mul_le_mul_of_nonneg_left z1 M0.le
    have it : 1 / t < 1 / w := one_div_lt_one_div_of_lt w0 wt
    have iw : 1 / w < v := by rw [div_lt_iff₀ w0]; exact vw
    have it0 : 0 < 1 / t := by positivity
    have zm : 0 < z * (1 + v ^ 2) := by positivity
    have n1 := le_max_left t (z * (1 + v ^ 2) - v)
    have n2 := le_max_right t (z * (1 + v ^ 2) - v)
    have n3 := le_max_left z (max t (z * (1 + v ^ 2) - v))
    have n4 := le_max_right z (max t (z * (1 + v ^ 2) - v))
    have p : max z (max t (z * (1 + v ^ 2) - v)) * v < 1 + d ^ 2 := by
      have i1 := mul_le_mul_of_nonneg_left Mv z0.le
      have i2 : 0 < z * v ^ 3 := by positivity
      rw [V1]; refine max_lt' ?_ (max_lt' (by linarith) ?_)
      · linarith
      · have := mul_pos v0 v0; linarith
    have V0 : 0 < 1 + d ^ 2 := by positivity
    refine k.bd v 0 v (max z (max t (z * (1 + v ^ 2) - v))) v0.le v0.le le_rfl ?_ ?_ ?_ ?_ ?_ le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [zero_mul]; exact one_pos) p (by rw [zero_mul]; exact V0) p <;> linarith
  rcases lt_or_gt_of_ne t0 with q | q <;> rcases lt_or_gt_of_ne v0 with q' | q'
  · exact k.minus q q'
  · exact opp k.swap q' q
  · exact opp k q q'
  · have X0 := k.basic.2.2.2.1
    have z0 := k.basic.2.2.1
    rcases lt_trichotomy t w with i | i | i
    · exact k.plus_low q q' i
    · rw [i, sub_self, zero_mul] at X0; exact lt_irrefl _ X0
    · have vw : 1 < v * w := by rcases mul_pos_iff.1 X0 with ⟨i', j⟩ | ⟨i', j⟩ <;> linarith
      have w0' : 0 < w := by
        by_contra con; have := mul_nonneg q'.le (by linarith : 0 ≤ -w); linarith
      rcases le_total 1 z with j | j
      · exact pos k q' w0' i vw j
      · refine pos k.swap q (by positivity) (by rw [div_lt_iff₀ w0']; exact vw) (by rw [mul_one_div, lt_div_iff₀ w0']; linarith) (by rw [le_div_iff₀ z0]; linarith)

/-- **Type 16 of 064q does not occur** (064zw): `R(A;B,D)`, `R(B;D,E)`, `R(C;B,E)`. -/
theorem type_sixteen {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 3)) (rB : R x (z 1) (z 3) (z 4)) (rC : R x (z 2) (z 1) (z 4)) : False := by
  obtain ⟨y, l, d, e, s, hd, he, y1, y3, y4, one, -⟩ := normal k.sys.rays (k.non 1 3 (by decide)) (k.non 1 4 (by decide)) (k.inj 1 3 (by decide)) (k.inj 1 4 (by decide)) rB
  have a1 := one _ (k.non 1 0 (by decide))
  have c1 := one _ (k.non 1 2 (by decide))
  have k' := k.same s
  have rA' := s.R.2 rA
  have rC' := s.R.2 rC
  have y0 : y (z 0) = !₂[1, y (z 0) 1, y (z 0) 2] := by conv_lhs => rw [StarFilling.eta (y (z 0)), a1]
  have y2 : y (z 2) = !₂[1, y (z 2) 1, y (z 2) 2] := by conv_lhs => rw [StarFilling.eta (y (z 2)), c1]
  generalize y (z 0) 1 = a at y0; generalize y (z 0) 2 = a' at y0; generalize y (z 2) 1 = c' at y2; generalize y (z 2) 2 = c at y2
  have hx := k'.sys.rays
  have par : ∀ n m : Fin 5, n ≠ m → y (z n) ≠ y (z m) := fun n m nm e => hx.not_parallel (z m) (z n) (k'.inj _ _ nm.symm) 1 (by rw [e, one_smul])
  obtain ⟨t, t0, rfl, ha⟩ : ∃ t, t ≠ 0 ∧ a' = a * t ∧ a * (1 + t ^ 2) = d := by
    unfold R at rA'; rw [y0, y1, y3, ip3, ip3, ip3, ip3] at rA'
    have r' : a ^ 2 + a' ^ 2 = d * a := by linarith
    have p0 : a ≠ 0 := by
      rintro rfl
      have q0 : a' = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith : a' ^ 2 = 0)
      exact par 0 1 (by decide) (by rw [y0, y1, q0])
    refine ⟨a' / a, div_ne_zero ?_ p0, by field_simp, by field_simp; linarith⟩
    rintro rfl
    have : a = d := mul_left_cancel₀ p0 (by linarith)
    exact par 0 3 (by decide) (by rw [y0, y3, this])
  obtain ⟨v, v0, rfl, hc⟩ : ∃ v, v ≠ 0 ∧ c' = c * v ∧ c * (1 + v ^ 2) = e := by
    unfold R at rC'; rw [y2, y1, y4, ip3, ip3, ip3, ip3] at rC'
    have r' : c' ^ 2 + c ^ 2 = e * c := by linarith
    have p0 : c ≠ 0 := by
      rintro rfl
      have q0 : c' = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith : c' ^ 2 = 0)
      exact par 2 1 (by decide) (by rw [y2, y1, q0])
    refine ⟨c' / c, div_ne_zero ?_ p0, by field_simp, by field_simp; linarith⟩
    rintro rfl
    have : c = e := mul_left_cancel₀ p0 (by linarith)
    exact par 2 4 (by decide) (by rw [y2, y4, this])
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
  have h0w : h0 = -(c * (1 - v * w) * h2) := by rw [h1w] at C2; linarith
  have f2n : f2 ≠ 0 := fun h => n0 (by rw [f0w, f1w, h]; ext i; fin_cases i <;> simp)
  have h2n : h2 ≠ 0 := fun h => n2 (by rw [h0w, h1w, h]; ext i; fin_cases i <;> simp)
  have hX : a * c * ((t - w) * (v * w - 1)) = 1 + w ^ 2 := by
    refine mul_left_cancel₀ (mul_ne_zero f2n h2n) ?_; rw [f0w, f1w, h0w, h1w] at p02; linarith
  refine Sb.false (t := t) (v := v) (w := w) (z := d / e) (d := d) (e := e) (a := a) (c := c) ⟨hd, he, ha, hc, by field_simp, hX, ⟨t0, v0, w0⟩, V, y, F, t₀, z, ax, k', y0, y1, y2, y3, y4, ⟨-f2, neg_ne_zero.2 f2n, ?_⟩, ⟨g1, g1n, ?_⟩, ⟨-h2, neg_ne_zero.2 h2n, ?_⟩⟩
  · rw [F0, f0w, f1w, smv]; exact v3 (by ring) (by ring) (by ring)
  · rw [F1, gw, smv]; exact v3 (by ring) (by ring) (by ring)
  · rw [F2, h0w, h1w, smv]; exact v3 (by ring) (by ring) (by ring)

end SameBlocker
