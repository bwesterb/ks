import SamePairTwice.Opposite

/-! # Type 15 (064zs): opposite signs, `C·E < 0` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SamePairTwice

variable {t w d e a c r : ℝ}

/-- Negating the second vector of the frame exchanges the bounds. -/
theorem flip {e₁ e₂ e₃ v : E} {σ A B C D : ℝ} (h : UnequalIntervals.InF e₁ e₂ e₃ σ A B C D v) : UnequalIntervals.InF e₁ (-e₂) e₃ σ C D A B v := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  unfold UnequalIntervals.InF
  rw [inner_neg_right, neg_sq]
  exact ⟨neg_ne_zero.2 h0, by linarith, by linarith, by linarith, by linarith⟩

theorem mono {e₁ e₂ e₃ v : E} {σ A B C D B' : ℝ} (h : UnequalIntervals.InF e₁ e₂ e₃ σ A B C D v) (q : B ≤ B') : UnequalIntervals.InF e₁ e₂ e₃ σ A B' C D v := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨h0, h1, h2, by have := mul_le_mul_of_nonneg_right q (sq_nonneg ⟪v, e₂⟫_ℝ); linarith, h4⟩

theorem mono' {e₁ e₂ e₃ v : E} {σ A B C D D' : ℝ} (h : UnequalIntervals.InF e₁ e₂ e₃ σ A B C D v) (q : D ≤ D') : UnequalIntervals.InF e₁ e₂ e₃ σ A B C D' v := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨h0, h1, h2, h3, by have := mul_le_mul_of_nonneg_right q (sq_nonneg ⟪v, e₂⟫_ℝ); linarith⟩

/-- The bounds of the test D, A, E: `α` in the plane of D and `Vβ` in that of A. -/
theorem Op.bounds (o : Op t r w d e a c) (ce : 1 < c * r * e) : ∃ α β, 0 ≤ α ∧ 0 ≤ β ∧ α * t < 1 + d ^ 2 ∧ β * t * (1 + a * d) < 1 + d ^ 2 ∧ β * t ≤ 1 ∧ (1 + d ^ 2 - r * t) / (r + t) ≤ α ∧ (1 + d ^ 2 - d * e * t) / (d * e + t) ≤ α ∧
    0 < (d * e + t) * (e + c * r) - c * (1 + e ^ 2) ∧ ((1 + d ^ 2 - d * e * t) * (e + c * r) + t * c * (1 + e ^ 2)) / ((d * e + t) * (e + c * r) - c * (1 + e ^ 2)) ≤ α ∧
    1 / r ≤ β ∧ (1 + t * w) / ((1 + a * d) * (t - w)) ≤ β ∧ 1 / (d * e + t) ≤ β ∧ (e + c * r + t * c * (1 + e ^ 2)) / ((d * e + t) * (e + c * r) - c * (1 + e ^ 2)) ≤ β := by
  obtain ⟨t0, r0, d0, e0, a0, c0, X1, X2, ha, hc, hw, hG, key, rt, tr, ca, ad, P1, P2, pq, pq'⟩ := o
  have m0 : 0 < 1 + t ^ 2 := by positivity
  have n0 : 0 < 1 + r ^ 2 := by positivity
  have V0 : 0 < 1 + d ^ 2 := by positivity
  have U0 : 0 < 1 + a * d := by positivity
  have UV : 1 + a * d < 1 + d ^ 2 := by have := mul_lt_mul_of_pos_right ad d0; linarith
  have de := mul_pos d0 e0
  have q0 : 0 < e + c * r := by positivity
  have t2 : 0 < t ^ 2 := by positivity
  have t2r : t ^ 2 < r ^ 2 := by have := mul_lt_mul_of_pos_left tr t0; have := mul_lt_mul_of_pos_right tr r0; linarith
  have cd : c < d := ca.trans ad
  have tUV : t * (1 + a * d) < r * (1 + d ^ 2) := by have := mul_lt_mul_of_pos_left UV t0; have := mul_lt_mul_of_pos_right tr V0; linarith
  have We : 1 + e ^ 2 < e * (e + c * r) := by linarith
  have W0 : 0 < 1 + e ^ 2 := by positivity
  have cW : c * (1 + e ^ 2) < d * (e * (e + c * r)) := mul_lt_mul cd We.le W0 d0.le
  have P0 : 0 < (d * e + t) * (e + c * r) - c * (1 + e ^ 2) := by have := mul_pos t0 q0; linarith
  have D0 : 0 < d * e + t := by positivity
  have cm : c * (1 + t ^ 2) < d := by rw [← ha]; exact mul_lt_mul_of_pos_right ca m0
  have S1 : (1 + t * w) * r < (1 + a * d) * (t - w) := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (w + r) < _ * (w + r)) X2.le
    have adX : a * d * ((t - w) * (w + r)) = (1 + w ^ 2) * (1 + r ^ 2) := by
      refine mul_right_cancel₀ m0.ne' ?_; linear_combination d * ((t - w) * (w + r)) * ha + key
    have : 0 < (1 - r * w) * (1 + t * w + r * (t - w)) := mul_pos P2 (by have := mul_pos r0 X1; linarith)
    linarith
  have F0 : 0 < (1 + a * d) * (t - w) := mul_pos U0 X1
  refine ⟨max ((1 + d ^ 2 - r * t) / (r + t)) (max ((1 + d ^ 2 - d * e * t) / (d * e + t)) (((1 + d ^ 2 - d * e * t) * (e + c * r) + t * c * (1 + e ^ 2)) / ((d * e + t) * (e + c * r) - c * (1 + e ^ 2)))),
    max (max (1 / r) ((1 + t * w) / ((1 + a * d) * (t - w)))) (max (1 / (d * e + t)) ((e + c * r + t * c * (1 + e ^ 2)) / ((d * e + t) * (e + c * r) - c * (1 + e ^ 2)))),
    (div_pos (by linarith) (by positivity)).le.trans (le_max_left _ _), (by positivity : 0 ≤ 1 / r).trans ((le_max_left _ _).trans (le_max_left _ _)), ?_, ?_, ?_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), P0, (le_max_right _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  · refine max_lt' ?_ (max_lt' ?_ ?_)
    · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; have := mul_pos r0 t2; have := mul_pos V0 r0; linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ D0]; have := mul_pos de t2; have := mul_pos V0 de; linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ P0]; have := mul_lt_mul_of_pos_right cW (by positivity : 0 < t ^ 2 + (1 + d ^ 2)); linarith
  · rw [mul_assoc]
    refine max_lt' (max_lt' ?_ ?_) (max_lt' ?_ ?_)
    · rw [div_mul_eq_mul_div, div_lt_iff₀ r0]; linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ F0]
      refine lt_of_mul_lt_mul_right (?_ : _ * r < _ * r) r0.le
      have := mul_lt_mul_of_pos_right S1 (mul_pos t0 U0); have := mul_lt_mul_of_pos_right tUV F0; linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ D0]; have := mul_lt_mul_of_pos_left UV t0; have := mul_pos V0 de; linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ P0]
      have i1 := mul_lt_mul_of_pos_right UV (mul_pos t0 q0)
      have i2 := mul_lt_mul UV t2r.le t2 V0.le
      have i3 : c * ((1 + a * d) * t ^ 2 + (1 + d ^ 2)) < (1 + d ^ 2) * d := by
        have := mul_lt_mul_of_pos_left i2 c0
        have e1 : (1 + d ^ 2) * d = c * ((1 + d ^ 2) * r ^ 2 + (1 + d ^ 2)) := by linear_combination (-(1 + d ^ 2)) * hc
        rw [e1]; linarith
      have i4 := mul_lt_mul i3 We.le W0 (by positivity)
      linarith
  · refine le_of_lt (lt_of_le_of_lt (le_refl _) ?_ |>.trans_le le_rfl) |>.trans le_rfl
    refine max_lt' (max_lt' ?_ ?_) (max_lt' ?_ ?_)
    · rw [div_mul_eq_mul_div, div_lt_iff₀ r0]; linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ F0]; have := mul_lt_mul_of_pos_left tr P1; linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ D0]; linarith
    · rw [div_mul_eq_mul_div, div_lt_iff₀ P0]
      have := mul_lt_mul cm We.le W0 d0.le
      linarith

set_option maxHeartbeats 1000000 in
/-- **Drop D, A, E** with unequal intervals (064zs, section 5). -/
theorem Pa.dae (h : Pa t (-r) w d e a c) (o : Op t r w d e a c) (ce : 1 < c * r * e) : False := by
  obtain ⟨α, β, α0, β0, αt, βU, βt, α1, α2, P0, α3, β1, β2, β3, β4⟩ := o.bounds ce
  obtain ⟨t0, r0, d0, e0, a0, c0, X1, X2, ha, hc, hw, hG, key, rt, tr, ca, ad, P1, P2, pq, pq'⟩ := o
  obtain ⟨-, -, -, -, -, -, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, fA, -, -⟩ := h
  have m0 : 0 < 1 + t ^ 2 := by positivity
  have U0 : 0 < 1 + a * d := by positivity
  have cr := mul_pos c0 r0
  have q0 : 0 < e + c * r := by positivity
  have D0 : 0 < d * e + t := by positivity
  have at0 := mul_pos a0 t0
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + d ^ 2 := ⟨_, rfl⟩
  have V0 : 0 < V := by rw [hV]; positivity
  rw [← hV] at αt βU α1 α2 α3
  have hM : V + t ^ 2 = (1 + a * d) * (1 + t ^ 2) := by rw [hV]; linear_combination (-d) * ha
  obtain ⟨T, hT⟩ : ∃ T, T = d * t + V * e := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  obtain ⟨κ₀, hκ⟩ : ∃ κ₀, κ₀ = V * (V + t ^ 2) / T := ⟨_, rfl⟩
  have κ00 : 0 < κ₀ := by rw [hκ]; positivity
  have gE : (!₂[κ₀, 0, κ₀ * e] : E) = κ₀ • !₂[1, 0, e] := by rw [smv]; exact v3 (by ring) (by ring) (by ring)
  have pB : pj (!₂[κ₀, 0, κ₀ * e] : E) (y (q 1)) = (κ₀ ^ 2 * e) • !₂[e, 0, -1] := by
    rw [gE, UnequalIntervals.pjs, y1, pj3, smv, smv]; exact v3 (by ring) (by ring) (by ring)
  have pC : pj (!₂[κ₀, 0, κ₀ * e] : E) (y (q 2)) = (κ₀ ^ 2) • !₂[e * (e + c * r), c * (1 + e ^ 2), -(e + c * r)] := by
    rw [gE, UnequalIntervals.pjs, y2, pj3, smv, smv]; exact v3 (by ring) (by ring) (by ring)
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : E, e₂ = !₂[d, -1, -t] := ⟨_, rfl⟩
  have two : ∀ p : Fin 5, p ≠ 3 → p ≠ 0 → p ≠ 4 → p = 1 ∨ p = 2 := by decide
  have Vβ : ∀ s, s ≤ β → -(V * β) ≤ -(V * s) := fun s hs => neg_le_neg (mul_le_mul_of_nonneg_left hs V0.le)
  have Vβ0 : 0 ≤ V * β := by positivity
  have inn : ∀ p, p ≠ 3 → p ≠ 0 → p ≠ 4 → UnequalIntervals.InF !₂[1, d, 0] e₂ !₂[d * t, -t, V] (d * t) α (V * β) t 0 (y (q p)) ∧ UnequalIntervals.InF !₂[1, d, 0] e₂ !₂[d * t, -t, V] (d * t) α (V * β) t 0 (pj !₂[κ₀, 0, κ₀ * e] (y (q p))) := fun p h1 h2 h3 => by
    rw [he₂]
    rcases two p h1 h2 h3 with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y1]
        exact inF' 1 d (d * t) 1 t 0 one_ne_zero d0.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by ring) (by ring) (by linarith) le_rfl (by linarith) le_rfl
      · rw [pB]
        refine inF' (κ₀ ^ 2 * e) (d * e + t) (d * e * t - V) e (-((V - d * e * t) / (d * e + t))) (-(V * (1 / (d * e + t)))) (by positivity) D0.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp; ring) (by field_simp; ring)
          (neg_le_neg α2) ?_ (Vβ _ β3) (neg_nonpos.2 (by positivity))
        rw [← neg_div, div_le_iff₀ D0]; have := mul_pos t0 t0; linarith
    · refine ⟨?_, ?_⟩
      · rw [y2]
        have rt' : 0 < r + t := by linarith
        refine inF' 1 (c * r * (r + t)) (-(c * r * (V - r * t))) (1 + c * d) (-((V - r * t) / (r + t))) (-(V * (1 / r))) one_ne_zero (by positivity) (by rw [ip3]; linear_combination (-1 : ℝ) * hc) (by rw [ip3]; linear_combination (-t) * hc) (by rw [ip3]; ring) (by field_simp) ?_
          (neg_le_neg α1) ?_ (Vβ _ β1) (neg_nonpos.2 (by positivity))
        · rw [hV]; field_simp; linear_combination t * hc + 0 * hV
        · have : 0 < (V - r * t) / (r + t) := div_pos (by rw [hV]; linarith) rt'
          linarith
      · rw [pC]
        refine inF' (κ₀ ^ 2) ((d * e + t) * (e + c * r) - c * (1 + e ^ 2)) (-((V - d * e * t) * (e + c * r) + t * c * (1 + e ^ 2))) (e * (e + c * r) + d * c * (1 + e ^ 2)) (-(((V - d * e * t) * (e + c * r) + t * c * (1 + e ^ 2)) / ((d * e + t) * (e + c * r) - c * (1 + e ^ 2)))) (-(V * ((e + c * r + t * c * (1 + e ^ 2)) / ((d * e + t) * (e + c * r) - c * (1 + e ^ 2))))) (by positivity) P0.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [neg_mul, div_mul_cancel₀ _ P0.ne']) ?_
          (neg_le_neg α3) ?_ (Vβ _ β4) (neg_nonpos.2 (mul_nonneg V0.le (div_nonneg (by positivity) P0.le)))
        · rw [neg_mul, mul_assoc V, div_mul_cancel₀ _ P0.ne', hV]; ring
        · rw [← neg_div, div_le_iff₀ P0]; have := mul_pos (mul_pos t0 t0) q0; have := mul_pos V0 q0; linarith
  have sgn : ∀ p s, p ≠ 3 → p ≠ 0 → p ≠ 4 → s ≠ 3 → s ≠ 0 → s ≠ 4 → p < s → 0 < ⟪pj !₂[κ₀, 0, κ₀ * e] (y (q p)), e₂⟫_ℝ * ⟪pj !₂[κ₀, 0, κ₀ * e] (y (q s)), e₂⟫_ℝ * ⟪pj !₂[κ₀, 0, κ₀ * e] (y (q p)), y (q s)⟫_ℝ := fun p s h1 h2 h3 r1 r2 r3 pr => by
    rcases two p h1 h2 h3 with rfl | rfl <;> rcases two s r1 r2 r3 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [he₂, pB, pC, y2]; simp only [smv, ip3]
      have i3 : 0 < (κ₀ ^ 2 * e) ^ 2 * κ₀ ^ 2 * ((d * e + t) * ((d * e + t) * (e + c * r) - c * (1 + e ^ 2)) * (e + c * r)) := mul_pos (by positivity) (mul_pos (mul_pos D0 P0) q0)
      refine lt_of_lt_of_eq i3 (by ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim
  have E2 : ⟪e₂, e₂⟫_ℝ = V + t ^ 2 := by rw [he₂, ip3, hV]; ring
  have E3 : ⟪(!₂[d * t, -t, V] : E), !₂[d * t, -t, V]⟫_ℝ = V * (V + t ^ 2) := by rw [ip3, hV]; ring
  have M0 : 0 < V + t ^ 2 := by positivity
  have s1 : 1 + a * t / (1 + a * d) * (d * t) = V / (1 + a * d) := by rw [hV]; field_simp; linear_combination d * ha
  have e20 : e₂ ≠ 0 := by rw [he₂]; exact nz (Or.inl d0.ne')
  have o12 : ⟪(!₂[1, d, 0] : E), e₂⟫_ℝ = 0 := by rw [he₂, ip3]; ring
  have o23 : ⟪e₂, (!₂[d * t, -t, V] : E)⟫_ℝ = 0 := by rw [he₂, ip3, hV]; ring
  have hsT : a * t / (1 + a * d) * ((V + t ^ 2) / T) = d * t / T := by rw [hM]; field_simp; linear_combination ha
  have h1T : 1 - a * t / (1 + a * d) * ((V + t ^ 2) / T) = V * e / T := by rw [hsT, hT]; field_simp; ring
  have gg : ∀ h' : ℝ, h' = V * (d - t * e) / T → (!₂[κ₀, 0, κ₀ * e] : E) = ((V + t ^ 2) / T) • !₂[1, d, 0] + h' • e₂ + !₂[d * t, -t, V] := fun h' hh => by
    rw [he₂, hh, smv, smv, ad3, ad3, hκ]
    refine v3 ?_ ?_ ?_
    · field_simp; rw [hT, hV]; ring
    · field_simp; rw [hT, hV]; ring
    · field_simp; rw [hT, hV]; ring
  have fe : ⟪(!₂[a * (t - w), w, -1] : E), e₂⟫_ℝ = (t - w) * (1 + a * d) := by rw [he₂, ip3]; ring
  have fe' : ⟪(!₂[a * (t - w), w, -1] : E), !₂[1, d, 0]⟫_ℝ + a * t / (1 + a * d) * ⟪(!₂[a * (t - w), w, -1] : E), !₂[d * t, -t, V]⟫_ℝ = 0 := by
    rw [ip3, ip3, hV]; field_simp; linear_combination (-w + a * d * t - a * d * w) * ha
  have fe2 : ⟪(!₂[a * (t - w), w, -1] : E), !₂[d * t, -t, V]⟫_ℝ - d * t * ⟪(!₂[a * (t - w), w, -1] : E), !₂[1, d, 0]⟫_ℝ = -(V * ((1 + t * w) / ((1 + a * d) * (t - w)))) * ((t - w) * (1 + a * d)) := by
    rw [ip3, ip3, hV]; field_simp; ring
  have F2 : 0 < (t - w) * (1 + a * d) := mul_pos X1 U0
  have f5 : -(V * β) * ((t - w) * (1 + a * d)) ^ 2 ≤ -(V * ((1 + t * w) / ((1 + a * d) * (t - w)))) * ((t - w) * (1 + a * d)) * ((t - w) * (1 + a * d)) := by
    have := mul_le_mul_of_nonneg_right (Vβ _ β2) (sq_nonneg ((t - w) * (1 + a * d))); linarith
  have f6 : -(V * ((1 + t * w) / ((1 + a * d) * (t - w)))) * ((t - w) * (1 + a * d)) * ((t - w) * (1 + a * d)) ≤ 0 := by
    have : 0 ≤ V * ((1 + t * w) / ((1 + a * d) * (t - w))) * (((t - w) * (1 + a * d)) * ((t - w) * (1 + a * d))) := by positivity
    linarith
  have VU : 0 < V / (1 + a * d) := by positivity
  have VM : 0 < V * (V + t ^ 2) := by positivity
  have βV : V * β * t < V / (1 + a * d) * V := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ U0]; have := mul_lt_mul_of_pos_left βU V0; linarith
  have hD : y (q 0) = ((1 + a * d) / V) • (!₂[1, d, 0] + (a * t / (1 + a * d)) • !₂[d * t, -t, V]) := by
    rw [y0, smv, ad3, smv]; refine v3 ?_ ?_ ?_
    · field_simp; rw [hV]; linear_combination (-d) * ha
    · field_simp; rw [hV]; linear_combination ha
    · field_simp; ring
  have hE : y (q 4) = (T / (V * (V + t ^ 2))) • !₂[κ₀, 0, κ₀ * e] := by rw [y4, smv, hκ]; exact v3 (by field_simp) (by ring) (by field_simp)
  have hσ : d * t * ⟪(!₂[1, d, 0] : E), !₂[1, d, 0]⟫_ℝ = a * t / (1 + a * d) * ⟪(!₂[d * t, -t, V] : E), !₂[d * t, -t, V]⟫_ℝ := by
    rw [E3, ip3, show (1 : ℝ) * 1 + d * d + 0 * 0 = V by rw [hV]; ring, hM]; field_simp; linear_combination (-1 : ℝ) * ha
  have st : a * t / (1 + a * d) * ((V + t ^ 2) / T) < 1 := by
    have : 0 < V * e / T := by positivity
    linarith
  have e10 : (!₂[1, d, 0] : E) ≠ 0 := nz (Or.inl one_ne_zero)
  have e30 : (!₂[d * t, -t, V] : E) ≠ 0 := nz (Or.inr (Or.inr V0.ne'))
  have o13 : ⟪(!₂[1, d, 0] : E), !₂[d * t, -t, V]⟫_ℝ = 0 := by rw [ip3]; ring
  have cdr : c * r * (d * t) < V := by
    have i1 := mul_lt_mul_of_pos_left tr (by positivity : 0 < c * r * d)
    have i2 : c * r ^ 2 * d < d * d := mul_lt_mul_of_pos_right (by linarith) d0
    rw [hV]; linarith
  by_cases s : t * e ≤ d
  · obtain ⟨ε, hε⟩ : ∃ ε, ε = (d / e - t) / (1 + a * d) := ⟨_, rfl⟩
    have ε0 : 0 ≤ ε := by rw [hε]; refine div_nonneg ?_ U0.le; rw [sub_nonneg, le_div_iff₀ e0]; exact s
    have εt : ε * t * (1 + a * d) < V := by
      have e1 : ε * t * (1 + a * d) = d * t / e - t ^ 2 := by rw [hε]; field_simp
      have i1 : d * t / e < V := by
        rw [div_lt_iff₀ e0]; have := mul_lt_mul_of_pos_left ce (mul_pos d0 t0); have := mul_lt_mul_of_pos_right cdr e0; linarith
      have := mul_pos t0 t0; rw [e1]; linarith
    have bm : V * max β ε * t < V / (1 + a * d) * V := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ U0]
      have := mul_lt_mul_of_pos_left (max_lt' (by linarith) (by linarith) : max β ε * (t * (1 + a * d)) < V) V0; linarith
    have bb : V * β ≤ V * max β ε := mul_le_mul_of_nonneg_left (le_max_left _ _) V0.le
    refine UnequalIntervals.unequal k (m := 3) (n := 0) (o := 4) (by decide) (by decide) (by decide) (j := 0) (by decide) e10 e20 e30 o12 o13 o23 (γ₁ := 1) (γ₂ := (1 + a * d) / V) (γ₃ := T / (V * (V + t ^ 2)))
      (s := a * t / (1 + a * d)) (t := (V + t ^ 2) / T) (h := V * (d - t * e) / T) (σ := d * t) (a := α) (b := V * max β ε) (c := t) (d := 0) one_ne_zero (by positivity) (by positivity) (by rw [y3, one_smul]) hD (g := !₂[κ₀, 0, κ₀ * e]) (gg _ rfl) hE hσ
      (by positivity) (by positivity) (div_nonneg (mul_nonneg V0.le (by linarith)) T0.le) st α0 t0.le le_rfl ?_ ?_ ?_ ?_ ?_ _ fA (by rw [fe]; exact F2.ne') (Or.inr ⟨fe', ?_, ?_⟩) (fun p h1 h2 h3 => ⟨mono (inn p h1 h2 h3).1 bb, mono (inn p h1 h2 h3).2 bb⟩) sgn
    · rw [s1, h1T]
      have e1 : V * (d - t * e) / T * (V / (1 + a * d)) = V * ε * (V * e / T) := by rw [hε]; field_simp
      rw [e1]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) V0.le) (by positivity)
    · rw [E2, E3]; exact mul_lt_mul_of_pos_right (by linarith) M0
    · rw [E2, E3, s1, mul_zero, zero_mul]; exact mul_pos VU VM
    · rw [E2, E3, s1]; have := mul_lt_mul_of_pos_right bm M0; linarith
    · rw [E2, E3, s1, mul_zero, zero_mul]; exact mul_pos VU VM
    · rw [fe2, fe]; have := mul_le_mul_of_nonneg_right bb (sq_nonneg ((t - w) * (1 + a * d))); linarith
    · rw [fe2, fe, zero_mul]; exact f6
  · have s := not_le.1 s
    obtain ⟨ε, hε⟩ : ∃ ε, ε = (t - d / e) / (1 + a * d) := ⟨_, rfl⟩
    have de1 : d / e < t := by rw [div_lt_iff₀ e0]; exact s
    have de0 : 0 < d / e := by positivity
    have ε0 : 0 ≤ ε := by rw [hε]; exact div_nonneg (by linarith) U0.le
    have εU : ε * (1 + a * d) = t - d / e := by rw [hε]; field_simp
    refine UnequalIntervals.unequal k (m := 3) (n := 0) (o := 4) (by decide) (by decide) (by decide) (j := 0) (by decide) e10 (neg_ne_zero.2 e20) e30 (by rw [inner_neg_right, o12, neg_zero]) o13 (by rw [inner_neg_left, o23, neg_zero]) (γ₁ := 1) (γ₂ := (1 + a * d) / V) (γ₃ := T / (V * (V + t ^ 2)))
      (s := a * t / (1 + a * d)) (t := (V + t ^ 2) / T) (h := V * (t * e - d) / T) (σ := d * t) (a := t) (b := V * ε) (c := α) (d := V * β) one_ne_zero (by positivity) (by positivity) (by rw [y3, one_smul]) hD (g := !₂[κ₀, 0, κ₀ * e]) ?_ hE hσ
      (by positivity) (by positivity) (div_nonneg (mul_nonneg V0.le (by linarith)) T0.le) st t0.le α0 Vβ0 ?_ ?_ ?_ ?_ ?_ _ fA (by rw [inner_neg_right, fe]; exact neg_ne_zero.2 F2.ne') (Or.inr ⟨fe', ?_, ?_⟩) (fun p h1 h2 h3 => ⟨mono (flip (inn p h1 h2 h3).1) (by positivity), mono (flip (inn p h1 h2 h3).2) (by positivity)⟩)
      (fun p s h1 h2 h3 r1 r2 r3 pr => by have := sgn p s h1 h2 h3 r1 r2 r3 pr; rw [inner_neg_right, inner_neg_right, neg_mul_neg]; exact this)
    · rw [gg _ rfl, smul_neg, ← neg_smul]; congr 3; ring
    · rw [s1, h1T]
      have e1 : V * (t * e - d) / T * (V / (1 + a * d)) = V * ε * (V * e / T) := by rw [hε]; field_simp
      rw [e1]
    · rw [inner_neg_neg, E2, E3]; exact mul_lt_mul_of_pos_right (by linarith) M0
    · rw [inner_neg_neg, E2, E3, s1]; have := mul_lt_mul_of_pos_right βV M0; linarith
    · rw [inner_neg_neg, E2, E3, s1]
      have i1 : V * ε * α < V / (1 + a * d) * V := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ U0]
        have : (t - d / e) * α < V := by have := mul_nonneg de0.le α0; linarith
        have := mul_lt_mul_of_pos_left this V0; rw [← εU] at this; linarith
      have := mul_lt_mul_of_pos_right i1 M0; linarith
    · rw [inner_neg_neg, E2, E3, s1]
      have i1 : V * ε * (V * β) < V / (1 + a * d) * V := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ U0]
        have : (t - d / e) * β < 1 := by
          rcases β0.eq_or_lt with q | q
          · rw [← q, mul_zero]; exact one_pos
          · have := mul_pos de0 q; linarith
        have := mul_lt_mul_of_pos_left this (mul_pos V0 V0); rw [← εU] at this; linarith
      have := mul_lt_mul_of_pos_right i1 M0; linarith
    · rw [inner_neg_right, fe2, fe, neg_sq]; have : 0 ≤ V * ε * ((t - w) * (1 + a * d)) ^ 2 := by positivity
      linarith
    · rw [inner_neg_right, fe2, fe, neg_sq]; linarith

end SamePairTwice
