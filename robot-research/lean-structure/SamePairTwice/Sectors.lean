import SamePairTwice.Tests

/-! # Type 15 (064zs): three stars with unequal intervals -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SamePairTwice

variable {t v w d e a c r : ℝ}

/-- A vector with products `P`, `Q`, `S` with the frame. -/
theorem inF' {e₁ e₂ e₃ x : E} {σ A B C D : ℝ} (k P Q S r r' : ℝ) (k0 : k ≠ 0) (P0 : P ≠ 0) (h2 : ⟪x, e₂⟫_ℝ = k * P) (h3 : ⟪x, e₃⟫_ℝ = k * Q) (h1 : ⟪x, e₁⟫_ℝ = k * S) (g1 : Q = r * P) (g2 : Q - σ * S = r' * P) (i1 : -A ≤ r) (i2 : r ≤ C) (i3 : -B ≤ r') (i4 : r' ≤ D) :
    UnequalIntervals.InF e₁ e₂ e₃ σ A B C D x := by
  refine inF r r' (by rw [h2]; exact mul_ne_zero k0 P0) (by rw [h3, h2, g1]; ring) ?_ i1 i2 i3 i4
  rw [h3, h2, h1]; linear_combination k * g2

/-- **Drop B, A, E** (064zs, section 2). -/
theorem Pa.bae (h : Pa t v w d e a c) (v0 : 0 < v) (vw : v < w) (wt : w < t) (de : d ≤ v * e) (tV : v * (1 + d ^ 2) ≤ t) : False := by
  obtain ⟨a0, c0, X0, -⟩ := h.basic
  obtain ⟨d0, e0, ha, hc, hw, -, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, fB, -⟩ := h
  have w0 : 0 < w := v0.trans vw
  have t0 : 0 < t := w0.trans wt
  have m0 : 0 < 1 + t ^ 2 := by positivity
  have n0 : 0 < 1 + v ^ 2 := by positivity
  have W0 : 0 < 1 + e ^ 2 := by positivity
  have X1 : 0 < t - w := by linarith
  have X2 : 0 < w - v := by linarith
  have ad : 0 < a * d := mul_pos a0 d0
  -- `d² (t-w)(w-v) = (1+w²)(1+t²)(1+v²)`
  have key : d ^ 2 * ((t - w) * (w - v)) = (1 + w ^ 2) * (1 + t ^ 2) * (1 + v ^ 2) := by
    rw [← hw, show d ^ 2 = d * d by ring]; nth_rewrite 1 [← ha]; rw [← hc]; ring
  have k1 : 2 * (1 + t ^ 2) * (1 + v ^ 2) < d ^ 2 * (t - w) := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (w - v) < _ * (w - v)) X2.le
    have i : 2 * (w - v) < 1 + w ^ 2 := by have := sq_nonneg (w - 1); linarith
    have := mul_lt_mul_of_pos_right i (mul_pos m0 n0); linarith
  have k2 : 2 * (1 + t ^ 2) * (1 + v ^ 2) < d ^ 2 * t := by have := mul_pos (pow_pos d0 2) w0; linarith
  have k3 : 2 * t * (1 + v ^ 2) < d ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) t0.le; linarith
  have k4 : 4 * (1 + v ^ 2) < d ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) t0.le
    have := mul_nonneg n0.le (sq_nonneg (t - 1)); linarith
  have v2 := mul_pos v0 v0
  have tv5 : 5 * v < t := by have := mul_lt_mul_of_pos_left (by linarith [sq_nonneg v] : 4 < d ^ 2) v0; linarith
  have v1 : v < 1 / 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) t0.le
    have := mul_lt_mul_of_pos_left k3 v0; have : 0 < v * t * v ^ 2 := by positivity
    linarith
  have vL : v * (1 + t * w) < t - w := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (d ^ 2 * (w - v)) < _ * (d ^ 2 * (w - v))) (by positivity)
    have e1 : (t - w) * (d ^ 2 * (w - v)) = (1 + w ^ 2) * (1 + t ^ 2) * (1 + v ^ 2) := by rw [← key]; ring
    have i1 := mul_le_mul_of_nonneg_right (by linarith : v * d ^ 2 ≤ t) (by positivity : 0 ≤ (1 + t * w) * (w - v))
    have i2 : 0 < t * (1 + t * w) * v := by positivity
    have i3 : 0 < (1 + w ^ 2) * (1 + t ^ 2) * v ^ 2 := by positivity
    have i4 := sq_nonneg (t - w); have i5 := sq_nonneg t; have i6 := sq_nonneg w
    rw [e1]; linarith
  -- the two projections to the plane at `E`
  have del : ∀ δ : ℝ, 0 < δ → δ * (d * e) ≤ 1 + v ^ 2 → t * δ < 1 ∧ δ < v / 4 ∧ -1 + (t + d * e) * δ ≤ v * (t + δ) := fun δ δ0 hδ => by
    have DE := mul_pos d0 e0
    have i0 := mul_le_mul_of_nonneg_left de d0.le
    have i1 : t * δ < 1 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (d * e) < _ * (d * e)) DE.le
      have := mul_le_mul_of_nonneg_left hδ t0.le; have := mul_lt_mul_of_pos_right v1 DE; linarith
    have i2 : δ < v / 4 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (d * e) < _ * (d * e)) DE.le; linarith
    refine ⟨i1, i2, ?_⟩
    have := mul_lt_mul_of_pos_left i2 t0; have := mul_lt_mul_of_pos_left tv5 v0; have := mul_pos v0 δ0; linarith
  have ecv : c * v < e := by
    refine lt_of_mul_lt_mul_left (?_ : v * _ < v * _) v0.le; have : c * (1 + v ^ 2) ≤ v * e := by rw [hc]; exact de
    linarith
  obtain ⟨δ₁, h1⟩ : ∃ δ, δ = (e - c * v) / (c * (1 + e ^ 2)) := ⟨_, rfl⟩
  obtain ⟨δ₂, h2⟩ : ∃ δ, δ = e / (d * (1 + e ^ 2)) := ⟨_, rfl⟩
  have δ10 : 0 < δ₁ := by rw [h1]; exact div_pos (sub_pos.2 ecv) (by positivity)
  have δ20 : 0 < δ₂ := by rw [h2]; positivity
  have g1 : c * (1 + e ^ 2) * δ₁ = e - c * v := by rw [h1]; field_simp
  have g2 : d * (1 + e ^ 2) * δ₂ = e := by rw [h2]; field_simp
  obtain ⟨t1, -, s1⟩ := del δ₁ δ10 (by
    refine le_of_mul_le_mul_left (?_ : c * (1 + e ^ 2) * _ ≤ c * (1 + e ^ 2) * _) (by positivity)
    have e1 : c * (1 + e ^ 2) * (δ₁ * (d * e)) = (e - c * v) * (d * e) := by rw [← g1]; ring
    have e2 : c * (1 + e ^ 2) * (1 + v ^ 2) = d * (1 + e ^ 2) := by rw [← hc]; ring
    rw [e1, e2]; have : 0 < c * v * (d * e) := by positivity
    linarith)
  obtain ⟨t2, -, s2⟩ := del δ₂ δ20 (by
    refine le_of_mul_le_mul_left (?_ : d * (1 + e ^ 2) * _ ≤ d * (1 + e ^ 2) * _) (by positivity)
    have e1 : d * (1 + e ^ 2) * (δ₂ * (d * e)) = e * (d * e) := by linear_combination (d * e) * g2
    rw [e1]; have : 0 < d * (1 + e ^ 2) * v ^ 2 := by positivity
    linarith)
  have et : d < e * t := by have := mul_lt_mul_of_pos_left tv5 e0; have := mul_pos v0 e0; linarith
  have et0 : 0 < e * t := by positivity
  obtain ⟨L, hL⟩ : ∃ L, L = (1 + t * w) / (t - w) := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have Lt : 1 / t ≤ L := by
    rw [hL, div_le_div_iff₀ t0 X1]; have : 0 < t * (t * w) := by positivity
    linarith
  have vL1 : L * v < 1 := by rw [hL, div_mul_eq_mul_div, div_lt_one X1]; linarith
  obtain ⟨b3, hb3⟩ : ∃ b3, b3 = (1 + a * d) * e / (e * t - d) := ⟨_, rfl⟩
  have b30 : b3 * (e * t - d) = (1 + a * d) * e := by rw [hb3]; exact div_mul_cancel₀ _ (sub_pos.2 et).ne'
  have b3v : b3 * v < 1 + a * d := by
    rw [hb3, div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.2 et)]
    have : v * e < e * t - d := by have := mul_lt_mul_of_pos_left tv5 e0; have := mul_pos v0 e0; linarith
    have := mul_lt_mul_of_pos_left this (by positivity : 0 < 1 + a * d); linarith
  have b3t : 1 / t ≤ b3 := by
    rw [hb3, div_le_div_iff₀ t0 (sub_pos.2 et)]; have : 0 < a * d * e * t := by positivity
    linarith
  have tv : 0 < t - v := by linarith
  have three : ∀ p : Fin 5, p ≠ 1 → p ≠ 0 → p ≠ 4 → p = 2 ∨ p = 3 := by decide
  obtain ⟨κ₀, hκ⟩ : ∃ κ₀, κ₀ = (1 + t ^ 2) / (e * t) := ⟨_, rfl⟩
  have κ00 : 0 < κ₀ := by rw [hκ]; positivity
  have gE : (!₂[(1 + t ^ 2) / (e * t), 0, (1 + t ^ 2) / t] : E) = κ₀ • !₂[1, 0, e] := by rw [hκ, smv]; exact v3 (by ring) (by ring) (by field_simp)
  have pC : pj (!₂[(1 + t ^ 2) / (e * t), 0, (1 + t ^ 2) / t] : E) (y (q 2)) = (κ₀ ^ 2 * (c * (1 + e ^ 2))) • !₂[e * δ₁, 1, -δ₁] := by
    rw [gE, UnequalIntervals.pjs, y2, pj3, smv, smv]; exact v3 (by linear_combination (-(κ₀ ^ 2 * e)) * g1) (by ring) (by linear_combination κ₀ ^ 2 * g1)
  have pD : pj (!₂[(1 + t ^ 2) / (e * t), 0, (1 + t ^ 2) / t] : E) (y (q 3)) = (κ₀ ^ 2 * (d * (1 + e ^ 2))) • !₂[e * δ₂, 1, -δ₂] := by
    rw [gE, UnequalIntervals.pjs, y3, pj3, smv, smv]; exact v3 (by linear_combination (-(κ₀ ^ 2 * e)) * g2) (by ring) (by linear_combination κ₀ ^ 2 * g2)
  have inE : ∀ κ δ : ℝ, κ ≠ 0 → 0 < δ → t * δ < 1 → -1 + (t + d * e) * δ ≤ v * (t + δ) → UnequalIntervals.InF !₂[1, 0, 0] !₂[0, -t, 1] !₂[0, 1, t] d L (max v b3) 0 v (κ • (!₂[e * δ, 1, -δ] : E)) := fun κ δ κ0 δ0 h1 h2 => by
    have p0 : 0 < t + δ := by linarith
    have i1 : (1 - t * δ) / (t + δ) ≤ 1 / t := by
      rw [div_le_div_iff₀ p0 t0]; have := mul_pos (mul_pos t0 t0) δ0; linarith
    refine inF' κ (-(t + δ)) (1 - t * δ) (e * δ) (-((1 - t * δ) / (t + δ))) ((-1 + (t + d * e) * δ) / (t + δ)) κ0 (neg_ne_zero.2 p0.ne') (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by field_simp; ring) (by linarith) ?_ ?_ ?_
    · rw [neg_nonpos]; exact div_nonneg (by linarith) p0.le
    · have i2 : -(1 / t) ≤ (-1 + (t + d * e) * δ) / (t + δ) := by
        rw [← neg_div, div_le_div_iff₀ t0 p0]; have : 0 < (t + d * e) * δ * t := by positivity
        linarith
      have := le_max_right v b3; linarith
    · rw [div_le_iff₀ p0]; exact h2
  refine UnequalIntervals.unequal k (m := 1) (n := 0) (o := 4) (by decide) (by decide) (by decide) (j := 1) (by decide) (e₁ := !₂[1, 0, 0]) (e₂ := !₂[0, -t, 1]) (e₃ := !₂[0, 1, t])
    (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inr one_ne_zero))) (nz (Or.inr (Or.inl one_ne_zero))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1) (γ₃ := e * t / (1 + t ^ 2)) (s := a) (t := (1 + t ^ 2) / (e * t)) (h := 1 / t) (σ := d) (a := L) (b := max v b3) (c := 0) (d := v) one_ne_zero one_ne_zero (by positivity)
    (by rw [y1, one_smul]) (by rw [y0, one_smul, smv, ad3]; exact v3 (by ring) (by ring) (by ring)) (g := !₂[(1 + t ^ 2) / (e * t), 0, (1 + t ^ 2) / t]) ?_ (by rw [y4, smv]; exact v3 (by field_simp) (by ring) (by field_simp))
    (by rw [ip3, ip3]; linear_combination (-1 : ℝ) * ha) a0.le (by positivity) (by positivity) ?_ L0.le le_rfl v0.le ?_ ?_ ?_ ?_ ?_ !₂[0, 1, w] fB (by rw [ip3]; intro e; linarith)
    (Or.inl ⟨by rw [ip3]; ring, ?_, ?_⟩) (fun p h1' h0' h4' => ?_) fun p r h1' h0' h4' r1 r0 r4 pr => ?_
  · rw [smv, smv, ad3, ad3]; exact v3 (by ring) (by field_simp; ring) (by field_simp; ring)
  · rw [mul_div_assoc', ha, div_lt_one et0]; exact et
  · rw [mul_div_assoc', ha]
    have i := mul_le_mul_of_nonneg_right (le_max_right v b3) (sub_pos.2 et).le
    rw [b30] at i
    have e1 : 1 / t * (1 + a * d) = (1 + a * d) * e / (e * t) := by field_simp
    have e2 : max v b3 * (1 - d / (e * t)) = max v b3 * (e * t - d) / (e * t) := by field_simp
    rw [e1, e2]; exact div_le_div_of_nonneg_right i et0.le
  all_goals try rw [ip3, ip3, show (0 : ℝ) * 0 + -t * -t + 1 * 1 = 1 + t ^ 2 by ring, show (0 : ℝ) * 0 + 1 * 1 + t * t = 1 + t ^ 2 by ring]
  · rw [mul_zero, zero_mul]; exact m0
  · exact mul_lt_mul_of_pos_right (by linarith) m0
  · rw [mul_zero, zero_mul]; positivity
  · refine mul_lt_mul_of_pos_right (max_lt' ?_ b3v) m0
    have := mul_lt_mul_of_pos_left v1 v0; linarith
  · rw [ip3, ip3]
    have : L * (t - w) = 1 + t * w := by rw [hL]; field_simp
    have := congrArg (fun s => s * (t - w)) this; linarith
  · rw [ip3, ip3]; have : 0 < (1 + t * w) * (t - w) := by positivity
    linarith
  · rcases three p h1' h0' h4' with rfl | rfl
    · refine ⟨?_, by rw [pC]; exact inE _ _ (by positivity) δ10 t1 s1⟩
      rw [y2]
      refine inF' 1 (-(c * (t - v))) (c * (1 + t * v)) 1 (-((1 + t * v) / (t - v))) (-v) one_ne_zero (neg_ne_zero.2 (by positivity)) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by field_simp) (by linear_combination hc) ?_ (neg_nonpos.2 (by positivity)) (neg_le_neg (le_max_left _ _)) (by linarith)
      rw [hL, neg_le_neg_iff, div_le_div_iff₀ tv X1]; have := mul_pos X2 m0; linarith
    · refine ⟨?_, by rw [pD]; exact inE _ _ (by positivity) δ20 t2 s2⟩
      rw [y3]
      refine inF' 1 (-(t * d)) d 1 (-(1 / t)) 0 one_ne_zero (neg_ne_zero.2 (by positivity)) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by field_simp) (by ring) (by linarith) (neg_nonpos.2 (by positivity)) ?_ v0.le
      have := le_max_left v b3; linarith
  · rcases three p h1' h0' h4' with rfl | rfl <;> rcases three r r1 r0 r4 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [pC, pD, y3]; simp only [smv, ip3]
      have i1 : 0 < κ₀ ^ 2 * (c * (1 + e ^ 2)) := by positivity
      have i2 : 0 < κ₀ ^ 2 * (d * (1 + e ^ 2)) := by positivity
      have i3 : 0 < (κ₀ ^ 2 * (c * (1 + e ^ 2))) ^ 2 * (κ₀ ^ 2 * (d * (1 + e ^ 2))) * ((t + δ₁) * (t + δ₂) * (e * δ₁ + d)) := by positivity
      refine lt_of_lt_of_eq i3 (by ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim

end SamePairTwice
