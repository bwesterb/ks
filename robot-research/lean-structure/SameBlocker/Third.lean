import SameBlocker.Signs

/-! # Type 16 (064zw section 3): dropping B, C, D -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice

namespace SameBlocker

variable {t v w z d e a c : ℝ}

set_option maxHeartbeats 1000000 in
/-- **Drop B, C, D**. -/
theorem Sb.bcd (k : Sb t v w z d e a c) (w0 : 0 < w) (wt : w < t) (v0 : 0 < v) (vw : 1 < v * w) (z1 : 1 ≤ z) (Mv : d * e < (1 + v ^ 2) * v) : False := by
  obtain ⟨a0, c0, z0, X0, hM, dM, aM, eM, cM, uX⟩ := k.basic
  obtain ⟨d0, e0, ha, hc, hz, hw, -, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, fB, -⟩ := k
  have t0 := w0.trans wt
  have tw : 0 < t - w := by linarith
  have vv : 0 < v * w - 1 := by linarith
  have n0 : 0 < 1 + t ^ 2 := by positivity
  have m0 : 0 < 1 + v ^ 2 := by positivity
  have W0 : 0 < 1 + w ^ 2 := by positivity
  obtain ⟨M, hMM⟩ : ∃ M, M = d * e := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hMM]; positivity
  rw [← hMM] at hM dM cM Mv aM eM
  -- size of `v`
  have big : (1 + w ^ 2) * (1 + t ^ 2) < v * ((t - w) * (v * w - 1)) := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + v ^ 2) < _ * (1 + v ^ 2)) m0.le
    have := mul_lt_mul_of_pos_right Mv X0; linarith
  have v1 : 2 * (1 + t ^ 2) < v ^ 2 * (t - w) := by
    refine lt_of_mul_lt_mul_left (?_ : w * _ < w * _) w0.le
    have := mul_nonneg (sq_nonneg (1 - w)) n0.le; have := mul_pos v0 tw; linarith
  have v2 : 2 * t < v ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) t0.le
    have : 0 < v ^ 2 * w := by positivity
    linarith
  have v3' : 2 < v := by
    have : 4 < v ^ 2 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) t0.le
      have : 0 < v ^ 2 * w := by positivity
      have := sq_nonneg (t - 1); linarith
    by_contra con; have := mul_le_mul (not_lt.1 con) (not_lt.1 con) v0.le zero_le_two; linarith
  have tv := mul_pos t0 v0
  have tw0 := mul_pos t0 w0
  have tv1 : 1 < t * v := by have := mul_pos v0 tw; linarith
  have Mt : t * v < M := by
    refine lt_of_mul_lt_mul_right (?_ : _ * ((t - w) * (v * w - 1)) < _ * ((t - w) * (v * w - 1))) X0.le
    have : 0 < (1 - w) ^ 2 * (t ^ 2 * v ^ 2) + (1 + w ^ 2) * (1 + t ^ 2 + v ^ 2) + t * v * (w * (v * w)) + t * v * (t - w) + t ^ 2 * v ^ 2 * w := by positivity
    rw [hM]; linarith
  have MV : v < M := by
    have i : v < M * 1 := by
      refine lt_of_mul_lt_mul_right (?_ : _ * ((t - w) * (v * w - 1)) < _ * ((t - w) * (v * w - 1))) X0.le
      have : 0 < (1 - w) ^ 2 * (v ^ 2 * t) + (1 + w ^ 2) * (1 + t ^ 2) + (1 + w ^ 2) * v ^ 2 * (1 - t) ^ 2 + v ^ 2 * w * (w + t) + v * (t - w) + t * v ^ 2 * (1 + w ^ 2) := by positivity
      rw [mul_one, hM]; linarith
    linarith
  have vz : 1 < v * z := by have := mul_le_mul_of_nonneg_left z1 v0.le; linarith
  have vz0 : 0 < v * z := by positivity
  have Mz := mul_pos M0 z0
  have V0 : 0 < 1 + M * z := by linarith
  have tz := mul_pos t0 z0
  have G0 : 0 < 1 + c * e := by positivity
  have hG : c * e = M / (z * (1 + v ^ 2)) := by rw [eq_div_iff (by positivity), ← cM]; ring
  -- lower bound `L`, and `q₀ = (v z - 1)/z`
  obtain ⟨L, hL⟩ : ∃ L, L = (v + w) / (v * w - 1) := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have tvp : 0 < t * v - 1 := by linarith
  have μL : (1 + t ^ 2) * (1 + v ^ 2) * L < M * (t * v - 1) := by
    refine lt_of_mul_lt_mul_right (?_ : _ * ((t - w) * (v * w - 1)) < _ * ((t - w) * (v * w - 1))) X0.le
    have e1 : (1 + t ^ 2) * (1 + v ^ 2) * L * ((t - w) * (v * w - 1)) = (1 + t ^ 2) * (1 + v ^ 2) * ((t - w) * (v + w)) := by rw [hL]; field_simp
    have e2 : M * (t * v - 1) * ((t - w) * (v * w - 1)) = (1 + w ^ 2) * ((1 + t ^ 2) * (1 + v ^ 2)) * (t * v - 1) := by linear_combination (t * v - 1) * hM
    rw [e1, e2]
    have : 0 < (1 + t ^ 2) * (1 + v ^ 2) * ((1 + t * w) * (v * w - 1)) := by positivity
    linarith
  -- the returns
  have D1 : 0 < v * (1 + M * z) + t := by positivity
  have D2 : 0 < v * (1 + M * z) + z := by positivity
  obtain ⟨x₁, hx₁⟩ : ∃ x, x = ((1 + t ^ 2) / z - t - v) / (t * v - 1) := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x, x = (t * (v + M) - (1 + M * z)) / (v * (1 + M * z) + t) := ⟨_, rfl⟩
  obtain ⟨x₃, hx₃⟩ : ∃ x, x = (v * z - 1) / (v * (1 + M * z) + z) := ⟨_, rfl⟩
  have q0 : 0 < v - 1 / z := by rw [sub_pos, div_lt_iff₀ z0]; exact vz
  have iz : 1 / z ≤ 1 := by rw [div_le_one z0]; exact z1
  have a1 : x₁ < v - 1 / z := by
    rw [hx₁, div_lt_iff₀ tvp]
    have e1 : (v - 1 / z) * (t * v - 1) - ((1 + t ^ 2) / z - t - v) = t * ((1 + v ^ 2) - (t + v) / z) := by field_simp; ring
    have i1 : (t + v) / z ≤ t + v := div_le_self (by positivity) z1
    have i2 := mul_lt_mul_of_pos_right v3' v0
    have := mul_pos t0 (by linarith : 0 < (1 + v ^ 2) - (t + v) / z)
    linarith
  have a2 : x₁ * L < 1 + c * e := by
    rw [hx₁, div_mul_eq_mul_div, div_lt_iff₀ tvp, hG]
    have i1 : (1 + t ^ 2) / z * L < M / (z * (1 + v ^ 2)) * (t * v - 1) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ z0 (by positivity)]
      have := mul_lt_mul_of_pos_right μL z0; linarith
    have := mul_pos (by positivity : 0 < t + v) L0
    linarith
  have b0 : x₂ < t / (v * z) := by
    rw [hx₂, div_lt_div_iff₀ D1 vz0]
    have := mul_lt_mul_of_pos_right Mt (by positivity : 0 < v * z)
    have i1 := mul_lt_mul_of_pos_right MV (by positivity : 0 < z)
    have i2 := mul_le_mul_of_nonneg_left z1 (mul_pos v0 (mul_pos M0 z0)).le
    have : 0 < t * v + t ^ 2 + v * z := by positivity
    linarith
  have tz' : t / (v * z) ≤ t / v := by rw [div_le_div_iff₀ vz0 v0]; have := mul_le_mul_of_nonneg_left z1 tv.le; linarith
  have b1 : x₂ < v - 1 / z := by
    have : t / v < v / 2 := by rw [div_lt_div_iff₀ v0 two_pos]; linarith
    linarith
  have b2 : x₂ * L < 1 + c * e := by
    refine (mul_lt_mul_of_pos_right b0 L0).trans ?_
    have i1 : t / (v * z) * L < M / (z * (1 + v ^ 2)) := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ vz0 (by positivity)]
      refine lt_of_mul_lt_mul_left (?_ : (1 + t ^ 2) * _ < (1 + t ^ 2) * _) n0.le
      have i2 := mul_lt_mul_of_pos_left μL tz
      have : 0 < M * z * (t + v) := by positivity
      linarith
    rw [hG]; linarith
  have c0' : x₃ < 1 / M := by
    rw [hx₃, div_lt_div_iff₀ D2 M0]; have : 0 < v + z := by positivity
    linarith
  have iM : 1 / M < 1 := by rw [div_lt_one M0]; linarith
  have c1 : x₃ < v - 1 / z := by linarith
  have c2 : x₃ * L < 1 + c * e := by
    refine (mul_lt_mul_of_pos_right c0' L0).trans ?_
    have i1 : 1 / M * L < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one M0]
      refine lt_of_mul_lt_mul_left (?_ : ((1 + t ^ 2) * (1 + v ^ 2)) * _ < ((1 + t ^ 2) * (1 + v ^ 2)) * _) (by positivity)
      have : 0 < M * (1 + (t * v - 1) ^ 2 + t * v + t ^ 2 + v ^ 2) := by positivity
      linarith
    have := mul_pos c0 e0; linarith
  -- the intervals
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = max 0 (max x₁ (max x₂ x₃)) := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := by rw [hκ]; exact le_max_left _ _
  have k1 : x₁ ≤ κ := by rw [hκ]; exact (le_max_left _ _).trans (le_max_right _ _)
  have k2 : x₂ ≤ κ := by rw [hκ]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have k3 : x₃ ≤ κ := by rw [hκ]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have K1 : κ < v - 1 / z := by rw [hκ]; exact max_lt q0 (max_lt a1 (max_lt b1 c1))
  have K2 : κ * L < 1 + c * e := by rw [hκ]; exact max_lt' (by rw [zero_mul]; exact G0) (max_lt' a2 (max_lt' b2 c2))
  obtain ⟨b, hb⟩ : ∃ b, b = max ((1 + c * e) / (v - 1 / z)) L := ⟨_, rfl⟩
  have bL : L ≤ b := by rw [hb]; exact le_max_right _ _
  have bq : (1 + c * e) / (v - 1 / z) ≤ b := by rw [hb]; exact le_max_left _ _
  have bκ : b * κ < 1 + c * e := by
    rw [hb]; refine max_lt' ?_ (by linarith)
    rw [div_mul_eq_mul_div, div_lt_iff₀ q0]; exact mul_lt_mul_of_pos_left K1 G0
  have b0' : 0 < b := L0.trans_le bL
  have κG : κ / (1 + c * e) ≤ κ := div_le_self κ0 (by have := mul_pos c0 e0; linarith)
  have κG0 : 0 ≤ κ / (1 + c * e) := div_nonneg κ0 G0.le
  have E2 : ⟪(!₂[0, 1, -v] : E), !₂[0, 1, -v]⟫_ℝ = 1 + v ^ 2 := by rw [ip3]; ring
  have E3 : ⟪(!₂[0, v, 1] : E), !₂[0, v, 1]⟫_ℝ = 1 + v ^ 2 := by rw [ip3]; ring
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = (1 + v ^ 2) / (d * v) := ⟨_, rfl⟩
  have g10 : 0 < g₁ := by rw [hg₁]; positivity
  have gE : (!₂[g₁, g₁ * d, 0] : E) = g₁ • !₂[1, d, 0] := by rw [smv]; exact v3 (by ring) (by ring) (by ring)
  have pA : pj (!₂[g₁, g₁ * d, 0] : E) (y (q 0)) = (g₁ ^ 2 * (a * t)) • !₂[d * t, -t, 1 + M * z] := by
    rw [gE, UnequalIntervals.pjs, y0, pj3, smv, smv]; refine v3 ?_ ?_ ?_
    · linear_combination (-d * g₁ ^ 2) * ha
    · linear_combination g₁ ^ 2 * ha
    · rw [← dM]; ring
  have pE : pj (!₂[g₁, g₁ * d, 0] : E) (y (q 4)) = (g₁ ^ 2) • !₂[d * d, -d, e * (1 + M * z)] := by
    rw [gE, UnequalIntervals.pjs, y4, pj3, smv, smv, ← dM]; exact v3 (by ring) (by ring) (by ring)
  have ed : e * (1 + M * z) + v * d = e * (1 + M * z + v * z) := by rw [hz]; ring
  have two : ∀ p : Fin 5, p ≠ 1 → p ≠ 2 → p ≠ 3 → p = 0 ∨ p = 4 := by decide
  have Lvw : (v + w) / (v * w - 1) = L := hL.symm
  have lA : (t + v) / (t * v - 1) ≤ L := by
    rw [hL, div_le_div_iff₀ tvp vv]; have := mul_pos m0 tw; linarith
  have lE : 1 / v ≤ L := by rw [hL, div_le_div_iff₀ v0 vv]; have := mul_pos v0 v0; linarith
  have lA0 : 0 < (t + v) / (t * v - 1) := by positivity
  have iv : 0 < 1 / v := by positivity
  have VvT : 0 < (1 + M * z) - v * t := by have := mul_le_mul_of_nonneg_left z1 M0.le; linarith
  have VvZ : 0 < (1 + M * z) - v * z := by have := mul_lt_mul_of_pos_right MV z0; linarith
  have rA : ((1 + M * z) - v * t) / (v * (1 + M * z) + t) ≤ 1 / v := by rw [div_le_div_iff₀ D1 v0]; have := mul_pos (mul_pos v0 v0) t0; linarith
  have rE : ((1 + M * z) - v * z) / (v * (1 + M * z) + z) ≤ 1 / v := by rw [div_le_div_iff₀ D2 v0]; have := mul_pos (mul_pos v0 v0) z0; linarith
  have rA0 := div_pos VvT D1
  have rE0 := div_pos VvZ D2
  have x1l : -L ≤ x₁ := by
    have e1 : x₁ = (1 + t ^ 2) / z / (t * v - 1) - (t + v) / (t * v - 1) := by rw [hx₁]; ring
    have : 0 < (1 + t ^ 2) / z / (t * v - 1) := by positivity
    rw [e1]; linarith
  have x2l : -L ≤ x₂ := by
    have : -(1 / v) ≤ x₂ := by
      rw [hx₂, ← neg_div, div_le_div_iff₀ v0 D1]; have : 0 < t + v * (t * (v + M)) := by positivity
      linarith
    linarith
  have x3l : 0 < x₃ := by rw [hx₃]; exact div_pos (by linarith) D2
  have ceM : e * d = M := by rw [hMM]; ring
  have hea : e * (1 + t ^ 2) / z / 1 = e * (1 + t ^ 2) / z := by rw [div_one]
  have aen : e = a * ((1 + t ^ 2) / z) := by rw [mul_div_assoc', ha, hz]; field_simp
  have inn : ∀ p', p' ≠ 1 → p' ≠ 2 → p' ≠ 3 → UnequalIntervals.InF !₂[1, 0, 0] !₂[0, 1, -v] !₂[0, v, 1] e L b 0 κ (y (q p')) ∧ UnequalIntervals.InF !₂[1, 0, 0] !₂[0, 1, -v] !₂[0, v, 1] e L b 0 κ (pj !₂[g₁, g₁ * d, 0] (y (q p'))) := fun p' h1 h2 h3 => by
    rcases two p' h1 h2 h3 with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y0]
        exact inF' (-a) (t * v - 1) (-(t + v)) (-(1 / a)) (-((t + v) / (t * v - 1))) x₁ (neg_ne_zero.2 a0.ne') tvp.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; field_simp; ring) (by field_simp) (by rw [hx₁, div_mul_cancel₀ _ tvp.ne']; nth_rewrite 1 [aen]; field_simp; ring) (by linarith) (by linarith) (by linarith) k1
      · rw [pA]
        exact inF' (-(g₁ ^ 2 * (a * t))) (v * (1 + M * z) + t) (-((1 + M * z) - v * t)) (-(d * t)) (-(((1 + M * z) - v * t) / (v * (1 + M * z) + t))) x₂ (neg_ne_zero.2 (by positivity : 0 < g₁ ^ 2 * (a * t)).ne') D1.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by rw [hx₂, div_mul_cancel₀ _ D1.ne', ← ceM]; ring) (by linarith) (by linarith) (by linarith) k2
    · refine ⟨?_, ?_⟩
      · rw [y4]
        exact inF' (-e) v (-1) (-(1 / e)) (-(1 / v)) 0 (neg_ne_zero.2 e0.ne') v0.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; field_simp; ring) (by field_simp) (by field_simp; ring) (by linarith) (by linarith) (by linarith) κ0
      · rw [pE]
        refine inF' (-(g₁ ^ 2 * e)) (v * (1 + M * z) + z) (-((1 + M * z) - v * z)) (-(z * d)) (-(((1 + M * z) - v * z) / (v * (1 + M * z) + z))) x₃ (neg_ne_zero.2 (by positivity : 0 < g₁ ^ 2 * e).ne') D2.ne' (by rw [smv, ip3]; rw [hz]; ring) (by rw [smv, ip3]; rw [hz]; ring) (by rw [smv, ip3]; nth_rewrite 2 [hz]; ring) (by field_simp) ?_ (by linarith) (by linarith) (by linarith) k3
        rw [hx₃, div_mul_cancel₀ _ D2.ne', ← ceM]; ring
  have sgn : ∀ p' s, p' ≠ 1 → p' ≠ 2 → p' ≠ 3 → s ≠ 1 → s ≠ 2 → s ≠ 3 → p' < s → 0 < ⟪pj !₂[g₁, g₁ * d, 0] (y (q p')), !₂[0, 1, -v]⟫_ℝ * ⟪pj !₂[g₁, g₁ * d, 0] (y (q s)), !₂[0, 1, -v]⟫_ℝ * ⟪pj !₂[g₁, g₁ * d, 0] (y (q p')), y (q s)⟫_ℝ := fun p' s h1 h2 h3 r1 r2 r3 pr => by
    rcases two p' h1 h2 h3 with rfl | rfl <;> rcases two s r1 r2 r3 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [pA, pE, y4]; simp only [smv, ip3]
      have i3 : 0 < g₁ ^ 6 * ((a * t) * (v * (1 + M * z) + t) * (d + v * (e * (1 + M * z))) * ((a * t) * (d * t + e * (1 + M * z)))) := by positivity
      refine lt_of_lt_of_eq i3 (by ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim
  have gd : d * v / (1 + v ^ 2) ≠ 0 := (by positivity : 0 < d * v / (1 + v ^ 2)).ne'
  have sT : c * g₁ = 1 / (v * z) := by rw [hg₁, hz]; field_simp; linear_combination hc
  have xx : ∀ r, r * 1 = r := mul_one
  refine UnequalIntervals.unequal k (m := 1) (n := 2) (o := 3) (by decide) (by decide) (by decide) (j := 1) (by decide) (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inr (Or.inr one_ne_zero))) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    one_ne_zero one_ne_zero gd (s := c) (t := g₁) (h := 1 / v) (by rw [y1, one_smul]) (by rw [y2, one_smul, smv, ad3]; exact v3 (by ring) (by ring) (by ring)) (g := !₂[g₁, g₁ * d, 0]) (by rw [smv, smv, ad3, ad3, hg₁]; exact v3 (by ring) (by field_simp; ring) (by field_simp; ring)) (by rw [y3, smv, hg₁]; exact v3 (by field_simp) (by field_simp) (by ring)) (by rw [E3, ip3]; linear_combination (-1 : ℝ) * hc) c0.le g10.le iv.le (by rw [sT, div_lt_one vz0]; exact vz) L0.le le_rfl κ0 ?_ ?_ ?_ ?_ ?_
    !₂[0, 1, w] fB ?_ (Or.inl ⟨by rw [ip3]; ring, ?_, ?_⟩) inn sgn
  · rw [sT]
    have e1 : (1 + c * e) / (v - 1 / z) * (1 - 1 / (v * z)) = 1 / v * (1 + c * e) := by
      have : v - 1 / z = (v * z - 1) / z := by field_simp
      have h2 : v * z - 1 ≠ 0 := by linarith
      rw [this]; field_simp
    rw [← e1]; refine mul_le_mul_of_nonneg_right bq ?_
    rw [sub_nonneg, div_le_one vz0]; exact vz.le
  · rw [E3, mul_zero, zero_mul]; exact m0
  · rw [E2, E3]; exact mul_lt_mul_of_pos_right (by linarith) m0
  · rw [E3, mul_zero, zero_mul]; positivity
  · rw [E2, E3]; exact mul_lt_mul_of_pos_right bκ m0
  · rw [ip3]; intro h; linarith
  · rw [ip3, ip3]
    have : L * (v * w - 1) = v + w := by rw [hL]; field_simp
    have e2 : -L * (0 * 0 + 1 * 1 + w * -v) ^ 2 = -(L * (v * w - 1)) * (v * w - 1) := by ring
    rw [e2, this]; linarith
  · rw [ip3, ip3]
    have := mul_pos (by linarith : 0 < v + w) vv; linarith

end SameBlocker
