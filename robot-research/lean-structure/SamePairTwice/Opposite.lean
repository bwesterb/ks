import SamePairTwice.Sectors

/-! # Type 15 (064zs): opposite signs, `C·E > 0` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SamePairTwice

variable {t v w d e a c r : ℝ}

/-- **The stars C and D for opposite signs** (064zs, section 3). -/
theorem Pa.cd_opp (h : Pa t v w d e a c) (v0 : v < 0) (t0 : 0 < t) (vw : v < w) (wt : w < t) (rt : -(t * v) < d ^ 2) (hG : -v * (1 + c * d) < t * (1 + d ^ 2)) : False := by
  obtain ⟨a0, c0, X0, -⟩ := h.basic
  obtain ⟨d0, e0, ha, hc, hw, -⟩ := id h
  have X1 : 0 < t - w := by linarith
  have X2 : 0 < w - v := by linarith
  have R0 : 0 < -v := by linarith
  have T : 0 < t - v := by linarith
  have ve : 0 < -v * e := mul_pos R0 e0
  have De : 0 < d - v * e := by linarith
  have V0 : 0 < 1 + d ^ 2 := by positivity
  have G0 : 0 < 1 + c * d := by positivity
  have v2 : 0 < v ^ 2 := by have := mul_pos R0 R0; linarith
  have n0 : 0 < 1 + v ^ 2 := by positivity
  have cd : c < d := by have := mul_pos c0 v2; linarith
  have GV : 1 + c * d < 1 + d ^ 2 := by have := mul_lt_mul_of_pos_right cd d0; linarith
  have key : d ^ 2 * ((t - w) * (w - v)) = (1 + w ^ 2) * (1 + t ^ 2) * (1 + v ^ 2) := by
    rw [← hw, show d ^ 2 = d * d by ring]; nth_rewrite 1 [← ha]; rw [← hc]; ring
  obtain ⟨f, hf⟩ : ∃ f, f = (1 + v * w) / (w - v) := ⟨_, rfl⟩
  have ff : f * (w - v) = 1 + v * w := by rw [hf]; exact div_mul_cancel₀ _ X2.ne'
  have H0 : 0 < (1 + d ^ 2 + t * v) / (t - v) := div_pos (by linarith) T
  have fH : f ≤ (1 + d ^ 2 + t * v) / (t - v) := by
    rw [hf, div_le_div_iff₀ X2 T]
    refine le_of_mul_le_mul_right (?_ : _ * (t - w) ≤ _ * (t - w)) X1
    have : 0 ≤ (1 + v ^ 2) * (1 + t * w) ^ 2 := by positivity
    linarith
  have f3 : v < f := by rw [hf, lt_div_iff₀ X2]; linarith
  have f4 : -f < w := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (w - v) < _ * (w - v)) X2.le; have := sq_nonneg w; linarith
  obtain ⟨n, hn⟩ : ∃ n, n = max 0 (-f) := ⟨_, rfl⟩
  have n1 : 0 ≤ n := by rw [hn]; exact le_max_left _ _
  have n2 : -f ≤ n := by rw [hn]; exact le_max_right _ _
  have n3 : n < t := by rw [hn]; exact max_lt t0 (by linarith)
  have n4 : n < -v := by rw [hn]; exact max_lt R0 (by linarith)
  have n5 : n * f ≤ 0 := by
    rw [hn]; rcases le_total 0 (-f) with q | q
    · rw [max_eq_right q]; have := mul_self_nonneg f; linarith
    · rw [max_eq_left q, zero_mul]
  have E1 : 0 < (1 + c * d) * e / (d - v * e) := by positivity
  have Gt : 0 < (1 + c * d) / t := by positivity
  have c22 : -v * max ((1 + d ^ 2 + t * v) / (t - v)) ((v * d + (1 + d ^ 2) * e) / (d - v * e)) < 1 + d ^ 2 := by
    refine lt_max' ?_ ?_
    · rw [mul_div_assoc', div_lt_iff₀ T]; have := mul_pos V0 t0; have := mul_pos v2 t0; linarith
    · rw [mul_div_assoc', div_lt_iff₀ De]; have := mul_pos V0 d0; have := mul_pos v2 d0; linarith
  have vH : -v * f < 1 + d ^ 2 := by
    have := mul_le_mul_of_nonneg_left (fH.trans (le_max_left _ ((v * d + (1 + d ^ 2) * e) / (d - v * e)))) R0.le; linarith
  refine h.cd De.ne' (max ((1 + c * d) / t) (max ((1 + c * d) * e / (d - v * e)) f)) n (max ((1 + d ^ 2 + t * v) / (t - v)) ((v * d + (1 + d ^ 2) * e) / (d - v * e))) (-v)
    (Gt.le.trans (le_max_left _ _)) (H0.le.trans (le_max_left _ _)) n1 (by linarith) ((v0.trans H0).le.trans (le_max_left _ _)) (by linarith) (le_max_left _ _) (by linarith) (le_max_left _ _)
    (by linarith) ((le_max_left _ _).trans (le_max_right _ _)) ?_ (le_max_right _ _) (by rw [← hf]; linarith) (by rw [← hf]; exact (le_max_right _ _).trans (le_max_right _ _)) (by rw [← hf]; linarith) (by rw [← hf]; exact fH.trans (le_max_left _ _)) ?_ c22 ?_ ?_
  · rw [neg_neg, le_div_iff₀ De]; have := mul_pos V0 e0; have := mul_pos v2 e0; linarith
  · refine lt_max' ?_ (lt_max' ?_ (by linarith))
    · rw [mul_div_assoc', div_lt_iff₀ t0]; have := mul_lt_mul_of_pos_right n3 G0; linarith
    · rw [mul_div_assoc', div_lt_iff₀ De]; have := mul_lt_mul_of_pos_right n4 (mul_pos G0 e0); have := mul_pos G0 d0; linarith
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right n4.le (H0.le.trans (le_max_left _ _))) c22
  · refine lt_max' ?_ (lt_max' ?_ vH)
    · rw [mul_div_assoc', div_lt_iff₀ t0]; linarith
    · rw [mul_div_assoc', div_lt_iff₀ De]; have := mul_lt_mul_of_pos_right GV ve; have := mul_pos V0 d0; linarith

/-- The numbers left by the stars C, D when `v = -r < 0 < t`. -/
structure Op (t r w d e a c : ℝ) : Prop where
  t0 : 0 < t
  r0 : 0 < r
  d0 : 0 < d
  e0 : 0 < e
  a0 : 0 < a
  c0 : 0 < c
  X1 : 0 < t - w
  X2 : 0 < w + r
  ha : a * (1 + t ^ 2) = d
  hc : c * (1 + r ^ 2) = d
  hw : a * c * ((t - w) * (w + r)) = 1 + w ^ 2
  hG : t * (1 + d ^ 2) ≤ r * (1 + c * d)
  key : d ^ 2 * ((t - w) * (w + r)) = (1 + w ^ 2) * (1 + t ^ 2) * (1 + r ^ 2)
  rt : t * r < d ^ 2
  tr : t < r
  ca : c < a
  ad : a < d
  P1 : 0 < 1 + t * w
  P2 : 0 < 1 - r * w
  pq : (1 + t ^ 2) * (1 + r ^ 2) < r ^ 2 * d ^ 2
  pq' : (1 + t ^ 2) * (1 + r ^ 2) ≤ (d ^ 2) ^ 2

/-- `m²n² ≤ d⁴` (064zs, section 3). -/
theorem pq_le (X1 : 0 < t - w) (X2 : 0 < w + r) (key : d ^ 2 * ((t - w) * (w + r)) = (1 + w ^ 2) * (1 + t ^ 2) * (1 + r ^ 2)) : (1 + t ^ 2) * (1 + r ^ 2) ≤ (d ^ 2) ^ 2 := by
  have i1 : (t - w) ^ 2 ≤ (1 + t ^ 2) * (1 + w ^ 2) := by have := sq_nonneg (1 + t * w); linarith
  have i2 : (w + r) ^ 2 ≤ (1 + r ^ 2) * (1 + w ^ 2) := by have := sq_nonneg (1 - r * w); linarith
  have i3 := mul_le_mul i1 i2 (sq_nonneg _) (by positivity)
  have i4 := mul_le_mul_of_nonneg_left i3 (sq_nonneg (d ^ 2))
  have e1 : (d ^ 2) ^ 2 * ((t - w) ^ 2 * (w + r) ^ 2) = ((1 + w ^ 2) * (1 + t ^ 2) * (1 + r ^ 2)) ^ 2 := by rw [← key]; ring
  refine le_of_mul_le_mul_left (?_ : (1 + w ^ 2) ^ 2 * ((1 + t ^ 2) * (1 + r ^ 2)) * _ ≤ (1 + w ^ 2) ^ 2 * ((1 + t ^ 2) * (1 + r ^ 2)) * _) (by positivity)
  rw [e1] at i4; linarith

theorem Pa.op (h : Pa t v w d e a c) (v0 : v < 0) (t0 : 0 < t) : Op t (-v) w d e a c := by
  obtain ⟨a0, c0, X0, -⟩ := h.basic
  obtain ⟨d0, e0, ha, hc, hw, -⟩ := id h
  have X1 : 0 < t - w := by
    by_contra n; have n := not_lt.1 n; have := mul_nonneg (neg_nonneg.2 n) (by linarith : 0 ≤ w - v); linarith
  have X2 : 0 < w - v := (mul_pos_iff_of_pos_left X1).1 X0
  have key' : d ^ 2 * ((t - w) * (w - v)) = (1 + w ^ 2) * (1 + t ^ 2) * (1 + v ^ 2) := by
    rw [← hw, show d ^ 2 = d * d by ring]; nth_rewrite 1 [← ha]; rw [← hc]; ring
  obtain ⟨r, rfl⟩ : ∃ r, v = -r := ⟨-v, by ring⟩
  have r0 : 0 < r := by linarith
  have key : d ^ 2 * ((t - w) * (w + r)) = (1 + w ^ 2) * (1 + t ^ 2) * (1 + r ^ 2) := by linarith
  have hc : c * (1 + r ^ 2) = d := by linarith
  have hw : a * c * ((t - w) * (w + r)) = 1 + w ^ 2 := by linarith
  have X2 : 0 < w + r := by linarith
  have pq' := pq_le X1 X2 key
  have m0 : 0 < 1 + t ^ 2 := by positivity
  have n0 : 0 < 1 + r ^ 2 := by positivity
  have V0 : 0 < 1 + d ^ 2 := by positivity
  have G0 : 0 < 1 + c * d := by positivity
  have t2 : 0 < t ^ 2 := by positivity
  have r2 : 0 < r ^ 2 := by positivity
  have tr0 := mul_pos t0 r0
  have rt : t * r < d ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (lt_of_lt_of_le ?_ pq'); linarith
  have cd : c < d := by have := mul_pos c0 r2; linarith
  have ad : a < d := by have := mul_pos a0 t2; linarith
  have GV : 1 + c * d < 1 + d ^ 2 := by have := mul_lt_mul_of_pos_right cd d0; linarith
  have hG : t * (1 + d ^ 2) ≤ r * (1 + c * d) := by
    by_contra n; exact h.cd_opp v0 t0 (by linarith) (by linarith) (by linarith) (by rw [neg_neg]; exact not_le.1 n)
  have tr : t < r := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + d ^ 2) < _ * (1 + d ^ 2)) V0.le
    have := mul_lt_mul_of_pos_left GV r0; linarith
  have t2r : t ^ 2 < r ^ 2 := by have := mul_lt_mul_of_pos_left tr t0; have := mul_lt_mul_of_pos_right tr r0; linarith
  have ca : c < a := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + r ^ 2) < _ * (1 + r ^ 2)) n0.le
    have := mul_lt_mul_of_pos_left t2r a0; linarith
  have PP : 0 < (1 - r * w) * (1 + t * w) := by
    have id1 : ((1 + d ^ 2 - t * r) * t - (1 + c * d) * (t + r)) * (1 + r ^ 2) * ((t - w) * (w + r)) = -(r * (1 + t ^ 2) * (1 + r ^ 2)) * ((1 - r * w) * (1 + t * w)) := by
      linear_combination r * (t * r - 1) * key - d * (t + r) * ((t - w) * (w + r)) * hc
    have i1 : 0 < (1 + c * d) * (t + r) - (1 + d ^ 2 - t * r) * t := by have := mul_pos G0 t0; have := mul_pos tr0 t0; linarith
    have i2 := mul_pos (mul_pos i1 n0) (mul_pos X1 X2)
    refine (mul_pos_iff_of_pos_left (by positivity : 0 < r * (1 + t ^ 2) * (1 + r ^ 2))).1 ?_
    linarith
  have P1 : 0 < 1 + t * w := by
    by_contra n
    have n := not_lt.1 n
    have w0 : w < 0 := by by_contra q; have := mul_nonneg t0.le (not_lt.1 q); linarith
    have := mul_pos r0 (neg_pos.2 w0)
    have := mul_nonneg (by linarith : 0 ≤ 1 - r * w) (neg_nonneg.2 n); linarith
  have P2 := (mul_pos_iff_of_pos_right P1).1 PP
  have pq : (1 + t ^ 2) * (1 + r ^ 2) < r ^ 2 * d ^ 2 := by
    have i1 := mul_le_mul_of_nonneg_left (by have := sq_nonneg (t - w - (w + r)); linarith : 4 * ((t - w) * (w + r)) ≤ (t + r) ^ 2) (sq_nonneg d)
    have i2 : 0 ≤ w ^ 2 * ((1 + t ^ 2) * (1 + r ^ 2)) := by positivity
    have i3 := mul_lt_mul_of_pos_left (by have := mul_lt_mul_of_pos_right tr r0; linarith : (t + r) ^ 2 < 4 * r ^ 2) (by positivity : 0 < d ^ 2)
    linarith
  rw [neg_neg]
  exact ⟨t0, r0, d0, e0, a0, c0, X1, X2, ha, hc, hw, hG, key, rt, tr, ca, ad, P1, P2, pq, pq'⟩

/-- `λ < 2a` for `λ = (G+rt)/(rG-t)` (064zs, section 4). -/
theorem Op.lam (h : Op t r w d e a c) : ∃ l, l * (r * (1 + c * d) - t) = 1 + c * d + r * t ∧ 0 < r * (1 + c * d) - t ∧ 0 < l ∧ 1 < r * l ∧ t < l ∧ l < 2 * a ∧ 0 < 1 + w * l ∧ w < l := by
  obtain ⟨t0, r0, d0, e0, a0, c0, X1, X2, ha, hc, hw, hG, key, rt, tr, ca, ad, P1, P2, pq, pq'⟩ := h
  have m0 : 0 < 1 + t ^ 2 := by positivity
  have n0 : 0 < 1 + r ^ 2 := by positivity
  have d2 : 0 < d ^ 2 := by positivity
  have G0 : 0 < 1 + c * d := by positivity
  have K1 : t * d ^ 2 ≤ r * (1 + c * d) - t := by linarith
  have K0 : 0 < r * (1 + c * d) - t := lt_of_lt_of_le (by positivity) K1
  obtain ⟨l, hl⟩ : ∃ l, l = (1 + c * d + r * t) / (r * (1 + c * d) - t) := ⟨_, rfl⟩
  have l1 : l * (r * (1 + c * d) - t) = 1 + c * d + r * t := by rw [hl]; exact div_mul_cancel₀ _ K0.ne'
  have l0 : 0 < l := by rw [hl]; positivity
  have l2 : (r * l - 1) * (r * (1 + c * d) - t) = t * (1 + r ^ 2) := by linear_combination r * l1
  have l3 : 0 < r * l - 1 := (mul_pos_iff_of_pos_right K0).1 (by rw [l2]; positivity)
  have AC : 0 < 1 + a * c - a * t * c * r := by
    refine (mul_pos_iff_of_pos_right (mul_pos X1 X2)).1 ?_
    have := mul_pos P1 P2
    have e1 : (1 + a * c - a * t * c * r) * ((t - w) * (w + r)) = (1 + t * w) * (1 - r * w) := by linear_combination (1 - t * r) * hw
    rw [e1]; exact this
  have l4 : t < l := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (r * (1 + c * d) - t) < _ * (r * (1 + c * d) - t)) K0.le
    have e1 : (1 + a * c - a * t * c * r) * (1 + t ^ 2) = 1 + c * d + r * t - t * (r * (1 + c * d) - t) := by linear_combination (c - t * c * r) * ha
    have := mul_pos AC m0; rw [l1]; linarith
  refine ⟨l, l1, K0, l0, by linarith, l4, ?_, ?_, by linarith⟩
  · have i1 : (r * l - 1) * d ^ 2 ≤ 1 + r ^ 2 := by
      refine le_of_mul_le_mul_left (?_ : t * _ ≤ t * _) t0
      have := mul_le_mul_of_nonneg_left K1 l3.le; linarith
    have pd : 1 + t ^ 2 ≤ d ^ 2 := by
      refine le_of_sq_le_sq (?_ : _ ≤ _) d2.le
      have := mul_lt_mul_of_pos_left (by have := mul_lt_mul_of_pos_left tr t0; have := mul_lt_mul_of_pos_right tr r0; linarith : 1 + t ^ 2 < 1 + r ^ 2) m0
      linarith
    have i2 : (1 + t ^ 2) * (d ^ 2 + (1 + r ^ 2)) < 2 * (r * d ^ 2) * d := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      generalize hp : 1 + t ^ 2 = p at *; generalize hq : 1 + r ^ 2 = q at *
      have rd : (2 * (r * d ^ 2) * d) ^ 2 = 4 * (r ^ 2 * d ^ 2) * (d ^ 2) ^ 2 := by ring
      rw [rd]
      generalize d ^ 2 = D at *
      have tq : p ≤ q := by rw [← hp, ← hq]; have := mul_lt_mul_of_pos_left tr t0; have := mul_lt_mul_of_pos_right tr r0; linarith
      have j1 := mul_le_mul_of_nonneg_left tq (by positivity : 0 ≤ p * D ^ 2)
      have j2 := mul_le_mul_of_nonneg_left pd (by positivity : 0 ≤ 2 * p * q * D)
      have j3 := mul_le_mul_of_nonneg_left pq' (by positivity : 0 ≤ p * q)
      have j4 := mul_lt_mul_of_pos_right pq (by positivity : 0 < 4 * D ^ 2)
      linarith
    refine lt_of_mul_lt_mul_right (?_ : _ * (r * d ^ 2 * (1 + t ^ 2)) < _ * (r * d ^ 2 * (1 + t ^ 2))) (by positivity)
    have e1 : 2 * a * (r * d ^ 2 * (1 + t ^ 2)) = 2 * (r * d ^ 2) * d := by linear_combination 2 * (r * d ^ 2) * ha
    have := mul_le_mul_of_nonneg_right i1 m0.le
    rw [e1]; linarith
  · refine (mul_pos_iff_of_pos_right (mul_pos X1 K0)).1 ?_
    have e1 : (1 + w * l) * ((t - w) * (r * (1 + c * d) - t)) = (1 + t * w) * (1 + t * w + r * (t - w)) := by
      have cdX : c * d * ((t - w) * (w + r)) = (1 + w ^ 2) * (1 + t ^ 2) := by
        refine mul_right_cancel₀ n0.ne' ?_; linear_combination d * ((t - w) * (w + r)) * hc + key
      linear_combination w * (t - w) * l1 + cdX
    rw [e1]; exact mul_pos P1 (by have := mul_pos r0 X1; linarith)

/-- **Drop E, B, C** with unequal intervals (064zs, section 4). -/
theorem Pa.ebc (h : Pa t (-r) w d e a c) (o : Op t r w d e a c) (ce : c * r * e < 1) : False := by
  obtain ⟨l, l1, K0, l0, l2, l3, l4, l5, l6⟩ := o.lam
  obtain ⟨t0, r0, d0, e0, a0, c0, X1, X2, ha, hc, hw, hG, key, rt, tr, ca, ad, P1, P2, pq, pq'⟩ := o
  obtain ⟨-, -, -, -, -, -, Y, y, F, t₀, q, ax, k, y0, y1, y2, y3, y4, -, fB, -⟩ := h
  obtain ⟨W, hW⟩ : ∃ W, W = 1 + e ^ 2 := ⟨_, rfl⟩
  have W0 : 0 < W := by rw [hW]; positivity
  have W2 : 2 * e ≤ W := by rw [hW]; have := sq_nonneg (e - 1); linarith
  have cr := mul_pos c0 r0
  have q0 : 0 < e + c * r := by positivity
  obtain ⟨κ₀, hκ⟩ : ∃ κ₀, κ₀ = W / (e + c * r) := ⟨_, rfl⟩
  have κ00 : 0 < κ₀ := by rw [hκ]; positivity
  have κq : κ₀ * (e + c * r) = W := by rw [hκ]; field_simp
  have G0 : 0 < 1 + c * d := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = a * (1 + c * d) - c * (1 + a * c - a * t * c * r) := ⟨_, rfl⟩
  have Qd : Q * d = a * c * (r + t) * (r * (1 + c * d) - t) := by rw [hQ]; linear_combination (-(a * c * d) - a) * hc + c * ha
  have Q0 : 0 < Q := (mul_pos_iff_of_pos_right d0).1 (by rw [Qd]; positivity)
  have Zd : a * t * (1 + c * d) + c * r * (1 + a * c - a * t * c * r) = l * Q := by
    refine mul_right_cancel₀ d0.ne' ?_
    linear_combination (-(a * c * t * d) - a * t) * hc - c * r * ha - l * Qd - a * c * (r + t) * l1
  have gE : (!₂[κ₀, κ₀ * c, -(κ₀ * c * r)] : E) = κ₀ • !₂[1, c, c * -r] := by rw [smv]; exact v3 (by ring) (by ring) (by ring)
  have pA : pj (!₂[κ₀, κ₀ * c, -(κ₀ * c * r)] : E) (y (q 0)) = (κ₀ ^ 2 * Q) • !₂[c * (r * l - 1), 1, l] := by
    rw [gE, UnequalIntervals.pjs, y0, pj3, smv, smv]
    refine v3 ?_ ?_ ?_
    · rw [hQ] at Zd ⊢; linear_combination κ₀ ^ 2 * c * r * Zd - κ₀ ^ 2 * a * c ^ 2 * (1 - t * r) * hc
    · rw [hQ]; linear_combination κ₀ ^ 2 * a * c * hc
    · linear_combination κ₀ ^ 2 * Zd + κ₀ ^ 2 * a * t * c * hc
  have pD : pj (!₂[κ₀, κ₀ * c, -(κ₀ * c * r)] : E) (y (q 3)) = (κ₀ ^ 2 * ((1 + c * d) * (c * r))) • !₂[0, r, 1] := by
    rw [gE, UnequalIntervals.pjs, y3, pj3, smv, smv]
    refine v3 ?_ ?_ ?_
    · linear_combination κ₀ ^ 2 * c * hc
    · linear_combination (κ₀ ^ 2 * d * c - κ₀ ^ 2 * (1 + c * d)) * hc
    · ring
  have two : ∀ p : Fin 5, p ≠ 4 → p ≠ 1 → p ≠ 2 → p = 0 ∨ p = 3 := by decide
  obtain ⟨U, hU⟩ : ∃ U, U = max (e / d) (max (e / a - t) (-(W * w))) := ⟨_, rfl⟩
  have U1 : e / d ≤ U := by rw [hU]; exact le_max_left _ _
  have U2 : e / a - t ≤ U := by rw [hU]; exact (le_max_left _ _).trans (le_max_right _ _)
  have U3 : -(W * w) ≤ U := by rw [hU]; exact (le_max_right _ _).trans (le_max_right _ _)
  have U0 : 0 < U := lt_of_lt_of_le (by positivity) U1
  have lU : l * U < W := by
    have i1 : l * e < 2 * a * e := mul_lt_mul_of_pos_right l4 e0
    have i2 := mul_le_mul_of_nonneg_left W2 a0.le
    rw [hU]; refine lt_max' ?_ (lt_max' ?_ ?_)
    · rw [mul_div_assoc', div_lt_iff₀ d0]; have := mul_lt_mul_of_pos_left ad W0; linarith
    · have : l * (e / a) < W := by rw [mul_div_assoc', div_lt_iff₀ a0]; linarith
      have := mul_pos l0 t0; linarith
    · have := mul_pos W0 l5; linarith
  have hh : 1 - e * ((1 - c * r * e) / (e + c * r)) = c * r * W / (e + c * r) := by rw [hW]; field_simp; ring
  have E3 : e * e + 0 * 0 + -1 * -1 = W := by rw [hW]; ring
  have E2 : (0 : ℝ) * 0 + 1 * 1 + 0 * 0 = 1 := by ring
  have WW : 0 < W * W := mul_pos W0 W0
  have s1 : 1 + e * e = W := by rw [hW]; ring
  have W1 : 1 < W := by rw [hW]; have := mul_pos e0 e0; linarith
  have lUW := mul_lt_mul_of_pos_left lU W0
  have i0 : W < W * W := by have := mul_lt_mul_of_pos_left W1 W0; linarith
  have Wl := mul_pos W0 l0
  refine UnequalIntervals.unequal k (m := 4) (n := 1) (o := 2) (by decide) (by decide) (by decide) (j := 1) (by decide) (e₁ := !₂[1, 0, e]) (e₂ := !₂[0, 1, 0]) (e₃ := !₂[e, 0, -1])
    (nz (Or.inl one_ne_zero)) (nz (Or.inr (Or.inl one_ne_zero))) (nz (Or.inl e0.ne')) (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring)
    (γ₁ := 1) (γ₂ := 1 / W) (γ₃ := (e + c * r) / W) (s := e) (t := (1 - c * r * e) / (e + c * r)) (h := c * W / (e + c * r)) (σ := e) (a := l) (b := W * l) (c := U) (d := U) one_ne_zero (by positivity) (by positivity)
    (by rw [y4, one_smul]) (by rw [y1, smv, ad3, smv]; exact v3 (by rw [hW]; field_simp) (by ring) (by ring)) (g := !₂[κ₀, κ₀ * c, -(κ₀ * c * r)]) ?_ (by rw [y2, smv, hκ]; exact v3 (by field_simp) (by field_simp) (by field_simp))
    (by rw [ip3, ip3]; ring) e0.le (div_nonneg (by linarith) q0.le) (by positivity) ?_ l0.le U0.le U0.le ?_ ?_ ?_ ?_ ?_ !₂[0, 1, w] fB (by rw [ip3]; norm_num)
    (Or.inr ⟨by rw [ip3, ip3]; ring, ?_, ?_⟩) (fun p h1' h0' h4' => ?_) fun p s h1' h0' h4' r1 r0' r4 pr => ?_
  · rw [smv, smv, ad3, ad3, hκ, hW]; exact v3 (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)
  · have : 0 < c * r * W / (e + c * r) := by positivity
    linarith
  · rw [hh, s1]
    have e1 : c * W / (e + c * r) * W = c * W * W / (e + c * r) * 1 := by ring
    have e2 : W * l * (c * r * W / (e + c * r)) = c * W * W / (e + c * r) * (r * l) := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left l2.le (by positivity)
  · rw [ip3, ip3, E2, E3]; linarith
  · rw [ip3, ip3, E2, E3, s1]; linarith
  · rw [ip3, ip3, E2, E3, s1]; linarith
  · rw [ip3, ip3, E2, E3, s1]; linarith
  · rw [ip3, ip3, ip3]; have := mul_le_mul_of_nonneg_left l6.le W0.le; have := mul_lt_mul_of_pos_left (by linarith : w < l) W0; rw [hW] at this ⊢; linarith
  · rw [ip3, ip3, ip3]; rw [hW] at U3; linarith
  · rcases two p h1' h0' h4' with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [y0]
        exact inF' 1 a (e - a * t) (1 + e * (a * t)) (e / a - t) (-(t * W)) one_ne_zero a0.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by field_simp) (by rw [hW]; ring)
          (by have := div_pos e0 a0; linarith) U2 (by have := mul_lt_mul_of_pos_left l3 W0; linarith) (by have := mul_pos t0 W0; linarith)
      · rw [pA]
        have i1 : c * r * e * l < 1 * l := mul_lt_mul_of_pos_right ce l0
        have i2 := mul_pos e0 c0
        have i3 := mul_pos i2 (sub_pos.2 l2)
        exact inF' (κ₀ ^ 2 * Q) 1 (e * (c * (r * l - 1)) - l) (c * (r * l - 1) + e * l) (e * (c * (r * l - 1)) - l) (-(W * l)) (by positivity) one_ne_zero (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by ring) (by rw [hW]; ring)
          (by linarith) (by linarith) le_rfl (by linarith)
    · refine ⟨?_, ?_⟩
      · rw [y3]
        exact inF' 1 d e 1 (e / d) 0 one_ne_zero d0.ne' (by rw [ip3]; ring) (by rw [ip3]; ring) (by rw [ip3]; ring) (by field_simp) (by ring)
          (by have := div_pos e0 d0; linarith) U1 (by linarith) U0.le
      · rw [pD]
        have i1 : 1 / r ≤ l := by rw [div_le_iff₀ r0]; linarith
        have i2 : 0 < 1 / r := by positivity
        have i3 := mul_le_mul_of_nonneg_left i1 W0.le
        have i4 := mul_pos W0 i2
        exact inF' (κ₀ ^ 2 * ((1 + c * d) * (c * r))) r (-1) e (-(1 / r)) (-(W * (1 / r))) (by positivity) r0.ne' (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by rw [smv, ip3]; ring) (by field_simp) (by rw [hW]; field_simp; ring)
          (by linarith) (by linarith) (by linarith) (by linarith)
  · rcases two p h1' h0' h4' with rfl | rfl <;> rcases two s r1 r0' r4 with rfl | rfl
    · exact (lt_irrefl _ pr).elim
    · rw [pA, pD, y3]; simp only [smv, ip3]
      have i1 := mul_pos c0 (sub_pos.2 l2)
      have i3 : 0 < (κ₀ ^ 2 * Q) ^ 2 * (κ₀ ^ 2 * ((1 + c * d) * (c * r))) * (r * (c * (r * l - 1) + d)) := by positivity
      refine lt_of_lt_of_eq i3 (by ring)
    · exact absurd pr (by decide)
    · exact (lt_irrefl _ pr).elim

end SamePairTwice
