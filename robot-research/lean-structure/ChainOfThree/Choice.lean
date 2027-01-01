import ChainOfThree.Negative

/-! # Type 6: the endpoints of section 6, and the theorem -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace ChainOfThree

/-- A fractional linear function with nonnegative determinant increases. -/
theorem sl {n1 n0 d1 d0 P q : ℝ} (hP : P * (d1 * q + d0) = n1 * q + n0) (dq : 0 < d1 * q + d0) (det : 0 ≤ n1 * d0 - n0 * d1) (q' : ℝ) :
    (q ≤ q' → P * (d1 * q' + d0) ≤ n1 * q' + n0) ∧ (q' ≤ q → n1 * q' + n0 ≤ P * (d1 * q' + d0)) := by
  have e : (n1 * q' + n0 - P * (d1 * q' + d0)) * (d1 * q + d0) = (n1 * d0 - n0 * d1) * (q' - q) := by linear_combination (-(d1 * q' + d0)) * hP
  constructor <;> intro h
  · have := mul_nonneg det (sub_nonneg.2 h); rw [← e] at this
    have := nonneg_of_mul_nonneg_left this dq; linarith
  · have := mul_nonneg det (sub_nonneg.2 h)
    have : 0 ≤ (P * (d1 * q' + d0) - (n1 * q' + n0)) * (d1 * q + d0) := by linarith
    have := nonneg_of_mul_nonneg_left this dq; linarith

/-- The denominator of `L(R_E)`: `Δ(h) > 0`. -/
theorem delta {p r s u h K : ℝ} (rs : r * s = p) (hK : K = 1 - p ^ 2) (p0 : 0 < p) (p3 : p ≤ 1 / 3) (r0 : 0 < r) (s0 : 0 < s) (u0 : 0 < u) (i0 : s < (1 + s ^ 2) * u) (h4 : s * h < r * u)
    (h6 : 1 / 2 < r → s * (1 + s ^ 2) < K * u ∧ h * (r * (1 + K * u ^ 2) - p * u) ≤ 1 + u ^ 2) :
    0 < ((1 + s ^ 2) * (1 + r ^ 2) + K) * (K * (1 + u ^ 2) * u - p * h) - K * ((1 + s ^ 2) * u - s) * (1 + u ^ 2 + p * u * h) := by
  have p2 : p ^ 2 ≤ 1 / 9 := by have := mul_le_mul p3 p3 p0.le (by norm_num); linarith
  have K0 : 0 < K := by linarith
  have i1 := sub_pos.2 i0
  obtain ⟨β, hβ⟩ : ∃ β, β = p * ((1 + s ^ 2) * (1 + r ^ 2) + K) + K * ((1 + s ^ 2) * u - s) * (p * u) := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; positivity
  rcases le_or_gt r (1 / 2) with c | c
  · have r2 : r ^ 2 ≤ 1 / 4 := by have := mul_le_mul c c r0.le (by norm_num); linarith
    have r4 : r ^ 4 ≤ 1 / 16 := by have := mul_le_mul r2 r2 (by positivity) (by norm_num); linarith
    have rp : r ^ 2 * p ^ 2 ≤ 1 / 36 := by have := mul_le_mul r2 p2 (by positivity) (by norm_num); linarith
    have j1 := mul_lt_mul_of_pos_left h4 β0
    have j2 : 0 < s * (K ^ 2 * u ^ 3 + K * s * (1 + r ^ 2) * u ^ 2 + (1 - r ^ 2 - 2 * p ^ 2 - r ^ 2 * p ^ 2 - r ^ 4) * u + K * s) := by
      have : 0 < (1 - r ^ 2 - 2 * p ^ 2 - r ^ 2 * p ^ 2 - r ^ 4) * u := mul_pos (by linarith) u0
      positivity
    refine (mul_pos_iff_of_pos_left s0).1 ?_
    have e : s * (((1 + s ^ 2) * (1 + r ^ 2) + K) * (K * (1 + u ^ 2) * u - p * h) - K * ((1 + s ^ 2) * u - s) * (1 + u ^ 2 + p * u * h)) =
        s * (K ^ 2 * u ^ 3 + K * s * (1 + r ^ 2) * u ^ 2 + (1 - r ^ 2 - 2 * p ^ 2 - r ^ 2 * p ^ 2 - r ^ 4) * u + K * s) + (β * (r * u) - β * (s * h)) := by
      rw [hβ, hK, ← rs]; ring
    rw [e]; linarith
  · obtain ⟨h5, h6⟩ := h6 c
    have j0 : 0 < 1 + K * u ^ 2 - s * u := by
      have := mul_lt_mul_of_pos_right h5 u0; have : 0 < s ^ 3 * u := by positivity
      linarith
    have j1 := mul_le_mul_of_nonneg_left h6 β0.le
    have j2 : 0 < r * ((1 + u ^ 2) * (1 + r ^ 2) * (1 + K * u ^ 2) * (K * u - s * (1 + s ^ 2))) := mul_pos r0 (mul_pos (by positivity) (by linarith))
    refine (mul_pos_iff_of_pos_left (mul_pos r0 j0)).1 ?_
    have e : r * (1 + K * u ^ 2 - s * u) * (((1 + s ^ 2) * (1 + r ^ 2) + K) * (K * (1 + u ^ 2) * u - p * h) - K * ((1 + s ^ 2) * u - s) * (1 + u ^ 2 + p * u * h)) =
        r * ((1 + u ^ 2) * (1 + r ^ 2) * (1 + K * u ^ 2) * (K * u - s * (1 + s ^ 2))) + (β * (1 + u ^ 2) - β * (h * (r * (1 + K * u ^ 2) - p * u))) := by
      rw [hβ, hK, ← rs]; ring
    rw [e]; linarith

/-- **The upper endpoints of section 6**: `R` and `Q`.  Here `t = k e`, `c = b e`. -/
theorem upper {p r s u h K B t c z : ℝ} (rs : r * s = p) (hK : K = 1 - p ^ 2) (p0 : 0 < p) (p3 : p ≤ 1 / 3) (r0 : 0 < r) (s0 : 0 < s) (u0 : 0 < u) (i0 : s < (1 + s ^ 2) * u) (h4 : s * h < r * u)
    (h6 : 1 / 2 < r → s * (1 + s ^ 2) < K * u ∧ h * (r * (1 + K * u ^ 2) - p * u) ≤ 1 + u ^ 2)
    (B0 : 0 < B) (hB : B * K = r ^ 2 * (1 + s ^ 2) ^ 2) (ht : t = h + p * u) (t0 : 0 < t) (hc : c * K = r * (1 + s ^ 2) * t) (z0 : 0 < z) (hz : z * ((1 + s ^ 2) * u - s) = 1) :
    0 < (1 + K * u ^ 2) * u - p * t ∧ 0 < u * (1 + B) + s - s * c ∧ ∃ R Q, 1 ≤ R * (K * u) ∧ 1 + K * u ^ 2 + p * t * u ≤ R * ((1 + K * u ^ 2) * u - p * t) ∧
      0 < s * (1 + B + (1 + s ^ 2)) + s * (s - (1 + s ^ 2) * u) * R ∧ s ≤ Q ∧ z ≤ Q ∧ R ≤ Q ∧
      -1 + (s * B + s ^ 3 + (1 + s ^ 2) * u) * R ≤ Q * (s * (1 + B + (1 + s ^ 2)) + s * (s - (1 + s ^ 2) * u) * R) ∧
      B + s ^ 2 + c + s * u ≤ Q * (u * (1 + B) + s - s * c) ∧ 0 < (z - s) * (Q - s) + B * (1 + z * Q) := by
  have De := delta rs hK p0 p3 r0 s0 u0 i0 h4 h6
  have p2 : p ^ 2 ≤ 1 / 9 := by have := mul_le_mul p3 p3 p0.le (by norm_num); linarith
  have K0 : 0 < K := by linarith
  have V0 : 0 < 1 + s ^ 2 := by positivity
  have i1 := sub_pos.2 i0
  have rV : 0 < r * (1 + s ^ 2) := by positivity
  have eE : K * (1 + u ^ 2) * u - p * h = (1 + K * u ^ 2) * u - p * t := by rw [ht, hK]; ring
  have eN : 1 + u ^ 2 + p * u * h = 1 + K * u ^ 2 + p * t * u := by rw [ht, hK]; ring
  rw [eE, eN] at De
  obtain ⟨dE, hdE⟩ : ∃ x, x = (1 + K * u ^ 2) * u - p * t := ⟨_, rfl⟩
  obtain ⟨nE, hnE⟩ : ∃ x, x = 1 + K * u ^ 2 + p * t * u := ⟨_, rfl⟩
  have nE0 : 0 < nE := by rw [hnE]; positivity
  rw [← hdE, ← hnE] at De ⊢
  have dE0 : 0 < dE := by
    have := mul_pos (mul_pos K0 i1) nE0
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < (1 + s ^ 2) * (1 + r ^ 2) + K)).1 (by linarith)
  have eK : K * (1 + B + (1 + s ^ 2)) = (1 + s ^ 2) * (1 + r ^ 2) + K := by
    have : K * (1 + B + (1 + s ^ 2)) = B * K + K * (1 + s ^ 2) + K := by ring
    rw [this, hB, hK, ← rs]; ring
  have st : s * t < r * (1 + s ^ 2) * u := by rw [ht, ← rs]; linarith
  have dw0 : 0 < u * (1 + B) + s - s * c := by
    refine (mul_pos_iff_of_pos_left K0).1 ?_
    have e : K * (u * (1 + B) + s - s * c) = K * u + K * s + u * (B * K) - s * (c * K) := by ring
    rw [e, hB, hc]; have := mul_lt_mul_of_pos_left st rV; have := mul_pos K0 u0; have := mul_pos K0 s0; linarith
  refine ⟨dE0, dw0, ?_⟩
  have key : 0 < B * (u + z) + c * (z - s) := by
    refine (mul_pos_iff_of_pos_left K0).1 ?_
    have e : K * (B * (u + z) + c * (z - s)) = (B * K) * (u + z) + (c * K) * (z - s) := by ring
    have e2 : r ^ 2 * (1 + s ^ 2) ^ 2 * (u + z) + r * (1 + s ^ 2) * t * (z - s) = r * (1 + s ^ 2) * (r * (1 + s ^ 2) * u - s * t + r * (1 + s ^ 2) * z + t * z) := by ring
    rw [e, hB, hc, e2]
    have := mul_pos rV z0; have := mul_pos t0 z0
    exact mul_pos rV (by linarith)
  -- `s DA(R)`
  have DA : ∃ R, 1 ≤ R * (K * u) ∧ nE ≤ R * dE ∧ 0 < s * (1 + B + (1 + s ^ 2)) + s * (s - (1 + s ^ 2) * u) * R ∧ 0 < (z - s) * ((1 + s ^ 2) * (u * R - 1)) + s * B * (1 + z * R) := by
    have Ku := mul_pos K0 u0
    have h1 : 1 / (K * u) * (K * u) = 1 := by field_simp
    have h2 : nE / dE * dE = nE := by field_simp
    have a1 : 0 < s * (1 + B + (1 + s ^ 2)) + s * (s - (1 + s ^ 2) * u) * (1 / (K * u)) := by
      refine (mul_pos_iff_of_pos_right Ku).1 ?_
      have e : (s * (1 + B + (1 + s ^ 2)) + s * (s - (1 + s ^ 2) * u) * (1 / (K * u))) * (K * u) = s * (u * (K * (1 + B + (1 + s ^ 2))) + (s - (1 + s ^ 2) * u)) := by linear_combination (s * (s - (1 + s ^ 2) * u)) * h1
      have e2 : u * ((1 + s ^ 2) * (1 + r ^ 2) + K) + (s - (1 + s ^ 2) * u) = u * (1 + r ^ 2) + s := by rw [hK, ← rs]; ring
      rw [e, eK, e2]; positivity
    have a2 : 0 < s * (1 + B + (1 + s ^ 2)) + s * (s - (1 + s ^ 2) * u) * (nE / dE) := by
      refine (mul_pos_iff_of_pos_right (mul_pos K0 dE0)).1 ?_
      have e : (s * (1 + B + (1 + s ^ 2)) + s * (s - (1 + s ^ 2) * u) * (nE / dE)) * (K * dE) = s * ((K * (1 + B + (1 + s ^ 2))) * dE - K * ((1 + s ^ 2) * u - s) * nE) := by linear_combination (K * s * (s - (1 + s ^ 2) * u)) * h2
      rw [e, eK]; exact mul_pos s0 De
    have b1 : 0 < (z - s) * ((1 + s ^ 2) * (u * (1 / (K * u)) - 1)) + s * B * (1 + z * (1 / (K * u))) := by
      refine (mul_pos_iff_of_pos_right K0).1 ?_
      have x0 : 0 < 1 / (K * u) := by positivity
      have e : ((z - s) * ((1 + s ^ 2) * (u * (1 / (K * u)) - 1)) + s * B * (1 + z * (1 / (K * u)))) * K = (z - s) * ((1 + s ^ 2) * (1 - K)) + s * (B * K) * (1 + z * (1 / (K * u))) := by linear_combination ((z - s) * (1 + s ^ 2)) * h1
      have e2 : (z - s) * ((1 + s ^ 2) * (1 - K)) + s * (r ^ 2 * (1 + s ^ 2) ^ 2) * (1 + z * (1 / (K * u))) = z * ((1 + s ^ 2) * p ^ 2) + s * (r ^ 2 * (1 + s ^ 2)) + s * (r ^ 2 * (1 + s ^ 2) ^ 2) * (z * (1 / (K * u))) := by rw [hK, ← rs]; ring
      rw [e, hB, e2]; positivity
    have b2 : 0 < (z - s) * ((1 + s ^ 2) * (u * (nE / dE) - 1)) + s * B * (1 + z * (nE / dE)) := by
      refine (mul_pos_iff_of_pos_right (mul_pos K0 dE0)).1 ?_
      have e : ((z - s) * ((1 + s ^ 2) * (u * (nE / dE) - 1)) + s * B * (1 + z * (nE / dE))) * (K * dE) = (z - s) * ((1 + s ^ 2) * (u * nE - dE)) * K + s * (B * K) * (dE + z * nE) := by linear_combination (K * ((z - s) * (1 + s ^ 2) * u + s * B * z)) * h2
      have e2 : (z - s) * ((1 + s ^ 2) * (u * nE - dE)) * K + s * (r ^ 2 * (1 + s ^ 2) ^ 2) * (dE + z * nE) = s * (1 + K * u ^ 2) * ((r ^ 2 * (1 + s ^ 2) ^ 2) * (u + z) + (r * (1 + s ^ 2) * t) * (z - s)) := by
        rw [hdE, hnE, hK, ← rs]; linear_combination (r * s * (1 + s ^ 2) * t * (s * r ^ 2)) * hz
      have e3 : (r ^ 2 * (1 + s ^ 2) ^ 2) * (u + z) + (r * (1 + s ^ 2) * t) * (z - s) = K * (B * (u + z) + c * (z - s)) := by rw [← hB, ← hc]; ring
      rw [e, hB, e2, e3]; positivity
    rcases le_total (1 / (K * u)) (nE / dE) with w | w
    · exact ⟨nE / dE, by have := mul_le_mul_of_nonneg_right w Ku.le; linarith, h2.ge, a2, b2⟩
    · exact ⟨1 / (K * u), h1.ge, by have := mul_le_mul_of_nonneg_right w dE0.le; linarith, a1, b1⟩
  obtain ⟨R, R1, R2, R3, R4⟩ := DA
  obtain ⟨dL, hdL⟩ : ∃ x, x = s * (1 + B + (1 + s ^ 2)) + s * (s - (1 + s ^ 2) * u) * R := ⟨_, rfl⟩
  obtain ⟨nL, hnL⟩ : ∃ x, x = -1 + (s * B + s ^ 3 + (1 + s ^ 2) * u) * R := ⟨_, rfl⟩
  rw [← hdL] at R3
  refine ⟨R, ?_⟩
  simp only [← hdL, ← hnL]
  obtain ⟨L, hL⟩ : ∃ L, L * dL = nL := ⟨_, div_mul_cancel₀ _ R3.ne'⟩
  obtain ⟨w, hw⟩ : ∃ w, w * (u * (1 + B) + s - s * c) = B + s ^ 2 + c + s * u := ⟨_, div_mul_cancel₀ _ dw0.ne'⟩
  have W1 : 0 < (z - s) * (s - s) + B * (1 + z * s) := by rw [sub_self, mul_zero]; positivity
  have W2 : 0 < (z - s) * (z - s) + B * (1 + z * z) := by have := mul_self_nonneg (z - s); positivity
  have W3 : s ≤ R → 0 < (z - s) * (R - s) + B * (1 + z * R) := fun c => by
    have R0 : 0 < R := by linarith
    rcases le_total s z with v | v
    · have := mul_nonneg (sub_nonneg.2 v) (sub_nonneg.2 c); positivity
    · refine (mul_pos_iff_of_pos_left s0).1 ?_
      have i2 : 1 ≤ R * ((1 + s ^ 2) * u - s) := by have := mul_le_mul_of_nonneg_right (v.trans c) i1.le; linarith
      have := mul_nonneg (sub_nonneg.2 v) (sub_nonneg.2 i2)
      linarith
  have W4 : 0 < (z - s) * (L - s) + B * (1 + z * L) := by
    refine (mul_pos_iff_of_pos_right R3).1 ?_
    have e : ((z - s) * (L - s) + B * (1 + z * L)) * dL = (z - s) * (nL - s * dL) + B * (dL + z * nL) := by rw [← hL]; ring
    have e2 : (z - s) * (nL - s * dL) + B * (dL + z * nL) = (1 + B + s ^ 2) * ((z - s) * ((1 + s ^ 2) * (u * R - 1)) + s * B * (1 + z * R)) := by
      rw [hdL, hnL]; ring
    rw [e, e2]; exact mul_pos (by positivity) R4
  have W5 : 0 < (z - s) * (w - s) + B * (1 + z * w) := by
    refine (mul_pos_iff_of_pos_right dw0).1 ?_
    have e : ((z - s) * (w - s) + B * (1 + z * w)) * (u * (1 + B) + s - s * c) = (1 + B + s ^ 2) * (B * (u + z) + c * (z - s)) := by linear_combination (z - s + B * z) * hw
    rw [e]; exact mul_pos (by positivity) key
  obtain ⟨Q, q1, q2, q3, q4, q5, q6⟩ : ∃ Q, s ≤ Q ∧ z ≤ Q ∧ R ≤ Q ∧ L ≤ Q ∧ w ≤ Q ∧ (Q = s ∨ Q = z ∨ Q = R ∨ Q = L ∨ Q = w) := by
    refine ⟨max s (max z (max R (max L w))), by simp, by simp, by simp, by simp, by simp, ?_⟩
    rcases max_choice s (max z (max R (max L w))) with c | c <;> rw [c]
    · simp
    · rcases max_choice z (max R (max L w)) with c | c <;> rw [c]
      · simp
      · rcases max_choice R (max L w) with c | c <;> rw [c]
        · simp
        · rcases max_choice L w with c | c <;> rw [c] <;> simp
  refine ⟨Q, R1, R2, R3, q1, q2, q3, ?_, ?_, ?_⟩
  · rw [← hL]; exact mul_le_mul_of_nonneg_right q4 R3.le
  · rw [← hw]; exact mul_le_mul_of_nonneg_right q5 dw0.le
  · rcases q6 with e | e | e | e | e
    · rw [e]; exact W1
    · rw [e]; exact W2
    · rw [e]; exact W3 (by linarith)
    · rw [e]; exact W4
    · rw [e]; exact W5

set_option maxHeartbeats 1000000 in
/-- **Type 6, negative `y`, under (4), (5), (6).** -/
theorem Bch.negative {p k a r s t u h : ℝ} (H : Bch p k a r s t (-u) h) (u0 : 0 < u) (e0 : -(p * u) < h) : False := by
  obtain ⟨h4, h5, h6⟩ := H.left u0 e0
  have n := H.num
  have C := H.toC
  have p0 := n.p0; have k0 := n.k0; have r0 := n.r0; have s0 := n.s0; have rs := n.rs; have pk := n.pk; have p3 := n.p3
  have b0 := n.swap.a0; have bk := n.swap.ak; have T0 := n.swap.t0
  obtain ⟨b, hb⟩ : ∃ b, b = a * p + r * k := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 1 / (p * t) := ⟨_, rfl⟩
  rw [← hb] at C b0 bk; rw [← hT] at C T0
  obtain ⟨K, hk⟩ : ∃ K, K = k ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hb2⟩ : ∃ B, B = b ^ 2 := ⟨_, rfl⟩
  have hK : K = 1 - p ^ 2 := by rw [hk]; linarith
  have K0 : 0 < K := by rw [hk]; positivity
  have K1 : K < 1 := by have := pow_pos p0 2; linarith
  have B0 : 0 < B := by rw [hb2]; positivity
  have hB : B * K = r ^ 2 * (1 + s ^ 2) ^ 2 := by rw [hb2, hk, ← mul_pow, bk]; ring
  have V0 : 0 < 1 + s ^ 2 := by positivity
  obtain ⟨e, ke⟩ : ∃ e, k * e = h + p * u := ⟨(h + p * u) / k, by field_simp⟩
  have t0 : 0 < k * e := by rw [ke]; linarith
  have e0' : 0 < e := (mul_pos_iff_of_pos_left k0).1 t0
  have hc : b * e * K = r * (1 + s ^ 2) * (k * e) := by rw [hk, ← bk]; ring
  have i1 : 0 < (1 + s ^ 2) * u - s := by linarith
  obtain ⟨z, hz, z0⟩ : ∃ z, z * ((1 + s ^ 2) * u - s) = 1 ∧ 0 < z := ⟨_, one_div_mul_cancel i1.ne', by positivity⟩
  have h6' : 1 / 2 < r → s * (1 + s ^ 2) < K * u ∧ h * (r * (1 + K * u ^ 2) - p * u) ≤ 1 + u ^ 2 := fun q => by
    have := h6 q; rw [mul_pow, ← hk] at this; exact this
  obtain ⟨dE0, dw0, R, Q, R1, R2, R3, sQ, zQ, RQ, LQ, wQ, WQ⟩ := upper rs hK p0 (by linarith) r0 s0 u0 h5 h4 h6' B0 hB ke t0 hc z0 hz
  have Q0 : 0 < Q := by linarith
  have Ku := mul_pos K0 u0
  have uQ : 1 ≤ Q * u := by
    have j1 := mul_le_mul_of_nonneg_right RQ Ku.le
    have j2 := mul_lt_mul_of_pos_right K1 (mul_pos Q0 u0); linarith
  -- the lower endpoint in the plane of `C`
  obtain ⟨l, l0, lQ, hf⟩ : ∃ l, l ≤ 0 ∧ 0 < 1 + l * Q ∧ (T ≤ Q ∨ l ≤ -(1 / T)) := by
    rcases le_or_gt T Q with q | q
    · exact ⟨0, le_rfl, by linarith, Or.inl q⟩
    · have j : 1 / T * T = 1 := by field_simp
      have j0 : 0 < 1 / T := by positivity
      exact ⟨-(1 / T), by linarith, by have := mul_lt_mul_of_pos_left q j0; linarith, Or.inr le_rfl⟩
  have lu : -u < l := by
    by_contra q; have := mul_le_mul_of_nonneg_right (not_lt.1 q) Q0.le; linarith
  have sl' : 0 < 1 + s * l := by have := mul_nonneg (neg_nonneg.2 l0) (sub_nonneg.2 sQ); linarith
  have sq : ∀ q, l ≤ q → 0 < 1 + s * q := fun q h => by have := mul_le_mul_of_nonneg_left h s0.le; linarith
  have il : 0 < (1 + s ^ 2) * u - s + l := by
    have j1 := mul_nonneg (neg_nonneg.2 l0) (sub_nonneg.2 zQ)
    have j2 := mul_pos i1 (by linarith : 0 < 1 + l * z)
    have : ((1 + s ^ 2) * u - s) * (1 + l * z) = (1 + s ^ 2) * u - s + l := by linear_combination l * hz
    linarith
  -- `F`
  have dF : ∀ q, l ≤ q → 0 < s * q + (1 + B) := fun q h => by have := sq q h; linarith
  obtain ⟨f, hF⟩ : ∃ f, f * (s * l + (1 + B)) = (B + s ^ 2) * l + s := ⟨_, div_mul_cancel₀ _ (dF l le_rfl).ne'⟩
  have detF : 0 ≤ (B + s ^ 2) * (1 + B) - s * s := by
    have : 0 ≤ B * (1 + B + s ^ 2) := by positivity
    linarith
  have Fs : f ≤ s := by
    refine le_of_mul_le_mul_right (?_ : _ * _ ≤ _ * _) (dF l le_rfl); rw [hF]
    have := mul_nonneg B0.le (by linarith : 0 ≤ s - l); linarith
  have Fl : l ≤ f := by
    refine le_of_mul_le_mul_right (?_ : _ * _ ≤ _ * _) (dF l le_rfl); rw [hF]
    have := mul_nonneg (by linarith : 0 ≤ s - l) sl'.le; linarith
  obtain ⟨m, mz, mF, ml, wA⟩ : ∃ m, m ≤ z ∧ m ≤ f ∧ l ≤ m ∧ 0 < (m - s) * (Q - s) + B * (1 + m * Q) := by
    rcases le_total z f with q | q
    · exact ⟨z, le_rfl, q, by linarith, WQ⟩
    · refine ⟨f, q, le_rfl, Fl, (mul_pos_iff_of_pos_right (dF l le_rfl)).1 ?_⟩
      have e : ((f - s) * (Q - s) + B * (1 + f * Q)) * (s * l + (1 + B)) = B * (1 + B + s ^ 2) * (1 + l * Q) := by linear_combination (Q - s + B * Q) * hF
      rw [e]; positivity
  -- `P`
  obtain ⟨n1, hn1⟩ : ∃ x, x = 1 + s ^ 2 + s * K * u := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ x, x = K * ((1 + s ^ 2) * u - s) := ⟨_, rfl⟩
  obtain ⟨d0, hd0⟩ : ∃ x, x = (1 + s ^ 2) * (p ^ 2 + K * u ^ 2) + s ^ 2 * K := ⟨_, rfl⟩
  have d10 : 0 < d1 := by rw [hd1]; exact mul_pos K0 i1
  have dP : ∀ q, -u < q → 0 < d1 * q + d0 := fun q h => by
    have := mul_lt_mul_of_pos_left h d10
    have e : d1 * -u + d0 = (1 + s ^ 2) * p ^ 2 + s ^ 2 * K + s * (K * u) := by rw [hd1, hd0]; ring
    have : 0 < (1 + s ^ 2) * p ^ 2 + s ^ 2 * K + s * (K * u) := by positivity
    linarith
  have detP : 0 ≤ n1 * d0 - K * u * d1 := by
    have e : n1 * d0 - K * u * d1 = (1 + s ^ 2) * ((1 + s ^ 2) * p ^ 2 + s ^ 2 * K) + K * u ^ 2 * ((1 + s ^ 2) * (1 + s ^ 2 - K)) + s * K * u * ((1 + s ^ 2) * (p ^ 2 + K * u ^ 2) + s ^ 2 * K) + s * K ^ 2 * u := by
      rw [hn1, hd0, hd1]; ring
    have : 0 < 1 + s ^ 2 - K := by have := pow_pos s0 2; linarith
    rw [e]; positivity
  have mu : -u < m := by linarith
  have Qu : -u < Q := by linarith
  obtain ⟨Dl, hDl⟩ : ∃ x, x * (d1 * m + d0) = n1 * m + K * u := ⟨_, div_mul_cancel₀ _ (dP m mu).ne'⟩
  obtain ⟨D, hD⟩ : ∃ x, x * (d1 * Q + d0) = n1 * Q + K * u := ⟨_, div_mul_cancel₀ _ (dP Q Qu).ne'⟩
  have Pz : ∀ q, n1 * q + K * u - z * (d1 * q + d0) = (1 + s ^ 2 + s * K * u - K) * (q - z) := fun q => by
    rw [hn1, hd1, hd0, hK]; linear_combination (-((1 - p ^ 2) * (q + u))) * hz
  have Pq : ∀ q, n1 * q + K * u - q * (d1 * q + d0) = K * (q + u) * ((1 + s ^ 2) * u - s) * (z - q) := fun q => by
    rw [hn1, hd1, hd0, hK]; linear_combination (-((1 - p ^ 2) * (q + u))) * hz
  have cz0 : 0 < s ^ 2 + s * K * u := by positivity
  have cz : 0 < 1 + s ^ 2 + s * K * u - K := by linarith
  have Dl1 : m ≤ Dl := by
    refine le_of_mul_le_mul_right (?_ : _ * _ ≤ _ * _) (dP m mu); rw [hDl]
    have := Pq m; have := mul_nonneg (mul_nonneg (mul_nonneg K0.le (by linarith : 0 ≤ m + u)) i1.le) (sub_nonneg.2 mz); linarith
  have Dl2 : Dl ≤ z := by
    refine le_of_mul_le_mul_right (?_ : _ * _ ≤ _ * _) (dP m mu); rw [hDl]
    have := Pz m; have := mul_nonneg cz.le (sub_nonneg.2 mz); linarith
  have D1 : D ≤ Q := by
    refine le_of_mul_le_mul_right (?_ : _ * _ ≤ _ * _) (dP Q Qu); rw [hD]
    have := Pq Q; have := mul_nonneg (mul_nonneg (mul_nonneg K0.le (by linarith : 0 ≤ Q + u)) i1.le) (sub_nonneg.2 zQ); linarith
  have D2 : z ≤ D := by
    refine le_of_mul_le_mul_right (?_ : _ * _ ≤ _ * _) (dP Q Qu); rw [hD]
    have := Pz Q; have := mul_nonneg cz.le (sub_nonneg.2 zQ); linarith
  -- the return to `A`
  obtain ⟨A1, hA1⟩ : ∃ x, x = s * (1 + B + (1 + s ^ 2)) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ x, x = s * ((1 + s ^ 2) * u - s) := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ x, x = s * B + s ^ 3 + (1 + s ^ 2) * u := ⟨_, rfl⟩
  have A20 : 0 < A2 := by rw [hA2]; exact mul_pos s0 i1
  have R3' : 0 < A1 - A2 * R := by rw [hA1, hA2]; linarith
  have LQ' : -1 + A3 * R ≤ Q * (A1 - A2 * R) := by rw [hA1, hA2, hA3]; linarith
  have ret : ∀ q P, -u < q → P * (d1 * q + d0) = n1 * q + K * u → 0 < (z - s) * (q - s) + B * (1 + z * q) → 0 < A1 - A2 * P ∧
      (q ≤ z → q * (A1 - A2 * P) ≤ -1 + A3 * P ∧ -1 + A3 * P ≤ z * (A1 - A2 * P)) ∧ (z ≤ q → z * (A1 - A2 * P) ≤ -1 + A3 * P ∧ -1 + A3 * P ≤ q * (A1 - A2 * P)) := fun q P uq hP W => by
    have dq := dP q uq
    obtain ⟨b1, b2⟩ := back (q := q) (p2 := p ^ 2) (B := B) (K := K) s0 K0 (by rw [hK, ← rs]; ring) (by rw [← rs]; ring) hB i1 hz
    obtain ⟨X, hX⟩ : ∃ X, X = s * (1 + s ^ 2) * (K * u + s * (1 + r ^ 2)) ^ 2 / K := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = s * K * ((1 + s ^ 2) * u - s) ^ 2 / (1 + s ^ 2) := ⟨_, rfl⟩
    have X0 : 0 < X := by rw [hX]; positivity
    have Y0 : 0 < Y := by rw [hY]; positivity
    rw [← hX, ← hY] at b1; rw [b1, ← hX] at b2
    have c1 : (A1 - A2 * P) * (d1 * q + d0) = X + Y * ((z - s) * (q - s) + B * (1 + z * q)) := by
      rw [← b1, hA1, hA2]
      have : (s * (1 + B + (1 + s ^ 2)) - s * ((1 + s ^ 2) * u - s) * P) * (d1 * q + d0) = s * (1 + B + (1 + s ^ 2)) * (d1 * q + d0) - s * ((1 + s ^ 2) * u - s) * (P * (d1 * q + d0)) := by ring
      rw [this, hP, hn1, hd1, hd0]; ring
    have c2 : (-1 + A3 * P) * (d1 * q + d0) = z * (X + Y * ((z - s) * (q - s) + B * (1 + z * q))) + X * (q - z) := by
      rw [← b2, hA3]
      have : (-1 + (s * B + s ^ 3 + (1 + s ^ 2) * u) * P) * (d1 * q + d0) = -(d1 * q + d0) + (s * B + s ^ 3 + (1 + s ^ 2) * u) * (P * (d1 * q + d0)) := by ring
      rw [this, hP, hn1, hd1, hd0]; ring
    have YW := mul_pos Y0 W
    have c3 : (-1 + A3 * P - z * (A1 - A2 * P)) * (d1 * q + d0) = X * (q - z) := by linear_combination c2 - z * c1
    have c4 : (-1 + A3 * P - q * (A1 - A2 * P)) * (d1 * q + d0) = Y * ((z - s) * (q - s) + B * (1 + z * q)) * (z - q) := by linear_combination c2 - q * c1
    refine ⟨(mul_pos_iff_of_pos_right dq).1 (by rw [c1]; positivity), fun v => ⟨?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩ <;> refine le_of_mul_le_mul_right (?_ : _ * _ ≤ _ * _) dq
    · have := mul_nonneg YW.le (sub_nonneg.2 v); linarith
    · have := mul_nonneg X0.le (sub_nonneg.2 v); linarith
    · have := mul_nonneg X0.le (sub_nonneg.2 v); linarith
    · have := mul_nonneg YW.le (sub_nonneg.2 v); linarith
  have Wm : 0 < (z - s) * (m - s) + B * (1 + z * m) := by
    have dg : ∀ q : ℝ, 0 < (s ^ 2 + B) + -s * (q + q) + (1 + B) * (q * q) := fun q => by
      have : 0 ≤ (q - s) ^ 2 + B * q ^ 2 := by positivity
      linarith
    have := corners (A := s ^ 2 + B) (B := -s) (C := 1 + B) (lo := m) (hi := Q) (q := z) (q' := m) (by linarith) (dg m) (dg Q) mz zQ le_rfl (by linarith)
    linarith
  obtain ⟨-, rm, -⟩ := ret m Dl mu hDl Wm
  obtain ⟨rm1, rm2⟩ := rm mz
  obtain ⟨rQ0, -, rQ⟩ := ret Q D Qu hD WQ
  obtain ⟨rQ1, rQ2⟩ := rQ zQ
  have AD : 0 < A1 - A2 * Dl := by have := mul_le_mul_of_nonneg_left (Dl2.trans D2) A20.le; linarith
  -- the upper endpoint in the plane of `D`
  obtain ⟨Dh, h1, h2, h3, h7, h8, h9⟩ : ∃ Dh, R ≤ Dh ∧ D ≤ Dh ∧ Dh ≤ Q ∧ 0 < A1 - A2 * Dh ∧ m * (A1 - A2 * Dh) ≤ -1 + A3 * Dh ∧ -1 + A3 * Dh ≤ Q * (A1 - A2 * Dh) := by
    rcases le_total R D with q | q
    · exact ⟨D, q, le_rfl, D1, rQ0, by have := mul_le_mul_of_nonneg_right mz rQ0.le; linarith, rQ2⟩
    · refine ⟨R, le_rfl, q, RQ, R3', ?_, LQ'⟩
      have j1 := mul_le_mul_of_nonneg_right mz R3'.le
      have j2 : -1 + A3 * R - z * (A1 - A2 * R) = (s * B + s ^ 3 + (1 + s ^ 2) * u + s) * (R - z) := by rw [hA1, hA2, hA3]; linear_combination (s * (R + u) - s * u + 1 - 1) * hz + hz
      have := mul_nonneg (by positivity : 0 ≤ s * B + s ^ 3 + (1 + s ^ 2) * u + s) (sub_nonneg.2 (D2.trans q)); linarith
  -- `U`
  have dU : ∀ q, -u < q → 0 < K * u * q + (p ^ 2 + K * u ^ 2) := fun q h => by
    have := mul_lt_mul_of_pos_left h Ku; have := pow_pos p0 2; linarith
  have Ul : ∀ q, l ≤ q → Dl * (K * u * q + (p ^ 2 + K * u ^ 2)) ≤ 1 * q + K * u := fun q lq => by
    obtain ⟨U, hU⟩ : ∃ U, U * (K * u * l + (p ^ 2 + K * u ^ 2)) = 1 * l + K * u := ⟨_, div_mul_cancel₀ _ (dU l lu).ne'⟩
    have detU : 0 ≤ 1 * (p ^ 2 + K * u ^ 2) - K * u * (K * u) := by
      have e : 1 * (p ^ 2 + K * u ^ 2) - K * u * (K * u) = p ^ 2 + K * u ^ 2 * (1 - K) := by ring
      have := sub_pos.2 K1; rw [e]; positivity
    have j1 := (sl hU (dU l lu) detU q).1 lq
    have j2 : Dl ≤ U := by
      have k1 := (sl hDl (dP m mu) detP f).1 mF
      have df := dP f (by linarith)
      refine le_of_mul_le_mul_right (k1.trans (?_ : _ ≤ U * _)) df
      refine le_of_mul_le_mul_right (?_ : _ * ((s * l + (1 + B)) * (K * u * l + (p ^ 2 + K * u ^ 2))) ≤ _ * _) (mul_pos (dF l le_rfl) (dU l lu))
      have g1 : (n1 * f + K * u) * ((s * l + (1 + B)) * (K * u * l + (p ^ 2 + K * u ^ 2))) = (n1 * ((B + s ^ 2) * l + s) + K * u * (s * l + (1 + B))) * (K * u * l + (p ^ 2 + K * u ^ 2)) := by rw [← hF]; ring
      have g2 : U * (d1 * f + d0) * ((s * l + (1 + B)) * (K * u * l + (p ^ 2 + K * u ^ 2))) = (1 * l + K * u) * (d1 * ((B + s ^ 2) * l + s) + d0 * (s * l + (1 + B))) := by rw [← hF, ← hU]; ring
      have g3 : K * ((1 * l + K * u) * (d1 * ((B + s ^ 2) * l + s) + d0 * (s * l + (1 + B))) - (n1 * ((B + s ^ 2) * l + s) + K * u * (s * l + (1 + B))) * (K * u * l + (p ^ 2 + K * u ^ 2))) = K * (r ^ 2 * s * (s - l) * (1 + s ^ 2) * (1 + K * u ^ 2) * ((1 + s ^ 2) * u - s + l)) := by
        have : K * ((1 * l + K * u) * (d1 * ((B + s ^ 2) * l + s) + d0 * (s * l + (1 + B))) - (n1 * ((B + s ^ 2) * l + s) + K * u * (s * l + (1 + B))) * (K * u * l + (p ^ 2 + K * u ^ 2))) =
          (1 * l + K * u) * (d1 * ((B * K + K * s ^ 2) * l + K * s) + d0 * (K * (s * l) + (K + B * K))) - (n1 * ((B * K + K * s ^ 2) * l + K * s) + K * u * (K * (s * l) + (K + B * K))) * (K * u * l + (p ^ 2 + K * u ^ 2)) := by ring
        rw [this, hB, hn1, hd1, hd0, hK, ← rs]; ring
      have sl0 : 0 < s - l := by linarith
      have g4 : 0 < r ^ 2 * s * (s - l) * (1 + s ^ 2) * (1 + K * u ^ 2) * ((1 + s ^ 2) * u - s + l) := by positivity
      have g5 := mul_left_cancel₀ K0.ne' g3
      rw [g1, g2]; linarith
    have := mul_le_mul_of_nonneg_right j2 (dU q (by linarith)).le; linarith
  have Uh : ∀ q, l ≤ q → q ≤ Q → 1 * q + K * u ≤ Dh * (K * u * q + (p ^ 2 + K * u ^ 2)) := fun q lq qQ => by
    obtain ⟨U, hU⟩ : ∃ U, U * (K * u * Q + (p ^ 2 + K * u ^ 2)) = 1 * Q + K * u := ⟨_, div_mul_cancel₀ _ (dU Q Qu).ne'⟩
    have detU : 0 ≤ 1 * (p ^ 2 + K * u ^ 2) - K * u * (K * u) := by
      have e : 1 * (p ^ 2 + K * u ^ 2) - K * u * (K * u) = p ^ 2 + K * u ^ 2 * (1 - K) := by ring
      have := sub_pos.2 K1; rw [e]; positivity
    have j1 := (sl hU (dU Q Qu) detU q).2 qQ
    have j2 : U ≤ D := by
      refine le_of_mul_le_mul_right (?_ : _ * _ ≤ _ * ((d1 * Q + d0) * (K * u * Q + (p ^ 2 + K * u ^ 2)))) (mul_pos (dP Q Qu) (dU Q Qu))
      have g1 : U * ((d1 * Q + d0) * (K * u * Q + (p ^ 2 + K * u ^ 2))) = (1 * Q + K * u) * (d1 * Q + d0) := by rw [← hU]; ring
      have g2 : D * ((d1 * Q + d0) * (K * u * Q + (p ^ 2 + K * u ^ 2))) = (n1 * Q + K * u) * (K * u * Q + (p ^ 2 + K * u ^ 2)) := by rw [← hD]; ring
      have g3 : (n1 * Q + K * u) * (K * u * Q + (p ^ 2 + K * u ^ 2)) - (1 * Q + K * u) * (d1 * Q + d0) = s * K * (Q - s) * (u * (K * u * Q + (p ^ 2 + K * u ^ 2)) + (1 * Q + K * u)) := by rw [hn1, hd1, hd0]; ring
      have g4 := mul_nonneg (mul_nonneg (mul_pos s0 K0).le (sub_nonneg.2 sQ)) (by have := mul_pos u0 (dU Q Qu); linarith : 0 ≤ u * (K * u * Q + (p ^ 2 + K * u ^ 2)) + (1 * Q + K * u))
      rw [g1, g2]; linarith
    have := mul_le_mul_of_nonneg_right (j2.trans h2) (dU q (by linarith)).le; linarith
  have iu : 1 / u * u = 1 := by field_simp
  have iu0 : 0 < 1 / u := by positivity
  have J0 : 0 < 1 + K * u ^ 2 := by positivity
  have Du : Dl * u ≤ 1 := by
    have j := mul_le_mul_of_nonneg_right (Ul (1 / u) (by linarith)) u0.le
    refine le_of_mul_le_mul_right (?_ : _ * (1 + K * u ^ 2) ≤ _ * _) J0
    have e1 : Dl * (K * u * (1 / u) + (p ^ 2 + K * u ^ 2)) * u = Dl * u * (1 + K * u ^ 2) := by rw [hK]; linear_combination (Dl * (1 - p ^ 2) * u) * iu
    have e2 : (1 * (1 / u) + K * u) * u = 1 * (1 + K * u ^ 2) := by linear_combination iu
    linarith
  have mFq : ∀ q, l ≤ q → m * (s * q + (1 + B)) ≤ (B + s ^ 2) * q + s := fun q lq => by
    have j1 := (sl hF (dF l le_rfl) detF q).1 lq
    have := mul_le_mul_of_nonneg_right mF (dF q lq).le; linarith
  have Dz : Dl ≤ Dh := (Dl2.trans D2).trans h2
  refine C.acd (e := e) (z := z) (m := m) (Q := Q) (l := l) (Dl := Dl) (Dh := Dh) ke u0 e0' hz l0 uQ lQ ml (mF.trans Fs) sQ mz zQ (by rw [← hb2]; exact wA) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf <;> simp only [← hb2, ← hk]
  · intro q q1 q2
    have g1 := mul_le_mul_of_nonneg_left q2 A20.le
    have g2 := ends (α := A3 + m * A2) (β := -1 - m * A1) (x := Dl) (y := Dh) (q := q) (by linarith) (by linarith) q1 q2
    have rm3 := mul_le_mul_of_nonneg_right zQ AD.le
    have g3 := ends (α := -(Q * A2) - A3) (β := Q * A1 + 1) (x := Dl) (y := Dh) (q := q) (by linarith) (by linarith) q1 q2
    have e1 : s * (1 + B + (1 + s ^ 2)) + s * (s - (1 + s ^ 2) * u) * q = A1 - A2 * q := by rw [hA1, hA2]; ring
    rw [e1, ← hA3]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro q q1 q2
    have uq : -u < q := by linarith
    have e1 : (1 + s ^ 2) * (p ^ 2 + K * u ^ 2 + K * u * q) - s * K * (q - s) = d1 * q + d0 := by rw [hd1, hd0]; ring
    have e2 : (1 + s ^ 2) * (q + K * u) + s * K * u * (q - s) = n1 * q + K * u := by rw [hn1]; ring
    rw [e1, e2]
    have g1 := (sl hD (dP Q Qu) detP q).2 q2
    have g2 := mul_le_mul_of_nonneg_right h2 (dP q uq).le
    exact ⟨dP q uq, (sl hDl (dP m mu) detP q).1 q1, by linarith⟩
  · intro q q1 q2
    have e1 : 1 + B + s * q = s * q + (1 + B) := by ring
    have e2 : p ^ 2 + K * u ^ 2 + K * u * q = K * u * q + (p ^ 2 + K * u ^ 2) := by ring
    rw [e1, e2]
    have g1 := Ul q q1; have g2 := Uh q q1 q2
    refine ⟨⟨dF q q1, mFq q q1, ?_⟩, dU q (by linarith), by linarith, by linarith⟩
    rcases le_total q s with v | v
    · have := mul_nonneg B0.le (sub_nonneg.2 v); have := mul_nonneg (sub_nonneg.2 sQ) (dF q q1).le; linarith
    · have := mul_nonneg (sub_nonneg.2 v) (sq q q1).le; have := mul_nonneg (sub_nonneg.2 q2) (dF q q1).le; linarith
  · have := mul_le_mul_of_nonneg_left Du K0.le; linarith
  · have := mul_le_mul_of_nonneg_right h1 Ku.le; linarith
  · linarith
  · have g1 := mul_le_mul_of_nonneg_right (mFq (1 / u) (by linarith)) u0.le
    have e1 : m * (s * (1 / u) + (1 + B)) * u = m * (u * (1 + B) + s) := by linear_combination (m * s) * iu
    have e2 : ((B + s ^ 2) * (1 / u) + s) * u = B + s ^ 2 + s * u := by linear_combination (B + s ^ 2) * iu
    have := mul_pos (sq m ml) (mul_pos b0 e0')
    linarith
  · linarith
  · exact dE0
  · have g0 : 0 < p * (k * e) := mul_pos p0 t0
    refine le_of_mul_le_mul_right (?_ : _ * u ≤ _ * u) u0
    have g1 := mul_le_mul_of_nonneg_right Du dE0.le
    have : 0 < p * (k * e) * u * u := by positivity
    linarith
  · have := mul_le_mul_of_nonneg_right h1 dE0.le; linarith

/-- **Type 6 (064z)**: the words `R(A,B,C)`, `R(B,C,D)`, `R(C,D,E)` cannot occur together. -/
theorem type_six {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 2)) (rB : R x (z 1) (z 2) (z 3)) (rC : R x (z 2) (z 3) (z 4)) : False := by
  obtain ⟨p, k', a, r, s, t, u, h, H, u0, e0, -⟩ := type_six_negative k rA rB rC
  exact H.negative u0 e0

end ChainOfThree
