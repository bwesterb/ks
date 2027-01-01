import SameBlocker.Tests

/-! # Type 16 (064zw, 064zw1): what two stars settle -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SameBlocker

variable {t v w z d e a c r s h : ℝ}

/-- `a < d`, so `1 + ad < 1 + d²`. -/
theorem Sb.uv (k : Sb t v w z d e a c) : 0 < 1 + a * d ∧ 1 + a * d < 1 + d ^ 2 := by
  have a0 := k.basic.1
  obtain ⟨d0, -, ha, -, -, -, ⟨t0, -⟩, -⟩ := k
  have t2 : 0 < t ^ 2 := by positivity
  have := mul_pos a0 t2
  have := mul_lt_mul_of_pos_right (by linarith : a < d) d0
  exact ⟨by positivity, by linarith⟩

/-- The stars A, D with no negative slope. -/
theorem Sb.ad_nonneg (k : Sb t v w z d e a c) (t0 : 0 < t) (P0 : 0 < z * (1 + v ^ 2) - t - v) (Q0 : 0 < z - t) (tv : 0 ≤ 1 - t * v) (f : 0 ≤ (1 + t * w) / (w - t)) : False := by
  obtain ⟨U0, UV⟩ := k.uv
  have V0 := U0.trans UV
  have c1 : 0 ≤ (1 + a * d) * (1 - t * v) / (z * (1 + v ^ 2) - t - v) := div_nonneg (mul_nonneg U0.le tv) P0.le
  have c2 : 0 < (1 + d ^ 2 + t ^ 2) / (z * (1 + v ^ 2) - t - v) := by positivity
  have c3 : 0 < (1 + a * d) / (z - t) := div_pos U0 Q0
  have c4 : 0 < (1 + d ^ 2 + t ^ 2) / (z - t) := by positivity
  refine k.ad rfl rfl P0.ne' Q0.ne' ((1 + a * d) * (1 - t * v) / (z * (1 + v ^ 2) - t - v) + (1 + a * d) / (z - t) + (1 + t * w) / (w - t)) 0 (t + (1 + d ^ 2 + t ^ 2) / (z * (1 + v ^ 2) - t - v) + (1 + d ^ 2 + t ^ 2) / (z - t) + (1 + t * w) / (w - t)) 0
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [zero_mul]; exact U0) (by rw [zero_mul]; exact V0) (by rw [zero_mul]; exact V0) (by rw [zero_mul]; exact V0) <;> linarith

/-- 064zw section 3, `0 < t < w`, `0 < v`. -/
theorem Sb.plus_low (k : Sb t v w z d e a c) (t0 : 0 < t) (v0 : 0 < v) (tw : t < w) : False := by
  have low : ∀ {t v w z d e a c : ℝ}, Sb t v w z d e a c → 0 < t → 0 < v → t < w → v * w < 1 → t + v < z * (1 + v ^ 2) → False := fun {t v w z d e a c} k t0 v0 tw vw zm => by
    have tv : t * v < 1 := by have := mul_lt_mul_of_pos_right tw v0; linarith
    refine k.ad_nonneg t0 (by linarith) ?_ (by linarith) (div_nonneg (by have := mul_pos t0 (t0.trans tw); linarith) (by linarith))
    by_contra c
    have i1 := mul_le_mul_of_nonneg_right (by linarith : z ≤ t) (by positivity : 0 ≤ 1 + v ^ 2)
    have i2 := mul_lt_mul_of_pos_right tv v0
    linarith
  have vw : v * w < 1 := by
    have X := k.basic.2.2.2.1
    rcases mul_pos_iff.1 X with ⟨i, j⟩ | ⟨i, j⟩ <;> linarith
  have z0 := k.basic.2.2.1
  have w0 := t0.trans tw
  by_cases c : t + v < z * (1 + v ^ 2)
  · exact low k t0 v0 tw vw c
  · have c := not_lt.1 c
    refine low k.swap v0 t0 (by rw [lt_div_iff₀ w0]; exact vw) (by rw [mul_one_div, div_lt_one w0]; exact tw) ?_
    rw [one_div_mul_eq_div, lt_div_iff₀ z0]
    have tv : t * v < 1 := by have := mul_lt_mul_of_pos_right tw v0; linarith
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + v ^ 2) < _ * (1 + v ^ 2)) (by positivity)
    have i1 := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ t + v)
    have : 0 < (1 - t * v) ^ 2 := pow_pos (by linarith) 2
    linarith

/-- 064zw section 4, both negative and `w > 0`, `s ≥ r`. -/
theorem Sb.minus_pos (k : Sb (-s) (-r) w z d e a c) (r0 : 0 < r) (w0 : 0 < w) (rs : r ≤ s) : False := by
  obtain ⟨a0, c0, z0, X0, hM, dM, aM, eM, cM, uX⟩ := k.basic
  obtain ⟨U0, UV⟩ := k.uv
  have d0 := k.1
  have V0 := U0.trans UV
  have s0 := r0.trans_le rs
  have P0 : 0 < z * (1 + (-r) ^ 2) - -s - -r := by have : 0 < z * (1 + (-r) ^ 2) := (by positivity); linarith
  have Q0 : 0 < z - -s := by linarith
  have QP : z - -s ≤ z * (1 + (-r) ^ 2) - -s - -r := by have : 0 < z * r ^ 2 := (by positivity); linarith
  have X1 : (-s - w) * (-r * w - 1) = (s + w) * (1 + r * w) := by ring
  rw [X1] at X0 uX
  have W0 : 0 < 1 + w ^ 2 := by positivity
  have fl : -s ≤ (1 + -s * w) / (w - -s) := by rw [le_div_iff₀ (by linarith)]; have := mul_pos s0 s0; linarith
  have fu : (1 + -s * w) / (w - -s) ≤ 1 / s := by rw [div_le_div_iff₀ (by linarith) s0]; have := mul_pos (mul_pos s0 s0) w0; linarith
  have cl : -s ≤ (1 + a * d) * (1 - -s * -r) / (z * (1 + (-r) ^ 2) - -s - -r) := by
    rw [le_div_iff₀ P0]
    -- `s P - U (s r - 1) = n + z m [s - (s r - 1)/μ]`
    refine le_of_mul_le_mul_right (?_ : _ * ((s + w) * (1 + r * w)) ≤ _ * ((s + w) * (1 + r * w))) X0
    have i1 : r * (1 + w ^ 2) ≤ (s + w) * (1 + r * w) := by have := mul_pos (mul_pos s0 r0) w0; linarith
    have i2 : (s * r - 1) * (1 + w ^ 2) ≤ s * ((s + w) * (1 + r * w)) := by have := mul_le_mul_of_nonneg_left i1 s0.le; linarith
    have i3 := mul_le_mul_of_nonneg_left i2 (by positivity : 0 ≤ z * (1 + r ^ 2))
    have e1 : (1 + a * d) * (1 - -s * -r) * ((s + w) * (1 + r * w)) = (1 - s * r) * ((s + w) * (1 + r * w)) + (1 - s * r) * (z * (1 + r ^ 2) * (1 + w ^ 2)) := by linear_combination (1 - s * r) * uX
    have i4 : 0 < (1 + s ^ 2) * ((s + w) * (1 + r * w)) := by positivity
    rw [e1]; linarith
  have cu : (1 + a * d) * (1 - -s * -r) / (z * (1 + (-r) ^ 2) - -s - -r) ≤ (1 + a * d) / (z - -s) := by
    rw [div_le_div_iff₀ P0 Q0]; have := mul_le_mul_of_nonneg_left QP U0.le; have : 0 < (1 + a * d) * (s * r * (z - -s)) := by positivity
    linarith
  have S0 : 0 < 1 + d ^ 2 + (-s) ^ 2 := by positivity
  have ca : (1 + d ^ 2 + (-s) ^ 2) / (z * (1 + (-r) ^ 2) - -s - -r) ≤ (1 + d ^ 2 + (-s) ^ 2) / (z - -s) := div_le_div_of_nonneg_left S0.le Q0 QP
  have cp := div_pos S0 P0
  have cq := div_pos S0 Q0
  have uq := div_pos U0 Q0
  have is : 0 < 1 / s := by positivity
  have i5 : s * max ((1 + a * d) / (z - -s)) (1 / s) < 1 + a * d := by
    refine lt_max' ?_ ?_
    · rw [mul_div_assoc', div_lt_iff₀ Q0]; have := mul_pos U0 z0; linarith
    · rw [mul_one_div, div_self s0.ne']; have := mul_pos a0 d0; linarith
  have i6 : s * max ((1 + d ^ 2) / (z - -s)) (1 / s) < 1 + d ^ 2 := by
    refine lt_max' ?_ ?_
    · rw [mul_div_assoc', div_lt_iff₀ Q0]; have := mul_pos V0 z0; linarith
    · rw [mul_one_div, div_self s0.ne']; have := pow_pos d0 2; linarith
  have i7 : -s + (1 + d ^ 2 + (-s) ^ 2) / (z - -s) ≤ (1 + d ^ 2) / (z - -s) := by
    have e1 : -s + (1 + d ^ 2 + (-s) ^ 2) / (z - -s) = (1 + d ^ 2 - s * z) / (z - -s) := by field_simp; ring
    rw [e1]; exact div_le_div_of_nonneg_right (by have := mul_pos s0 z0; linarith) Q0.le
  have m1 := le_max_left ((1 + a * d) / (z - -s)) (1 / s)
  have m2 := le_max_right ((1 + a * d) / (z - -s)) (1 / s)
  have m3 := le_max_left ((1 + d ^ 2) / (z - -s)) (1 / s)
  have m4 := le_max_right ((1 + d ^ 2) / (z - -s)) (1 / s)
  refine k.ad rfl rfl P0.ne' Q0.ne' (max ((1 + a * d) / (z - -s)) (1 / s)) s (max ((1 + d ^ 2) / (z - -s)) (1 / s)) s ?_ ?_ s0.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i5 i6 i6 (i5.trans UV) <;> linarith

/-- 064zw section 4, both negative and `w = -h < 0`. -/
theorem Sb.minus_neg (k : Sb (-s) (-r) (-h) z d e a c) (s0 : 0 < s) (r0 : 0 < r) (sh : s < h) (rh : 1 < r * h) : False := by
  obtain ⟨a0, c0, z0, X0, hM, dM, aM, eM, cM, uX⟩ := k.basic
  obtain ⟨U0, UV⟩ := k.uv
  have d0 := k.1
  have e0 := k.2.1
  have V0 := U0.trans UV
  have h0 := s0.trans sh
  have hs : 0 < h - s := by linarith
  have rr : 0 < r * h - 1 := by linarith
  have X1 : (-s - -h) * (-r * -h - 1) = (h - s) * (r * h - 1) := by ring
  rw [X1] at X0 uX hM
  obtain ⟨M, hMM⟩ : ∃ M, M = d * e := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hMM]; positivity
  rw [← hMM] at hM dM eM
  have H0 : 0 < 1 + h ^ 2 := by positivity
  have hM' : M * ((h - s) * (r * h - 1)) = (1 + h ^ 2) * ((1 + s ^ 2) * (1 + r ^ 2)) := by rw [hM]; ring
  by_cases zz : z * (r * h - 1) < M
  · -- B, E
    have W1 : 1 + e ^ 2 = 1 + M / z := by rw [← eM]; field_simp
    have W0 : 0 < 1 + M / z := by positivity
    have j1 : h * r < 1 + M / z := by
      have : r * h - 1 < M / z := by rw [lt_div_iff₀ z0]; linarith
      linarith
    have Mr : 0 < M - r * (1 + s ^ 2) := by
      refine pos_of_mul_pos_left (?_ : 0 < _ * ((h - s) * (r * h - 1))) X0.le
      have i1 : (h - s) * (r * h - 1) < h * (r * h) := mul_lt_mul'' (by linarith) (by linarith) hs.le rr.le
      have i2 := mul_lt_mul_of_pos_left i1 (by positivity : 0 < r * (1 + s ^ 2))
      have : 0 < (1 + s ^ 2) * (1 + r ^ 2 + h ^ 2) := by positivity
      rw [sub_mul, hM']; linarith
    have j2 : (s + (1 + s ^ 2) / z) * r < 1 + M / z := by
      have e1 : (s + (1 + s ^ 2) / z) * r = s * r + r * (1 + s ^ 2) / z := by field_simp
      have i0 : s * r - 1 < (M - r * (1 + s ^ 2)) / z := by
        rw [lt_div_iff₀ z0]
        by_cases q : s * r ≤ 1
        · have := mul_nonneg (by linarith : 0 ≤ 1 - s * r) z0.le; linarith
        have q : 0 < s * r - 1 := by linarith [not_le.1 q]
        refine lt_of_mul_lt_mul_right (?_ : _ * (r * h - 1) < _ * (r * h - 1)) rr.le
        have i1 := mul_lt_mul_of_pos_right zz q
        have i2 : 0 < (M - r * (1 + s ^ 2)) * (r * h - 1) - M * (s * r - 1) := by
          refine pos_of_mul_pos_left (?_ : 0 < _ * (r * h - 1)) rr.le
          have e2 : ((M - r * (1 + s ^ 2)) * (r * h - 1) - M * (s * r - 1)) * (r * h - 1) = r * (1 + s ^ 2) * (h + r) ^ 2 := by linear_combination r * hM'
          rw [e2]; positivity
        linarith
      rw [sub_div] at i0; rw [e1]; linarith
    have j3 : 0 < (1 + s ^ 2) / z := by positivity
    have iz : 1 / z ≤ (1 + s ^ 2) / z := div_le_div_of_nonneg_right (by have := sq_nonneg s; linarith) z0.le
    have iz0 : 0 < 1 / z := by positivity
    have ir : 1 / r < h := by rw [div_lt_iff₀ r0]; linarith
    have ir0 : 0 < 1 / r := by positivity
    have e1 : 1 / (-r) = -(1 / r) := by rw [div_neg]
    have e2 : 1 / (1 / -h) = -h := one_div_one_div _
    have e3 : -s - 1 / z * (1 + (-s) ^ 2) = -(s + (1 + s ^ 2) / z) := by ring
    have n1 := le_max_left h (s + (1 + s ^ 2) / z)
    have n2 := le_max_right h (s + (1 + s ^ 2) / z)
    have pr : max h (s + (1 + s ^ 2) / z) * r < 1 + e ^ 2 := by rw [W1]; exact max_lt' j1 j2
    refine k.swap.bd 0 h r (max h (s + (1 + s ^ 2) / z)) le_rfl r0.le h0.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [mul_zero]; exact one_pos) pr (by rw [W1]; exact j1) (by rw [mul_zero, W1]; exact W0) <;> first | rw [e1] | rw [e2] | rw [e3] | skip
    all_goals linarith
  · -- A, D
    have zz := not_lt.1 zz
    have P0 : 0 < z * (1 + (-r) ^ 2) - -s - -r := by have : 0 < z * (1 + (-r) ^ 2) := (by positivity); linarith
    have Q0 : 0 < z - -s := by linarith
    have QP : z - -s ≤ z * (1 + (-r) ^ 2) - -s - -r := by have : 0 < z * r ^ 2 := (by positivity); linarith
    have S0 : 0 < 1 + d ^ 2 + (-s) ^ 2 := by positivity
    have cp := div_pos S0 P0
    have cq := div_pos S0 Q0
    have uq := div_pos U0 Q0
    have vq := div_pos V0 Q0
    have ca : (1 + d ^ 2 + (-s) ^ 2) / (z * (1 + (-r) ^ 2) - -s - -r) ≤ (1 + d ^ 2 + (-s) ^ 2) / (z - -s) := div_le_div_of_nonneg_left S0.le Q0 QP
    have i7 : -s + (1 + d ^ 2 + (-s) ^ 2) / (z - -s) ≤ (1 + d ^ 2) / (z - -s) := by
      have e1 : -s + (1 + d ^ 2 + (-s) ^ 2) / (z - -s) = (1 + d ^ 2 - s * z) / (z - -s) := by field_simp; ring
      rw [e1]; exact div_le_div_of_nonneg_right (by have := mul_pos s0 z0; linarith) Q0.le
    have cu : (1 + a * d) * (1 - -s * -r) / (z * (1 + (-r) ^ 2) - -s - -r) ≤ (1 + a * d) / (z - -s) := by
      rw [div_le_div_iff₀ P0 Q0]; have := mul_le_mul_of_nonneg_left QP U0.le; have : 0 < (1 + a * d) * (s * r * (z - -s)) := by positivity
      linarith
    have ef : (1 + -s * -h) / (-h - -s) = -((1 + s * h) / (h - s)) := by rw [← neg_div_neg_eq, neg_div]; congr 2 <;> ring
    have b1 : (1 + s * h) / (h - s) < z - -s := by
      rw [div_lt_iff₀ hs]
      have i1 : 1 + s ^ 2 < z * (h - s) := by
        refine lt_of_mul_lt_mul_right (?_ : _ * (r * h - 1) < _ * (r * h - 1)) rr.le
        have i2 := mul_le_mul_of_nonneg_left zz hs.le
        refine lt_of_lt_of_le (?_ : _ < (h - s) * M) (by linarith)
        refine lt_of_mul_lt_mul_right (?_ : _ * (r * h - 1) < _ * (r * h - 1)) rr.le
        have : 0 < (1 + s ^ 2) * (h + r) ^ 2 := by positivity
        linarith
      linarith
    have b0 : s ≤ (1 + s * h) / (h - s) := by rw [le_div_iff₀ hs]; have := mul_pos s0 s0; linarith
    have b2 : (1 + a * d) * (s * r - 1) / (z * (1 + (-r) ^ 2) - -s - -r) < z - -s := by
      rw [div_lt_iff₀ P0]
      refine lt_of_mul_lt_mul_right (?_ : _ * ((h - s) * (r * h - 1)) < _ * ((h - s) * (r * h - 1))) X0.le
      have e1 : (1 + a * d) * (s * r - 1) * ((h - s) * (r * h - 1)) = (s * r - 1) * ((h - s) * (r * h - 1)) + (s * r - 1) * (z * (1 + r ^ 2) * (1 + h ^ 2)) := by linear_combination (s * r - 1) * uX
      have i1 : (s * r - 1) * (1 + h ^ 2) < (z + s) * ((h - s) * (r * h - 1)) := by
        refine lt_of_mul_lt_mul_right (?_ : _ * (r * h - 1) < _ * (r * h - 1)) rr.le
        have i2 := mul_le_mul_of_nonneg_left zz X0.le
        have e2 : ((1 + h ^ 2) * ((1 + s ^ 2) * (1 + r ^ 2)) + s * ((h - s) * (r * h - 1)) * (r * h - 1)) - (s * r - 1) * (1 + h ^ 2) * (r * h - 1) = (h + r) * (h * r * (h - s) + h * s ^ 2 + r * s ^ 2 + r + s) := by ring
        have : 0 < (h + r) * (h * r * (h - s) + h * s ^ 2 + r * s ^ 2 + r + s) := by positivity
        linarith
      have i3 := mul_lt_mul_of_pos_left i1 (by positivity : 0 < z * (1 + r ^ 2))
      have i4 : 0 < ((s + r) * z + (1 + s ^ 2)) * ((h - s) * (r * h - 1)) := by positivity
      rw [e1]; linarith
    have ec : (1 + a * d) * (1 - -s * -r) / (z * (1 + (-r) ^ 2) - -s - -r) = -((1 + a * d) * (s * r - 1) / (z * (1 + (-r) ^ 2) - -s - -r)) := by rw [← neg_div]; congr 1; ring
    obtain ⟨N, hN⟩ : ∃ N, N = max ((1 + s * h) / (h - s)) ((1 + a * d) * (s * r - 1) / (z * (1 + (-r) ^ 2) - -s - -r)) := ⟨_, rfl⟩
    have N1 : N < z - -s := by rw [hN]; exact max_lt b1 b2
    have N2 : (1 + s * h) / (h - s) ≤ N := by rw [hN]; exact le_max_left _ _
    have N3 : (1 + a * d) * (s * r - 1) / (z * (1 + (-r) ^ 2) - -s - -r) ≤ N := by rw [hN]; exact le_max_right _ _
    have pu : N * ((1 + a * d) / (z - -s)) < 1 + a * d := by rw [mul_div_assoc', div_lt_iff₀ Q0]; have := mul_lt_mul_of_pos_right N1 U0; linarith
    have pv : N * ((1 + d ^ 2) / (z - -s)) < 1 + d ^ 2 := by rw [mul_div_assoc', div_lt_iff₀ Q0]; have := mul_lt_mul_of_pos_right N1 V0; linarith
    refine k.ad rfl rfl P0.ne' Q0.ne' ((1 + a * d) / (z - -s)) N ((1 + d ^ 2) / (z - -s)) N uq.le vq.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ pu pv pv (pu.trans UV) <;> (try rw [ef]) <;> linarith

/-- Both negative (064zw, section 4). -/
theorem Sb.minus (k : Sb t v w z d e a c) (t0 : t < 0) (v0 : v < 0) : False := by
  have w0 := k.2.2.2.2.2.2.1.2.2
  obtain ⟨s, rfl⟩ : ∃ s, t = -s := ⟨-t, by ring⟩
  obtain ⟨r, rfl⟩ : ∃ r, v = -r := ⟨-v, by ring⟩
  have s0 : 0 < s := by linarith
  have r0 : 0 < r := by linarith
  rcases lt_or_gt_of_ne w0 with q | q
  · obtain ⟨h, rfl⟩ : ∃ h, w = -h := ⟨-w, by ring⟩
    have h0 : 0 < h := by linarith
    have X0 := k.basic.2.2.2.1
    have X1 : (-s - -h) * (-r * -h - 1) = (h - s) * (r * h - 1) := by ring
    rw [X1] at X0
    rcases mul_pos_iff.1 X0 with ⟨i, j⟩ | ⟨i, j⟩
    · exact k.minus_neg s0 r0 (by linarith) (by linarith)
    · have k' := k.swap
      have e : 1 / -h = -(1 / h) := by rw [div_neg]
      rw [e] at k'
      exact k'.minus_neg r0 s0 (by rw [lt_div_iff₀ h0]; linarith) (by rw [mul_one_div, lt_div_iff₀ h0]; linarith)
  · rcases le_total r s with i | i
    · exact k.minus_pos r0 q i
    · exact k.swap.minus_pos s0 (by positivity) i

/-- The stars C, E for opposite signs (064zw1, section 1). -/
theorem Sb.ce (k : Sb t (-r) w z d e a c) (t0 : 0 < t) (r0 : 0 < r) (P1 : r < (1 + t ^ 2) / z + r - t) (X1 : -r ≤ (w - r) / (1 + r * w)) (X2 : r * ((w - r) / (1 + r * w)) < 1 + e ^ 2)
    (X3 : -((w - r) / (1 + r * w)) * (1 + r * t) < (1 + t ^ 2) / z + r - t) (n2 : r * ((1 + c * e) * (1 + r * t)) < (1 + e ^ 2) * ((1 + t ^ 2) / z + r - t)) : False := by
  have k' := k.swap
  have z0 := k.basic.2.2.1
  obtain ⟨-, -, -, -, -, -, ⟨-, -, w0⟩, -⟩ := k
  obtain ⟨G0, GW⟩ := k'.uv
  have W0 := G0.trans GW
  obtain ⟨P, hP⟩ : ∃ P, P = (1 + t ^ 2) / z + r - t := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (w - r) / (1 + r * w) := ⟨_, rfl⟩
  rw [← hP] at P1 X3 n2; rw [← hX] at X1 X2 X3
  have P0 := r0.trans P1
  have iz : 0 < 1 / z := by positivity
  have Q0 : 0 < 1 / z + r := by linarith
  have rt := mul_pos r0 t0
  have eX : (1 + -r * (1 / w)) / (1 / w - -r) = X := by
    rw [hX]; have e1 : 1 + -r * (1 / w) = (w - r) / w := by field_simp; ring
    have e2 : 1 / w - -r = (1 + r * w) / w := by field_simp; ring
    rw [e1, e2, div_div_div_cancel_right₀ w0]
  have S0 : 0 < 1 + e ^ 2 + (-r) ^ 2 := by positivity
  have c1 : 0 < (1 + c * e) * (1 - -r * t) / P := div_pos (mul_pos G0 (by linarith)) P0
  have c2 : 0 < (1 + c * e) / (1 / z + r) := div_pos G0 Q0
  have c3 := div_pos S0 P0
  have c4 := div_pos S0 Q0
  have i0 : ∀ D, r < D → r * (-r + (1 + e ^ 2 + (-r) ^ 2) / D) < 1 + e ^ 2 := fun D hD => by
    have D0 := r0.trans hD
    have : r * ((1 + e ^ 2 + (-r) ^ 2) / D) < 1 + e ^ 2 + (-r) ^ 2 := by rw [mul_div_assoc', div_lt_iff₀ D0]; have := mul_lt_mul_of_pos_right hD S0; linarith
    linarith
  obtain ⟨l₂, hl⟩ : ∃ l₂, l₂ = max 0 (max (max (-r + (1 + e ^ 2 + (-r) ^ 2) / P) (-r + (1 + e ^ 2 + (-r) ^ 2) / (1 / z + r))) X) := ⟨_, rfl⟩
  have m0 : 0 ≤ l₂ := by rw [hl]; exact le_max_left _ _
  have m1 : -r + (1 + e ^ 2 + (-r) ^ 2) / P ≤ l₂ := by rw [hl]; exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have m2 : -r + (1 + e ^ 2 + (-r) ^ 2) / (1 / z + r) ≤ l₂ := by rw [hl]; exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have m3 : X ≤ l₂ := by rw [hl]; exact (le_max_right _ _).trans (le_max_right _ _)
  have p2 : r * l₂ < 1 + e ^ 2 := by rw [hl]; exact lt_max' (by rw [mul_zero]; exact W0) (lt_max' (lt_max' (i0 _ P1) (i0 _ (by linarith))) X2)
  obtain ⟨l₁, hl'⟩ : ∃ l₁, l₁ = max ((1 + c * e) * (1 - -r * t) / P) ((1 + c * e) / (1 / z + r)) := ⟨_, rfl⟩
  have n1 : (1 + c * e) * (1 - -r * t) / P ≤ l₁ := by rw [hl']; exact le_max_left _ _
  have n3 : (1 + c * e) / (1 / z + r) ≤ l₁ := by rw [hl']; exact le_max_right _ _
  have p1 : r * l₁ < 1 + e ^ 2 := by
    rw [hl']; refine lt_max' ?_ ?_
    · rw [mul_div_assoc', div_lt_iff₀ P0]; linarith
    · rw [mul_div_assoc', div_lt_iff₀ Q0]; have := mul_lt_mul_of_pos_left GW r0; have := mul_pos W0 iz; linarith
  by_cases sg : 0 ≤ X
  · have p3 : r * max l₁ X < 1 + e ^ 2 := lt_max' p1 X2
    have o1 := le_max_left l₁ X
    have o2 := le_max_right l₁ X
    refine k'.ad (P := P) (Q := 1 / z + r) (by rw [hP]; ring) (by ring) P0.ne' Q0.ne' (max l₁ X) 0 l₂ r ?_ m0 le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [zero_mul]; exact G0) p2 (by rw [zero_mul]; exact W0) p3 <;> (try rw [eX]) <;> linarith
  · have sg := not_le.1 sg
    have p4 : -X * l₁ < 1 + c * e := by
      rw [hl']; refine lt_max' ?_ ?_
      · rw [mul_div_assoc', div_lt_iff₀ P0]; have := mul_lt_mul_of_pos_left X3 G0; linarith
      · rw [mul_div_assoc', div_lt_iff₀ Q0]; have := mul_lt_mul_of_pos_right (by linarith : -X < 1 / z + r) G0; linarith
    have p5 : -X * l₂ < 1 + e ^ 2 := by have := mul_le_mul_of_nonneg_right (by linarith : -X ≤ r) m0; linarith
    refine k'.ad (P := P) (Q := 1 / z + r) (by rw [hP]; ring) (by ring) P0.ne' Q0.ne' l₁ (-X) l₂ r ?_ m0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p4 p2 p5 p1 <;> (try rw [eX]) <;> linarith

/-- The polynomial of 064zw1, section 2, at the upper bound for `z`. -/
theorem certificate (h0 : 0 < h) (t0 : 0 < t) (r0 : 0 < r) (th : t * h < 1) (rh : 1 < r * h) :
    0 < 4 * ((h + t) * (r * h - 1) * (3 + t * h) - 4 * t * (1 + r ^ 2) * (r * h - 1)) + (1 + h ^ 2) * (3 + t * h) * (4 * (r ^ 3 - t - 2 * r ^ 2 * t) + (1 + r ^ 2) * (3 + t * h) * (t + h)) := by
  obtain ⟨p, hp⟩ : ∃ p, p = r * h - 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 1 / t - h := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; linarith
  have q0 : 0 < q := by rw [hq]; have : h < 1 / t := by rw [lt_div_iff₀ t0]; linarith
                        linarith
  have er : r = (1 + p) / h := by rw [hp]; field_simp; ring
  have et : t = 1 / (h + q) := by rw [hq]; field_simp; ring
  have key : 4 * ((h + t) * (r * h - 1) * (3 + t * h) - 4 * t * (1 + r ^ 2) * (r * h - 1)) + (1 + h ^ 2) * (3 + t * h) * (4 * (r ^ 3 - t - 2 * r ^ 2 * t) + (1 + r ^ 2) * (3 + t * h) * (t + h)) =
      (74*h*p*q^2 + 73*h*p^2*q^2 + 24*h*p^3*q^2 + 25*h*q^2 + 36*h^2*p*q + 54*h^2*p*q^3 + 36*h^2*p^2*q + 45*h^2*p^2*q^3 + 12*h^2*p^3*q + 12*h^2*p^3*q^3 + 12*h^2*q + 21*h^2*q^3 + 152*h^3*p*q^2 + 138*h^3*p^2*q^2 + 40*h^3*p^3*q^2 + 55*h^3*q^2 + 144*h^4*p*q + 30*h^4*p*q^3 + 140*h^4*p^2*q + 9*h^4*p^2*q^3 + 44*h^4*p^3*q + 48*h^4*q + 18*h^4*q^3 + 16*h^5 + 48*h^5*p + 106*h^5*p*q^2 + 48*h^5*p^2 + 33*h^5*p^2*q^2 + 16*h^5*p^3 + 63*h^5*q^2 + 124*h^6*p*q + 40*h^6*p^2*q + 76*h^6*q + 9*h^6*q^3 + 32*h^7 + 48*h^7*p + 16*h^7*p^2 + 33*h^7*q^2 + 40*h^8*q + 16*h^9 + 36*p*q^3 + 36*p^2*q^3 + 12*p^3*q^3 + 12*q^3) / (h ^ 3 * (h + q) ^ 3) := by
    clear hp hq; rw [er, et]; field_simp; ring
  rw [key]; positivity

/-- 064zw1, section 2: `w = -h`, `1/r < h < 1/t`. -/
theorem Sb.opposite_mid (k : Sb t (-r) (-h) z d e a c) (t0 : 0 < t) (r0 : 0 < r) (h0 : 0 < h) (rh : 1 < r * h) (th : t * h < 1) : False := by
  obtain ⟨a0, c0, z0, X0, hM, dM, aM, eM, cM, uX⟩ := k.basic
  obtain ⟨U0, UV⟩ := k.uv
  have d0 := k.1
  have e0 := k.2.1
  have V0 := U0.trans UV
  have rr : 0 < r * h - 1 := by linarith
  have ht : 0 < t + h := by linarith
  have X1 : (t - -h) * (-r * -h - 1) = (t + h) * (r * h - 1) := by ring
  rw [X1] at X0 hM
  obtain ⟨M, hMM⟩ : ∃ M, M = d * e := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hMM]; positivity
  rw [← hMM] at hM dM eM cM
  have H0 : 0 < 1 + h ^ 2 := by positivity
  have n0 : 0 < 1 + t ^ 2 := by positivity
  have m0 : 0 < 1 + r ^ 2 := by positivity
  have hM' : M * ((t + h) * (r * h - 1)) = (1 + h ^ 2) * ((1 + t ^ 2) * (1 + r ^ 2)) := by rw [hM]; ring
  have F0 : 0 < (1 - t * h) / (t + h) := div_pos (by linarith) ht
  have ef : (1 + t * -h) / (-h - t) = -((1 - t * h) / (t + h)) := by rw [← neg_div_neg_eq, neg_div]; congr 2 <;> ring
  -- otherwise A, D
  have fail : z - t ≤ 0 ∨ (1 + d ^ 2) * (z - t) ≤ (1 - t * h) / (t + h) * (1 + d ^ 2 + t * z) := by
    by_contra con
    push Not at con
    obtain ⟨Q0, big⟩ := con
    obtain ⟨F, hF⟩ : ∃ F, F = (1 - t * h) / (t + h) := ⟨_, rfl⟩
    rw [← hF] at F0 ef big
    have FQ : F < z - t := by
      refine lt_of_mul_lt_mul_left (?_ : (1 + d ^ 2) * _ < (1 + d ^ 2) * _) V0.le
      have : 0 < F * (t * z) := by positivity
      linarith
    have Fr : F < r := by rw [hF, div_lt_iff₀ ht]; have := mul_pos r0 t0; have := mul_pos t0 h0; linarith
    obtain ⟨P, hP⟩ : ∃ P, P = z * (1 + (-r) ^ 2) - t - -r := ⟨_, rfl⟩
    have PQ : P = (z - t) * (1 + r ^ 2) + r * (1 + r * t) := by rw [hP]; ring
    have rt : 0 < 1 + r * t := by positivity
    have PQ' : z - t < P := by rw [PQ]; have : 0 < (z - t) * r ^ 2 + r * (1 + r * t) := by positivity
                               linarith
    have P0 : 0 < P := Q0.trans PQ'
    have FP : F * (1 + r * t) < P := by
      rw [PQ]; have := mul_lt_mul_of_pos_right Fr rt; have := mul_pos Q0 m0; linarith
    have S0 : 0 < 1 + d ^ 2 + t ^ 2 := by positivity
    have c1 : 0 < (1 + a * d) * (1 - t * -r) / P := div_pos (mul_pos U0 (by linarith)) P0
    have c2 : 0 < (1 + a * d) / (z - t) := div_pos U0 Q0
    have c3 := div_pos S0 P0
    have c4 := div_pos S0 Q0
    have c5 : (1 + d ^ 2 + t ^ 2) / P ≤ (1 + d ^ 2 + t ^ 2) / (z - t) := div_le_div_of_nonneg_left S0.le Q0 PQ'.le
    have q1 : F * max ((1 + a * d) * (1 - t * -r) / P) ((1 + a * d) / (z - t)) < 1 + a * d := by
      refine lt_max' ?_ ?_
      · rw [mul_div_assoc', div_lt_iff₀ P0]; have := mul_lt_mul_of_pos_left FP U0; linarith
      · rw [mul_div_assoc', div_lt_iff₀ Q0]; have := mul_lt_mul_of_pos_left FQ U0; linarith
    have q2 : F * (t + (1 + d ^ 2 + t ^ 2) / (z - t)) < 1 + d ^ 2 := by
      have e1 : t + (1 + d ^ 2 + t ^ 2) / (z - t) = (1 + d ^ 2 + t * z) / (z - t) := by field_simp; ring
      rw [e1, mul_div_assoc', div_lt_iff₀ Q0]; exact big
    have o1 := le_max_left ((1 + a * d) * (1 - t * -r) / P) ((1 + a * d) / (z - t))
    have o2 := le_max_right ((1 + a * d) * (1 - t * -r) / P) ((1 + a * d) / (z - t))
    refine k.ad hP rfl P0.ne' Q0.ne' (max ((1 + a * d) * (1 - t * -r) / P) ((1 + a * d) / (z - t))) F (t + (1 + d ^ 2 + t ^ 2) / (z - t)) F ?_ ?_ F0.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ q1 q2 q2 (q1.trans UV) <;> (try rw [ef]) <;> linarith
  -- the upper bound for `z`
  have zb : z * ((3 + t * h) * (t + h)) < 4 * (1 + t ^ 2) := by
    have th0 := mul_pos t0 h0
    have hz0 : z * (t + h) - (1 + t ^ 2) < (1 - t * h) * (t / M) := by
      rcases fail with q | q
      · have i1 := mul_le_mul_of_nonneg_right (by linarith : z ≤ t) ht.le
        have : 0 < (1 - t * h) * (t / M) := mul_pos (by linarith) (by positivity)
        linarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ ht] at q
        have i1 : (1 + d ^ 2) * (z * (t + h) - (1 + t ^ 2)) ≤ (1 - t * h) * (t * z) := by linarith
        rw [mul_div_assoc', lt_div_iff₀ M0]
        by_contra con
        have con := not_lt.1 con
        have i2 := mul_le_mul_of_nonneg_right con z0.le
        have i3 : 0 < (1 - t * h) * t := mul_pos (by linarith) t0
        have i4 : 0 < z * (t + h) - (1 + t ^ 2) := pos_of_mul_pos_left (i3.trans_le con) M0.le
        rw [dM] at i1; linarith
    have hη : (t / M) * (3 + t * h) ≤ 1 + t ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ M0]
      refine le_of_mul_le_mul_right (?_ : _ * ((t + h) * (r * h - 1)) ≤ _ * ((t + h) * (r * h - 1))) X0
      rw [mul_assoc (1 + t ^ 2) M, hM']
      have j1 : t * (t + h) ≤ 1 + t ^ 2 := by linarith
      have j2 : 4 * (r * h - 1) ≤ (1 + h ^ 2) * (1 + r ^ 2) := by have := sq_nonneg (r * h - 2); have := sq_nonneg h; have := sq_nonneg r; linarith
      have j3 := mul_le_mul j1 j2 (by linarith) n0.le
      have j4 := mul_le_mul_of_nonneg_left (by linarith : 3 + t * h ≤ 4) (by positivity : 0 ≤ t * ((t + h) * (r * h - 1)))
      have j5 : 1 * ((1 + t ^ 2) * ((1 + h ^ 2) * (1 + r ^ 2))) ≤ (1 + t ^ 2) * ((1 + t ^ 2) * ((1 + h ^ 2) * (1 + r ^ 2))) := mul_le_mul_of_nonneg_right (by have := sq_nonneg t; linarith) (by positivity)
      linarith
    have j1 := mul_lt_mul_of_pos_right hz0 (by linarith : 0 < 3 + t * h)
    have j2 := mul_le_mul_of_nonneg_left hη (by linarith : 0 ≤ 1 - t * h)
    linarith
  have zn : z * (t + h) < (1 + h ^ 2) * (1 + t ^ 2) := by
    -- from `4 n/(3 + τ)`; direct
    have hz0 : z * (t + h) - (1 + t ^ 2) < (1 - t * h) * (t / M) := by
      rcases fail with q | q
      · have i1 := mul_le_mul_of_nonneg_right (by linarith : z ≤ t) ht.le
        have : 0 < (1 - t * h) * (t / M) := mul_pos (by linarith) (by positivity)
        linarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ ht] at q
        have i1 : (1 + d ^ 2) * (z * (t + h) - (1 + t ^ 2)) ≤ (1 - t * h) * (t * z) := by linarith
        rw [mul_div_assoc', lt_div_iff₀ M0]
        by_contra con
        have con := not_lt.1 con
        have i2 := mul_le_mul_of_nonneg_right con z0.le
        have i3 : 0 < (1 - t * h) * t := mul_pos (by linarith) t0
        have i4 : 0 < z * (t + h) - (1 + t ^ 2) := pos_of_mul_pos_left (i3.trans_le con) M0.le
        rw [dM] at i1; linarith
    have hη : t / M ≤ h ^ 2 * (1 + t ^ 2) := by
      rw [div_le_iff₀ M0]
      refine le_of_mul_le_mul_right (?_ : _ * ((t + h) * (r * h - 1)) ≤ _ * ((t + h) * (r * h - 1))) X0
      rw [mul_assoc (h ^ 2 * (1 + t ^ 2)) M, hM']
      have j1 : t * (t + h) ≤ 1 + t ^ 2 := by linarith
      have j2 : r * h - 1 ≤ h ^ 2 * (1 + r ^ 2) := by have := mul_lt_mul_of_pos_left rh (by positivity : 0 < r * h); have := sq_nonneg h; linarith
      have j3 := mul_le_mul j1 j2 rr.le n0.le
      have j5 : 1 * ((1 + t ^ 2) * (h ^ 2 * (1 + r ^ 2))) ≤ ((1 + h ^ 2) * (1 + t ^ 2)) * ((1 + t ^ 2) * (h ^ 2 * (1 + r ^ 2))) := mul_le_mul_of_nonneg_right (by have : 0 < t ^ 2 + h ^ 2 + h ^ 2 * t ^ 2 := (by positivity); linarith) (by positivity)
      linarith
    have j2 := mul_le_mul_of_nonneg_left hη (by linarith : 0 ≤ 1 - t * h)
    have : 0 < t * h * (h ^ 2 * (1 + t ^ 2)) := by positivity
    linarith
  have zt : z * t < 1 + t ^ 2 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (t + h) < _ * (t + h)) ht.le
    have i1 := mul_lt_mul_of_pos_left zn t0
    have i2 := mul_pos (mul_pos h0 (by linarith : 0 < 1 - t * h)) n0
    linarith
  have P1 : 0 < (1 + t ^ 2) / z - t := by
    have : t < (1 + t ^ 2) / z := by rw [lt_div_iff₀ z0]; linarith
    linarith
  have eX : (-h - r) / (1 + r * -h) = (h + r) / (r * h - 1) := by rw [← neg_div_neg_eq]; congr 1 <;> ring
  have Xp : 0 < (h + r) / (r * h - 1) := by positivity
  have W1 : 1 + e ^ 2 = 1 + M / z := by rw [← eM]; field_simp
  have G1 : 1 + c * e = 1 + M / (z * (1 + r ^ 2)) := by
    have : c * e = M / (z * (1 + r ^ 2)) := by rw [eq_div_iff (by positivity), ← cM]; ring
    rw [this]
  have rt0 := mul_pos r0 t0
  refine k.ce t0 r0 (by linarith) (by rw [eX]; linarith) ?_ ?_ ?_
  · rw [eX, W1]
    have e1 : r * ((h + r) / (r * h - 1)) = 1 + (1 + r ^ 2) / (r * h - 1) := by field_simp; ring
    have i1 : (1 + r ^ 2) / (r * h - 1) < M / z := by
      rw [div_lt_div_iff₀ rr z0]
      refine lt_of_mul_lt_mul_right (?_ : _ * (t + h) < _ * (t + h)) ht.le
      have := mul_lt_mul_of_pos_left zn m0; linarith
    rw [e1]; linarith
  · rw [eX]; have := mul_pos Xp (by linarith : 0 < 1 + r * t); linarith
  · rw [W1, G1]
    have D0 : 0 < (3 + t * h) * (t + h) := by positivity
    -- f/z
    have f1 : 0 < -(t * (1 + r ^ 2) * z) + (1 + t ^ 2) + M / (1 + r ^ 2) * (r ^ 3 - t - 2 * r ^ 2 * t) + M * ((1 + t ^ 2) / z) := by
      have g1 : z ≤ 4 * (1 + t ^ 2) / ((3 + t * h) * (t + h)) := by rw [le_div_iff₀ D0]; exact zb.le
      have g2 : (3 + t * h) * (t + h) / 4 ≤ (1 + t ^ 2) / z := by rw [div_le_div_iff₀ (by norm_num) z0]; linarith
      have g3 := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ t * (1 + r ^ 2))
      have g4 := mul_le_mul_of_nonneg_left g2 M0.le
      have cert := certificate h0 t0 r0 th rh
      have eM' : M = (1 + h ^ 2) * ((1 + t ^ 2) * (1 + r ^ 2)) / ((t + h) * (r * h - 1)) := by rw [eq_div_iff X0.ne']; exact hM'
      have g5 : -(t * (1 + r ^ 2) * (4 * (1 + t ^ 2) / ((3 + t * h) * (t + h)))) + (1 + t ^ 2) + M / (1 + r ^ 2) * (r ^ 3 - t - 2 * r ^ 2 * t) + M * ((3 + t * h) * (t + h) / 4) =
          (1 + t ^ 2) / (4 * (3 + t * h) * ((t + h) * (r * h - 1))) * (4 * ((h + t) * (r * h - 1) * (3 + t * h) - 4 * t * (1 + r ^ 2) * (r * h - 1)) + (1 + h ^ 2) * (3 + t * h) * (4 * (r ^ 3 - t - 2 * r ^ 2 * t) + (1 + r ^ 2) * (3 + t * h) * (t + h))) := by
        rw [eM']; field_simp; ring
      have g6 : 0 < (1 + t ^ 2) / (4 * (3 + t * h) * ((t + h) * (r * h - 1))) := by positivity
      have g7 := mul_pos g6 cert
      rw [← g5] at g7; linarith
    have f2 := div_pos f1 z0
    have e2 : (1 + M / z) * ((1 + t ^ 2) / z + r - t) - r * ((1 + M / (z * (1 + r ^ 2))) * (1 + r * t)) = (-(t * (1 + r ^ 2) * z) + (1 + t ^ 2) + M / (1 + r ^ 2) * (r ^ 3 - t - 2 * r ^ 2 * t) + M * ((1 + t ^ 2) / z)) / z := by field_simp; ring
    rw [← e2] at f2; linarith

end SameBlocker
