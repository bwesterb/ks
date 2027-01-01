import ReturnTypes.Cases

/-! # Type 8 (064zl): the case `t > u`, and the case `t < 0` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace ReturnTypes

variable {b u a t m z : ℝ}

theorem key_s {s Z : ℝ} (hs : 9 / 25 < s) (Z0 : 0 ≤ Z) (hZ : Z < s + 1 / 2) : Z * ((1 + s) * (1 + 2 * s) / 4 - s ^ 2 * (1 + s + 1)) < (3 / 2 * s + s ^ 2 - 1 / 2) * (1 + s + 1) := by
  have s0 : 0 < s := by linarith
  have a1 : 0 < s - 9 / 25 := by linarith
  have a2 := mul_pos s0 a1
  have a3 := pow_pos s0 3; have a4 := pow_pos s0 4
  rcases le_total ((1 + s) * (1 + 2 * s) / 4 - s ^ 2 * (1 + s + 1)) 0 with q | q
  · have := mul_nonneg Z0 (neg_nonneg.2 q)
    have : 0 < (3 / 2 * s + s ^ 2 - 1 / 2) * (1 + s + 1) := mul_pos (by linarith) (by linarith)
    linarith
  · have := mul_le_mul_of_nonneg_right hZ.le q
    linarith

/-- **Case II**: `-1/u < a < 0`, `z < t`, `mz > 1`, `z (1+2u²) ≥ m L`. -/
theorem Ret.three (h : Ret b u a t m z) (ha : a < 0) (u0 : 0 < u) (t0 : 0 < t) (m0 : 0 < m) (z0 : 0 < z) (ut1 : u < t) (zt : z < t) (mz : 1 < m * z) (zj : z * (1 + u ^ 2 + m * t) ≤ t * (1 + u ^ 2 + m * u)) (zD : m * (1 + u ^ 2) ≤ z * (1 + 2 * u ^ 2)) : False := by
  have ht := h.2.2.1
  have A0 : 0 < 1 + a ^ 2 := by positivity
  obtain ⟨-, -, t4⟩ := at_le ht
  have α0 : 0 < -a := neg_pos.2 ha
  have at1 : -a * t < 1 := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (1 + a ^ 2) < _ * (1 + a ^ 2)) A0.le
    have e : -a * t * (1 + a ^ 2) = -a * u + a ^ 2 := by linear_combination (-a) * ht
    have i : t * (1 + a ^ 2) - u * (1 + a ^ 2) = -a * (1 + a * u) := by linear_combination ht
    have i1 : 0 < (t - u) * (1 + a ^ 2) := mul_pos (sub_pos.2 ut1) A0
    have i2 : 0 < 1 + a * u := by
      by_contra n; have := mul_nonneg α0.le (neg_nonneg.2 (not_lt.1 n)); linarith
    rw [e]; linarith
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + u ^ 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = L + m * t := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = W + L * z ^ 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = t + L * m - m * u * t := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = t + L * (m + u) := ⟨_, rfl⟩
  have D0 : 0 < 1 + 2 * u ^ 2 := by positivity
  rw [← hL] at zj zD
  rw [← hW] at zj
  have L0 : 0 < L := by rw [hL]; positivity
  have L1 : 1 ≤ L := by rw [hL]; linarith [sq_nonneg u]
  have mt := mul_pos m0 t0; have mu := mul_pos m0 u0
  have W0 : 0 < W := by rw [hW]; positivity
  have mt1 : 1 < m * t := mz.trans (mul_lt_mul_of_pos_left zt m0)
  have tu := sub_pos.2 ut1
  have tt : t * t ≤ u * t + 1 / 4 := by linarith
  have uu : u * t ≤ u ^ 2 + 1 / 4 := by have := mul_pos tu tu; have := mul_pos u0 tu; linarith
  -- `u > 3/5`
  have z2 : L < z ^ 2 * (1 + 2 * u ^ 2) := by
    have i1 := mul_le_mul_of_nonneg_left zD z0.le; have i2 := mul_lt_mul_of_pos_right mz L0; linarith
  have t2 : z ^ 2 < t ^ 2 := pow_lt_pow_left₀ zt z0.le two_ne_zero
  have u35 : 3 / 5 < u := by
    by_contra n
    have n := not_lt.1 n
    have i1 : L < t ^ 2 * (1 + 2 * u ^ 2) := z2.trans (mul_lt_mul_of_pos_right t2 D0)
    have i2 : t ≤ 221 / 250 := by
      by_contra c
      have c := not_le.1 c
      have := mul_le_mul_of_nonneg_right n t0.le
      have := mul_pos (sub_pos.2 c) t0; linarith
    have i3 : t ^ 2 ≤ 391 / 500 := by have := mul_le_mul i2 i2 t0.le (by norm_num); linarith
    have i4 : u ^ 2 ≤ 9 / 25 := by have := mul_le_mul n n u0.le (by norm_num); linarith
    have i5 := mul_le_mul_of_nonneg_right i3 D0.le
    rw [hL] at i1; linarith
  have s36 : 9 / 25 < u ^ 2 := by have := mul_lt_mul u35 u35.le (by norm_num) u0.le; linarith
  have t2u : t < 2 * u := by
    by_contra n
    have := mul_nonneg t0.le (sub_nonneg.2 (not_lt.1 n)); have := mul_lt_mul_of_pos_left ut1 u0; linarith
  have mu2 : 1 / 2 < m * u := by have := mul_lt_mul_of_pos_left t2u m0; linarith
  have mtu : m * (t - u) * (4 * L) ≤ 1 + 2 * u ^ 2 := by
    have i1 := mul_le_mul_of_nonneg_right zD (mul_pos t0 tu).le
    have i2 := mul_le_mul_of_nonneg_left t4 D0.le
    have i3 := mul_le_mul_of_nonneg_right zt.le (by positivity : 0 ≤ (1 + 2 * u ^ 2) * (t - u))
    have i4 := mul_le_mul_of_nonneg_right zD tu.le
    linarith
  have mtu2 : m * (t - u) ≤ 1 / 2 := by
    refine le_of_mul_le_mul_right (mtu.trans ?_) (by positivity : 0 < 4 * L); rw [hL]; linarith
  have mu3 : u ^ 2 / 2 < m * u ^ 3 := by have := mul_lt_mul_of_pos_right mu2 (pow_pos u0 2); linarith
  -- `δ = L (L + mu) - W`
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = L * (L + m * u) - W := ⟨_, rfl⟩
  have δe : δ = u ^ 2 + u ^ 4 + m * u ^ 3 - m * (t - u) := by rw [hδ, hW, hL]; ring
  have u4 : 81 / 625 < u ^ 4 := by have := mul_lt_mul s36 s36.le (by norm_num) (by positivity); linarith
  have δ1 : 3 / 2 * u ^ 2 + u ^ 4 - 1 / 2 < δ := by rw [δe]; linarith
  have δ0 : 0 < δ := by linarith
  have ut : u * t < L := by rw [hL]; linarith
  have tz : t * z < u * t + 1 / 4 := (mul_lt_mul_of_pos_left zt t0).trans_le tt
  have S0 : 1 < W - t * z := by rw [hW]; linarith
  have g : z * (t - u) < 1 / 4 := (mul_lt_mul_of_pos_right zt tu).trans_le (by linarith)
  have mLz : m * L * z ≤ z ^ 2 * (1 + 2 * u ^ 2) := by have := mul_le_mul_of_nonneg_left zD z0.le; linarith
  have LD : L ^ 2 = 1 + 2 * u ^ 2 + u ^ 4 := by rw [hL]; ring
  have z20 : 0 < z ^ 2 := by positivity
  have mLz2 : m * L * z < L ^ 2 * z ^ 2 := by rw [LD]; have := mul_pos z20 (pow_pos u0 4); linarith
  refine h.neg ha u0 t0 m0 z0 L W X y Y hL hW hX hy hY ut (by linarith) (sub_pos.1 (hδ ▸ δ0)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- S2
    have W2 : L + 1 < W := by rw [hW]; linarith
    have i1 := mul_le_mul_of_nonneg_right mLz W0.le
    have i2 : (1 + 2 * u ^ 2) * W = L ^ 2 * W - u ^ 4 * W := by rw [LD]; ring
    have i3 := mul_le_mul_of_nonneg_left mtu (by positivity : 0 ≤ L * z ^ 2)
    have e : L * (L + m * u) * X = L * (L + m * u) * W + L ^ 2 * z ^ 2 * W - L ^ 2 * z ^ 2 * (m * (t - u)) := by rw [hX, hW]; ring
    have e1 : L * (L + m * u) = δ + W := by rw [hδ]; ring
    rw [e, e1]
    -- it remains `z² (L D/4 - u⁴ W) < δ W`
    have k1 := mul_lt_mul_of_pos_left W2 δ0
    have k2 := mul_lt_mul_of_pos_left W2 (by positivity : 0 < z ^ 2 * u ^ 4)
    have k3 := mul_lt_mul_of_pos_right δ1 (by positivity : 0 < L + 1)
    have s0 : 0 < u ^ 2 := by positivity
    have zs : z ^ 2 < u ^ 2 + 1 / 2 := by linarith
    have key : z ^ 2 * (L * (1 + 2 * u ^ 2) / 4 - u ^ 4 * (L + 1)) < (3 / 2 * u ^ 2 + u ^ 4 - 1 / 2) * (L + 1) := by
      have := key_s (s := u ^ 2) (Z := z ^ 2) s36 z20.le zs
      rw [hL]; linarith
    have e5 : L * z ^ 2 * (1 + 2 * u ^ 2) = z ^ 2 * (L * (1 + 2 * u ^ 2)) := by ring
    have e6 : z ^ 2 * (1 + 2 * u ^ 2) * W = z ^ 2 * (L ^ 2 * W - u ^ 4 * W) := by rw [← i2]; ring
    rw [e6] at i1; rw [e5] at i3
    linarith
  · -- S3
    have i0 : L + m * u < W := by rw [hW]; have := mul_pos m0 tu; linarith
    have J0 : 0 < L + m * u := by positivity
    have i1 : t * z * (L + m * u) < t * t * (L + m * u) := by gcongr
    have i2 : t * z * (L + m * u) * W ≤ t * t * (L + m * u) * (L + m * u) := by have := mul_le_mul_of_nonneg_left zj (by positivity : 0 ≤ t * (L + m * u)); linarith
    have i3 : t * t < u ^ 2 + m * u := by linarith
    have i4 : t * z * (L + m * u) < (L + m * u) * (u ^ 2 + m * u) := by
      refine i1.trans ?_; rw [mul_comm]; exact mul_lt_mul_of_pos_left i3 J0
    have i5 := mul_lt_mul_of_pos_right i0 (by positivity : 0 < u ^ 2 + m * u)
    have e : (W - t * z) * (L + m * u) = W + W * (u ^ 2 + m * u) - t * z * (L + m * u) := by rw [show L + m * u = 1 + (u ^ 2 + m * u) by rw [hL]; ring]; ring
    rw [e]; linarith
  · -- S4
    have e : L ^ 2 * z ^ 2 - L * (u - t + m) * z + L ^ 2 + L * (m * u) - W = (L ^ 2 * z ^ 2 - m * L * z) + L * z * (t - u) + δ := by rw [hδ]; ring
    have := mul_pos (mul_pos L0 z0) tu
    rw [e]; linarith
  · -- S5
    have : t * (t - u) < t * m := by linarith
    have := lt_of_mul_lt_mul_left this t0.le; linarith
  · -- S6
    have i1 : L * t * z < L * (u * t + 1 / 4) := by have := mul_lt_mul_of_pos_left tz L0; linarith
    have i2 : L ^ 2 * m * z ≤ L ^ 2 * m * u + L ^ 2 * (m * (t - u)) := by have := mul_le_mul_of_nonneg_left zt.le (by positivity : 0 ≤ L ^ 2 * m); linarith
    have i3 : L * (u * t) < L * (m * z) * (u * t) := by have := mul_lt_mul_of_pos_right mz (by positivity : 0 < L * (u * t)); linarith
    have i4 : L * (u * t) < u * t * W := by rw [hW]; have : 0 < u * t * (m * t) := by positivity
                                            linarith
    have i5 : L ^ 2 * (m * (t - u)) < L ^ 2 * (m * m) := by
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      refine mul_lt_mul_of_pos_left ?_ m0
      refine lt_of_mul_lt_mul_left (?_ : t * _ < t * _) t0.le; linarith
    have i6 : m * L * Y = m * L * t + L ^ 2 * (m * m) + L ^ 2 * m * u := by rw [hY]; ring
    have i7 : 0 < m * L ^ 2 * u * z ^ 2 := by positivity
    have i8 : L < m * L * t := by have := mul_lt_mul_of_pos_left mt1 L0; linarith
    have i9 : 0 < L * (u * t) := by positivity
    rw [i6]; linarith
  · have := mul_lt_mul_of_pos_left g L0
    rw [hW]; linarith
  · linarith
  · have i0 : 0 < W + m * L * z := by positivity
    have i1 := mul_lt_mul_of_pos_right at1 i0
    have i2 := mul_le_mul_of_nonneg_right L1 W0.le
    rw [hX]; linarith
  · linarith

end ReturnTypes
