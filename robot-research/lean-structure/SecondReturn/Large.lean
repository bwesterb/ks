import SecondReturn.Positive

/-! # Type 9 (064zn, sections 2-4; 064zzl; 064zzj): `t > 0`, the remaining regions with `m > 0`, and `u < 0` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SecondReturn

variable {b u a t m z M : ℝ}

theorem large_square {k H J : ℝ} (hH : H = 1 + k) (hJ : J = k * t + u) (k0 : 0 < k) (hz : z = u + M) (hm : k * (M * t) = 1 + u ^ 2) (t0 : 0 < t) (i4 : 4 * (t * (t - u)) ≤ 1) (JH : H * z ≤ J) : 24 / 5 ≤ k := by
  have i1 : H * M ≤ k * (t - u) := by rw [hJ, hH, hz] at JH; rw [hH]; linarith
  have i2 := mul_le_mul_of_nonneg_right i1 (mul_pos k0 t0).le
  have i3 := mul_le_mul_of_nonneg_left i4 (mul_pos k0 k0).le
  have i5 : H * (1 + u ^ 2) * 4 ≤ k * k := by rw [← hm]; linarith
  have i6 : 0 ≤ H * u ^ 2 := by rw [hH]; positivity
  have i7 : 4 * (1 + k) ≤ k * k := by rw [← hH]; linarith
  by_contra n
  have := mul_lt_mul_of_pos_right (not_le.1 n) k0; linarith [mul_pos k0 k0]

set_option maxHeartbeats 1000000 in
/-- **Drop B, E, D** for large `b²` (the last region of 064zn, section 4). -/
theorem Nin.bed_far {H J g U : ℝ} (h : Nin b u a t m z M) (hH : H = 1 + b ^ 2) (hJ : J = b ^ 2 * t + u) (hg : g = b ^ 2 * M - u) (hU : U = H + b ^ 2 * z ^ 2) (k5 : 24 / 5 ≤ b ^ 2) (z0 : 0 < z) (m0 : 0 < m) (J0 : 0 < J) (JH : H * z ≤ J) (mU : U ≤ m * z * H) (g0 : 0 < g) (a0 : a < 0) (gJ : J * g ≤ H) (aJ : -a * J ≤ H)
    (y3 : -(u * m) * 3 ≤ m * J - 1) (um : -u ≤ m) (Q : 0 < b ^ 2 * m * t - 1) (N0 : 0 ≤ (b ^ 2 * m * t - 1) * (H + b ^ 2 * m * z) - b ^ 2 * z * u * (1 + b ^ 2 * m ^ 2)) : False := by
  obtain ⟨k, hk⟩ : ∃ k, k = b ^ 2 := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; linarith
  have H0 : 0 < H := by rw [hH]; linarith
  have UH : H < U := by rw [hU]; have : 0 < b ^ 2 * z ^ 2 := by rw [← hk]; positivity
                        linarith
  have U0 : 0 < U := by linarith
  have mJ : U ≤ m * J := by have := mul_le_mul_of_nonneg_left JH m0.le; linarith
  obtain ⟨X, hX⟩ : ∃ X, X = m * J - 1 := ⟨_, rfl⟩
  have Xk : k ≤ X := by rw [hX, hk]; linarith
  rw [← hk] at k5 hJ hg
  have X0 : 0 < X := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = k * m * X + u := ⟨_, rfl⟩
  have km : 0 < k * m := mul_pos k0 m0
  have kmX : 23 * m ≤ k * m * X := by
    have i1 := mul_le_mul_of_nonneg_left (k5.trans Xk) km.le; have i2 := mul_le_mul_of_nonneg_right k5 m0.le; linarith
  have E95 : 19 / 20 * (k * m * X) ≤ E := by rw [hE]; linarith
  have E0 : 0 < E := by linarith
  have ktm : k * m * t - 1 = X - u * m := by rw [hX, hJ]; ring
  have zm : z < H * m := by
    have : 1 * (1 : ℝ) ≤ k := by linarith
    refine lt_of_mul_lt_mul_right (?_ : z * z < H * m * z) z0.le
    have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ k) (mul_pos z0 z0).le
    rw [hU, ← hk] at mU; linarith
  have D0 : 0 < H * m - z := sub_pos.2 zm
  have HD : 0 < H * (H * m - z) := mul_pos H0 D0
  have HE : 0 < H * E := mul_pos H0 E0
  have hP : -E = b ^ 2 * m * (1 - m * J) - u := by rw [← hk, hE, hX]; ring
  have iJ : 0 < 1 / J := by positivity
  obtain ⟨B₁, h1⟩ : ∃ B₁, B₁ = (3 * (H + k * m * z) / (2 * (k * m)) + z * (9 / 25 * k + 1 / 4)) / H := ⟨_, rfl⟩
  have e31 : 3 * (H + k * m * z) / (2 * (k * m)) = 3 / 2 * (H / (k * m)) + 3 / 2 * z := by field_simp
  have Hkm : 0 < H / (k * m) := div_pos H0 km
  have zk : 0 < z * (9 / 25 * k + 1 / 4) := by positivity
  have A1 : (X - u * m) / E ≤ 3 / (2 * (k * m)) := by
    rw [div_le_div_iff₀ E0 (by positivity)]
    have i1 := mul_le_mul_of_nonneg_left (by linarith : X - u * m ≤ 4 / 3 * X) km.le
    have : 9 * -u ≤ k * m * X := by linarith
    rw [hE]; linarith
  have f1 : 1 / (k * m) ≤ 3 / (2 * (k * m)) := by rw [div_le_div_iff₀ km (by positivity)]; linarith
  have f0 : 0 < 1 / (k * m) := by positivity
  have n1 : -E < 0 := by linarith
  have aH : -a / H ≤ 1 / J := by rw [div_le_div_iff₀ H0 J0]; linarith
  have B1 : z / H ≤ B₁ := by rw [h1, e31]; exact div_le_div_of_nonneg_right (by linarith) H0.le
  have hHk : 1 < H := by rw [hH, ← hk]; linarith
  have JD : H < J * (H * m - z) := by
    have i1 : H * z * (H * m - z) ≤ J * (H * m - z) := mul_le_mul_of_nonneg_right JH D0.le
    have i2 := mul_le_mul_of_nonneg_left mU H0.le
    rw [hU, ← hk] at i2
    have i3 := mul_lt_mul_of_pos_left hHk H0
    have i4 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ k) (mul_pos H0 (mul_pos z0 z0)).le
    linarith
  have kJU : H * H ≤ 121 / 100 * (J * (k * m)) := by
    have i0 : H ≤ 121 / 100 * k := by rw [hH, ← hk]; linarith
    have i1 := mul_le_mul_of_nonneg_left i0 H0.le
    have i2 := mul_le_mul_of_nonneg_left (UH.le.trans mJ) k0.le
    linarith
  have Hdiv : H / (k * m) * H ≤ 121 / 100 * J := by rw [div_mul_eq_mul_div, div_le_iff₀ km]; linarith
  have BH : max B₁ (U / (H * (H * m - z))) * (H ^ 2) < J * U := by
    refine max_lt' ?_ ?_
    · have : B₁ * H ^ 2 = (3 / 2 * (H / (k * m)) + 3 / 2 * z + z * (9 / 25 * k + 1 / 4)) * H := by rw [h1, e31]; field_simp
      rw [this]
      have i1 := mul_le_mul_of_nonneg_right JH (by linarith : 0 ≤ 9 / 25 * k + 7 / 4)
      have i2 := mul_lt_mul_of_pos_left UH J0
      have i3 : J * H = J + J * k := by rw [hH, ← hk]; ring
      have i4 := mul_le_mul_of_nonneg_left k5 J0.le
      linarith
    · have : U / (H * (H * m - z)) * H ^ 2 = U * H / (H * m - z) := by field_simp
      rw [this, div_lt_iff₀ D0]; have := mul_lt_mul_of_pos_left JD U0; linarith
  have AH : 3 / (2 * (k * m)) * H < J := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have i2 := mul_le_mul_of_nonneg_left (UH.le.trans mJ) k0.le
    have i3 := mul_le_mul_of_nonneg_right k5 H0.le
    linarith
  have N1 : (X - u * m) * (H + k * m * z) - k * z * u * (1 + k * m ^ 2) ≤ B₁ * (H * E) := by
    have i0 : B₁ * (H * E) = E * (3 / (2 * (k * m))) * (H + k * m * z) + z * (9 / 25 * k + 1 / 4) * E := by rw [h1]; field_simp
    have i1 := mul_le_mul_of_nonneg_right ((div_le_iff₀ E0).1 A1) (by positivity : 0 ≤ H + k * m * z)
    have i2 := mul_le_mul_of_nonneg_left um (mul_pos k0 z0).le
    have i3 := mul_le_mul_of_nonneg_left (by linarith : -(u * m) ≤ X / 3) (by positivity : 0 ≤ k * (k * m) * z)
    have i4 := mul_le_mul_of_nonneg_left E95 (by positivity : 0 ≤ z * (9 / 25 * k + 1 / 4))
    have i5 := mul_le_mul_of_nonneg_left (k5.trans Xk) (by positivity : 0 ≤ z * (k * m))
    have i6 : 0 ≤ k * (k * m) * z * X := by positivity
    rw [i0]; generalize 3 / (2 * (k * m)) = q at i1 ⊢; have i7 : 0 ≤ z * (k * m) * X := by positivity
    linarith only [i1, i2, i3, i4, i5, i6, i7]
  subst hk
  refine h.bed H J g (-E) hH hJ hg hP z0 m0 J0.ne' zm (by have := mul_pos E0 Q; linarith) (3 / (2 * (b ^ 2 * m))) (max B₁ (U / (H * (H * m - z)))) (1 / J) (1 / J) (by positivity) iJ.le iJ.le
    (B1.trans (le_max_left _ _)) (by have : 0 < 3 / (2 * (b ^ 2 * m)) := by positivity
                                     linarith) le_rfl ?_ ?_ ?_ aH f1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := div_pos g0 H0; have := (div_pos z0 H0).le.trans (B1.trans (le_max_left _ (U / (H * (H * m - z))))); linarith
  · rw [div_le_div_iff₀ H0 J0]; linarith
  · have := div_pos (neg_pos.2 a0) H0; have : 0 < 3 / (2 * (b ^ 2 * m)) := by positivity
    linarith
  · refine le_trans ?_ (le_max_left _ _)
    have : (H + b ^ 2 * m * z) / (H * (b ^ 2 * m)) = (H / (b ^ 2 * m) + z) / H := by rw [div_add' _ _ _ km.ne', div_div]; congr 1 <;> ring
    rw [this, h1, e31]; exact div_le_div_of_nonneg_right (by linarith) H0.le
  · rw [ktm, div_neg]; exact neg_le_neg A1
  · rw [div_neg]; have := div_pos Q E0; linarith
  · rw [mul_neg, div_neg]; refine neg_le_neg (le_trans ?_ (le_max_left _ _)); rw [div_le_iff₀ HE, ktm]; exact N1
  · rw [mul_neg, div_neg]; have := div_nonneg N0 HE.le; linarith
  · rw [← hU, ← div_le_iff₀ HD]; exact le_max_right _ _
  · rw [mul_one_div, div_mul_eq_mul_div, div_lt_one J0]; exact AH
  · rw [← hU, mul_one_div, div_mul_eq_mul_div, div_lt_iff₀ J0]
    have i1 := mul_lt_mul_of_pos_right AH H0; have := mul_lt_mul_of_pos_left UH J0; linarith
  · rw [← hU, mul_one_div, div_mul_eq_mul_div, div_lt_iff₀ J0]; linarith
  · rw [← hU, mul_one_div, div_mul_eq_mul_div, div_lt_iff₀ J0]; linarith

/-- The case of 064zzl, section 1: stars C, E. -/
theorem Nin.ce_pos {H J U : ℝ} (h : Nin b u a t m z M) (hH : H = 1 + b ^ 2) (hJ : J = b ^ 2 * t + u) (hU : U = H + b ^ 2 * z ^ 2) (u0 : 0 < u) (ut : u < t) (m0 : 0 < m) (M0 : 0 < M) (a0 : a < 0) (mz : m * z * H ≤ 1) (UJ : J * U ≤ z * H) : False := by
  have hb := h.1
  have ht := h.2.2.2.1
  have hm := h.2.2.2.2.1
  have hz := h.2.2.2.2.2.1
  have b2 : 0 < b ^ 2 := by positivity
  have t0 : 0 < t := u0.trans ut
  have uz : u < z := by linarith
  have z0 : 0 < z := by linarith
  obtain ⟨g, hg⟩ : ∃ g, g = b ^ 2 * M - u := ⟨_, rfl⟩
  obtain ⟨JM, Jg, Uz, gt, i4, i5, ag⟩ := basics hH hJ hg hU b2 t0 z0 hz hm ht
  have H1 : 1 < H := by rw [hH]; linarith
  have H0 : 0 < H := by linarith
  have J0 : 0 < J := by rw [hJ]; positivity
  have g0 : 0 < g := by linarith
  have U0 : 0 < U := by rw [hU]; positivity
  have HU : H ≤ U := by rw [hU]; have : 0 < b ^ 2 * z ^ 2 := by positivity
                        linarith
  have ua : 0 < u - a := by linarith
  have tM := mul_pos t0 M0
  have ktz : b ^ 2 * t * z = 1 + u ^ 2 + b ^ 2 * t * u := by rw [hz]; linear_combination hm
  have ktu : 0 < b ^ 2 * t * u := by positivity
  have uu : 0 < u ^ 2 := by positivity
  -- `t M (z M - 1) ≥ 1`
  have big : 1 ≤ t * M * (z * M - 1) := by
    have i1 : b ^ 2 * z ≤ (M - b ^ 2 * t) * H := by
      have e : J * U = b ^ 2 * t * H + u * H + J * (b ^ 2 * z ^ 2) := by rw [hU, mul_add]; nth_rw 1 [hJ]; ring
      have : b ^ 2 * t * (b ^ 2 * z ^ 2) ≤ J * (b ^ 2 * z ^ 2) := mul_le_mul_of_nonneg_right (by rw [hJ]; linarith) (by positivity)
      have e2 : b ^ 2 * t * (b ^ 2 * z ^ 2) = b ^ 2 * z * (1 + u ^ 2 + b ^ 2 * t * u) := by rw [← ktz]; ring
      have : 0 < b ^ 2 * z * (u ^ 2 + b ^ 2 * t * u) := by positivity
      have e3 : z * H = u * H + M * H := by rw [hz]; ring
      rw [e, e3] at UJ; linarith
    have i2 := mul_le_mul_of_nonneg_right i1 M0.le
    have i3 : M ^ 2 ≤ z * M := by have := mul_pos u0 M0; rw [hz]; linarith
    have i5 : b ^ 2 ≤ M ^ 2 - 1 := by
      have e : (M - b ^ 2 * t) * H * M = M ^ 2 * (1 + b ^ 2) - (1 + u ^ 2) * (1 + b ^ 2) := by rw [← hH]; linear_combination (-H) * hm
      rw [e] at i2; have := mul_le_mul_of_nonneg_left i3 b2.le; have := mul_pos b2 uu; linarith
    have i6 := mul_le_mul_of_nonneg_left (i5.trans (sub_le_sub_right i3 1)) tM.le
    linarith
  have zM : 1 < z * M := by
    by_contra n; have := mul_nonneg tM.le (sub_nonneg.2 (not_lt.1 n)); linarith
  have z1 : 1 < z := by
    by_contra n; have := mul_le_mul_of_nonneg_left (not_lt.1 n) z0.le; have := mul_pos u0 z0; have : z * M = z * z - u * z := by rw [hz]; ring
    linarith
  have Jz : J ≤ z := by
    refine le_of_mul_le_mul_right (?_ : _ * H ≤ _ * H) H0; have := mul_le_mul_of_nonneg_left HU J0.le; linarith
  have d0 : 0 < t - u := sub_pos.2 ut
  have td : t * (t - u) ≤ 1 / 4 := by linarith
  -- `((M + t) / z)² ≤ z M`
  have sq : (M + t) ^ 2 ≤ z ^ 2 * (z * M) := by
    refine le_of_mul_le_mul_left (?_ : t * _ ≤ t * _) t0
    have e : M + t = z + (t - u) := by rw [hz]; ring
    have i1 : z ≤ t * (z * (z * (z * M - 1))) := by
      refine le_of_mul_le_mul_right (?_ : _ * M ≤ _ * M) M0
      have := mul_le_mul_of_nonneg_left big (mul_pos z0 z0).le
      have := mul_le_mul_of_nonneg_left (by linarith : M ≤ z) z0.le; linarith
    have i2 := mul_le_mul_of_nonneg_right td d0.le
    have i3 := mul_le_mul_of_nonneg_left td z0.le
    have i4 : t - u ≤ 1 := by
      by_contra n; have n := not_le.1 n; have := mul_lt_mul_of_pos_left n t0; linarith
    rw [e]; linarith
  have Mt : 0 < M + t := by linarith
  have mM : m * H ≤ M := by
    refine le_of_mul_le_mul_left (?_ : z * _ ≤ z * _) z0; linarith
  have mk : M * b ^ 2 ≤ (M - m) * H := by rw [hH] at mM ⊢; linarith
  have Mm : 0 < M - m := by
    refine pos_of_mul_pos_left (?_ : 0 < _ * H) H0.le; have := mul_pos M0 b2; linarith
  -- the second slope of D
  obtain ⟨n₂, hn⟩ : ∃ n₂, n₂ = (1 + u * z + m * g) / (M - m) := ⟨_, rfl⟩
  have n2 : n₂ ≤ J + (M + t) / (z * M) := by
    rw [hn, div_le_iff₀ Mm]
    have i1 : 1 + u * z + m * g = J * (M - m) + m * (b ^ 2 * (M + t)) := by rw [← JM, hg, hJ]; ring
    have i2 : m * b ^ 2 ≤ (M - m) / (z * M) := by
      rw [le_div_iff₀ (mul_pos z0 M0)]
      have i3 := mul_le_mul_of_nonneg_left mk (mul_pos m0 z0).le
      have i4 := mul_le_mul_of_nonneg_right mz Mm.le
      linarith
    have i5 := mul_le_mul_of_nonneg_right i2 Mt.le
    have i6 : (M - m) / (z * M) * (M + t) = (M + t) / (z * M) * (M - m) := by ring
    rw [i1, add_mul]; linarith
  have Jn : J ≤ n₂ := by
    rw [hn, le_div_iff₀ Mm]; have := mul_pos m0 J0; have := mul_pos m0 g0; linarith
  have n0 : 0 < n₂ := J0.trans_le Jn
  have cg : n₂ * g < U := by
    have i1 := mul_le_mul_of_nonneg_right n2 g0.le
    have i2 : (M + t) / (z * M) * g ≤ (M + t) / (z * M) * (b ^ 2 * M) := mul_le_mul_of_nonneg_left (by rw [hg]; linarith) (by positivity)
    have i3 : (M + t) / (z * M) * (b ^ 2 * M) = b ^ 2 * ((M + t) / z) := by field_simp
    have i5 : (M + t) / z < z ^ 2 + z * (t - u) := by
      rw [div_lt_iff₀ z0]
      have e : M + t = z + (t - u) := by rw [hz]; ring
      have j1 := mul_lt_mul_of_pos_left z1 z0
      have j2 := mul_lt_mul_of_pos_left j1 z0
      have j3 := mul_lt_mul_of_pos_right (z1.trans (by linarith : z < z * z)) d0
      rw [e]; linarith
    have i6 := mul_lt_mul_of_pos_left i5 b2
    rw [hU]; linarith
  have c1z : n₂ * (M + t) < t * U * z := by
    have i1 := mul_le_mul_of_nonneg_right n2 Mt.le
    have i2 : (M + t) / (z * M) * (M + t) ≤ z ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos z0 M0)]; linarith
    have i3 : J * (M + t) ≤ t * H * z := by
      have e : J * (M + t) = J * z + J * (t - u) := by rw [hz]; ring
      have e2 : t * H * z = J * z + (t - u) * z := by rw [hH, hJ]; ring
      have := mul_le_mul_of_nonneg_right Jz d0.le
      rw [e, e2]; linarith
    have i4 : t * U * z = t * H * z + z ^ 2 * (1 + u ^ 2 + b ^ 2 * t * u) := by rw [← ktz, hU]; ring
    have : 0 < z ^ 2 * (u ^ 2 + b ^ 2 * t * u) := by positivity
    rw [i4]; linarith
  obtain ⟨f, hf⟩ : ∃ f, f = (1 + u * a) / (u - a) := ⟨_, rfl⟩
  have ff : f * (u - a) = 1 + u * a := by rw [hf]; exact div_mul_cancel₀ _ ua.ne'
  have ua1 : 0 < 1 + u * a := by
    have e : t * (1 + a ^ 2) = u - a := ht
    have : -a * t < 1 := by
      refine lt_of_mul_lt_mul_left (?_ : -a * _ < -a * _) (neg_pos.2 a0).le; linarith
    have := mul_lt_mul_of_pos_right ut (neg_pos.2 a0); linarith
  have f0 : 0 < f := by rw [hf]; exact div_pos ua1 ua
  have fg := f_le_g ht gt ff t0 ua
  have iz : 0 < 1 / z := by positivity
  have ft0 : 0 < f * t / (M + t) := by positivity
  have wJ : (1 + u * z) / M = J := by rw [div_eq_iff M0.ne']; exact JM.symm
  have um0 : 0 < u * m / (M - m) := by positivity
  have umz : u * m / (M - m) ≤ 1 / z := by
    rw [div_le_div_iff₀ Mm z0]
    have i1 : J ≤ z * H := by have := mul_lt_mul_of_pos_left H1 z0; linarith
    have i2 := mul_le_mul_of_nonneg_right i1 (mul_pos M0 m0).le
    have i3 := mul_le_mul_of_nonneg_left mz M0.le
    have i4 : J * (M * m) = (1 + u * z) * m := by rw [← JM]; ring
    linarith
  refine h.ce U f g (by rw [hU, hH]) hg ff t0 M0 Mm.ne' (max (1 / z) (f * t / (M + t))) 0 g n₂ (iz.le.trans (le_max_left _ _)) g0.le le_rfl (by rw [wJ]; exact neg_le_neg Jn) (by rw [wJ]; linarith) (by linarith) (le_max_left _ _) (by linarith) le_rfl
    (by linarith) (umz.trans (le_max_left _ _)) (by rw [← hn]) (by rw [← hn]; linarith) (by linarith) (le_max_right _ _) (by linarith) fg (by rw [zero_mul, zero_mul]; exact t0) cg (by rw [zero_mul, zero_mul]; exact mul_pos t0 U0) ?_
  rw [mul_right_comm]; refine lt_max' ?_ ?_
  · rw [mul_one_div, div_lt_iff₀ z0]; exact c1z
  · have : n₂ * (M + t) * (f * t / (M + t)) = n₂ * f * t := by field_simp
    rw [this]; have := mul_le_mul_of_nonneg_left fg n0.le; have := mul_lt_mul_of_pos_right cg t0; have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fg n0.le) t0.le; linarith

/-- `t > u > 0`, `m > 0`. -/
theorem Nin.far_pos (h : Nin b u a t m z M) (u0 : 0 < u) (ut : u < t) (m0 : 0 < m) : False := by
  have hb := h.1
  have ht := h.2.2.2.1
  have hm := h.2.2.2.2.1
  have hz := h.2.2.2.2.2.1
  have b2 : 0 < b ^ 2 := by positivity
  have t0 : 0 < t := u0.trans ut
  have M0 : 0 < M := by
    by_contra n; have := mul_nonneg b2.le (mul_nonneg (neg_nonneg.2 (not_lt.1 n)) t0.le); have := sq_nonneg u; linarith
  have uz : u < z := by linarith
  have z0 : 0 < z := by linarith
  have a0 : a < 0 := by
    by_contra n; have := mul_nonneg t0.le (sq_nonneg a); linarith
  obtain ⟨H, hH⟩ : ∃ H, H = 1 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = b ^ 2 * t + u := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = b ^ 2 * M - u := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = H + b ^ 2 * z ^ 2 := ⟨_, rfl⟩
  obtain ⟨JM, Jg, Uz, gt, i4, i5, ag⟩ := basics hH hJ hg hU b2 t0 z0 hz hm ht
  have H1 : 1 < H := by rw [hH]; linarith
  have H0 : 0 < H := by linarith
  have J0 : 0 < J := by rw [hJ]; positivity
  have uz1 : 0 < 1 + u * z := by positivity
  have UH : H < U := by rw [hU]; have : 0 < b ^ 2 * z ^ 2 := by positivity
                        linarith
  rcases le_or_gt (H * z) J with q | q
  · by_cases c : z * m * H < U
    · refine h.be_pos hH hJ hU t0 z0 m0 a0 J0 c ?_ uz1
      have := mul_lt_mul_of_pos_left (H1.trans UH) J0; linarith
    have c := not_lt.1 c
    have k5 := large_square hH hJ b2 hz hm t0 i4 q
    have mJ : U ≤ m * J := by have := mul_le_mul_of_nonneg_left q m0.le; linarith
    have kt : b ^ 2 * u ≤ b ^ 2 * t := mul_le_mul_of_nonneg_left ut.le b2.le
    have um := mul_pos u0 m0
    have kmt : U * (4 / 5) ≤ b ^ 2 * m * t := by
      have e : m * J = b ^ 2 * m * t + u * m := by rw [hJ]; ring
      have i1 := mul_le_mul_of_nonneg_left kt m0.le
      have i2 := mul_le_mul_of_nonneg_right k5 um.le
      linarith
    have αt : -a * t < 1 := by
      have e : t * (1 + a ^ 2) = u - a := ht
      refine lt_of_mul_lt_mul_left (?_ : -a * _ < -a * _) (neg_pos.2 a0).le
      linarith
    refine h.bed_far hH hJ hg hU k5 z0 m0 J0 q (by linarith) (by linarith) a0 ?_ ?_ ?_ (by linarith) ?_ ?_
    · rw [Jg]; have := mul_pos (mul_pos b2 z0) (sub_pos.2 ut); linarith
    · have i1 := mul_lt_mul_of_pos_left αt b2; have i2 := mul_lt_mul_of_pos_right ut (neg_pos.2 a0)
      rw [hJ, hH]; linarith
    · linarith
    · rw [hH] at UH; linarith
    · have zt : z ≤ t := by
        refine le_of_mul_le_mul_left (?_ : H * _ ≤ H * _) H0; rw [hJ] at q; rw [hH] at q ⊢; linarith
      have e : (b ^ 2 * m * t - 1) * (H + b ^ 2 * m * z) - b ^ 2 * z * u * (1 + b ^ 2 * m ^ 2) = b ^ 2 * (b ^ 2 * m ^ 2 * (z * (t - u))) + b ^ 2 * (b ^ 2 * m * t) + b ^ 2 * m * (t - z) - H - b ^ 2 * (z * u) := by rw [hH]; ring
      have i1 : 0 ≤ b ^ 2 * (b ^ 2 * m ^ 2 * (z * (t - u))) := by have := sub_pos.2 ut; positivity
      have i2 : 0 ≤ b ^ 2 * m * (t - z) := mul_nonneg (by positivity) (sub_nonneg.2 zt)
      have i3 := mul_le_mul_of_nonneg_left kmt b2.le
      have i5 := mul_le_mul_of_nonneg_right k5 (by linarith : 0 ≤ U)
      have i6 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left uz z0) b2
      have i7 : U = H + b ^ 2 * (z * z) := by rw [hU]; ring
      rw [e]; linarith
  · by_cases c : 1 < m * z * H
    · have im : 0 < 1 / m := by positivity
      have iz : 0 < 1 / z := by positivity
      refine h.ab u (1 / z) (max J (1 / m)) 0 u0.le (im.le.trans (le_max_right _ _)) iz.le le_rfl (by linarith) le_rfl (by rw [← hJ]; linarith) (by rw [← hJ]; exact le_max_left _ _) (by linarith) (le_max_right _ _) (by rw [neg_div]) (by rw [neg_div]; linarith) ?_ (by rw [zero_mul, ← hH]; exact H0) ?_ (by rw [zero_mul, ← hH]; exact H0)
      · rw [one_div_mul_eq_div, div_lt_one z0]; exact uz
      · rw [← hH, one_div_mul_eq_div, div_lt_iff₀ z0]; refine max_lt q ?_
        rw [div_lt_iff₀ m0]; linarith
    have c := not_lt.1 c
    by_cases d : z * H < J * U
    · exact h.be_pos hH hJ hU t0 z0 m0 a0 J0 (by linarith) d uz1
    exact h.ce_pos hH hJ hU u0 ut m0 M0 a0 c (not_lt.1 d)

/-- `t > 0`, `u < 0`, `z > 0`. -/
theorem Nin.cross (h : Nin b u a t m z M) (u0 : u < 0) (t0 : 0 < t) (z0 : 0 < z) (uz1 : 1 + u * z ≠ 0) : False := by
  have hb := h.1
  have m00 := h.2.2.1.2.1
  have ht := h.2.2.2.1
  have hm := h.2.2.2.2.1
  have hz := h.2.2.2.2.2.1
  have b2 : 0 < b ^ 2 := by positivity
  have v0 : 0 < -u := neg_pos.2 u0
  have M0 : 0 < M := by linarith
  have a0 : a < u := by have := mul_pos t0 (by positivity : 0 < 1 + a ^ 2); linarith
  have a1 : a < 0 := a0.trans u0
  obtain ⟨H, hH⟩ : ∃ H, H = 1 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = b ^ 2 * t + u := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = b ^ 2 * M - u := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = H + b ^ 2 * z ^ 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + b ^ 2 * m ^ 2 := ⟨_, rfl⟩
  obtain ⟨JM, Jg, Uz, gt, i4, i5, ag⟩ := basics hH hJ hg hU b2 t0 z0 hz hm ht
  have H1 : 1 < H := by rw [hH]; linarith
  have H0 : 0 < H := by linarith
  have S1 : 1 ≤ S := by rw [hS]; have : 0 ≤ b ^ 2 * m ^ 2 := by positivity
                        linarith
  have iu : 1 / u < 0 := one_div_neg.2 u0
  have ia : 1 / a < 0 := one_div_neg.2 a1
  have iau : 1 / u < 1 / a := (one_div_lt_one_div_of_neg u0 a1).2 a0
  have UH : H < U := by rw [hU]; have : 0 < b ^ 2 * z ^ 2 := by positivity
                        linarith
  rcases lt_or_gt_of_ne m00 with m0 | m0
  · have q : (1 - b ^ 2 * m * t) / u < 0 := div_neg_of_pos_of_neg (by have := mul_pos (mul_pos b2 (neg_pos.2 m0)) t0; linarith) u0
    have zl : ∀ x : ℝ, x * 0 < 1 := fun x => by rw [mul_zero]; exact one_pos
    have l1 := le_max_left (-1 / u) z
    have l2 := le_max_right (-1 / u) z
    have e1 : -1 / u = -(1 / u) := neg_div _ _
    refine h.ad u0.ne 0 (max (-1 / u) z) 0 (max (-((1 - b ^ 2 * m * t) / u)) (max (z - m) (-1 / u))) le_rfl le_rfl (by linarith) ?_ m0.le (by linarith) iu.le ?_ q.le (by linarith) (by linarith) ?_ (by linarith) (by linarith) ia.le ?_ ia.le (zl _) ?_ ?_ ?_
    · have := (le_max_left (z - m) (-1 / u)).trans (le_max_right (-((1 - b ^ 2 * m * t) / u)) _); linarith
    · have := le_max_left (-((1 - b ^ 2 * m * t) / u)) (max (z - m) (-1 / u)); linarith
    · have := (le_max_left (z - m) (-1 / u)).trans (le_max_right (-((1 - b ^ 2 * m * t) / u)) _); linarith
    · have := (le_max_right (z - m) (-1 / u)).trans (le_max_right (-((1 - b ^ 2 * m * t) / u)) _); linarith
    all_goals rw [← hS]; exact (zl _).trans_le S1
  have iz : 0 < 1 / z := by positivity
  have im : 0 < 1 / m := by positivity
  rcases lt_or_gt_of_ne uz1 with uz | uz
  · -- `1 + u z < 0`
    have J0 : J < 0 := by
      refine neg_of_mul_neg_left (?_ : J * M < 0) M0.le; rw [JM]; exact uz
    have zv : 1 / z < -u := by rw [div_lt_iff₀ z0]; linarith
    have kt0 := mul_pos b2 t0
    have mH : m * H ≤ -u := by
      by_contra n; have n := not_le.1 n
      have vm : -u * (1 / m) < H := by rw [mul_one_div, div_lt_iff₀ m0]; linarith
      refine h.ab 0 (-u) (1 / m) (-J) le_rfl im.le v0.le (by linarith) (by linarith) u0.le (by rw [← hJ]; linarith) (by rw [← hJ]; linarith) (by linarith) le_rfl (by rw [neg_div]; linarith) (by rw [neg_div]; linarith) (by rw [mul_zero]; exact one_pos) ?_ (by rw [← hH]; exact vm) (by rw [mul_zero, ← hH]; exact H0)
      rw [← hH]; have := mul_lt_mul_of_pos_right (by linarith : -J < -u) im; linarith
    have mS : S ≤ m * z := by
      by_contra n; have n := not_le.1 n
      have q : (1 - b ^ 2 * m * t) / u < m := by
        rw [div_lt_iff_of_neg u0]; have := mul_lt_mul_of_pos_right J0 m0; rw [hJ] at this; linarith
      have q2 : -z ≤ (1 - b ^ 2 * m * t) / u := by
        rw [le_div_iff_of_neg u0]; have := mul_pos kt0 m0; linarith
      have uz' : -(1 / u) < z := by rw [← div_neg, div_lt_iff₀ v0]; linarith
      refine h.ad u0.ne 0 z m z le_rfl m0.le z0.le (by linarith) le_rfl (by linarith) iu.le q2 q.le le_rfl (by linarith) (by linarith) (by linarith) (by linarith) ia.le (by linarith) (by linarith) (by rw [mul_zero]; exact one_pos) ?_ ?_ ?_
      · rw [← hS]; linarith
      · rw [← hS]; linarith
      · rw [mul_zero, ← hS]; linarith
    have h' : Nin b (- -u) (- -a) t m z M := by rw [neg_neg, neg_neg]; exact h
    exact h'.bce v0 t0 m0 (by linarith) z0 (by rw [hJ] at J0; linarith) (by rw [← hH]; exact mH) (by rw [← hS]; exact mS)
  · have J0 : 0 < J := by
      refine pos_of_mul_pos_left (?_ : 0 < J * M) M0.le; rw [JM]; exact uz
    have vz : -u < 1 / z := by rw [lt_div_iff₀ z0]; linarith
    have tt : 4 * (t * (t + -u)) ≤ 1 := by linarith
    rcases le_or_gt (H * z) J with q | q
    · by_cases c : z * m * H < U
      · refine h.be_pos hH hJ hU t0 z0 m0 a1 J0 c ?_ uz
        have := mul_lt_mul_of_pos_left (H1.trans UH) J0; linarith
      have c := not_lt.1 c
      have k5 := large_square hH hJ b2 hz hm t0 i4 q
      have mJ : U ≤ m * J := by have := mul_le_mul_of_nonneg_left q m0.le; linarith
      have mz1 : 1 < m * z := by
        refine lt_of_mul_lt_mul_right (?_ : _ * H < _ * H) H0.le; linarith
      have vm : -u < m := vz.trans (by rw [div_lt_iff₀ z0]; exact mz1)
      have kt0 : -u < b ^ 2 * t := by rw [hJ] at J0; linarith
      have mv := mul_pos v0 m0
      have eJ : m * J = b ^ 2 * m * t + u * m := by rw [hJ]; ring
      have Q : 0 < b ^ 2 * m * t - 1 := by linarith
      -- the failure of the stars A, D
      have vt : u ^ 2 * m < t := by
        by_contra n; have n := not_lt.1 n
        have S0 : 0 < S := by linarith
        have iv : z < -(1 / u) := by rw [← div_neg, lt_div_iff₀ v0]; linarith
        have iv0 : 0 < -(1 / u) := by linarith
        have q1 : (1 - b ^ 2 * m * t) / u = (b ^ 2 * m * t - 1) / -u := by rw [← neg_div_neg_eq]; congr 1; ring
        have q0 : 0 < (b ^ 2 * m * t - 1) / -u := div_pos Q v0
        have cc : max m ((b ^ 2 * m * t - 1) / -u) * -(1 / u) < S := by
          rw [← div_neg]
          refine max_lt' ?_ ?_
          · rw [mul_one_div, div_lt_iff₀ v0]
            by_contra n2; have n2 := not_lt.1 n2
            have i1 : -u * (b ^ 2 * m ^ 2) < m := by rw [hS] at n2; linarith
            have i2 : -u * (b ^ 2 * m) < 1 := by
              refine lt_of_mul_lt_mul_right (?_ : _ * m < _ * m) m0.le; linarith
            have i3 := mul_lt_mul_of_pos_right i2 v0
            have i4 := mul_le_mul_of_nonneg_left n b2.le
            linarith
          · rw [mul_one_div, div_div, div_lt_iff₀ (mul_pos v0 v0)]
            have i1 := mul_le_mul_of_nonneg_left n (mul_pos b2 m0).le
            have := mul_pos v0 v0
            rw [hS]; linarith
        have ml := lt_of_lt_of_le m0 (le_max_left m ((b ^ 2 * m * t - 1) / -u))
        refine h.ad u0.ne 0 (-(1 / u)) (max m ((b ^ 2 * m * t - 1) / -u)) (-(1 / u)) le_rfl ml.le iv0.le (by linarith) (le_max_left _ _) (by linarith) iu.le (by rw [q1]; linarith) (by rw [q1]; exact le_max_right _ _) (by linarith) (by linarith) (by linarith) (by have := le_max_left m ((b ^ 2 * m * t - 1) / -u); linarith) (by linarith) ia.le (by linarith) (by linarith) (by rw [mul_zero]; exact one_pos) ?_ ?_ ?_
        · rw [← hS, mul_comm]; exact cc
        · rw [← hS, mul_comm]; exact cc
        · rw [mul_zero, ← hS]; exact S0
      have y3 : -(u * m) * 3 ≤ m * J - 1 := by
        by_contra n; have n := not_le.1 n
        have i1 : b ^ 2 * (-(u * m)) ^ 2 < b ^ 2 * m * t := by
          have := mul_lt_mul_of_pos_left vt (mul_pos b2 m0); linarith
        obtain ⟨X, hX⟩ : ∃ X, X = m * J - 1 := ⟨_, rfl⟩
        obtain ⟨y, hy⟩ : ∃ y, y = -(u * m) := ⟨_, rfl⟩
        rw [← hX, ← hy] at n
        have i2 : b ^ 2 * m * t = X + 1 + y := by rw [hX, hy, eJ]; ring
        rw [i2, ← hy] at i1
        have X5 : 24 / 5 ≤ X := by rw [hX]; linarith
        have y0 : 0 < y := by linarith
        have i3 := mul_le_mul_of_nonneg_right k5 (sq_nonneg y)
        have i4 := mul_lt_mul_of_pos_right n y0
        have i5 := mul_le_mul_of_nonneg_right X5 y0.le
        have i6 := mul_lt_mul_of_pos_left n (by linarith : 0 < X)
        have i7 := mul_le_mul_of_nonneg_right X5 (by linarith : 0 ≤ X)
        linarith
      refine h.bed_far hH hJ hg hU k5 z0 m0 J0 q (by linarith) (by linarith) a1 ?_ ?_ y3 vm.le Q ?_
      · rw [Jg]; have := mul_pos (mul_pos b2 z0) (by linarith : 0 < t - u); linarith
      · have αt : -a * t < 1 := by
          have e : t * (1 + a ^ 2) = u - a := ht
          refine lt_of_mul_lt_mul_left (?_ : -a * _ < -a * _) (neg_pos.2 a1).le
          linarith
        have i1 := mul_lt_mul_of_pos_left αt b2; have i2 := mul_pos v0 (neg_pos.2 a1)
        rw [hJ, hH]; linarith
      · have i1 := mul_pos Q (by positivity : 0 < H + b ^ 2 * m * z)
        have i2 : 0 < b ^ 2 * z * -u * (1 + b ^ 2 * m ^ 2) := by positivity
        linarith
    · by_cases c : 1 < m * z * H
      · have mzH : 1 / m < H * z := by rw [div_lt_iff₀ m0]; linarith
        have ll := lt_of_lt_of_le im (le_max_right J (1 / m))
        refine h.ab 0 (1 / z) (max J (1 / m)) 0 le_rfl ll.le iz.le le_rfl (by linarith) u0.le (by rw [← hJ]; linarith) (by rw [← hJ]; exact le_max_left _ _) (by linarith) (le_max_right _ _) (by rw [neg_div]) (by rw [neg_div]; linarith) (by rw [mul_zero]; exact one_pos) (by rw [zero_mul, ← hH]; exact H0) ?_ (by rw [zero_mul, ← hH]; exact H0)
        rw [← hH, one_div_mul_eq_div, div_lt_iff₀ z0]; exact max_lt q mzH
      have c := not_lt.1 c
      by_cases d : z * H < J * U
      · exact h.be_pos hH hJ hU t0 z0 m0 a1 J0 (by linarith) d uz
      have d := not_lt.1 d
      refine h.bec H J g U hH hJ hg hU u0 t0 z0 m0 J0 ?_ c (by linarith) a1 ?_
      · by_contra n; have n := not_le.1 n
        have i1 := mul_le_mul_of_nonneg_right d M0.le
        have i2 : J * U * M = (1 + u * z) * U := by rw [← JM]; ring
        have i3 : z * (z + -u) < 1 / 4 := by
          have j1 := mul_lt_mul_of_pos_right n (by linarith : 0 < z + -u)
          have j2 := mul_lt_mul_of_pos_left (by linarith : z + -u < t + -u) t0
          linarith
        have zu := mul_pos z0 v0
        have zz := mul_pos z0 z0
        rw [i2, show M = z + -u by linarith, hU] at i1
        have i5 := mul_lt_mul_of_pos_left (by linarith : z * z + 2 * (z * -u) < 1) H0
        have i6 := mul_lt_mul_of_pos_left (by linarith : z * -u < 1) (mul_pos b2 zz)
        linarith
      · refine lt_of_le_of_ne ag fun e => ?_
        have e1 := i5
        have : 1 + u ^ 2 - u * t + a * t = 0 := by rw [← gt, ← e]; ring
        rw [this, zero_mul] at e1
        have := pow_eq_zero_iff (two_ne_zero) |>.1 e1
        have := mul_pos v0 (neg_pos.2 a1); linarith

end SecondReturn
