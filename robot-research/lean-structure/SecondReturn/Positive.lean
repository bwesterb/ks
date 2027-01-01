import SecondReturn.Back
import SecondReturn.Far
import SecondReturn.Abc

/-! # Type 9 (064zn, sections 2-4): `t > 0`, `u > 0` -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes

namespace SecondReturn

variable {b u a t m z M : ℝ}

/-- Identities and inequalities for `t > 0`, `1 + uz > 0`. -/
theorem basics {k H J g U : ℝ} (hH : H = 1 + k) (hJ : J = k * t + u) (hg : g = k * M - u) (hU : U = H + k * z ^ 2) (k0 : 0 < k) (t0 : 0 < t) (z0 : 0 < z) (hz : z = u + M) (hm : k * (M * t) = 1 + u ^ 2) (ht : t * (1 + a ^ 2) = u - a) :
    J * M = 1 + u * z ∧ J * g = H - k * z * (t - u) ∧ U - z * g = (1 + u * z) * H ∧ t * g = 1 + u ^ 2 - u * t ∧ 4 * (t * (t - u)) ≤ 1 ∧ (1 + u * a) ^ 2 = (1 + u ^ 2 - u * t + a * t) * (1 + a ^ 2) ∧ -a ≤ g := by
  have gt : t * g = 1 + u ^ 2 - u * t := by rw [hg]; linear_combination hm
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have i4 : 4 * (t * (t - u)) ≤ 1 := by
    have : 4 * t * (t * (1 + a ^ 2)) = 4 * t * (u - a) := by rw [ht]
    have := sq_nonneg (2 * t * a + 1); linarith
  have i5 : (1 + u * a) ^ 2 = (1 + u ^ 2 - u * t + a * t) * (1 + a ^ 2) := by linear_combination (u - a) * ht
  refine ⟨by rw [hJ, hz]; linear_combination hm, by rw [hJ, hg, hH, hz]; linear_combination (k + 1) * hm, by rw [hU, hg, hH, hz]; ring, gt, i4, i5, ?_⟩
  have : 0 ≤ 1 + u ^ 2 - u * t + a * t := by
    by_contra n; have := mul_pos (neg_pos.2 (not_le.1 n)) A0; have := sq_nonneg (1 + u * a); linarith
  refine le_of_mul_le_mul_right (?_ : _ * t ≤ _ * t) t0; linarith

theorem f_le_g {f g : ℝ} (ht : t * (1 + a ^ 2) = u - a) (gt : t * g = 1 + u ^ 2 - u * t) (ff : f * (u - a) = 1 + u * a) (t0 : 0 < t) (ua : 0 < u - a) : f ≤ g := by
  have e : (g - f) * (t * (u - a)) = a ^ 2 * (1 + u ^ 2) * t := by linear_combination (u - a) * gt - t * ff - (1 + u ^ 2) * ht
  have : 0 ≤ a ^ 2 * (1 + u ^ 2) * t := by positivity
  rw [← e] at this; exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this (mul_pos t0 ua))

/-- `0 < t < u`, `m > 0`: the stars A, B or B, E. -/
theorem Nin.near_pos (h : Nin b u a t m z M) (t0 : 0 < t) (ut : t < u) (m0 : 0 < m) : False := by
  have hb := h.1
  have ht := h.2.2.2.1
  have hm := h.2.2.2.2.1
  have hz := h.2.2.2.2.2.1
  have b2 : 0 < b ^ 2 := by positivity
  have u0 : 0 < u := t0.trans ut
  have M0 : 0 < M := by
    by_contra n; have := mul_nonneg b2.le (mul_nonneg (neg_nonneg.2 (not_lt.1 n)) t0.le); have := sq_nonneg u; linarith
  have uz : u < z := by linarith
  have z0 : 0 < z := by linarith
  obtain ⟨H, hH⟩ : ∃ H, H = 1 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = b ^ 2 * t + u := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = b ^ 2 * M - u := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = H + b ^ 2 * z ^ 2 := ⟨_, rfl⟩
  obtain ⟨JM, Jg, Uz, gt, i4, i5, ag⟩ := basics hH hJ hg hU b2 t0 z0 hz hm ht
  have H1 : 1 < H := by rw [hH]; linarith
  have H0 : 0 < H := by linarith
  have J0 : 0 < J := by rw [hJ]; positivity
  have zg : z * g < U := by have := mul_pos (by positivity : 0 < 1 + u * z) H0; linarith
  have g0 : 0 < g := by
    refine (mul_pos_iff_of_pos_left t0).1 ?_; rw [gt]; have := mul_pos u0 (sub_pos.2 ut); linarith
  have JHz : J < H * z := by rw [hJ, hH]; have := mul_lt_mul_of_pos_left (ut.trans uz) b2; linarith
  have im : 0 < 1 / m := by positivity
  have iz : 0 < 1 / z := by positivity
  have iJ : 0 < 1 / J := by positivity
  by_cases q : 1 < m * z * H
  · refine h.ab u (1 / z) (max J (1 / m)) 0 u0.le (im.le.trans (le_max_right _ _)) iz.le le_rfl (by linarith) le_rfl (by rw [← hJ]; linarith) (by rw [← hJ]; exact le_max_left _ _) (by linarith) (le_max_right _ _) (by rw [neg_div]) (by rw [neg_div]; linarith) ?_ (by rw [zero_mul, ← hH]; exact H0) ?_ (by rw [zero_mul, ← hH]; exact H0)
    · rw [one_div_mul_eq_div, div_lt_one z0]; exact uz
    · rw [← hH, one_div_mul_eq_div, div_lt_iff₀ z0]; refine max_lt JHz ?_
      rw [div_lt_iff₀ m0]; linarith
  have q := not_lt.1 q
  have mz : m * z < 1 := by have := mul_lt_mul_of_pos_left H1 (mul_pos m0 z0); linarith
  have gJ : (1 + b ^ 2 + b ^ 2 * z * (u - t)) / (b ^ 2 * t + u) = g := by rw [← hJ, div_eq_iff J0.ne']; linarith
  have za : z * -a < U := by have := mul_le_mul_of_nonneg_left ag z0.le; linarith
  have c21a : z * (1 / J) * H < U := by
    rw [mul_one_div, div_mul_eq_mul_div, div_lt_iff₀ J0]
    have i1 : z * (1 / 1) ≤ z := by linarith
    have i2 : z < J + b ^ 2 * (t * z ^ 2) := by
      have : b ^ 2 * (t * z ^ 2) = (1 + u ^ 2) * z + b ^ 2 * t * (u * z) := by rw [hz]; linear_combination (u + M) * hm
      have : 0 < u ^ 2 * z + b ^ 2 * t * (u * z) := by positivity
      linarith
    have i3 := mul_lt_mul_of_pos_right i2 H0
    have i4 : b ^ 2 * z ^ 2 * (H * t) ≤ b ^ 2 * z ^ 2 * J := mul_le_mul_of_nonneg_left (by rw [hH, hJ]; linarith) (by positivity)
    rw [hU]; linarith
  have U0 : 1 < U := by rw [hU]; have : 0 < b ^ 2 * z ^ 2 := by positivity
                        linarith
  have up : m * (1 + b ^ 2) - z ≤ 1 / z := by rw [← hH, le_div_iff₀ z0]; have := mul_pos z0 z0; linarith
  by_cases a0 : 0 < a
  · have au : a < u := by have := mul_pos t0 (by positivity : 0 < 1 + a ^ 2); linarith
    have az : a < z := au.trans uz
    refine h.be (by rw [← hJ]; exact J0.ne') (max (1 / J) m) (a / H) (max g (1 / z)) z (m0.le.trans (le_max_right _ _)) (g0.le.trans (le_max_left _ _)) (by positivity) le_rfl (by have := le_max_right g (1 / z); linarith)
      (by rw [← hJ]; have : 0 < a / H := by positivity
          linarith) (by rw [← hJ]; exact le_max_left _ _) (by rw [gJ]; linarith) (by rw [gJ]; exact le_max_left _ _) (by have : 0 < a / H := by positivity
                                                                                                                         linarith) (le_max_right _ _) (by have := mul_pos m0 (by positivity : 0 < 1 + b ^ 2); linarith) (up.trans (le_max_right _ _))
      (by rw [← hH, neg_div]) (by rw [← hH, neg_div]; have : 0 < a / H := by positivity
                                  have := le_max_right (1 / J) m; linarith) (by linarith) (by have := le_max_right g (1 / z); linarith) ?_ ?_ ?_ ?_ <;> rw [← hH]
    · rw [div_mul_eq_mul_div, div_mul_cancel₀ _ H0.ne']
      refine lt_max' ?_ ?_
      · rw [mul_one_div, div_lt_one J0, hJ]; have := mul_pos b2 t0; linarith
      · have := mul_lt_mul_of_pos_right az m0; linarith
    · rw [← hU]; refine lt_max' zg ?_
      rw [mul_one_div_cancel z0.ne']; exact U0
    · rw [← hU, div_mul_eq_mul_div, div_mul_cancel₀ _ H0.ne']
      refine lt_max' ?_ ?_
      · have := mul_lt_mul_of_pos_right az g0; linarith
      · rw [mul_one_div]; have : a / z < 1 := by rw [div_lt_one z0]; exact az
        linarith
    · rw [← hU]
      rcases max_choice (1 / J) m with e | e <;> rw [e]
      · exact c21a
      · linarith
  · have a0 := not_lt.1 a0
    have aH : 0 ≤ -a / H := div_nonneg (by linarith) H0.le
    refine h.be (by rw [← hJ]; exact J0.ne') (max (1 / J) (max m (-a / H))) 0 (max g (max (1 / z) (-a))) z (iJ.le.trans (le_max_left _ _)) (g0.le.trans (le_max_left _ _)) le_rfl le_rfl (by have := (le_max_left (1 / z) (-a)).trans (le_max_right g _); linarith)
      (by rw [← hJ]; linarith) (by rw [← hJ]; exact le_max_left _ _) (by rw [gJ]; linarith) (by rw [gJ]; exact le_max_left _ _) (by linarith) ((le_max_left _ _).trans (le_max_right _ _)) (by have := mul_pos m0 (by positivity : 0 < 1 + b ^ 2); linarith) (up.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (by rw [← hH]; linarith) (by rw [← hH]; exact (le_max_right _ _).trans (le_max_right _ _)) (by linarith) ((le_max_right _ _).trans (le_max_right _ _)) ?_ ?_ ?_ ?_ <;> rw [← hH]
    · rw [zero_mul, zero_mul]; exact one_pos
    · rw [← hU]; refine lt_max' zg (lt_max' ?_ za)
      rw [mul_one_div_cancel z0.ne']; exact U0
    · rw [← hU, zero_mul, zero_mul]; linarith
    · rw [← hU]
      rcases max_choice (1 / J) (max m (-a / H)) with e | e <;> rw [e]
      · exact c21a
      · rcases max_choice m (-a / H) with e | e <;> rw [e]
        · linarith
        · have : z * (-a / H) * H = z * -a := by field_simp
          rw [this]; exact za

/-- `0 < t < u`, `m = -n < 0`: the stars A, B, C; B, E; or C, E. -/
theorem Nin.near_neg {n : ℝ} (h : Nin b u a t (-n) z M) (t0 : 0 < t) (ut : t < u) (n0 : 0 < n) : False := by
  have hb := h.1
  have a00 := h.2.1
  have ht := h.2.2.2.1
  have hm := h.2.2.2.2.1
  have hz := h.2.2.2.2.2.1
  have b2 : 0 < b ^ 2 := by positivity
  have u0 : 0 < u := t0.trans ut
  have M0 : 0 < M := by
    by_contra n; have := mul_nonneg b2.le (mul_nonneg (neg_nonneg.2 (not_lt.1 n)) t0.le); have := sq_nonneg u; linarith
  have uz : u < z := by linarith
  have z0 : 0 < z := by linarith
  obtain ⟨H, hH⟩ : ∃ H, H = 1 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = b ^ 2 * t + u := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = b ^ 2 * M - u := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = H + b ^ 2 * z ^ 2 := ⟨_, rfl⟩
  obtain ⟨JM, Jg, Uz, gt, i4, i5, ag⟩ := basics hH hJ hg hU b2 t0 z0 hz hm ht
  have H1 : 1 < H := by rw [hH]; linarith
  have H0 : 0 < H := by linarith
  have J0 : 0 < J := by rw [hJ]; positivity
  have zg : z * g < U := by have := mul_pos (by positivity : 0 < 1 + u * z) H0; linarith
  have g0 : 0 < g := by
    refine (mul_pos_iff_of_pos_left t0).1 ?_; rw [gt]; have := mul_pos u0 (sub_pos.2 ut); linarith
  have U1 : 1 < U := by rw [hU]; have : 0 < b ^ 2 * z ^ 2 := by positivity
                        linarith
  rcases le_or_gt J (n * H) with q | q
  · exact h.abc t0 ut n0 z0 M0 (by rw [← hJ, ← hH]; exact q)
  have ug : u * g < U := by have := mul_lt_mul_of_pos_right uz g0; linarith
  have Jgz : (J + z) * g < U := by
    have e : U - (J + z) * g = z * J := by
      have : J * g = H - b ^ 2 * z * (t - u) := Jg
      have e2 : z * g = U - (1 + u * z) * H := by linarith
      rw [add_mul, this, e2, hH, hJ]; ring
    have := mul_pos z0 J0; linarith
  by_cases a0 : 0 < a
  · have au : a < u := by have := mul_pos t0 (by positivity : 0 < 1 + a ^ 2); linarith
    have gJ : (1 + b ^ 2 + b ^ 2 * z * (u - t)) / (b ^ 2 * t + u) = g := by rw [← hJ, div_eq_iff J0.ne']; linarith
    have iJ : 0 < 1 / J := by positivity
    have aH : 0 < a / H := by positivity
    have uJ : u < J := by rw [hJ]; have := mul_pos b2 t0; linarith
    have nH := mul_pos n0 H0
    have iJg : H * (1 / J) ≤ g := by
      rw [mul_one_div, div_le_iff₀ J0]; have := mul_pos (mul_pos b2 z0) (sub_pos.2 ut); linarith
    refine h.be (by rw [← hJ]; exact J0.ne') (1 / J) (max n (a / H)) g (J + z) iJ.le g0.le (n0.le.trans (le_max_left _ _)) (by linarith) (by linarith)
      (by rw [← hJ]; have := le_max_left n (a / H); linarith) (by rw [← hJ]) (by rw [gJ]; linarith) (by rw [gJ]) (neg_le_neg (le_max_left _ _)) (by linarith) (by rw [← hH]; linarith) (by rw [← hH]; linarith)
      (by rw [← hH, neg_div]; exact neg_le_neg (le_max_right _ _)) (by rw [← hH, neg_div]; linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_ <;> rw [← hH]
    · rw [mul_one_div, div_mul_eq_mul_div, div_lt_one J0]; refine max_lt' q ?_
      rw [div_mul_cancel₀ _ H0.ne']; linarith
    · rw [← hU]; exact Jgz
    · rw [← hU, mul_right_comm]; have : max n (a / H) * H < J := max_lt' q (by rw [div_mul_cancel₀ _ H0.ne']; linarith)
      have := mul_lt_mul_of_pos_right this g0; have := mul_pos z0 g0; linarith
    · rw [← hU]; have := mul_le_mul_of_nonneg_left iJg (by linarith : 0 ≤ J + z); linarith
  · have a0 : a < 0 := lt_of_le_of_ne (not_lt.1 a0) a00
    have ua : 0 < u - a := by linarith
    have αt : 1 ≤ -a * t := by
      have e : t * (1 + a ^ 2) = u - a := ht
      refine le_of_mul_le_mul_left (?_ : -a * _ ≤ -a * _) (neg_pos.2 a0)
      have : 0 < t := t0
      linarith
    have ua1 : 1 + u * a ≤ 0 := by
      have := mul_le_mul_of_nonneg_right ut.le (neg_pos.2 a0).le; linarith
    obtain ⟨f, hf⟩ : ∃ f, f = (1 + u * a) / (u - a) := ⟨_, rfl⟩
    have ff : f * (u - a) = 1 + u * a := by rw [hf]; exact div_mul_cancel₀ _ ua.ne'
    have f0 : f ≤ 0 := by rw [hf]; exact div_nonpos_of_nonpos_of_nonneg ua1 ua.le
    have fu : -u ≤ f := by rw [hf, le_div_iff₀ ua]; have := sq_nonneg u; linarith
    have Mn : 0 < M + n := by linarith
    have Mt : 0 < M + t := by linarith
    have wJ : (1 + u * z) / M = J := by rw [div_eq_iff M0.ne']; exact JM.symm
    have iz : 0 < 1 / z := by positivity
    have un : 0 < u * n / (M + n) := by positivity
    have d0 : u * -n / (M - -n) = -(u * n / (M + n)) := by rw [sub_neg_eq_add, mul_neg, neg_div]
    have d0' : -((1 + u * z + -n * g) / (M - -n)) = (n * g - J * M) / (M + n) := by rw [sub_neg_eq_add, JM, ← neg_div]; congr 1; ring
    have ng := mul_pos n0 g0
    have JM0 := mul_pos J0 M0
    obtain ⟨n₁, hn1⟩ : ∃ n₁, n₁ = max (u * n / (M + n)) (-f * t / (M + t)) := ⟨_, rfl⟩
    have n10 : 0 < n₁ := by rw [hn1]; exact lt_of_lt_of_le un (le_max_left _ _)
    -- `ρ n₁ < z`
    have n1z : n₁ * (M + t) < t * z := by
      rw [hn1]; refine max_lt' ?_ ?_
      · rw [div_mul_eq_mul_div, div_lt_iff₀ Mn]
        have i1 : n * (u - t) < t * z := by
          have i2 := mul_lt_mul_of_pos_right q (sub_pos.2 ut)
          refine lt_of_mul_lt_mul_right (?_ : _ * H < _ * H) H0.le
          have e : b ^ 2 * (t * z) = (1 + u ^ 2) + b ^ 2 * (t * u) := by rw [hz]; linear_combination hm
          have : 0 < b ^ 2 * (t * t) := by positivity
          have : 0 < t * z + t * u := by positivity
          have e2 : t * z * H = t * z + ((1 + u ^ 2) + b ^ 2 * (t * u)) := by rw [hH, ← e]; ring
          rw [e2]; rw [hJ] at i2; linarith
        have i2 := mul_lt_mul_of_pos_right i1 M0
        have : 0 < t * (u * M) + t * M * M := by positivity
        rw [hz] at i2 ⊢; linarith
      · rw [div_mul_cancel₀ _ Mt.ne']; have := mul_lt_mul_of_pos_right (by linarith : -f < z) t0; linarith
    have rg : 1 / z * (M + t) ≤ t * g := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ z0]
      have e : t * g * z = (1 + u ^ 2 - u * t) * z := by rw [gt]
      have : 0 ≤ (u - t) * (1 + u * z) := by have := sub_pos.2 ut; positivity
      rw [e, show M = z - u by linarith]; linarith
    have n₂ : max J u * g < U := max_lt' (by have := mul_pos z0 g0; linarith) ug
    have Jm : 0 < max J u := lt_of_lt_of_le J0 (le_max_left _ _)
    have ft0 : f * t / (M + t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg f0 t0.le) Mt.le
    refine h.ce U f g (by rw [hU, hH]) hg ff t0 M0 (by linarith) (1 / z) n₁ g (max J u) iz.le g0.le n10.le (by rw [wJ]; exact neg_le_neg (le_max_left _ _)) (by rw [wJ]; linarith) (by linarith) le_rfl (by linarith) le_rfl
      (by rw [d0, hn1]; exact neg_le_neg (le_max_left _ _)) (by rw [d0]; linarith) ?_ ?_ ?_ (by linarith) (by have := le_max_right J u; linarith) (by linarith) ?_ n₂ ?_ ?_
    · rw [d0', le_div_iff₀ Mn]; have := mul_le_mul_of_nonneg_right (le_max_left J u) Mn.le; have := mul_pos J0 n0; linarith
    · rw [d0', div_le_iff₀ Mn]; have := mul_pos g0 M0; linarith
    · have e : f * t / (M + t) = -(-f * t / (M + t)) := by rw [← neg_div]; congr 1; ring
      rw [e, hn1]; exact neg_le_neg (le_max_right _ _)
    · rw [mul_one_div, div_mul_eq_mul_div, div_lt_iff₀ z0]; exact n1z
    · have := mul_lt_mul_of_pos_right n1z g0; have := mul_lt_mul_of_pos_left zg t0; linarith
    · have := mul_le_mul_of_nonneg_left rg Jm.le; have := mul_lt_mul_of_pos_left n₂ t0; linarith

/-- `t > u > 0`, `m = -n < 0`: the stars A, B; B, E; or B, A, C. -/
theorem Nin.far_neg {n : ℝ} (h : Nin b u a t (-n) z M) (u0 : 0 < u) (ut : u < t) (n0 : 0 < n) : False := by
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
  have αt : -a * t < 1 := by
    have e : t * (1 + a ^ 2) = u - a := ht
    refine lt_of_mul_lt_mul_left (?_ : -a * _ < -a * _) (neg_pos.2 a0).le
    linarith
  obtain ⟨H, hH⟩ : ∃ H, H = 1 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = b ^ 2 * t + u := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = b ^ 2 * M - u := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = H + b ^ 2 * z ^ 2 := ⟨_, rfl⟩
  obtain ⟨JM, Jg, Uz, gt, i4, i5, ag⟩ := basics hH hJ hg hU b2 t0 z0 hz hm ht
  have H1 : 1 < H := by rw [hH]; linarith
  have H0 : 0 < H := by linarith
  have J0 : 0 < J := by rw [hJ]; positivity
  by_cases q : t ≤ n
  · exact h.bac H J _ hH hJ rfl u0 ut n0 z0 a0 αt uz (Or.inl q)
  by_cases q2 : u * (t - n) < H * n * (n * (b ^ 2 * t ^ 2 + u ^ 2) + t)
  · exact h.bac H J _ hH hJ rfl u0 ut n0 z0 a0 αt uz (Or.inr q2)
  have q2 := not_lt.1 q2
  have nH : n * H < u := by
    refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) t0.le
    have := mul_pos u0 n0; have : 0 < H * n * (n * (b ^ 2 * t ^ 2 + u ^ 2)) := by positivity
    linarith
  have uJ : u < J := by rw [hJ]; have := mul_pos b2 t0; linarith
  have kz : 0 < b ^ 2 * z ^ 2 := by positivity
  have HU : H < U := by rw [hU]; linarith
  have U0 : 0 < U := by linarith
  have td : 0 < t - u := sub_pos.2 ut
  have nt : n < t := not_le.1 q
  have g0 : 0 < g := by linarith
  have JgH : J * g < H := by rw [Jg]; have := mul_pos (mul_pos b2 z0) td; linarith
  have ug : u * g < H := by have := mul_lt_mul_of_pos_right uJ g0; linarith
  have nHg : n * H * g < H := by have := mul_lt_mul_of_pos_right nH g0; linarith
  have iJ : 0 < 1 / J := by positivity
  have iz : 0 < 1 / z := by positivity
  have uza : (u + z) * g < U := by have := mul_pos (mul_pos u0 z0) H0; linarith
  have gJ : (1 + b ^ 2 + b ^ 2 * z * (u - t)) / (b ^ 2 * t + u) = g := by rw [← hJ, div_eq_iff J0.ne']; linarith
  by_cases c : (u + z) * H < J * U
  · refine h.be (by rw [← hJ]; exact J0.ne') (max (1 / J) (-a / H)) n g (n * H + z) (iJ.le.trans (le_max_left _ _)) g0.le n0.le (by have := mul_pos n0 H0; linarith) (by linarith)
      (by rw [← hJ]; linarith) (by rw [← hJ]; exact le_max_left _ _) (by rw [gJ]; have := mul_pos n0 H0; linarith) (by rw [gJ]) le_rfl (by have := le_max_left (1 / J) (-a / H); linarith) (by rw [← hH]; linarith) (by rw [← hH]; have := mul_pos n0 H0; linarith)
      (by rw [← hH]; have : 0 < -a / H := div_pos (neg_pos.2 a0) H0
          linarith) (by rw [← hH]; exact le_max_right _ _) (by have := mul_pos n0 H0; linarith) ag ?_ ?_ ?_ ?_ <;> rw [← hH]
    · rw [mul_right_comm]; refine lt_max' ?_ ?_
      · rw [mul_one_div, div_lt_one J0]; exact nH.trans uJ
      · have : n * H * (-a / H) = n * -a := by field_simp
        rw [this]; have := mul_lt_mul_of_pos_right nt (neg_pos.2 a0); linarith
    · rw [← hU]; have := mul_lt_mul_of_pos_right (by linarith : n * H + z < u + z) g0; linarith
    · rw [← hU]; linarith
    · rw [← hU, mul_right_comm]; refine lt_max' ?_ ?_
      · rw [mul_one_div, div_lt_iff₀ J0]; have := mul_lt_mul_of_pos_right (by linarith : n * H + z < u + z) H0; linarith
      · have : (n * H + z) * H * (-a / H) = (n * H + z) * -a := by field_simp
        rw [this]; have := mul_lt_mul_of_pos_right (by linarith : n * H + z < u + z) (neg_pos.2 a0); have := mul_le_mul_of_nonneg_left ag (by linarith : 0 ≤ u + z); linarith
  have c := not_lt.1 c
  have ua : 0 < u - a := by linarith
  have ua1 : 0 < 1 + u * a := by have := mul_lt_mul_of_pos_right ut (neg_pos.2 a0); linarith
  obtain ⟨f, hf⟩ : ∃ f, f = (1 + u * a) / (u - a) := ⟨_, rfl⟩
  have ff : f * (u - a) = 1 + u * a := by rw [hf]; exact div_mul_cancel₀ _ ua.ne'
  have f0 : 0 < f := by rw [hf]; exact div_pos ua1 ua
  have fg := f_le_g ht gt ff t0 ua
  have fu : f * u ≤ 1 := by have := mul_pos f0 (neg_pos.2 a0); have := mul_pos u0 (neg_pos.2 a0); linarith
  have Mn : 0 < M + n := by linarith
  have Mt : 0 < M + t := by linarith
  have wJ : (1 + u * z) / M = J := by rw [div_eq_iff M0.ne']; exact JM.symm
  have un : 0 < u * n / (M + n) := by positivity
  have d0 : u * -n / (M - -n) = -(u * n / (M + n)) := by rw [sub_neg_eq_add, mul_neg, neg_div]
  have d0' : -((1 + u * z + -n * g) / (M - -n)) = (n * g - J * M) / (M + n) := by rw [sub_neg_eq_add, JM, ← neg_div]; congr 1; ring
  have ng := mul_pos n0 g0
  have JM0 := mul_pos J0 M0
  have Jn0 := mul_pos J0 n0
  have gM0 := mul_pos g0 M0
  have ft0 : 0 < f * t / (M + t) := by positivity
  have unt : u * n / (M + n) * (M + t) < u * t := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ Mn]; have := mul_lt_mul_of_pos_left nt (mul_pos u0 M0); linarith
  have gU : J * g < U := by linarith
  refine h.ce U f g (by rw [hU, hH]) hg ff t0 M0 (by linarith) (max (1 / z) (f * t / (M + t))) (u * n / (M + n)) g J (iz.le.trans (le_max_left _ _)) g0.le un.le (by rw [wJ]) (by rw [wJ]; linarith) (by linarith) (le_max_left _ _) (by linarith) le_rfl
    (by rw [d0]) (by rw [d0]; have := le_max_left (1 / z) (f * t / (M + t)); linarith) (by rw [d0', le_div_iff₀ Mn]; linarith) (by rw [d0', div_le_iff₀ Mn]; linarith) (by linarith) (le_max_right _ _) (by linarith) fg ?_ gU ?_ ?_
  · rw [mul_right_comm]; refine lt_max' ?_ ?_
    · rw [mul_one_div, div_lt_iff₀ z0]; have := mul_lt_mul_of_pos_right uz t0; linarith
    · have : u * n / (M + n) * (M + t) * (f * t / (M + t)) = f * u * n / (M + n) * t := by field_simp
      rw [this]; have : f * u * n / (M + n) < 1 := by rw [div_lt_one Mn]; have := mul_le_mul_of_nonneg_right fu n0.le; linarith
      have := mul_lt_mul_of_pos_right this t0; linarith
  · have := mul_lt_mul_of_pos_right unt g0; have := mul_lt_mul_of_pos_right (ug.trans HU) t0; linarith
  · rw [mul_right_comm]; refine lt_max' ?_ ?_
    · rw [mul_one_div, div_lt_iff₀ z0]
      have e1 : b ^ 2 * t * z = 1 + u ^ 2 + b ^ 2 * t * u := by rw [hz]; linear_combination hm
      have e3 : t * U * z = t * z + (1 + u ^ 2 + b ^ 2 * t * u) + z ^ 2 * (1 + u ^ 2 + b ^ 2 * t * u) := by rw [← e1, hU, hH]; ring
      have e2 : J * (M + t) = 1 + u * z + b ^ 2 * t * t + u * t := by rw [mul_add, JM, hJ]; ring
      have zk : b ^ 2 * t ≤ z := by
        refine le_of_mul_le_mul_right (?_ : _ * H ≤ _ * H) H0
        rw [hU] at c; have : 0 < J * (b ^ 2 * z ^ 2) := by positivity
        have : (b ^ 2 * t + u) * H = J * H := by rw [hJ]
        linarith
      have i1 := mul_le_mul_of_nonneg_right zk t0.le
      have i2 : u * (t - u) < z * M + b ^ 2 * t * u := by
        rcases le_or_gt 1 (b ^ 2) with k1 | k1
        · have := mul_le_mul_of_nonneg_right k1 (mul_pos t0 u0).le; have := mul_pos z0 M0; have := mul_pos u0 u0; linarith
        · have : t - u < M := by
            refine lt_of_mul_lt_mul_left (?_ : t * _ < t * _) t0.le
            have := mul_lt_mul_of_pos_right k1 (mul_pos M0 t0); have := sq_nonneg u; linarith
          have := mul_lt_mul_of_pos_left this u0; have := mul_lt_mul_of_pos_right uz M0; have : 0 < b ^ 2 * t * u := by positivity
          linarith
      have i3 : 0 < z ^ 2 * (u ^ 2 + b ^ 2 * t * u) := by positivity
      have i4 : z * M = z ^ 2 - u * z := by rw [hz]; ring
      rw [e2, e3]; linarith
    · have : J * (M + t) * (f * t / (M + t)) = J * f * t := by field_simp
      rw [this]; have := mul_le_mul_of_nonneg_left fg J0.le; have := mul_lt_mul_of_pos_right (by linarith : J * f < U) t0; linarith

/-- The stars B, E when `m > 0`, `a < 0`. -/
theorem Nin.be_pos {H J U : ℝ} (h : Nin b u a t m z M) (hH : H = 1 + b ^ 2) (hJ : J = b ^ 2 * t + u) (hU : U = H + b ^ 2 * z ^ 2) (t0 : 0 < t) (z0 : 0 < z) (m0 : 0 < m) (a0 : a < 0) (J0 : 0 < J) (c1 : z * m * H < U) (c2 : z * H < J * U) (uz1 : 0 < 1 + u * z) : False := by
  have hb := h.1
  have b2 : 0 < b ^ 2 := by positivity
  obtain ⟨JM, Jg, Uz, gt, i4, i5, ag⟩ := basics hH hJ rfl hU b2 t0 z0 h.2.2.2.2.2.1 h.2.2.2.2.1 h.2.2.2.1
  obtain ⟨g, hg⟩ : ∃ g, g = b ^ 2 * M - u := ⟨_, rfl⟩
  rw [← hg] at Jg Uz gt ag
  have H1 : 1 < H := by rw [hH]; linarith
  have H0 : 0 < H := by linarith
  have g0 : 0 < g := by linarith
  have iJ : 0 < 1 / J := by positivity
  have aH : 0 < -a / H := div_pos (neg_pos.2 a0) H0
  have zg : z * g < U := by have := mul_pos uz1 H0; linarith
  have gJ : (1 + b ^ 2 + b ^ 2 * z * (u - t)) / (b ^ 2 * t + u) = g := by rw [← hJ, div_eq_iff J0.ne']; linarith
  have U0 : 0 < U := by rw [hU]; positivity
  refine h.be (by rw [← hJ]; exact J0.ne') (max (1 / J) (max m (-a / H))) 0 (max g (m * H - z)) z (iJ.le.trans (le_max_left _ _)) (g0.le.trans (le_max_left _ _)) le_rfl le_rfl (by have := le_max_left g (m * H - z); linarith)
    (by rw [← hJ]; linarith) (by rw [← hJ]; exact le_max_left _ _) (by rw [gJ]; linarith) (by rw [gJ]; exact le_max_left _ _) (by linarith) ((le_max_left _ _).trans (le_max_right _ _)) (by have := mul_pos m0 (by positivity : 0 < 1 + b ^ 2); linarith) (by rw [← hH]; exact le_max_right _ _)
    (by rw [← hH]; linarith) (by rw [← hH]; exact (le_max_right _ _).trans (le_max_right _ _)) (by linarith) (ag.trans (le_max_left _ _)) ?_ ?_ ?_ ?_ <;> rw [← hH]
  · rw [zero_mul, zero_mul]; exact one_pos
  · rw [← hU]; refine lt_max' zg ?_; have := mul_pos z0 z0; linarith
  · rw [← hU, zero_mul, zero_mul]; exact U0
  · rw [← hU, mul_right_comm]; refine lt_max' ?_ (lt_max' (by linarith) ?_)
    · rw [mul_one_div, div_lt_iff₀ J0]; linarith
    · have : z * H * (-a / H) = z * -a := by field_simp
      rw [this]; have := mul_le_mul_of_nonneg_left ag z0.le; linarith

end SecondReturn
