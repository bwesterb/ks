import ReturnTypes.Far

/-! # Type 8 (064zl) is impossible -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes

namespace ReturnTypes

variable {b u a t m z : ℝ}

/-- Products with a maximum. -/
theorem max_lt' {a b c N : ℝ} (h1 : a * c < N) (h2 : b * c < N) : max a b * c < N := by rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem lt_max' {a b c N : ℝ} (h1 : a * b < N) (h2 : a * c < N) : a * max b c < N := by rcases max_choice b c with h | h <;> rw [h] <;> assumption

/-- The numbers `H`, `J`. -/
theorem Ret.hj (h : Ret b u a t m z) : 0 < b ∧ (1 + b ^ 2) * (m * t) = 1 + u ^ 2 + m * t ∧ (b ^ 2 * t + u) * m = 1 + u ^ 2 + m * u ∧ (b ^ 2 * m ^ 2) * t = (1 + u ^ 2) * m := by
  obtain ⟨hb, a0, ht, hm, -⟩ := h
  exact ⟨hb, by linear_combination hm, by linear_combination hm, by linear_combination m * hm⟩

/-- Dropping A, B for `t > 0`. -/
theorem Ret.high (h : Ret b u a t m z) (u0 : 0 < u) (t0 : 0 < t) (m0 : 0 < m) : 0 < z ∧ (z ≤ u ∨ z * (1 + u ^ 2 + m * t) ≤ t * (1 + u ^ 2 + m * u)) := by
  obtain ⟨-, -, z0, -⟩ := h.ne
  obtain ⟨hb, hH, hJ, -⟩ := h.hj
  have b2 : 0 < b ^ 2 := by positivity
  have mt := mul_pos m0 t0
  have J0 : 0 < b ^ 2 * t + u := by positivity
  have im : 0 < 1 / m := by positivity
  rcases lt_or_gt_of_ne z0 with q | q
  · exfalso
    have iz : 0 < -1 / z := div_pos_of_neg_of_neg (by norm_num) q
    exact h.ab (max u (-1 / z)) 0 (max (b ^ 2 * t + u) (1 / m)) 0 (u0.le.trans (le_max_left _ _)) (im.le.trans (le_max_right _ _)) le_rfl le_rfl (by linarith) (le_max_left _ _) (by linarith) (le_max_left _ _) (by linarith) (le_max_right _ _) (by linarith) (le_max_right _ _)
      (by rw [zero_mul]; norm_num) (by rw [zero_mul]; positivity) (by rw [zero_mul]; positivity) (by rw [zero_mul]; positivity)
  · refine ⟨q, ?_⟩
    by_contra n
    push Not at n
    obtain ⟨n1, n2⟩ := n
    have iz : 0 < 1 / z := by positivity
    have k1 : b ^ 2 * t + u < z * (1 + b ^ 2) := by
      refine lt_of_mul_lt_mul_right (?_ : _ * (m * t) < _ * (m * t)) mt.le
      have e : (b ^ 2 * t + u) * (m * t) = t * (1 + u ^ 2 + m * u) := by rw [← hJ]; ring
      rw [e, mul_assoc, hH]; exact n2
    have k2 : 1 / m ≤ b ^ 2 * t + u := by rw [div_le_iff₀ m0, hJ]; have := mul_pos m0 u0; have := sq_nonneg u; linarith
    refine h.ab u (1 / z) (b ^ 2 * t + u) 0 u0.le J0.le iz.le le_rfl (by linarith) le_rfl (by linarith) le_rfl (by linarith) k2 (by rw [neg_div]) (by rw [neg_div]; linarith) ?_ (by rw [zero_mul]; positivity) ?_ (by rw [zero_mul]; positivity)
    · rw [one_div_mul_eq_div, div_lt_one q]; exact n1
    · rw [one_div_mul_eq_div, div_lt_iff₀ q]; linarith

/-- `mu < 1 + b²m²`. -/
theorem Ret.uu (h : Ret b u a t m z) (t0 : 0 < t) (m0 : 0 < m) (ut : u * t < 1 + u ^ 2) : m * u < 1 + b ^ 2 * m ^ 2 := by
  obtain ⟨hb, hH, hJ, hU⟩ := h.hj
  refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) t0.le
  have := mul_lt_mul_of_pos_left ut m0; rw [add_mul, hU]; linarith

/-- Dropping A, D for `a < -1/u`. -/
theorem Ret.ad1 (h : Ret b u a t m z) (u0 : 0 < u) (t0 : 0 < t) (m0 : 0 < m) (z0 : 0 < z) (ut : u * t < 1 + u ^ 2) (ha : a < 0) (ua : 1 < u * -a) (zu : z < u) : False := by
  have α0 : 0 < -a := neg_pos.2 ha
  have U := h.uu t0 m0 ut
  have iu : 0 < 1 / u := by positivity
  have ia : 0 < 1 / -a := by positivity
  have ia' : 1 / a = -(1 / -a) := by rw [one_div_neg_eq_neg_one_div, neg_neg]
  have ia2 : 1 / -a < u := by rw [div_lt_iff₀ α0]; exact ua
  have iu1 : u * (1 / u) = 1 := by field_simp
  have U1 : 1 < 1 + b ^ 2 * m ^ 2 := by have := h.hj.1; have : 0 < b ^ 2 * m ^ 2 := by positivity
                                        linarith
  refine h.ad u0.ne' (1 / u) (max z (1 / -a)) m u iu.le m0.le (z0.le.trans (le_max_left _ _)) (by linarith) le_rfl (by have := le_max_left z (1 / -a); linarith) le_rfl le_rfl (by linarith) (neg_le_neg (le_max_left _ _)) (by linarith) (by linarith) (by linarith)
    (by rw [ia']; exact neg_le_neg (le_max_right _ _)) (by rw [ia']; linarith) (by rw [ia']; linarith) (by rw [ia']; linarith) ?_ (by linarith) ?_ (by rw [iu1]; exact U1)
  · refine max_lt' ?_ ?_ <;> rw [mul_one_div, div_lt_one u0] <;> assumption
  · refine max_lt' ?_ ?_
    · have := mul_lt_mul_of_pos_right zu m0; linarith
    · have := mul_lt_mul_of_pos_right ia2 m0; linarith

/-- Dropping A, D for `a > 0`. -/
theorem Ret.ad2 (h : Ret b u a t m z) (u0 : 0 < u) (t0 : 0 < t) (m0 : 0 < m) (z0 : 0 < z) (ut : u * t < 1 + u ^ 2) (ha : 0 < a) (au : a < u) (ma : 1 ≤ m * a) (za : z < a) : False := by
  have U := h.uu t0 m0 ut
  have iu : 0 < 1 / u := by positivity
  have ia : 0 < 1 / a := by positivity
  have i1 : 1 / u ≤ 1 / a := one_div_le_one_div_of_le ha au.le
  have i2 : 1 / a ≤ m := by rw [div_le_iff₀ ha]; exact ma
  refine h.ad u0.ne' (1 / a) z m u ia.le m0.le z0.le (by linarith) le_rfl (by linarith) i1 le_rfl (by linarith) le_rfl (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith) i2 ?_ (by linarith) ?_ ?_
  · rw [mul_one_div, div_lt_one ha]; exact za
  · have := mul_lt_mul_of_pos_right (za.trans au) m0; linarith
  · have := mul_le_mul_of_nonneg_left i2 u0.le; linarith

/-- Dropping C, D for `f > 0`. -/
theorem Ret.cd1 (h : Ret b u a t m z) (u0 : 0 < u) (t0 : 0 < t) (m0 : 0 < m) (z0 : 0 < z) (ut : u * t < 1 + u ^ 2) (ua : 0 < 1 + u * a) (am : a < m * (1 + a ^ 2)) (zm : z < m)
    (zR : z * (m * (1 + 2 * u ^ 2) + t * (1 + u ^ 2)) < m * (m * (1 + u ^ 2) + t + u ^ 3)) : False := by
  have ht := h.2.2.1
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have dp : 0 < u - a := by rw [← ht]; positivity
  have U1 := h.uu t0 m0 ut
  obtain ⟨hb, hH, hJ, hU⟩ := h.hj
  obtain ⟨U, eU⟩ : ∃ U, U = 1 + b ^ 2 * m ^ 2 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + u ^ 2 := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have Ut : U * t = t + L * m := by rw [eU, add_mul, hU, hL]; ring
  have U0 : 0 < U := by rw [eU]; positivity
  have V : (U + u ^ 2) * t = L * (m + t) := by rw [add_mul, Ut, hL]; ring
  rw [← eU] at U1
  rw [← hL] at zR
  have mu : 0 < m + u := by positivity
  have mz : 0 < m + u - z := by linarith
  have mt : 0 < m + t := by positivity
  obtain ⟨f, hf⟩ : ∃ f, f = (1 + u * a) / (u - a) := ⟨_, rfl⟩
  have f0 : 0 < f := by rw [hf]; positivity
  have ff : f * (u - a) = 1 + u * a := by rw [hf]; field_simp
  have ft : f * t * (1 + a ^ 2) = 1 + u * a := by rw [mul_assoc, ht, ff]
  have fU : u * f < U := by
    refine lt_of_mul_lt_mul_right (?_ : _ * (t * (1 + a ^ 2)) < _ * (t * (1 + a ^ 2))) (by positivity)
    have e1 : u * f * (t * (1 + a ^ 2)) = u * (1 + u * a) := by rw [← ft]; ring
    have e2 : U * (t * (1 + a ^ 2)) = (u - a) + L * m * (1 + a ^ 2) := by rw [← ht]; linear_combination (1 + a ^ 2) * Ut
    have := mul_lt_mul_of_pos_left am L0
    have e3 : L * a = a + u ^ 2 * a := by rw [hL]; ring
    rw [e1, e2]; linarith
  have E1 : 0 < (1 + u * z) / (m + u - z) := by positivity
  have E2 : 0 < (U - m * u + z * u) / (m + u - z) := by have := sub_pos.2 U1; positivity
  have F1 : 0 < f * t / (m + t) := by positivity
  have i1 : 1 / (m + u) ≤ (1 + u * z) / (m + u - z) := by
    rw [div_le_div_iff₀ mu mz]; have : 0 < u * z * (m + u) := by positivity
    linarith
  have i2 : (U - m * u) / (m + u) ≤ (U - m * u + z * u) / (m + u - z) := by
    rw [div_le_div_iff₀ mu mz]; have := mul_pos z0 (sub_pos.2 U1); have : 0 < z * u * (m + u) := by positivity
    linarith
  have B1 : 0 < 1 / (m + u) := by positivity
  have B2 : 0 < (U - m * u) / (m + u) := div_pos (sub_pos.2 U1) mu
  have V0 : 0 < U + u ^ 2 := by positivity
  refine h.cd U f eU ff mt.ne' mu.ne' mz.ne' (max ((1 + u * z) / (m + u - z)) (f * t / (m + t))) 0 (max ((U - m * u + z * u) / (m + u - z)) f) u (E1.le.trans (le_max_left _ _)) (E2.le.trans (le_max_left _ _)) le_rfl le_rfl (by have := E2.le.trans (le_max_left _ f); linarith)
    (by linarith) (i1.trans (le_max_left _ _)) (by linarith) (i2.trans (le_max_left _ _)) (by linarith) (le_max_left _ _) (by linarith) (le_max_left _ _) (by linarith) (le_max_right _ _) (by linarith) (le_max_right _ _)
    (by rw [zero_mul, zero_mul]; positivity) (lt_max' ?_ fU) (by rw [zero_mul, zero_mul]; positivity) ?_
  · rw [mul_div_assoc', div_lt_iff₀ mz]
    have := mul_pos (sub_pos.2 zm) U0; have := mul_pos (sub_pos.2 zm) (pow_pos u0 2); linarith
  · rw [← hL]
    refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) t0.le
    have e : ∀ r, u * r * (U + u ^ 2) * t = u * r * L * (m + t) := fun r => by linear_combination u * r * V
    rw [e]
    rcases max_choice ((1 + u * z) / (m + u - z)) (f * t / (m + t)) with q | q <;> rw [q]
    · have e1 : u * ((1 + u * z) / (m + u - z)) * L * (m + t) = L * (u * (1 + u * z) * (m + t)) / (m + u - z) := by field_simp
      rw [e1, div_lt_iff₀ mz]
      have e2 : L * U * t * (m + u - z) = L * ((t + L * m) * (m + u - z)) := by rw [← Ut]; ring
      rw [e2]; refine mul_lt_mul_of_pos_left ?_ L0
      have e3 : z * (m * (1 + 2 * u ^ 2) + t * L) = z * (u ^ 2 * (m + t) + (t + L * m)) := by rw [hL]; ring
      have e4 : m * (m * L + t + u ^ 3) = (t + L * m) * (m + u) - u * (m + t) := by rw [hL]; ring
      rw [e3, e4] at zR; linarith
    · have e1 : u * (f * t / (m + t)) * L * (m + t) = L * t * (u * f) := by field_simp
      rw [e1]; have := mul_lt_mul_of_pos_left fU (mul_pos L0 t0); linarith

/-- Dropping C, D for `z = u`, `a < -1/u`. -/
theorem Ret.cd2 (h : Ret b u a t m u) (u0 : 0 < u) (t0 : 0 < t) (m0 : 0 < m) (ut : u * t < 1 + u ^ 2) (ha : a < 0) (ua : 1 < u * -a) (am : (1 + u ^ 2) * (u * -a - 1) < m * (u - a)) (zm : u < m)
    (zR : u * (m * (1 + 2 * u ^ 2) + t * (1 + u ^ 2)) < m * (m * (1 + u ^ 2) + t + u ^ 3)) : False := by
  have ht := h.2.2.1
  have dp : 0 < u - a := by linarith
  have U1 := h.uu t0 m0 ut
  obtain ⟨hb, hH, hJ, hU⟩ := h.hj
  obtain ⟨U, eU⟩ : ∃ U, U = 1 + b ^ 2 * m ^ 2 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + u ^ 2 := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have Ut : U * t = t + L * m := by rw [eU, add_mul, hU, hL]; ring
  have U0 : 0 < U := by rw [eU]; positivity
  have V : (U + u ^ 2) * t = L * (m + t) := by rw [add_mul, Ut, hL]; ring
  rw [← eU] at U1
  rw [← hL] at zR am
  have mu : 0 < m + u := by positivity
  have mt : 0 < m + t := by positivity
  have e0 : m + u - u = m := by ring
  have e0' : U - m * u + u * u = U - m * u + u ^ 2 := by ring
  have e0'' : 1 + u * u = L := by rw [hL]; ring
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = (u * -a - 1) / (u - a) := ⟨_, rfl⟩
  have φ0 : 0 < φ := by rw [hφ]; exact div_pos (by linarith) dp
  have ff : -φ * (u - a) = 1 + u * a := by rw [hφ]; field_simp; ring
  have φu : φ < u := by rw [hφ, div_lt_iff₀ dp]; have := pow_pos u0 2; linarith
  have φm : φ * L < m := by rw [hφ, div_mul_eq_mul_div, div_lt_iff₀ dp]; linarith
  have U2 := sub_pos.2 U1
  have B1 : 0 < 1 / (m + u) := by positivity
  have B2 : 0 < (U - m * u) / (m + u) := div_pos (sub_pos.2 U1) mu
  have F1 : 0 < φ * t / (m + t) := by positivity
  have F2 : -φ * t / (m + t) = -(φ * t / (m + t)) := by ring
  have E1 : 0 < L / m := by positivity
  have E2 : 0 < (U - m * u + u ^ 2) / m := by positivity
  have V0 : 0 < U + u ^ 2 := by positivity
  have uE : u * ((U - m * u + u ^ 2) / m) < U := by
    rw [mul_div_assoc', div_lt_iff₀ m0]; have := mul_pos (sub_pos.2 zm) U0; have := mul_pos (sub_pos.2 zm) (pow_pos u0 2); linarith
  refine h.cd U (-φ) eU ff mt.ne' mu.ne' (by rw [e0]; exact m0.ne') (L / m) (φ * t / (m + t)) ((U - m * u + u ^ 2) / m) u E1.le E2.le F1.le le_rfl (by linarith) (by linarith) ?_ (by linarith) ?_ (by rw [e0, e0'']; linarith) (by rw [e0, e0'']) (by rw [e0, e0']; linarith) (by rw [e0, e0'])
    (by rw [F2]) (by rw [F2]; linarith) (by linarith) (by linarith) ?_ uE ?_ ?_
  · rw [div_le_div_iff₀ mu m0]; have := mul_pos L0 mu; rw [hL]; have := mul_pos (pow_pos u0 2) mu; linarith
  · rw [div_le_div_iff₀ mu m0]; have := mul_pos u0 U2; have := mul_pos (pow_pos u0 2) mu; linarith
  all_goals rw [← hL]; refine lt_of_mul_lt_mul_right (?_ : _ * t < _ * t) t0.le
  · have e : φ * t / (m + t) * (L / m) * (U + u ^ 2) * t = L * t * (φ * L) / m := by rw [mul_assoc _ _ t, V]; field_simp
    rw [e, div_lt_iff₀ m0]; exact mul_lt_mul_of_pos_left φm (mul_pos L0 t0)
  · have e : φ * t / (m + t) * ((U - m * u + u ^ 2) / m) * (U + u ^ 2) * t = L * t * (φ * ((U - m * u + u ^ 2) / m)) := by rw [mul_assoc _ _ t, V]; field_simp
    have := mul_lt_mul_of_pos_right φu E2
    rw [e]; have := mul_lt_mul_of_pos_left (this.trans uE) (mul_pos L0 t0); linarith
  · have e : u * (L / m) * (U + u ^ 2) * t = L * (u * L * (m + t)) / m := by rw [mul_assoc _ _ t, V]; field_simp
    rw [e, div_lt_iff₀ m0]
    have e2 : L * U * t * m = L * ((t + L * m) * m) := by rw [← Ut]; ring
    rw [e2]; refine mul_lt_mul_of_pos_left ?_ L0
    have e3 : u * (m * (1 + 2 * u ^ 2) + t * L) = u * (u ^ 2 * (m + t) + (t + L * m)) := by rw [hL]; ring
    have e4 : m * (m * L + t + u ^ 3) = (t + L * m) * (m + u) - u * (m + t) := by rw [hL]; ring
    have e5 : u * L * (m + t) = u * (m + t) + u * (u ^ 2 * (m + t)) := by rw [hL]; ring
    rw [e3, e4] at zR; rw [e5]; linarith

/-- Dropping B, E in case II. -/
theorem Ret.be1 (h : Ret b u a t m z) (t0 : 0 < t) (m0 : 0 < m) (z0 : 0 < z) (u0 : 0 < u) (ut : u < t) (ha : a < 0) (at1 : -a * z < 1) (zj : z * (1 + u ^ 2 + m * t) ≤ t * (1 + u ^ 2 + m * u)) (g : z * (t - u) < 1) (mz : m * z ≤ 1) : False := by
  obtain ⟨hb, hH, hJ, -⟩ := h.hj
  have b2 : 0 < b ^ 2 := by positivity
  have mt := mul_pos m0 t0
  obtain ⟨H, eH⟩ : ∃ H, H = 1 + b ^ 2 := ⟨_, rfl⟩
  obtain ⟨J, eJ⟩ : ∃ J, J = b ^ 2 * t + u := ⟨_, rfl⟩
  have J0 : 0 < J := by rw [eJ]; positivity
  have H0 : 0 < H := by rw [eH]; positivity
  have H1 : 1 < H := by rw [eH]; linarith
  have zJ : z * H ≤ J := by
    refine le_of_mul_le_mul_right (?_ : _ * (m * t) ≤ _ * (m * t)) mt
    have e : J * (m * t) = t * (1 + u ^ 2 + m * u) := by rw [← hJ, eJ]; ring
    rw [e, mul_assoc, eH, hH]; exact zj
  have α0 : 0 < -a := neg_pos.2 ha
  have iJ : 0 < 1 / J := by positivity
  have iH : 0 < -a / H := by positivity
  have bz : 0 < b ^ 2 * z ^ 2 := by positivity
  have num : -H < b ^ 2 * z * (u - t) := by have := mul_lt_mul_of_pos_left g b2; rw [eH]; linarith
  have num2 : b ^ 2 * z * (u - t) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have q0 : 0 < (H + b ^ 2 * z * (u - t)) / J := div_pos (by linarith) J0
  have d3 : z * (1 / J) ≤ 1 / H := by rw [mul_one_div, div_le_div_iff₀ J0 H0]; linarith
  refine h.be (eJ ▸ J0.ne') (max (max m (1 / J)) (-a / H)) 0 (max (max (m * H - z) ((H + b ^ 2 * z * (u - t)) / J)) (-a)) z (iH.le.trans (le_max_right _ _)) (α0.le.trans (le_max_right _ _)) le_rfl le_rfl ?_ ?_ ?_ ?_ ?_ (by linarith) ((le_max_left _ _).trans (le_max_left _ _)) ?_ ?_ ?_ ?_ (by linarith) (le_max_right _ _) ?_ ?_ ?_ ?_
  all_goals try rw [← eH]
  all_goals try rw [← eJ]
  · exact le_trans (by linarith) (le_max_right _ _)
  · linarith
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · linarith
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · have := mul_pos m0 H0; linarith
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · linarith
  · exact le_max_right _ _
  · rw [zero_mul, zero_mul]; norm_num
  · refine lt_max' (lt_max' ?_ ?_) (by linarith)
    · have := mul_le_mul_of_nonneg_right mz H0.le; have := pow_pos z0 2; linarith
    · rw [mul_div_assoc', div_lt_iff₀ J0]
      have i1 := mul_neg_of_pos_of_neg z0 num2
      have i2 := mul_lt_mul_of_pos_right (by linarith : 1 < H + b ^ 2 * z ^ 2) J0
      linarith
  · rw [zero_mul, zero_mul]; linarith
  · refine max_mul (b := -a / H) ?_ ?_ |> fun q => by rw [mul_comm z]; exact q
    · refine max_mul (by have := mul_le_mul_of_nonneg_right mz H0.le; linarith) ?_
      have := mul_le_mul_of_nonneg_right d3 H0.le; rw [one_div_mul_cancel H0.ne'] at this; linarith
    · have : -a / H * z * H = -a * z := by field_simp
      rw [this]; linarith

/-- **`t > 0` is impossible.** -/
theorem Ret.positive (h : Ret b u a t m z) (u0 : 0 < u) (t0 : 0 < t) : False := by
  have ht := h.2.2.1
  have hm := h.2.2.2.1
  have a0 := h.2.1
  have A0 : 0 < 1 + a ^ 2 := by positivity
  have hb := h.1
  have L0 : 0 < 1 + u ^ 2 := by positivity
  have m0 : 0 < m := by
    by_contra n
    have := mul_nonneg (by positivity : 0 ≤ b ^ 2 * t) (neg_nonneg.2 (not_lt.1 n)); linarith
  have mt := mul_pos m0 t0
  obtain ⟨at1, at2, t4⟩ := at_le ht
  have ut : u * t < 1 + u ^ 2 := by
    by_contra n
    have n := not_lt.1 n
    have i1 := mul_le_mul_of_nonneg_left n t0.le
    have tu : u < t := by by_contra c; have := mul_le_mul_of_nonneg_left (not_lt.1 c) u0.le; linarith
    have i2 := mul_le_mul_of_nonneg_left n u0.le
    have i3 : 1 ≤ u * (t - u) := by linarith
    have i4 := mul_lt_mul_of_pos_right tu (sub_pos.2 tu)
    linarith
  obtain ⟨z0, hz⟩ := h.high u0 t0 m0
  have small : t < u → z ≤ u := fun tu => by
    rcases hz with q | q
    · exact q
    · refine le_of_mul_le_mul_right (q.trans ?_) (by positivity : 0 < 1 + u ^ 2 + m * t)
      have := mul_pos (sub_pos.2 tu) L0; linarith
  rcases lt_or_gt_of_ne a0 with ha | ha
  · have g := h.ne.2.2.2
    have α0 : 0 < -a := neg_pos.2 ha
    have e : t * (1 + a ^ 2) - u * (1 + a ^ 2) = -a * (1 - u * -a) := by linear_combination ht
    rcases lt_trichotomy 1 (u * -a) with q | q | q
    · have tu : t < u := by
        refine lt_of_mul_lt_mul_right (?_ : _ * (1 + a ^ 2) < _ * (1 + a ^ 2)) A0.le
        have := mul_pos α0 (sub_pos.2 q); linarith
      have zu := small tu
      have zu : z = u := by
        by_contra n; exact h.ad1 u0 t0 m0 z0 ut ha q (lt_of_le_of_ne zu n)
      subst zu
      refine h.two ha z0 t0 m0 q ?_
      by_contra n
      push Not at n
      obtain ⟨n1, n2⟩ := n
      have zm : z < m := by
        refine lt_of_mul_lt_mul_right (?_ : _ * (1 + z ^ 2) < _ * (1 + z ^ 2)) L0.le
        have := pow_pos z0 3; linarith
      refine h.cd2 z0 t0 m0 ut ha q n1 zm ?_
      have i1 := mul_lt_mul_of_pos_left n2 m0
      have i2 := mul_lt_mul_of_pos_right zm t0
      have i3 := mul_lt_mul_of_pos_right zm (pow_pos z0 3)
      have i4 := mul_lt_mul_of_pos_right tu (pow_pos z0 3)
      linarith
    · rw [← q, sub_self, mul_zero] at e
      exact g (mul_right_cancel₀ A0.ne' (by linarith))
    · have tu : u < t := by
        refine lt_of_mul_lt_mul_right (?_ : _ * (1 + a ^ 2) < _ * (1 + a ^ 2)) A0.le
        have := mul_pos α0 (sub_pos.2 q); linarith
      have zj : z * (1 + u ^ 2 + m * t) ≤ t * (1 + u ^ 2 + m * u) := by
        rcases hz with q | q
        · have := mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ 1 + u ^ 2 + m * t)
          have := mul_pos (sub_pos.2 tu) L0; linarith
        · exact q
      have zt : z < t := by
        refine lt_of_mul_lt_mul_right (zj.trans_lt ?_) (by positivity : 0 ≤ 1 + u ^ 2 + m * t)
        have := mul_pos mt (sub_pos.2 tu); linarith
      have at3 : -a * t < 1 := by
        refine lt_of_mul_lt_mul_right (?_ : _ * (1 + a ^ 2) < _ * (1 + a ^ 2)) A0.le
        have e : -a * t * (1 + a ^ 2) = -a * u + a ^ 2 := by linear_combination (-a) * ht
        rw [e]; linarith
      have zg : z * (t - u) < 1 := by have := mul_lt_mul_of_pos_right zt (sub_pos.2 tu); linarith
      refine h.three ha u0 t0 m0 z0 tu zt ?_ zj ?_
      · by_contra n
        exact h.be1 t0 m0 z0 u0 tu ha (by have := mul_lt_mul_of_pos_left zt α0; linarith) zj zg (not_lt.1 n)
      · by_contra n
        have n := not_le.1 n
        have D0 : 0 < 1 + 2 * u ^ 2 := by positivity
        refine h.cd1 u0 t0 m0 z0 ut (by linarith) (by have := mul_pos m0 A0; linarith) ?_ ?_
        · refine lt_of_mul_lt_mul_right (n.trans_le ?_) D0.le
          have := mul_pos m0 (pow_pos u0 2); linarith
        · refine lt_of_mul_lt_mul_right (?_ : _ * (1 + 2 * u ^ 2) < _ * (1 + 2 * u ^ 2)) D0.le
          have i1 := mul_lt_mul_of_pos_right n (by positivity : 0 < m * (1 + 2 * u ^ 2) + t * (1 + u ^ 2))
          have i2 := mul_lt_mul_of_pos_left ut (by positivity : 0 < m * u ^ 3)
          have i3 : 0 < m * u ^ 5 := by positivity
          linarith
  · have tu : t < u := by have := mul_pos t0 (pow_pos ha 2); linarith
    have au : a < u := by have := mul_pos t0 A0; linarith
    have zu := small tu
    refine h.one ha u0 t0 m0 z0 zu ?_ ?_
    · by_contra n
      have n := not_lt.1 n
      have um : u < m := by linarith
      refine h.cd1 u0 t0 m0 z0 ut (by positivity) (by have := mul_pos m0 (pow_pos ha 2); linarith) (by linarith) ?_
      have i1 := mul_le_mul_of_nonneg_right zu (by positivity : 0 ≤ m * (1 + 2 * u ^ 2) + t * (1 + u ^ 2))
      have i2 := mul_le_mul_of_nonneg_left n (by positivity : 0 ≤ m * (1 + u ^ 2))
      have i3 := mul_lt_mul_of_pos_right um t0
      have i4 := mul_lt_mul_of_pos_right um (pow_pos u0 3)
      have i5 := mul_lt_mul_of_pos_right tu (pow_pos u0 3)
      have i6 := mul_pos m0 u0
      linarith
    · by_contra n
      push Not at n
      exact h.ad2 u0 t0 m0 z0 ut ha au n.2 n.1

end ReturnTypes
