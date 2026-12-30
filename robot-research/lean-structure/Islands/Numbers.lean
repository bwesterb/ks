import Islands.Statement

/-! # The functions `third` and `F`: monotone, concave, values -/

open MeasureTheory Set

namespace Islands

open Independent

lemma s0_sq : (1 / √3 : ℝ) ^ 2 = 1 / 3 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
lemma s0_pos : (0:ℝ) < 1 / √3 := by positivity
lemma s0_le {m : ℝ} (hm : 0 ≤ m) (h : 1 / 3 ≤ m ^ 2) : 1 / √3 ≤ m := by
  rw [← sq_le_sq₀ s0_pos.le hm, s0_sq]; exact h
lemma s0_le_c : (1:ℝ) / √3 ≤ 1 / √2 := s0_le (by positivity) (by rw [inv_sqrt_two_sq]; norm_num)

lemma al_anti {t u : ℝ} (h0 : 0 ≤ t) (h : t ≤ u) : al u ≤ al t := by
  unfold al; exact Real.arctan_mono (Real.sqrt_le_sqrt (by nlinarith))

lemma lo_anti {t u : ℝ} (h0 : 0 < t) (h : t ≤ u) : lo u ≤ lo t := by
  unfold lo
  exact Real.arctan_mono (div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by nlinarith)) h0 h)

lemma root_s0 : √(1 - 2 * (1 / √3 : ℝ) ^ 2) = 1 / √3 := by
  rw [s0_sq, show (1:ℝ) - 2 * (1 / 3) = (1 / √3) ^ 2 by rw [s0_sq]; norm_num, Real.sqrt_sq s0_pos.le]

lemma lo_s0 : lo (1 / √3) = Real.pi / 4 := by
  unfold lo; rw [root_s0, div_self s0_pos.ne', Real.arctan_one]

lemma al_s0 : al (1 / √3) = Real.pi / 6 := by
  have := Real.pi_pos
  unfold al; rw [root_s0, ← Real.tan_pi_div_six, Real.arctan_tan (by linarith) (by linarith)]

lemma wd_nonneg {t : ℝ} (h : 1 / √3 ≤ t) : 0 ≤ wd t := by
  have := lo_anti s0_pos h; rw [lo_s0] at this; unfold wd; linarith

/-- The integrand. -/
noncomputable def hh (k : ℕ) (t : ℝ) : ℝ := min (wd t) (k * al t)

lemma wd_cont {s u : ℝ} (hs : 0 < s) : ContinuousOn wd (Icc s u) := continuousOn_const.sub (lo_cont hs)

lemma hh_cont (k : ℕ) {s u : ℝ} (hs : 0 < s) : ContinuousOn (hh k) (Icc s u) :=
  (wd_cont hs).inf (continuousOn_const.mul al_cont.continuousOn)

lemma hh_int (k : ℕ) {s u : ℝ} (hs : 0 < s) (h : s ≤ u) : IntervalIntegrable (hh k) volume s u :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h]; exact hh_cont k hs)

lemma hh_nonneg (k : ℕ) {t : ℝ} (h : 1 / √3 ≤ t) : 0 ≤ hh k t :=
  le_min (wd_nonneg h) (mul_nonneg k.cast_nonneg (al_nonneg t))

lemma third_eq (k : ℕ) : third k = 1 / Real.pi * ∫ t in (1 / √3)..(1 / √2), hh k t := rfl

lemma third_mono {k l : ℕ} (h : k ≤ l) : third k ≤ third l := by
  rw [third_eq, third_eq]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on s0_le_c (hh_int k s0_pos s0_le_c)
    (hh_int l s0_pos s0_le_c) fun t _ => min_le_min_left _ ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (al_nonneg t)

lemma third_zero : third 0 = 0 := by
  rw [third_eq, intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · intro t ht
    rw [uIcc_of_le s0_le_c] at ht
    simp only [hh, Nat.cast_zero, zero_mul]; exact min_eq_right (wd_nonneg ht.1)

/-- Concavity, for numbers. -/
lemma min_tangent {w b : ℝ} (hb : 0 ≤ b) (n q : ℕ) :
    min w (n * b) ≤ (1 - ((n:ℝ) - q)) * min w (q * b) + ((n:ℝ) - q) * min w ((q + 1 : ℕ) * b) := by
  push_cast
  rcases le_or_gt (((q:ℝ) + 1) * b) w with h | h
  · rw [min_eq_right h, min_eq_right (by nlinarith : (q:ℝ) * b ≤ w)]
    exact (min_le_right _ _).trans (le_of_eq (by ring))
  rw [min_eq_left h.le]
  rcases le_or_gt w ((q:ℝ) * b) with h' | h'
  · rw [min_eq_left h']; exact (min_le_left _ _).trans (le_of_eq (by ring))
  rw [min_eq_right h'.le]
  rcases le_or_gt n q with k | k
  · have : (n:ℝ) ≤ q := by exact_mod_cast k
    refine (min_le_right _ _).trans ?_
    nlinarith
  · have : (q:ℝ) + 1 ≤ n := by exact_mod_cast k
    refine (min_le_left _ _).trans ?_
    nlinarith

/-- **Concavity** of `a`: below every chord line through neighbouring integers. -/
lemma third_tangent (n q : ℕ) :
    third n ≤ (1 - ((n:ℝ) - q)) * third q + ((n:ℝ) - q) * third (q + 1) := by
  have i := fun k => hh_int k s0_pos s0_le_c
  have : ∫ t in (1 / √3)..(1 / √2), hh n t ≤ ∫ t in (1 / √3)..(1 / √2),
      ((1 - ((n:ℝ) - q)) * hh q t + ((n:ℝ) - q) * hh (q + 1) t) :=
    intervalIntegral.integral_mono_on s0_le_c (i n) (((i q).const_mul _).add ((i (q + 1)).const_mul _))
      fun t _ => min_tangent (al_nonneg t) n q
  rw [intervalIntegral.integral_add ((i q).const_mul _) ((i (q + 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at this
  rw [third_eq, third_eq, third_eq]
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))

lemma F_mono {k l : ℕ} (h : k ≤ l) : F k ≤ F l := mul_le_mul_of_nonneg_left (third_mono h) (by norm_num)
lemma F_zero : F 0 = 0 := by unfold F; rw [third_zero, mul_zero]
lemma F_nonneg (k : ℕ) : 0 ≤ F k := F_zero ▸ F_mono (Nat.zero_le k)
lemma F_tangent (n q : ℕ) : F n ≤ (1 - ((n:ℝ) - q)) * F q + ((n:ℝ) - q) * F (q + 1) := by
  unfold F; linarith [third_tangent n q]
lemma F_le_mul (n : ℕ) : F n ≤ n * F 1 := by
  have := F_tangent n 0; rw [F_zero] at this; simpa using this

/-- The integral with the switch at `m`. -/
lemma switch {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (e : 2 * m ^ 2 + s ^ 2 = 1) (h : 1 / √3 ≤ m) (k : ℕ) :
    (∫ t in (1 / √3)..m, wd t) + ∫ t in m..(1 / √2), k * al t =
      Real.pi / 4 * m - Real.pi / 6 - m * Real.arctan (s / m) + Real.arctan s +
        k * (Real.arctan (s / m) - m * Real.arctan s - Real.arcsin s / √2) := by
  have r0 : 0 < √2 := by positivity
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : m ≤ 1 / √2 := by
    rw [← sq_le_sq₀ hm.le (by positivity), inv_sqrt_two_sq]; nlinarith
  have w : √(1 - 2 * m ^ 2) = s := by rw [show 1 - 2 * m ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs]
  have e1 : al m = Real.arctan s := by unfold al; rw [w]
  have e2 : lo m = Real.arctan (s / m) := by unfold lo; rw [w]
  have e3 : Real.arcsin (√2 * m) = Real.pi / 2 - Real.arcsin s := by
    rw [← Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_arcsin hs]
    congr 1
    rw [show 1 - s ^ 2 = (√2 * m) ^ 2 by rw [mul_pow, r2]; linarith, Real.sqrt_sq (by positivity)]
  unfold wd
  rw [intervalIntegral.integral_sub (by simp) (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le h]; exact lo_cont s0_pos)), int_lo s0_pos h hc, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, int_al hm hc le_rfl, at_end, smul_eq_mul]
  unfold Flo Fal
  rw [lo_s0, al_s0, e1, e2, e3]
  ring

/-- **Upper bound with any switch.** -/
lemma third_le {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (e : 2 * m ^ 2 + s ^ 2 = 1) (h : 1 / √3 ≤ m) (k : ℕ) :
    third k ≤ 1 / Real.pi * (Real.pi / 4 * m - Real.pi / 6 - m * Real.arctan (s / m) + Real.arctan s +
        k * (Real.arctan (s / m) - m * Real.arctan s - Real.arcsin s / √2)) := by
  have hc : m ≤ 1 / √2 := by
    rw [← sq_le_sq₀ hm.le (by positivity), inv_sqrt_two_sq]; nlinarith
  rw [← switch hm hs e h k, third_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hh_int k s0_pos h) (hh_int k hm hc)]
  exact add_le_add
    (intervalIntegral.integral_mono_on h (hh_int k s0_pos h)
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h]; exact wd_cont s0_pos)) fun t _ => min_le_left _ _)
    (intervalIntegral.integral_mono_on hc (hh_int k hm hc)
      ((al_cont.intervalIntegrable _ _).const_mul _) fun t _ => min_le_right _ _)

/-- **Closed form.** -/
lemma third_exact {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (e : 2 * m ^ 2 + s ^ 2 = 1) (k : ℕ)
    (root : Real.arctan (s / m) + k * Real.arctan s = Real.pi / 4) :
    third k = k / 4 - 1 / 6 - ((k ^ 2 - 1) * Real.arctan s + k * (Real.arcsin s / √2)) / Real.pi := by
  have hπ := Real.pi_pos
  have a0 : 0 ≤ Real.arctan s := Real.arctan_nonneg.2 hs
  have sm : s ≤ m := by
    have : Real.arctan (s / m) ≤ Real.arctan 1 := by
      rw [Real.arctan_one]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) a0]
    have := Real.arctan_strictMono.le_iff_le.1 this
    rwa [div_le_one hm] at this
  have h : 1 / √3 ≤ m := s0_le hm.le (by nlinarith)
  have hc : m ≤ 1 / √2 := by
    rw [← sq_le_sq₀ hm.le (by positivity), inv_sqrt_two_sq]; nlinarith
  have w : √(1 - 2 * m ^ 2) = s := by rw [show 1 - 2 * m ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs]
  have e1 : al m = Real.arctan s := by unfold al; rw [w]
  have e2 : lo m = Real.arctan (s / m) := by unfold lo; rw [w]
  have cr : wd m = k * al m := by unfold wd; rw [e1, e2]; linarith
  have k0 : (0:ℝ) ≤ k := k.cast_nonneg
  have v := switch hm hs e h k
  rw [third_eq, ← intervalIntegral.integral_add_adjacent_intervals (hh_int k s0_pos h) (hh_int k hm hc),
    intervalIntegral.integral_congr (g := wd) (a := 1 / √3) (b := m) fun t ht => by
      rw [uIcc_of_le h] at ht
      refine min_eq_left ?_
      have h1 := lo_anti (s0_pos.trans_le ht.1) ht.2
      have h2 := mul_le_mul_of_nonneg_left (al_anti (s0_pos.le.trans ht.1) ht.2) k0
      unfold wd at cr ⊢; linarith,
    intervalIntegral.integral_congr (g := fun t => k * al t) (a := m) (b := 1 / √2) fun t ht => by
      rw [uIcc_of_le hc] at ht
      refine min_eq_right ?_
      have h1 := lo_anti hm ht.1
      have h2 := mul_le_mul_of_nonneg_left (al_anti hm.le ht.1) k0
      unfold wd at cr ⊢; linarith, v]
  have : Real.arctan (s / m) = Real.pi / 4 - k * Real.arctan s := by linarith
  rw [this]; field_simp; ring

lemma arctan_third : Real.arctan (1 / 2) + Real.arctan (1 / 3) = Real.pi / 4 := by
  rw [Real.arctan_add (by norm_num), ← Real.arctan_one]; norm_num

lemma F_one : F 1 = 1 / 4 - 3 * Real.arcsin (1 / 3) / (Real.pi * √2) := by
  have hπ := Real.pi_pos
  unfold F
  rw [third_exact (m := 2 / 3) (s := 1 / 3) (by norm_num) (by norm_num) (by norm_num) 1 (by
    rw [show (1 / 3 : ℝ) / (2 / 3) = 1 / 2 by norm_num]; push_cast; linarith [arctan_third])]
  field_simp; push_cast; ring

/-- `1/√2` to eight digits. -/
lemma c_bounds : (0.70710678:ℝ) < 1 / √2 ∧ 1 / √2 < (0.70710679:ℝ) := by
  have r0 : 0 < √2 := by positivity
  constructor
  · rw [lt_div_iff₀ r0, ← lt_div_iff₀' (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [div_lt_iff₀ r0, ← div_lt_iff₀' (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num

/-- `arcsin s` as an arctangent, for the numerical bounds. -/
lemma arcsin_eq {m s : ℝ} (hm : 0 < m) (e : 2 * m ^ 2 + s ^ 2 = 1) :
    Real.arcsin s = Real.arctan (s / m * (1 / √2)) := by
  have r0 : 0 < √2 := by positivity
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : √(1 - s ^ 2) = √2 * m := by
    rw [show 1 - s ^ 2 = (√2 * m) ^ 2 by rw [mul_pow, r2]; linarith, Real.sqrt_sq (by positivity)]
  rw [Real.arcsin_eq_arctan ⟨by nlinarith, by nlinarith⟩, this]; congr 1; field_simp

lemma F_one_lt : F 1 < 0.02053 := by
  have hπ := Real.pi_pos
  obtain ⟨c1, c2⟩ := c_bounds
  have b : (0.3398368:ℝ) ≤ Real.arcsin (1 / 3) := by
    rw [arcsin_eq (m := 2 / 3) (by norm_num) (by norm_num)]
    refine le_trans ?_ (Real.arctan_mono (show (0.35355339:ℝ) ≤ _ by linarith))
    exact le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 8) (by decide) (by norm_num))
  have p2 := Real.pi_lt_d20
  rw [F_one, show 3 * Real.arcsin (1 / 3) / (Real.pi * √2) = 3 * (1 / √2) * Real.arcsin (1 / 3) / Real.pi by
    field_simp]
  have : 0.22947 < 3 * (1 / √2) * Real.arcsin (1 / 3) / Real.pi := by
    rw [lt_div_iff₀ hπ]
    have := mul_le_mul (show (3 * 0.70710678 : ℝ) ≤ 3 * (1 / √2) by linarith) b (by norm_num) (by positivity)
    linarith
  linarith

lemma F_two_lt : F 2 < 0.0258 := by
  have hπ := Real.pi_pos
  obtain ⟨c1, c2⟩ := c_bounds
  have h := third_le (m := 56 / 81) (s := 17 / 81) (by norm_num) (by norm_num) (by norm_num)
    (s0_le (by norm_num) (by norm_num)) 2
  rw [show (17 / 81 : ℝ) / (56 / 81) = 17 / 56 by norm_num, arcsin_eq (m := 56 / 81) (by norm_num) (by norm_num),
    show (17 / 81 : ℝ) / (56 / 81) = 17 / 56 by norm_num] at h
  have b1 : (0.20687:ℝ) ≤ Real.arctan (17 / 81) :=
    le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 6) (by decide) (by norm_num))
  have b2 : Real.arctan (17 / 56) ≤ (0.294731:ℝ) :=
    (le_atn (n := 7) (by decide) (by norm_num)).trans (by norm_num [atn, Finset.sum_range_succ])
  have b3 : (0.21144:ℝ) ≤ Real.arctan (17 / 56 * (1 / √2)) := by
    refine le_trans ?_ (Real.arctan_mono (show (0.21465741:ℝ) ≤ _ by linarith))
    exact le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 6) (by decide) (by norm_num))
  have b4 := mul_le_mul c1.le b3 (by norm_num) (by positivity)
  have p1 := Real.pi_gt_d20
  rw [one_div_mul_eq_div, le_div_iff₀ hπ] at h
  push_cast at h
  unfold F
  rw [show Real.arctan (17 / 56 * (1 / √2)) / √2 = 1 / √2 * Real.arctan (17 / 56 * (1 / √2)) by ring] at h
  by_contra hn
  push Not at hn
  nlinarith

lemma F_ten_lt : F 10 < 0.03 := by
  have hπ := Real.pi_pos
  obtain ⟨c1, c2⟩ := c_bounds
  have h := third_le (m := 12 / 17) (s := 1 / 17) (by norm_num) (by norm_num) (by norm_num)
    (s0_le (by norm_num) (by norm_num)) 10
  rw [show (1 / 17 : ℝ) / (12 / 17) = 1 / 12 by norm_num, arcsin_eq (m := 12 / 17) (by norm_num) (by norm_num),
    show (1 / 17 : ℝ) / (12 / 17) = 1 / 12 by norm_num] at h
  have b1 : (0.0587558:ℝ) ≤ Real.arctan (1 / 17) :=
    le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 4) (by decide) (by norm_num))
  have b2 : Real.arctan (1 / 12) ≤ (0.0831413:ℝ) :=
    (le_atn (n := 5) (by decide) (by norm_num)).trans (by norm_num [atn, Finset.sum_range_succ])
  have b3 : (0.0588574:ℝ) ≤ Real.arctan (1 / 12 * (1 / √2)) := by
    refine le_trans ?_ (Real.arctan_mono (show (0.058925565:ℝ) ≤ _ by linarith))
    exact le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 4) (by decide) (by norm_num))
  have b4 := mul_le_mul c1.le b3 (by norm_num) (by positivity)
  have p1 := Real.pi_gt_d20
  rw [one_div_mul_eq_div, le_div_iff₀ hπ] at h
  push_cast at h
  unfold F
  rw [show Real.arctan (1 / 12 * (1 / √2)) / √2 = 1 / √2 * Real.arctan (1 / 12 * (1 / √2)) by ring] at h
  by_contra hn
  push Not at hn
  nlinarith

end Islands
