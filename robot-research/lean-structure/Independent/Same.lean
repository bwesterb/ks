import Independent.Loss
import Mates.Main

/-!
# The two lines in the same quarter, and the number `best`

`th t = ∫ gg` from 0 to `t/2`, and `gg` decreases: so `th` lies below its tangents (`th_tangent`).  The tangent is
taken at `4 arctan (1/19)`, where the sine and cosine of the half are `19/181` and `180/181`.
-/

open MeasureTheory

namespace Independent

lemma th_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) : th t = ∫ s in (0:ℝ)..(t / 2), gg s := by
  rw [int_gg (by linarith) (by linarith)]; rfl

lemma gg_anti {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (h1 : t ≤ Real.pi / 2) : gg t ≤ gg s :=
  gg_mono (abs_cos_le h0 h (by linarith))

/-- `th` lies below its tangents. -/
lemma th_tangent {t r : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ Real.pi) (r0 : 0 ≤ r) (r1 : r ≤ Real.pi) :
    th t ≤ th r + gg (r / 2) * ((t - r) / 2) := by
  have i := fun u v => gg_cont.intervalIntegrable (μ := volume) u v
  have e : th t = th r + ∫ s in (r / 2)..(t / 2), gg s := by
    rw [th_eq t0 t1, th_eq r0 r1, intervalIntegral.integral_add_adjacent_intervals (i _ _) (i _ _)]
  rw [e]
  have c : ∀ u v : ℝ, ∫ _ in u..v, gg (r / 2) = (v - u) * gg (r / 2) := fun u v => by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  rcases le_total r t with h | h
  · have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : r / 2 ≤ t / 2) (i _ _) (by simp : IntervalIntegrable (fun _ => gg (r / 2)) volume (r / 2) (t / 2))
      fun s hs => gg_anti (by linarith) hs.1 (by linarith [hs.2])
    rw [c] at this; linarith
  · have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : t / 2 ≤ r / 2) (by simp : IntervalIntegrable (fun _ => gg (r / 2)) volume (t / 2) (r / 2)) (i _ _)
      fun s hs => gg_anti (by linarith [hs.1]) hs.2 (by linarith)
    rw [c] at this
    rw [intervalIntegral.integral_symm]; linarith

lemma arcsin_eq {y : ℝ} (h1 : y < 1) (h0 : -1 < y) : Real.arcsin y = Real.arctan (y / √(1 - y ^ 2)) :=
  Real.arcsin_eq_arctan ⟨h0, h1⟩

lemma arcsin_le {y T : ℝ} (y0 : 0 ≤ y) (y1 : y < 1) (T0 : 0 ≤ T) (h : y ^ 2 ≤ T ^ 2 * (1 - y ^ 2)) :
    Real.arcsin y ≤ Real.arctan T := by
  have p : 0 < 1 - y ^ 2 := by nlinarith
  rw [arcsin_eq y1 (by linarith)]
  refine Real.arctan_mono ?_
  rw [div_le_iff₀ (Real.sqrt_pos.2 p), ← sq_le_sq₀ y0 (by positivity), mul_pow, Real.sq_sqrt p.le]; exact h

lemma le_arcsin {y T : ℝ} (y0 : 0 ≤ y) (y1 : y < 1) (T0 : 0 ≤ T) (h : T ^ 2 * (1 - y ^ 2) ≤ y ^ 2) :
    Real.arctan T ≤ Real.arcsin y := by
  have p : 0 < 1 - y ^ 2 := by nlinarith
  rw [arcsin_eq y1 (by linarith)]
  refine Real.arctan_mono ?_
  rw [le_div_iff₀ (Real.sqrt_pos.2 p), ← sq_le_sq₀ (by positivity) y0, mul_pow, Real.sq_sqrt p.le]; exact h

/-- `sin² (th t) = (1 - cos t)/4`. -/
lemma arg_sq (t : ℝ) : (Real.sin (t / 2) / √2) ^ 2 = (1 - Real.cos t) / 4 := by
  have h := Real.cos_two_mul (t / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  rw [div_pow, Real.sq_sqrt (by norm_num), Real.sin_sq, h]; ring

lemma th_between {t T : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ Real.pi) (T0 : 0 ≤ T) :
    (1 - Real.cos t ≤ T ^ 2 * (3 + Real.cos t) → th t ≤ Real.arctan T) ∧
      (T ^ 2 * (3 + Real.cos t) ≤ 1 - Real.cos t → Real.arctan T ≤ th t) := by
  have s0 : 0 ≤ Real.sin (t / 2) / √2 :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])) (Real.sqrt_nonneg _)
  have s1 : Real.sin (t / 2) / √2 < 1 := by
    rw [← sq_lt_sq₀ s0 zero_le_one, arg_sq]; linarith [Real.neg_one_le_cos t]
  constructor <;> intro h
  · exact arcsin_le s0 s1 T0 (by rw [arg_sq]; linarith)
  · exact le_arcsin s0 s1 T0 (by rw [arg_sq]; linarith)

lemma th_quarter : (0.27401419:ℝ) ≤ th (Real.pi / 4) ∧ th (Real.pi / 4) ≤ (0.27401421:ℝ) := by
  have hπ := Real.pi_pos
  obtain ⟨c1, c2⟩ := c_bounds
  constructor
  · refine le_trans ?_ ((th_between (T := 0.28108463) (by linarith) (by linarith) (by norm_num)).2 ?_)
    · exact le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 8) (by decide) (by norm_num))
    · rw [Real.cos_pi_div_four]; norm_num; linarith
  · refine ((th_between (T := 0.281084642) (by linarith) (by linarith) (by norm_num)).1 ?_).trans ?_
    · rw [Real.cos_pi_div_four]; norm_num; linarith
    · exact (le_atn (n := 9) (by decide) (by norm_num)).trans (by norm_num [atn, Finset.sum_range_succ])

lemma th_half : th (Real.pi / 2) = Real.pi / 6 := by
  unfold th
  rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four, show √2 / 2 / √2 = 1 / 2 by field_simp,
    ← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- `2 cos² e` and a line. -/
lemma cos_line {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ Real.pi / 2) :
    0.009595 * (e - 0.21033) + 0.0235620 * Real.cos e ^ 2 ≤ 0.022563 := by
  have p := Real.pi_lt_d2
  have c0 := Real.cos_nonneg_of_mem_Icc (x := e) ⟨by linarith, h1⟩
  have k : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → Real.cos z ^ 2 ≤ 1 - z ^ 2 + z ^ 4 / 3 := by
    intro z z0 z1
    have a := (abs_le.1 (Real.cos_bound (x := z) (by rw [abs_of_nonneg z0]; exact z1))).2
    have b := Real.cos_two_mul z
    have := Real.sin_sq z
    have s := Real.sin_nonneg_of_nonneg_of_le_pi z0 (by linarith [Real.pi_gt_three])
    have s2 := Real.sin_ge_sub_cube z0
    have s3 : 0 ≤ z - z ^ 3 / 6 := by
      have : 0 ≤ z * (6 - z ^ 2) := mul_nonneg z0 (by nlinarith)
      linarith
    have s4 := pow_le_pow_left₀ s3 s2 2
    have : 0 ≤ z ^ 6 := by positivity
    linarith
  rcases le_total e 1 with h | h
  · have := k e h0 h
    nlinarith [sq_nonneg (e - 0.21), mul_nonneg (sub_nonneg.2 h) (sq_nonneg (e - 0.21)), sq_nonneg (e * (e - 0.21)),
      mul_nonneg h0 (sq_nonneg (e - 0.21))]
  · have a := k 1 zero_le_one le_rfl
    have b := Real.cos_le_cos_of_nonneg_of_le_pi zero_le_one (by linarith) h
    have : Real.cos e ^ 2 ≤ Real.cos 1 ^ 2 := pow_le_pow_left₀ c0 b 2
    norm_num at a; linarith

/-- `cos r`, `cos (r/2)` for `r = 4 arctan (1/19)`, and `sin (r/2)`. -/
lemma r_facts : ∃ r : ℝ, 0.210332 ≤ r ∧ r ≤ 0.210333 ∧ Real.cos (r / 2) = 180 / 181 ∧ Real.sin (r / 2) = 19 / 181 := by
  refine ⟨4 * Real.arctan (1 / 19), ?_, ?_, ?_, ?_⟩
  · have := atn_le (n := 4) (t := 1 / 19) (by decide) (by norm_num)
    norm_num [atn, Finset.sum_range_succ] at this ⊢; linarith
  · have := le_atn (n := 3) (t := 1 / 19) (by decide) (by norm_num)
    norm_num [atn, Finset.sum_range_succ] at this ⊢; linarith
  · rw [show 4 * Real.arctan (1 / 19) / 2 = 2 * Real.arctan (1 / 19) by ring, Real.cos_two_mul, Real.cos_sq_arctan]
    norm_num
  · rw [show 4 * Real.arctan (1 / 19) / 2 = 2 * Real.arctan (1 / 19) by ring, Real.sin_two_mul]
    have h := Real.cos_sq_arctan (1 / 19)
    have : Real.sin (Real.arctan (1 / 19)) = 1 / 19 * Real.cos (Real.arctan (1 / 19)) := by
      have := Real.tan_mul_cos (Real.cos_arctan_pos (1 / 19)).ne'
      rw [Real.tan_arctan] at this; exact this.symm
    rw [this]; norm_num at h ⊢; linarith

lemma gg_sq (t : ℝ) : gg (t / 2) ^ 2 = (1 + Real.cos t) / (3 + Real.cos t) := by
  have h := Real.cos_two_mul (t / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  have := Real.neg_one_le_cos t
  unfold gg
  rw [div_pow, sq_abs, Real.sq_sqrt (by positivity), div_eq_div_iff (by positivity) (by linarith), h]; ring

/-- The two lines in the same quarter, at the distance `e`; multiplied by `π/2`. -/
lemma same_quarter {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ Real.pi / 2) :
    2 * th (Real.pi / 4 - e / 2) + th e + th (Real.pi / 2) + Real.pi / 2 * (0.015 * Real.cos e ^ 2) ≤
      4 * th (Real.pi / 4) + Real.pi / 2 * 0.000437 := by
  have hπ := Real.pi_pos
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  obtain ⟨c1, c2⟩ := c_bounds
  obtain ⟨r, r0, r1, rc, rs⟩ := r_facts
  have q := th_quarter.1
  have t1 := th_tangent h0 (by linarith) (by linarith : 0 ≤ r) (by linarith)
  have t2 := th_tangent (t := Real.pi / 4 - e / 2) (r := Real.pi / 4 - r / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  have cr : Real.cos r = 32039 / 32761 := by
    have h := Real.cos_two_mul (r / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, rc] at h; rw [h]; norm_num
  have ct : Real.cos (Real.pi / 4 - r / 2) = 199 / 181 * (√2 / 2) := by
    rw [Real.cos_sub, rc, rs, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  have a := gg_sq r
  have b := gg_sq (Real.pi / 4 - r / 2)
  rw [cr] at a
  rw [ct] at b
  have g0 := gg_nonneg (r / 2)
  have g1 := gg_nonneg ((Real.pi / 4 - r / 2) / 2)
  have a2 : gg (r / 2) ≤ 0.7051454 := by
    rw [← sq_le_sq₀ g0 (by norm_num), a]; norm_num
  have a1 : 0.7051453 ≤ gg (r / 2) := by
    rw [← sq_le_sq₀ (by norm_num) g0, a]; norm_num
  have b2 : gg ((Real.pi / 4 - r / 2) / 2) ≤ 0.6859585 := by
    rw [← sq_le_sq₀ g1 (by norm_num), b, div_le_iff₀ (by linarith)]; norm_num; linarith
  have b1 : 0.6859584 ≤ gg ((Real.pi / 4 - r / 2) / 2) := by
    rw [← sq_le_sq₀ (by norm_num) g1, b, le_div_iff₀ (by linarith)]; norm_num; linarith
  have v1 : th r ≤ 0.0742952 := by
    refine ((th_between (T := 0.0744321) (by linarith) (by linarith) (by norm_num)).1 ?_).trans ?_
    · rw [cr]; norm_num
    · exact (le_atn (n := 3) (by decide) (by norm_num)).trans (by norm_num [atn, Finset.sum_range_succ])
  have v2 : th (Real.pi / 4 - r / 2) ≤ 0.2381327 := by
    refine ((th_between (T := 0.2427384) (by linarith) (by linarith) (by norm_num)).1 ?_).trans ?_
    · rw [ct]; norm_num; linarith
    · exact (le_atn (n := 7) (by decide) (by norm_num)).trans (by norm_num [atn, Finset.sum_range_succ])
  have l := cos_line h0 h1
  rw [th_half]
  set G0 := gg (r / 2)
  set G1 := gg ((Real.pi / 4 - r / 2) / 2)
  have m : (G0 - G1) * (e - r) ≤ 0.01919 * (e - 0.21033) + 0.00001 := by
    have : (G0 - G1 - 0.0191868) * (e - r) ≤ 0.000001 := by
      have : |(G0 - G1 - 0.0191868) * (e - r)| ≤ 0.0000003 * 2 := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
      linarith [le_abs_self ((G0 - G1 - 0.0191868) * (e - r))]
    linarith
  have c0 := sq_nonneg (Real.cos e)
  have : Real.pi / 2 * (0.015 * Real.cos e ^ 2) ≤ 0.0235620 * Real.cos e ^ 2 := by nlinarith
  linarith

end Independent
