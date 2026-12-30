import Independent.Sharp
import Independent.Series

/-!
# The value of the constant

Both parts of the integral have elementary antiderivatives.  The integral of the minimum is at most the
integral of `π/2 - al - lo` up to ANY point plus the integral of `2 al` after it; the point `600/913 = 0.65717…`
(the curves cross at `0.65729…`) is good enough for seven digits.
-/

open MeasureTheory Set

namespace Independent

/-- An antiderivative of `al`. -/
noncomputable def Fal (t : ℝ) : ℝ := t * al t - 1 / √2 * Real.arcsin (√2 * t) - lo t

/-- An antiderivative of `lo`. -/
noncomputable def Flo (t : ℝ) : ℝ := t * lo t - al t

section
variable {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / √2)
include h0 h1

lemma w_pos : 0 < 1 - 2 * t ^ 2 := by
  have := (sq_lt_sq₀ h0.le (by positivity)).2 h1
  rw [inv_sqrt_two_sq] at this; linarith

lemma deriv_w : HasDerivAt (fun t : ℝ => √(1 - 2 * t ^ 2)) (-(2 * t) / √(1 - 2 * t ^ 2)) t := by
  have w := w_pos h0 h1
  have h := (((hasDerivAt_pow 2 t).const_mul (2:ℝ)).const_sub 1).sqrt w.ne'
  convert h using 1
  have := Real.sqrt_pos.2 w
  field_simp; ring

lemma deriv_al : HasDerivAt al (-t / (√(1 - 2 * t ^ 2) * (1 - t ^ 2))) t := by
  have w := w_pos h0 h1
  have h := (deriv_w h0 h1).arctan
  refine HasDerivAt.congr_deriv (f := al) h ?_
  have p := Real.sqrt_pos.2 w
  have q : 0 < 1 - t ^ 2 := by nlinarith [sq_nonneg t]
  rw [Real.sq_sqrt w.le, show 1 + (1 - 2 * t ^ 2) = 2 * (1 - t ^ 2) by ring]
  field_simp

lemma deriv_lo : HasDerivAt lo (-1 / (√(1 - 2 * t ^ 2) * (1 - t ^ 2))) t := by
  have w := w_pos h0 h1
  have h := ((deriv_w h0 h1).div (hasDerivAt_id t) h0.ne').arctan
  refine HasDerivAt.congr_deriv (f := lo) h ?_
  have p := Real.sqrt_pos.2 w
  have s := Real.sq_sqrt w.le
  have q : 0 < 1 - t ^ 2 := by nlinarith [sq_nonneg t]
  simp only [id, Pi.div_apply]
  rw [div_pow, s, show 1 + (1 - 2 * t ^ 2) / t ^ 2 = (1 - t ^ 2) / t ^ 2 by field_simp; ring]
  field_simp
  rw [show t ^ 2 * 2 = 2 * t ^ 2 by ring, s]; ring

lemma deriv_Fal : HasDerivAt Fal (al t) t := by
  have w := w_pos h0 h1
  have p := Real.sqrt_pos.2 w
  have q : 0 < 1 - t ^ 2 := by nlinarith [sq_nonneg t]
  have r2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  have sm : √2 * t < 1 := by rwa [lt_div_iff₀ r0, mul_comm] at h1
  have a : HasDerivAt (fun t : ℝ => Real.arcsin (√2 * t)) (1 / √(1 - (√2 * t) ^ 2) * (√2 * 1)) t :=
    HasDerivAt.comp (h₂ := Real.arcsin) t (Real.hasDerivAt_arcsin (by nlinarith) sm.ne) ((hasDerivAt_id t).const_mul √2)
  have h := (((hasDerivAt_id t).mul (deriv_al h0 h1)).sub (a.const_mul (1 / √2))).sub (deriv_lo h0 h1)
  refine HasDerivAt.congr_deriv (f := Fal) h ?_
  try simp only [id]
  rw [mul_pow, r2]
  field_simp; ring

lemma deriv_Flo : HasDerivAt Flo (lo t) t := by
  have h := ((hasDerivAt_id t).mul (deriv_lo h0 h1)).sub (deriv_al h0 h1)
  refine HasDerivAt.congr_deriv (f := Flo) h ?_
  try simp only [id]
  ring

end

lemma al_cont : Continuous al := by unfold al; fun_prop

lemma lo_cont {s u : ℝ} (hs : 0 < s) : ContinuousOn lo (Icc s u) := by
  unfold lo
  exact Real.continuous_arctan.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => by
    linarith [ht.1])

lemma Fal_cont {s u : ℝ} (hs : 0 < s) : ContinuousOn Fal (Icc s u) := by
  unfold Fal
  exact ((continuousOn_id.mul al_cont.continuousOn).sub
    (Continuous.continuousOn (by fun_prop))).sub (lo_cont hs)

lemma int_al {s u : ℝ} (hs : 0 < s) (hsu : s ≤ u) (hu : u ≤ 1 / √2) : ∫ t in s..u, al t = Fal u - Fal s :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsu (Fal_cont hs)
    (fun _ ht => deriv_Fal (hs.trans ht.1) (ht.2.trans_le hu)) (al_cont.intervalIntegrable _ _)

lemma int_lo {s u : ℝ} (hs : 0 < s) (hsu : s ≤ u) (hu : u ≤ 1 / √2) : ∫ t in s..u, lo t = Flo u - Flo s :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsu
    ((continuousOn_id.mul (lo_cont hs)).sub al_cont.continuousOn)
    (fun _ ht => deriv_Flo (hs.trans ht.1) (ht.2.trans_le hu))
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hsu]; exact lo_cont hs))

/-- **Upper bound with any point `m` between.** -/
lemma hx_le {m : ℝ} (h1 : 1 / 2 ≤ m) (h2 : m ≤ 1 / √2) :
    hx ≤ 1 / Real.pi * (Real.pi / 2 * (m - 1 / 2) - (Fal m - Fal (1 / 2)) - (Flo m - Flo (1 / 2)) +
      2 * (Fal (1 / √2) - Fal m)) := by
  have hπ := Real.pi_pos
  have ii : ∀ {s u : ℝ}, 0 < s → s ≤ u → IntervalIntegrable (fun t => Real.pi / 2 - al t - lo t) volume s u := by
    intro s u hs hsu
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hsu]
    exact (continuousOn_const.sub al_cont.continuousOn).sub (lo_cont hs)
  have wi : ∀ {s u : ℝ}, 1 / 2 ≤ s → s ≤ u → u ≤ 1 / √2 → IntervalIntegrable width volume s u := by
    intro s u hs hsu hu
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hsu]
    exact width_cont.mono (Icc_subset_Icc hs hu)
  have e : hx = 1 / Real.pi * ∫ t in (1 / 2)..(1 / √2), width t := rfl
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← intervalIntegral.integral_add_adjacent_intervals (wi le_rfl h1 h2) (wi h1 h2 le_rfl)]
  refine add_le_add ?_ ?_
  · refine (intervalIntegral.integral_mono_on h1 (wi le_rfl h1 h2) (ii (by norm_num) h1) fun t _ => min_le_left _ _).trans ?_
    rw [intervalIntegral.integral_sub (IntervalIntegrable.sub (by simp) (al_cont.intervalIntegrable _ _))
        (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h1]; exact lo_cont (by norm_num))),
      intervalIntegral.integral_sub (by simp) (al_cont.intervalIntegrable _ _), int_al (by norm_num) h1 h2,
      int_lo (by norm_num) h1 h2, intervalIntegral.integral_const, smul_eq_mul]
    linarith
  · refine (intervalIntegral.integral_mono_on h2 (wi h1 h2 le_rfl)
      ((al_cont.intervalIntegrable _ _).const_mul 2) fun t _ => min_le_right _ _).trans ?_
    rw [intervalIntegral.integral_const_mul, int_al (by linarith) h2 le_rfl]

lemma w_half : √(1 - 2 * (1 / 2 : ℝ) ^ 2) = (√2)⁻¹ := by
  rw [← Real.sqrt_inv]; norm_num

/-- `al + lo = π/2` at height `1/2`: `Fal + Flo = -π/4 - (1/√2) π/4`. -/
lemma at_half : Fal (1 / 2) + Flo (1 / 2) = -(Real.pi / 4) - 1 / √2 * (Real.pi / 4) := by
  have r0 : 0 < √2 := by positivity
  have r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have a : Real.arcsin (√2 * (1 / 2)) = Real.pi / 4 := by
    rw [← Real.arcsin_sin (x := Real.pi / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      Real.sin_pi_div_four]; congr 1; ring
  have l : lo (1 / 2) = Real.pi / 2 - al (1 / 2) := by
    unfold lo al
    rw [w_half, ← Real.arctan_inv_of_pos (by positivity)]
    congr 1; rw [inv_inv]; field_simp; linarith
  unfold Fal Flo
  rw [a, l]; ring

/-- `lo = al = 0` at height `1/√2`. -/
lemma at_end : Fal (1 / √2) = -(1 / √2 * (Real.pi / 2)) := by
  have r0 : 0 < √2 := by positivity
  have w : √(1 - 2 * (1 / √2) ^ 2) = 0 := by rw [inv_sqrt_two_sq]; norm_num
  unfold Fal al lo
  rw [w, show √2 * (1 / √2) = 1 by field_simp, Real.arcsin_one]; simp

/-- **The number** (math-model 002). -/
theorem sharpValue : SharpValue := by
  have hπ := Real.pi_pos
  have r0 : 0 < √2 := by positivity
  have r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have c1 : (0.70710678:ℝ) < 1 / √2 := by
    rw [lt_div_iff₀ r0, ← lt_div_iff₀' (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  have c2 : 1 / √2 < (0.70710679:ℝ) := by
    rw [div_lt_iff₀ r0, ← div_lt_iff₀' (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num
  have h := hx_le (m := 600 / 913) (by norm_num) (by linarith)
  rw [at_end] at h
  have hh := at_half
  -- the values at `600/913`
  have w : √(1 - 2 * (600 / 913 : ℝ) ^ 2) = 337 / 913 := by
    rw [show 1 - 2 * (600 / 913 : ℝ) ^ 2 = (337 / 913) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e1 : al (600 / 913) = Real.arctan (337 / 913) := by unfold al; rw [w]
  have e2 : lo (600 / 913) = Real.arctan (337 / 600) := by unfold lo; rw [w]; norm_num
  have e3 : Real.arcsin (√2 * (600 / 913)) = Real.pi / 2 - Real.arctan (337 / 600 * (1 / √2)) := by
    have : Real.arctan ((337 / 600 * (1 / √2))⁻¹) = Real.arcsin (√2 * (600 / 913)) := by
      rw [Real.arctan_eq_arcsin]
      congr 1
      have : √(1 + ((337 / 600 * (1 / √2))⁻¹) ^ 2) = 913 / 337 := by
        rw [show 1 + ((337 / 600 * (1 / √2))⁻¹) ^ 2 = (913 / 337 : ℝ) ^ 2 by
          rw [inv_pow, mul_pow, inv_sqrt_two_sq]; norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; field_simp
    rw [← this, Real.arctan_inv_of_pos (by positivity)]
  have b1 : (0.35359933:ℝ) ≤ Real.arctan (337 / 913) :=
    le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 10) (by decide) (by norm_num))
  have b2 : Real.arctan (337 / 600) ≤ (0.5117562:ℝ) :=
    (le_atn (n := 15) (by decide) (by norm_num)).trans (by norm_num [atn, Finset.sum_range_succ])
  have b3 : (0.37805424:ℝ) ≤ Real.arctan (337 / 600 * (1 / √2)) := by
    refine le_trans ?_ (Real.arctan_mono (show (0.397158308:ℝ) ≤ _ by linarith))
    exact le_trans (by norm_num [atn, Finset.sum_range_succ]) (atn_le (n := 10) (by decide) (by norm_num))
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  unfold SharpValue
  refine h.trans_lt ?_
  rw [one_div_mul_eq_div, div_lt_iff₀ hπ]
  simp only [Fal, Flo, e1, e2, e3] at hh ⊢
  set A := Real.arctan (337 / 913)
  set B := Real.arctan (337 / 600)
  set C := Real.arctan (337 / 600 * (1 / √2))
  set c := 1 / √2
  have k1 : c * C ≥ 0.70710678 * 0.37805424 := mul_le_mul c1.le b3 (by norm_num) (by linarith)
  have k2 : c * Real.pi ≤ 0.70710679 * Real.pi := mul_le_mul_of_nonneg_right c2.le hπ.le
  nlinarith

end Independent
