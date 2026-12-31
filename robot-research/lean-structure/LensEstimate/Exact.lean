import LensEstimate.Cap

/-!
# Section 4: the window and the two radii of the text

`H0 ρ`, `r0`, `s0`: the exact functions of the height `t`; `radii_exact`: they satisfy `Radii`; `six_integrable`.
-/

open MeasureTheory Set Real
open scoped ENNReal

namespace LensEstimate

/-- `v = t/√(1 - t²)`. -/
noncomputable def vv (t : ℝ) : ℝ := t / √(1 - t ^ 2)

/-- The left end `H` of the window `[H, π/2 - H]`; `H = π/4` when it is empty. -/
noncomputable def H0 (ρ t : ℝ) : ℝ :=
  π / 4 - max 0 (min (π / 4 - arccos (vv t)) (arccos ((√3 * √(1 - ρ ^ 2) - t) / (√(1 - t ^ 2) * √2))))

/-- `r = arccos(1/√(2(1 - t²)))`. -/
noncomputable def r0 (t : ℝ) : ℝ := arccos (1 / (√2 * √(1 - t ^ 2)))

/-- `s`: the largest `u ∈ [0, arccos v]` with `√2 cos u - sin u = √3 cos(u + arccos √(2/3)) ≥ v`. -/
noncomputable def s0 (t : ℝ) : ℝ := max 0 (min (arccos (vv t)) (arccos (vv t / √3) - arccos √(2 / 3)))

lemma lt_arccos_of {k z : ℝ} (h0 : 0 ≤ z) (h1 : z < π) (h : k < cos z) : z < arccos k := by
  by_contra c; push Not at c
  rcases le_or_gt k (-1) with k1 | k1
  · rw [arccos_of_le_neg_one k1] at c; linarith
  · have := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg k) h1.le c
    rw [cos_arccos k1.le (h.le.trans (cos_le_one z))] at this; linarith

lemma lt_cos_of {k z : ℝ} (k0 : 0 ≤ k) (h0 : 0 ≤ z) (h : z < arccos k) : k < cos z := by
  have k1 : k ≤ 1 := by
    by_contra c; push Not at c
    rw [arccos_of_one_le c.le] at h; linarith
  have := cos_lt_cos_of_nonneg_of_le_pi h0 (arccos_le_pi k) h
  rwa [cos_arccos (by linarith) k1] at this

lemma phi_cos : cos (arccos √(2 / 3)) = √2 / √3 ∧ sin (arccos √(2 / 3)) = 1 / √3 := by
  have h : √(2 / 3 : ℝ) = √2 / √3 := by rw [Real.sqrt_div (by norm_num)]
  constructor
  · rw [cos_arccos (by linarith [Real.sqrt_nonneg (2/3 : ℝ)]) (Real.sqrt_le_one.2 (by norm_num)), h]
  · rw [sin_arccos, Real.sq_sqrt (by norm_num), show (1:ℝ) - 2 / 3 = 1 / 3 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]

lemma shift_cos (u : ℝ) : √2 * cos u - sin u = √3 * cos (u + arccos √(2 / 3)) := by
  rw [cos_add, phi_cos.1, phi_cos.2]
  have : √3 ≠ 0 := by positivity
  field_simp

theorem radii_exact (ρ : ℝ) : Radii ρ (H0 ρ) r0 s0 := by
  have hπ := pi_pos
  have s2 : 0 < √(2:ℝ) := by positivity
  have s3 : 0 < √(3:ℝ) := by positivity
  have q2 : √(2:ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have q3 : √(3:ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have W : ∀ t : ℝ, 0 < t → t < 1 → 0 < √(1 - t ^ 2) ∧ √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 := fun t t0 t1 =>
    ⟨Real.sqrt_pos.2 (by nlinarith), Real.sq_sqrt (by nlinarith)⟩
  refine ⟨fun t t0 t1 => ?_, fun t t0 t1 θ h0 h1 hc hs hK => ?_, fun t t0 t1 u u0 hu => ?_, fun t t0 t1 u u0 hu => ?_⟩
  · -- `r ≤ s`
    obtain ⟨wp, w2⟩ := W t t0 t1
    unfold r0 s0
    by_cases big : 1 ≤ 1 / (√2 * √(1 - t ^ 2))
    · rw [arccos_of_one_le big]; exact le_max_left _ _
    push Not at big
    refine le_max_of_le_right (le_min ?_ ?_)
    · refine arccos_le_arccos ?_
      unfold vv
      rw [div_lt_one (by positivity)] at big
      rw [div_le_div_iff₀ wp (by positivity)]
      have t2 : t ^ 2 < 1 / 2 := by
        have := pow_lt_pow_left₀ big zero_le_one two_ne_zero
        rw [mul_pow, q2, w2] at this; linarith
      have : t * √2 ≤ 1 := by
        refine (sq_le_sq₀ (by positivity) zero_le_one).1 ?_
        rw [mul_pow, q2]; linarith
      nlinarith
    · set q := 1 / (√2 * √(1 - t ^ 2)) with hq
      have qp : 0 < q := by positivity
      rw [le_sub_iff_add_le]
      have a1 : arccos q ≤ π / 2 := arccos_le_pi_div_two.2 qp.le
      have a2 : arccos √(2 / 3) ≤ π / 2 := arccos_le_pi_div_two.2 (Real.sqrt_nonneg _)
      have key : vv t / √3 ≤ cos (arccos q + arccos √(2 / 3)) := by
        have e := shift_cos (arccos q)
        rw [cos_arccos (by linarith) big.le] at e
        rw [div_le_iff₀ s3, mul_comm, ← e]
        unfold vv
        rw [div_le_iff₀ wp, sub_mul]
        have x1 : √2 * q * √(1 - t ^ 2) = 1 := by rw [hq]; field_simp
        rw [x1, sin_arccos, ← Real.sqrt_mul (by nlinarith)]
        have x2 : (1 - q ^ 2) * (1 - t ^ 2) = 1 / 2 - t ^ 2 := by
          have : q ^ 2 * (1 - t ^ 2) = 1 / 2 := by
            have := congrArg (· ^ 2) x1
            simp only [mul_pow, q2, w2] at this; linarith
          linarith
        rw [x2]
        have : √(1 / 2 - t ^ 2) ≤ 1 - t := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg (2 * t - 1)]
        linarith
      calc arccos q + arccos √(2 / 3) = arccos (cos (arccos q + arccos √(2 / 3))) :=
            (arccos_cos (add_nonneg (arccos_nonneg _) (arccos_nonneg _)) (by linarith)).symm
        _ ≤ arccos (vv t / √3) := arccos_le_arccos key
  · -- the window
    obtain ⟨wp, w2⟩ := W t t0 t1
    have b1 : arccos (vv t) < θ := by
      by_contra c; push Not at c
      rcases le_or_gt 1 (vv t) with h | h
      · rw [arccos_of_one_le h] at c; linarith
      · have v0 : 0 ≤ vv t := div_nonneg t0.le wp.le
        have := cos_le_cos_of_nonneg_of_le_pi h0.le (arccos_le_pi _) c
        rw [cos_arccos (by linarith) h.le] at this
        unfold vv at this
        rw [div_le_iff₀ wp] at this; linarith
    have b2 : arccos (vv t) < π / 2 - θ := by
      by_contra c; push Not at c
      rcases le_or_gt 1 (vv t) with h | h
      · rw [arccos_of_one_le h] at c; linarith
      · have v0 : 0 ≤ vv t := div_nonneg t0.le wp.le
        have := cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ π / 2 - θ) (arccos_le_pi _) c
        rw [cos_arccos (by linarith) h.le, cos_pi_div_two_sub] at this
        unfold vv at this
        rw [div_le_iff₀ wp] at this; linarith
    have cp := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have sp := sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have b3 : √3 * √(1 - ρ ^ 2) < t + √(1 - t ^ 2) * (cos θ + sin θ) := by
      have pos : 0 < t + √(1 - t ^ 2) * (cos θ + sin θ) := by positivity
      refine lt_of_pow_lt_pow_left₀ 2 pos.le ?_
      rcases le_or_gt 0 (1 - ρ ^ 2) with h | h
      · rw [mul_pow, q3, Real.sq_sqrt h]; exact hK
      · rw [Real.sqrt_eq_zero_of_nonpos h.le, mul_zero, zero_pow two_ne_zero]; exact pow_pos pos 2
    have b4 : cos θ + sin θ = √2 * cos |θ - π / 4| := by
      rw [cos_abs, cos_sub, cos_pi_div_four, sin_pi_div_four]; linear_combination (-(cos θ + sin θ) / 2) * q2
    have b5 : |θ - π / 4| < arccos ((√3 * √(1 - ρ ^ 2) - t) / (√(1 - t ^ 2) * √2)) := by
      refine lt_arccos_of (abs_nonneg _) (by rw [abs_lt]; constructor <;> linarith) ?_
      rw [div_lt_iff₀ (by positivity)]
      rw [b4] at b3; linarith
    have b6 : |θ - π / 4| < max 0 (min (π / 4 - arccos (vv t)) (arccos ((√3 * √(1 - ρ ^ 2) - t) / (√(1 - t ^ 2) * √2)))) :=
      lt_max_of_lt_right (lt_min (by rw [abs_lt]; constructor <;> linarith) b5)
    rw [abs_lt] at b6
    unfold H0
    constructor <;> linarith [b6.1, b6.2]
  · obtain ⟨wp, w2⟩ := W t t0 t1
    have h := lt_cos_of (by positivity) u0 hu
    rw [div_lt_iff₀ (by positivity)] at h
    have := pow_lt_pow_left₀ h zero_le_one two_ne_zero
    rw [mul_pow, mul_pow, q2, w2] at this
    linarith
  · obtain ⟨wp, w2⟩ := W t t0 t1
    have v0 : 0 ≤ vv t := div_nonneg t0.le wp.le
    unfold s0 at hu
    rcases lt_max_iff.1 hu with h | h
    · linarith
    obtain ⟨h1, h2⟩ := lt_min_iff.1 h
    have c1 := lt_cos_of v0 u0 h1
    have c2 := lt_cos_of (div_nonneg v0 s3.le) (add_nonneg u0 (arccos_nonneg _)) (by linarith : u + arccos √(2 / 3) < arccos (vv t / √3))
    rw [div_lt_iff₀ s3, mul_comm, ← shift_cos] at c2
    unfold vv at c1 c2
    rw [div_lt_iff₀ wp] at c1 c2
    constructor <;> linarith

lemma H0_bounds (ρ t : ℝ) : 0 ≤ H0 ρ t ∧ H0 ρ t ≤ π / 4 := by
  have := arccos_nonneg (vv t)
  have := pi_pos
  unfold H0
  constructor
  · have : max 0 (min (π / 4 - arccos (vv t)) (arccos ((√3 * √(1 - ρ ^ 2) - t) / (√(1 - t ^ 2) * √2)))) ≤ π / 4 :=
      max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    linarith
  · linarith [le_max_left 0 (min (π / 4 - arccos (vv t)) (arccos ((√3 * √(1 - ρ ^ 2) - t) / (√(1 - t ^ 2) * √2))))]

lemma measurable_exact (ρ : ℝ) : Measurable (H0 ρ) ∧ Measurable r0 ∧ Measurable s0 := by
  have mv : Measurable vv := by unfold vv; fun_prop
  refine ⟨?_, ?_, ?_⟩
  · unfold H0
    exact measurable_const.sub (measurable_const.max ((measurable_const.sub (measurable_arccos.comp mv)).min (measurable_arccos.comp (by fun_prop))))
  · exact measurable_arccos.comp (by fun_prop)
  · exact measurable_const.max ((measurable_arccos.comp mv).min ((measurable_arccos.comp (mv.div_const _)).sub_const _))

lemma measurable_free {lo hi d : ℝ → ℝ} (h1 : Measurable lo) (h2 : Measurable hi) (h3 : Measurable d) : ∀ (xs : List ℝ) {l : ℝ → ℝ}, Measurable l →
    Measurable fun t => free (lo t) (hi t) (fun _ => d t) (fun _ => d t) (l t) xs
  | [], l, hl => by simp only [free]; exact measurable_const.max (h2.sub hl)
  | x :: xs, l, hl => by
      simp only [free]
      exact (measurable_const.max ((h2.min (measurable_const.sub h3)).sub hl)).add
        (measurable_free h1 h2 h3 xs (h1.max (measurable_const.add h3)))

lemma free_le {lo hi C : ℝ} (h : hi - lo ≤ C) (C0 : 0 ≤ C) (d e : ℝ → ℝ) : ∀ (xs : List ℝ) (l : ℝ), lo ≤ l → free lo hi d e l xs ≤ (xs.length + 1) * C
  | [], l, hl => by simp only [free, List.length_nil]; push_cast; rw [zero_add, one_mul]; exact max_le C0 (by linarith)
  | x :: xs, l, hl => by
      have ih := free_le h C0 d e xs (max lo (x + e x)) (le_max_left _ _)
      have : max 0 (min hi (x - d x) - l) ≤ C := max_le C0 (by linarith [min_le_left hi (x - d x)])
      simp only [free, List.length_cons]; push_cast; linarith

lemma six_bounds (ρ : ℝ) (xs : List ℝ) (t : ℝ) : 0 ≤ six (H0 ρ) r0 s0 xs t ∧ six (H0 ρ) r0 s0 xs t ≤ 2 * ((xs.length + 1) * (π / 2)) := by
  have h := H0_bounds ρ t
  have hπ := pi_pos
  have a : ∀ d, free (H0 ρ t) (π / 2 - H0 ρ t) d d (H0 ρ t) xs ≤ (xs.length + 1) * (π / 2) := fun d =>
    free_le (by linarith) (by linarith) _ _ xs _ le_rfl
  unfold six
  exact ⟨add_nonneg (free_nonneg _ _ _ _) (free_nonneg _ _ _ _), by linarith [a fun _ => r0 t, a fun _ => s0 t]⟩

lemma six_integrable (ρ : ℝ) (xs : List ℝ) : IntegrableOn (six (H0 ρ) r0 s0 xs) (Ioo 0 1) := by
  obtain ⟨m1, m2, m3⟩ := measurable_exact ρ
  have m : Measurable (six (H0 ρ) r0 s0 xs) :=
    (measurable_free m1 (measurable_const.sub m1) m2 xs m1).add (measurable_free m1 (measurable_const.sub m1) m3 xs m1)
  refine Measure.integrableOn_of_bounded (M := 2 * ((xs.length + 1) * (π / 2))) (by simp) m.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (six_bounds ρ xs t).1]; exact (six_bounds ρ xs t).2

/-- **The bound (6)**, integrated over the height: `(1/π) ∫ (∑ G(r, r) + ∑ G(s, s))/2 dt`. -/
noncomputable def missQ (ρ : ℝ) (xs : List ℝ) : ℝ := 1 / (2 * π) * ∫ t in Ioo (0:ℝ) 1, six (H0 ρ) r0 s0 xs t

lemma missQ_nonneg (ρ : ℝ) (xs : List ℝ) : 0 ≤ missQ ρ xs :=
  mul_nonneg (by have := pi_pos; positivity) (integral_nonneg fun t => (six_bounds ρ xs t).1)

end LensEstimate
