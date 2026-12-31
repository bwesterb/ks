import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

/-!
# The functions of one angle

`half a = acos ((1 + cos a)/2)`: the step of the path of differences for a turn `a`; `best m = acos (2 cos(π/m) - 1)`: the turn of the regular ring.
-/

open Real Set Finset

namespace OddRings

/-- The step of the path of differences for a turn `a`. -/
noncomputable def half (a : ℝ) : ℝ := arccos ((1 + cos a) / 2)

/-- The turn at each ray of the regular ring of length `m`. -/
noncomputable def best (m : ℕ) : ℝ := arccos (2 * cos (π / m) - 1)

lemma s2pos : 0 < √2 := by positivity
lemma s2sq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)

lemma half_eq {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ π) : half a = 2 * arcsin (sin (a / 2) / √2) := by
  have s0 : 0 ≤ sin (a / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have y0 : 0 ≤ sin (a / 2) / √2 := by positivity
  have y2 : (sin (a / 2) / √2) ^ 2 = sin (a / 2) ^ 2 / 2 := by rw [div_pow, s2sq]
  have y1 : sin (a / 2) / √2 ≤ 1 := by
    by_contra k; push Not at k
    have := sin_sq_le_one (a / 2)
    nlinarith
  have e : (1 + cos a) / 2 = cos (2 * arcsin (sin (a / 2) / √2)) := by
    rw [cos_two_mul', cos_sq', sin_arcsin (by linarith) y1, y2]
    have : cos a = 1 - 2 * sin (a / 2) ^ 2 := by
      have := cos_two_mul (a / 2); rw [show 2 * (a / 2) = a by ring] at this; rw [this, cos_sq']; ring
    rw [this]; ring
  rw [half, e, arccos_cos]
  · have := arcsin_nonneg.2 y0; linarith
  · have := arcsin_le_pi_div_two (sin (a / 2) / √2); linarith

lemma half_cont : Continuous half := by unfold half; fun_prop

lemma half_deriv {a : ℝ} (h0 : 0 < a) (h1 : a < π) : HasDerivAt half (cos (a / 2) / √(1 + cos (a / 2) ^ 2)) a := by
  have c0 : 0 < cos (a / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have s0 : 0 < sin (a / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have y2 : (sin (a / 2) / √2) ^ 2 = sin (a / 2) ^ 2 / 2 := by rw [div_pow, s2sq]
  have y0 : 0 < sin (a / 2) / √2 := by positivity
  have y1 : sin (a / 2) / √2 < 1 := by
    by_contra k; push Not at k
    have := sin_sq_le_one (a / 2)
    nlinarith
  have d1 : HasDerivAt (fun x => sin (x / 2) / √2) (cos (a / 2) * (1 / 2) / √2) a :=
    ((hasDerivAt_sin (a / 2)).comp a ((hasDerivAt_id a).div_const 2)).div_const _
  have d2 := ((hasDerivAt_arcsin (x := sin (a / 2) / √2) (by linarith) (by linarith)).comp a d1).const_mul 2
  have ev : half =ᶠ[nhds a] fun x => 2 * (arcsin ∘ fun x => sin (x / 2) / √2) x := by
    filter_upwards [Ioo_mem_nhds h0 h1] with x hx
    exact half_eq hx.1.le hx.2.le
  refine (d2.congr_of_eventuallyEq ev).congr_deriv ?_
  have e : √(1 + cos (a / 2) ^ 2) = √2 * √(1 - (sin (a / 2) / √2) ^ 2) := by
    rw [← sqrt_mul (by norm_num), y2, cos_sq']; congr 1; ring
  have p : 0 < √(1 - (sin (a / 2) / √2) ^ 2) := sqrt_pos.2 (by nlinarith)
  rw [e]; field_simp

lemma ratio_mono {x y : ℝ} (hx : 0 < x) (h : x < y) : x / √(1 + x ^ 2) < y / √(1 + y ^ 2) := by
  have hy := hx.trans h
  have px : 0 < √(1 + x ^ 2) := by positivity
  have py : 0 < √(1 + y ^ 2) := by positivity
  rw [div_lt_div_iff₀ px py]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  nlinarith

/-- `half` is strictly concave (on the whole of `[0, π]`). -/
theorem half_concave : StrictConcaveOn ℝ (Icc 0 π) half := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) half_cont.continuousOn ?_
  rw [interior_Icc]
  intro a ha b hb hab
  rw [(half_deriv ha.1 ha.2).deriv, (half_deriv hb.1 hb.2).deriv]
  refine ratio_mono (cos_pos_of_mem_Ioo ⟨by linarith [hb.1, pi_pos], by linarith [hb.2]⟩) ?_
  exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [hb.2, pi_pos]) (by linarith)

lemma half_zero : half 0 = 0 := by simp [half]
lemma half_right : half (π / 2) = π / 3 := by
  rw [half, cos_pi_div_two, show ((1:ℝ) + 0) / 2 = cos (π / 3) by rw [cos_pi_div_three]; norm_num, arccos_cos] <;> linarith [pi_pos]

lemma from_zero {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ (Icc 0 π) f) {y c : ℝ} (y0 : 0 < y) (y1 : y ≤ π) (c0 : 0 < c) (c1 : c < 1) :
    (1 - c) * f 0 + c * f y < f (c * y) := by
  have := hf.2 (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩) (show y ∈ Icc 0 π from ⟨y0.le, y1⟩) y0.ne (sub_pos.2 c1) c0 (by ring)
  simpa only [smul_eq_mul, mul_zero, zero_add] using this

/-- The chord. -/
lemma chord_lt {a : ℝ} (h0 : 0 < a) (h1 : a < π / 2) : 2 * a / 3 < half a := by
  have hp := pi_pos
  have h := from_zero half_concave (y := π / 2) (c := 2 * a / π) (by linarith) (by linarith) (by positivity) (by rw [div_lt_one hp]; linarith)
  rw [half_zero, half_right, show 2 * a / π * (π / 2) = a by field_simp, show (1 - 2 * a / π) * 0 + 2 * a / π * (π / 3) = 2 * a / 3 by field_simp; ring] at h
  exact h

lemma chord {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ π / 2) : 2 * a / 3 ≤ half a := by
  rcases h0.eq_or_lt with rfl | h0
  · simp [half_zero]
  rcases h1.eq_or_lt with rfl | h1
  · rw [half_right]; linarith
  · exact (chord_lt h0 h1).le

/-- `half a < a/√2`. -/
lemma half_lt {a : ℝ} (h0 : 0 < a) (h1 : a ≤ π) : half a < a / √2 := by
  have one : 1 < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have i1 : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ one
  have i0 : 0 < (√2)⁻¹ := by positivity
  have h := from_zero strictConcaveOn_sin_Icc (y := a / 2) (by linarith) (by linarith) i0 i1
  rw [sin_zero, mul_zero, zero_add] at h
  have b1 : (√2)⁻¹ * (a / 2) ≤ π / 2 := by nlinarith
  have b0 : 0 < (√2)⁻¹ * (a / 2) := by positivity
  have k : arcsin (sin (a / 2) / √2) < (√2)⁻¹ * (a / 2) := by
    rw [arcsin_lt_iff_lt_sin' ⟨by linarith, b1⟩, div_eq_inv_mul]; exact h
  rw [half_eq h0.le h1, show a / √2 = 2 * ((√2)⁻¹ * (a / 2)) by ring]; linarith

lemma half_strictMono : StrictMonoOn half (Icc 0 π) := by
  intro a ha b hb h
  have := cos_lt_cos_of_nonneg_of_le_pi ha.1 hb.2 h
  exact arccos_lt_arccos (by linarith [neg_one_le_cos b]) (by linarith) (by linarith [cos_le_one a])

/-! ### The regular turn -/

lemma pim {m : ℕ} (hm : 3 ≤ m) : 0 < π / m ∧ π / m ≤ π / 3 ∧ 1 / 2 ≤ cos (π / m) ∧ cos (π / m) < 1 := by
  have m0 : (3:ℝ) ≤ m := by exact_mod_cast hm
  have a : 0 < π / m := div_pos pi_pos (by linarith)
  have b : π / m ≤ π / 3 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) m0
  refine ⟨a, b, ?_, ?_⟩
  · rw [← cos_pi_div_three]; exact cos_le_cos_of_nonneg_of_le_pi a.le (by linarith [pi_pos]) b
  · rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) a

lemma cos_best {m : ℕ} (hm : 3 ≤ m) : cos (best m) = 2 * cos (π / m) - 1 := by
  obtain ⟨-, -, c, d⟩ := pim hm
  exact cos_arccos (by linarith) (by linarith)

lemma best_mem {m : ℕ} (hm : 3 ≤ m) : 0 < best m ∧ best m ≤ π / 2 := by
  obtain ⟨-, -, c, d⟩ := pim hm
  exact ⟨arccos_pos.2 (by linarith), arccos_le_pi_div_two.2 (by linarith)⟩

lemma half_best {m : ℕ} (hm : 3 ≤ m) : half (best m) = π / m := by
  obtain ⟨a, b, -, -⟩ := pim hm
  rw [half, cos_best hm, show (1 + (2 * cos (π / m) - 1)) / 2 = cos (π / m) by ring, arccos_cos a.le (by linarith [pi_pos])]

/-- The regular ring costs more than `π √2`. -/
theorem best_gt {m : ℕ} (hm : 3 ≤ m) : π * √2 < m * best m := by
  obtain ⟨a, b⟩ := best_mem hm
  have h := half_lt a (by linarith [pi_pos])
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [half_best hm, lt_div_iff₀ s2pos, div_mul_eq_mul_div, div_lt_iff₀ m0] at h
  linarith

lemma best_three : best 3 = π / 2 := by
  rw [best]; push_cast; rw [cos_pi_div_three]; norm_num

lemma best_lt_right {m : ℕ} (hm : 4 ≤ m) : best m < π / 2 := by
  have m0 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have : cos (π / 3) < cos (π / m) := cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    (div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith))
  rw [cos_pi_div_three] at this
  exact arccos_lt_pi_div_two.2 (by linarith)

/-- Less than 270 degrees from length 4 on. -/
theorem best_lt {m : ℕ} (hm : 4 ≤ m) : m * best m < 3 * π / 2 := by
  have h := chord_lt (best_mem (by omega : 3 ≤ m)).1 (best_lt_right hm)
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [half_best (by omega), lt_div_iff₀ m0] at h
  linarith

/-- The total turn of the regular ring decreases strictly with the length. -/
theorem best_anti {m n : ℕ} (hm : 3 ≤ m) (h : m < n) : n * best n < m * best m := by
  have hn : 3 ≤ n := by omega
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have mn : (m:ℝ) < n := by exact_mod_cast h
  obtain ⟨a, b⟩ := best_mem hm
  -- the point m/n * best m of the chord from 0
  have k := from_zero half_concave (y := best m) (c := m / n) a (by linarith [pi_pos]) (by positivity) ((div_lt_one n0).2 mn)
  rw [half_zero, half_best hm, mul_zero, zero_add] at k
  rw [show (m:ℝ) / n * (π / m) = half (best n) by rw [half_best hn]; field_simp] at k
  obtain ⟨a', b'⟩ := best_mem hn
  have r1 : (m:ℝ) / n < 1 := (div_lt_one n0).2 mn
  have r0 : 0 < (m:ℝ) / n := by positivity
  have := (half_strictMono.lt_iff_lt ⟨a'.le, by linarith [pi_pos]⟩ ⟨by positivity, by nlinarith [pi_pos]⟩).1 k
  rw [div_mul_eq_mul_div, lt_div_iff₀ n0] at this
  linarith

/-- **The limit** `180 √2` degrees. -/
theorem best_limit : Filter.Tendsto (fun m : ℕ => m * best m) Filter.atTop (nhds (π * √2)) := by
  have d1 : HasDerivAt (fun x => √2 * sin (x / 2)) (√2 * (cos (0 / 2) * (1 / 2))) 0 :=
    ((hasDerivAt_sin (0 / 2)).comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).div_const 2)).const_mul _
  have d2 : HasDerivAt (fun x => 2 * arcsin (√2 * sin (x / 2))) √2 0 := by
    have := ((hasDerivAt_arcsin (x := √2 * sin (0 / 2)) (by simp) (by simp)).comp (0:ℝ) d1).const_mul 2
    refine this.congr_deriv ?_
    simp; ring
  have t := hasDerivAt_iff_tendsto_slope.1 d2
  have u : Filter.Tendsto (fun m : ℕ => π / (m:ℝ)) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat π, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have : (0:ℝ) < m := by exact_mod_cast hm
    exact (div_pos pi_pos this).ne'
  have w := (t.comp u).const_mul π
  refine w.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with m hm
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have e : best m = 2 * arcsin (√2 * sin (π / m / 2)) := by
    obtain ⟨a, b⟩ := best_mem hm
    have h := half_best hm
    rw [half_eq a.le (by linarith [pi_pos])] at h
    have h2 : sin (best m / 2) / √2 = sin (π / m / 2) := by
      rw [← h, show 2 * arcsin (sin (best m / 2) / √2) / 2 = arcsin (sin (best m / 2) / √2) by ring, sin_arcsin]
      · have := sin_nonneg_of_nonneg_of_le_pi (x := best m / 2) (by linarith) (by linarith [pi_pos])
        have : 0 ≤ sin (best m / 2) / √2 := by positivity
        linarith
      · rw [div_le_one s2pos]; exact (sin_le_one _).trans (by rw [le_sqrt (by norm_num)] <;> norm_num)
    rw [← h2, mul_div_cancel₀ _ s2pos.ne', arcsin_sin] <;> linarith [pi_pos]
  simp only [Function.comp, slope_def_field]
  rw [e]; simp; field_simp

/-! ### Averages -/

/-- Jensen for `half`: angles `a i` in `[0, π]` with `∑ half (a i) ≥ π` have sum at least `m · best m`; equality only if all are equal. -/
theorem sum_ge {m : ℕ} (hm : 3 ≤ m) {a : ℕ → ℝ} (ha : ∀ i, a i ∈ Icc 0 (π / 2)) (h : π ≤ ∑ i ∈ range m, half (a i)) :
    m * best m ≤ ∑ i ∈ range m, a i ∧ (∑ i ∈ range m, a i = m * best m → ∀ i ∈ range m, a i = best m) := by
  have hp := pi_pos
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ha' : ∀ i ∈ range m, a i ∈ Icc 0 π := fun i _ => ⟨(ha i).1, by linarith [(ha i).2]⟩
  have w1 : ∑ _i ∈ range m, (1 / m : ℝ) = 1 := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  have J := half_concave.concaveOn.le_map_sum (t := range m) (w := fun _ => (1 / m : ℝ)) (p := a) (fun _ _ => by positivity) w1 ha'
  have Je := half_concave.eq_of_map_sum_eq (t := range m) (w := fun _ => (1 / m : ℝ)) (p := a) (fun _ _ => by positivity) w1 ha'
  have A := half_concave.1.sum_mem (t := range m) (w := fun _ => (1 / m : ℝ)) (z := a) (fun _ _ => by positivity) w1 ha'
  simp only [smul_eq_mul, ← mul_sum] at J Je A
  obtain ⟨b0, b1⟩ := best_mem hm
  have b : best m ∈ Icc 0 π := ⟨b0.le, by linarith⟩
  have h' : half (best m) ≤ 1 / m * ∑ i ∈ range m, half (a i) := by
    rw [half_best hm, div_mul_eq_mul_div, one_mul]; exact div_le_div_of_nonneg_right h m0.le
  have k := (half_strictMono.le_iff_le b A).1 (h'.trans J)
  refine ⟨by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ m0] at k; linarith, fun e i hi => ?_⟩
  have av : 1 / (m:ℝ) * ∑ i ∈ range m, a i = best m := by rw [e]; field_simp
  rw [av] at J Je
  have E := Je h'
  have c : ∀ j ∈ range m, a j = a i := fun j hj => E hj hi
  rw [sum_congr rfl c, sum_const, card_range, nsmul_eq_mul] at e
  exact mul_left_cancel₀ m0.ne' e

/-- `acos` is strictly concave on `[0, 1]`. -/
theorem arccos_concave : StrictConcaveOn ℝ (Icc 0 1) arccos := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _) continuous_arccos.continuousOn ?_
  rw [interior_Icc]
  intro a ha b hb hab
  rw [(hasDerivAt_arccos (by linarith [ha.1]) ha.2.ne).deriv, (hasDerivAt_arccos (by linarith [hb.1]) hb.2.ne).deriv, neg_lt_neg_iff]
  have : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
  exact one_div_lt_one_div_of_lt (sqrt_pos.2 this) (sqrt_lt_sqrt this.le (by nlinarith [ha.1]))

/-- Jensen for the cosines: bound (3), and equality only if all are equal. -/
theorem sum_le {m : ℕ} (hm : 3 ≤ m) {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Icc (0:ℝ) 1) (h : π ≤ ∑ i ∈ range m, arccos ((1 + t i) / 2)) :
    ∑ i ∈ range m, t i ≤ m * (2 * cos (π / m) - 1) ∧
      (∑ i ∈ range m, t i = m * (2 * cos (π / m) - 1) → ∀ i ∈ range m, t i = 2 * cos (π / m) - 1) := by
  have hp := pi_pos
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ha' : ∀ i ∈ range m, (1 + t i) / 2 ∈ Icc (0:ℝ) 1 := fun i _ => ⟨by linarith [(ht i).1], by linarith [(ht i).2]⟩
  have w1 : ∑ _i ∈ range m, (1 / m : ℝ) = 1 := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  have J := arccos_concave.concaveOn.le_map_sum (t := range m) (w := fun _ => (1 / m : ℝ)) (p := fun i => (1 + t i) / 2) (fun _ _ => by positivity) w1 ha'
  have Je := arccos_concave.eq_of_map_sum_eq (t := range m) (w := fun _ => (1 / m : ℝ)) (p := fun i => (1 + t i) / 2) (fun _ _ => by positivity) w1 ha'
  have A := arccos_concave.1.sum_mem (t := range m) (w := fun _ => (1 / m : ℝ)) (z := fun i => (1 + t i) / 2) (fun _ _ => by positivity) w1 ha'
  simp only [smul_eq_mul, ← mul_sum] at J Je A
  obtain ⟨b0, b1, b2, b3⟩ := pim hm
  have hc : arccos (cos (π / m)) = π / m := arccos_cos b0.le (by linarith)
  have h' : arccos (cos (π / m)) ≤ 1 / m * ∑ i ∈ range m, arccos ((1 + t i) / 2) := by
    rw [hc, div_mul_eq_mul_div, one_mul]; exact div_le_div_of_nonneg_right h m0.le
  have S : ∑ i ∈ range m, (1 + t i) / 2 = (m + ∑ i ∈ range m, t i) / 2 := by
    rw [← sum_div, sum_add_distrib]; simp
  have k : 1 / m * ∑ i ∈ range m, (1 + t i) / 2 ≤ cos (π / m) := by
    by_contra q; push Not at q
    have := arccos_lt_arccos (by linarith) q A.2
    linarith
  refine ⟨by rw [S, div_mul_eq_mul_div, one_mul, div_le_iff₀ m0] at k; linarith, fun e i hi => ?_⟩
  have av : 1 / (m:ℝ) * ∑ i ∈ range m, (1 + t i) / 2 = cos (π / m) := by rw [S, e]; field_simp; ring
  rw [av] at J Je
  have E := Je h'
  have c : ∀ j ∈ range m, t j = t i := fun j hj => by have := E hj hi; linarith
  rw [sum_congr rfl c, sum_const, card_range, nsmul_eq_mul] at e
  exact mul_left_cancel₀ m0.ne' e

end OddRings
