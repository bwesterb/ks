import CapThrough.Mass
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# A random cap through a prescribed direction, and thirteen required bases (math-model 107zzh)
-/

open Real MeasureTheory Set
open scoped InnerProductSpace

namespace CapThrough

/-- Three-dimensional real space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The mass of the density in the height. -/
theorem mass_f : (∫⁻ h in Ioo c 1, ENNReal.ofReal (f h)) = ENNReal.ofReal J := by
  have cp := c_pos
  have cl := c_lt
  have cont : ContinuousOn f (Icc c 1) := by unfold f; fun_prop
  have pos : ∀ h, 0 ≤ f h := fun h => Real.sqrt_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal ((cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self) (Filter.Eventually.of_forall pos), ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le cl.le]
  congr 1
  have der : ∀ h ∈ Ioo c 1, HasDerivAt (fun h => 2 * c / 3 * ((h / c - 1) * √(h / c - 1))) (f h) h := fun h hh => by
    have y : 0 < h / c - 1 := by have := (one_lt_div cp).2 hh.1; linarith
    have d1 : HasDerivAt (fun h => h / c - 1) (1 / c) h := ((hasDerivAt_id h).div_const c).sub_const 1
    have d := (d1.mul (d1.sqrt y.ne')).const_mul (2 * c / 3)
    refine d.congr_deriv ?_
    have s : √(h / c - 1) ^ 2 = h / c - 1 := Real.sq_sqrt y.le
    have sp : 0 < √(h / c - 1) := Real.sqrt_pos.2 y
    unfold f
    generalize √(h / c - 1) = r at *
    rw [← s]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le cl.le (by fun_prop) der (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le cl.le]; exact cont.integrableOn_Icc)]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e1 : 1 / c = √2 := by unfold c; field_simp; linarith
  have e2 : c / c = 1 := div_self cp.ne'
  rw [e1, e2]; unfold J c; simp; ring

/-- The pole at height `h` and azimuth `p` in the coordinates of an orthonormal basis. -/
noncomputable def pole (b : OrthonormalBasis (Fin 3) ℝ E) (ω : ℝ × ℝ) : E := ω.1 • b 0 + (√(1 - ω.1 ^ 2) * cos ω.2) • b 1 + (√(1 - ω.1 ^ 2) * sin ω.2) • b 2

/-- The measure: density `f` in the height, uniform in the azimuth. -/
noncomputable def ν : Measure (ℝ × ℝ) := ((volume.restrict (Ioo c 1)).withDensity fun h => ENNReal.ofReal (f h)).prod (volume.restrict (Ioc (-π) π))

theorem meas_f : Measurable fun h => ENNReal.ofReal (f h) := by unfold f; fun_prop

instance : SFinite ν := by unfold ν; infer_instance

theorem ν_apply {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) : ν A = ∫⁻ h in Ioo c 1, ENNReal.ofReal (f h) * volume ({p | (h, p) ∈ A} ∩ Ioc (-π) π) := by
  rw [ν, Measure.prod_apply hA, lintegral_withDensity_eq_lintegral_mul _ meas_f (measurable_measure_prodMk_left hA)]
  refine lintegral_congr fun h => ?_
  rw [Pi.mul_apply, Measure.restrict_apply (measurable_prodMk_left hA)]; rfl

theorem ν_univ : ν univ = ENNReal.ofReal (2 * π * J) := by
  have pp := Real.pi_pos
  rw [ν_apply MeasurableSet.univ]
  have : ∀ h : ℝ, volume ({p : ℝ | (h, p) ∈ (univ : Set (ℝ × ℝ))} ∩ Ioc (-π) π) = ENNReal.ofReal (2 * π) := fun h => by
    simp only [mem_univ, setOf_true, univ_inter, Real.volume_Ioc]; congr 1; ring
  simp_rw [this]
  rw [lintegral_mul_const _ meas_f, mass_f, ← ENNReal.ofReal_mul J_pos.le]; congr 1; ring

theorem ν_good : ∀ᵐ ω ∂ν, ω.1 ∈ Ioo c 1 := by
  have ms : MeasurableSet {ω : ℝ × ℝ | ω.1 ∈ Ioo c 1} := measurable_fst measurableSet_Ioo
  rw [ae_iff, show {ω : ℝ × ℝ | ¬ω.1 ∈ Ioo c 1} = {ω : ℝ × ℝ | ω.1 ∈ Ioo c 1}ᶜ from rfl, ν_apply ms.compl, setLIntegral_eq_zero_iff' measurableSet_Ioo]
  · refine Filter.Eventually.of_forall fun h hh => ?_
    have : {p : ℝ | (h, p) ∈ {ω : ℝ × ℝ | ω.1 ∈ Ioo c 1}ᶜ} = ∅ := by ext p; simp [hh.1, hh.2]
    rw [this]; simp
  · refine (meas_f.mul ?_).aemeasurable
    have := measurable_measure_prodMk_left (ν := volume.restrict (Ioc (-π) π)) ms.compl
    have e : (fun h => volume ({p | (h, p) ∈ {ω : ℝ × ℝ | ω.1 ∈ Ioo c 1}ᶜ} ∩ Ioc (-π) π)) = fun h => (volume.restrict (Ioc (-π) π)) (Prod.mk h ⁻¹' {ω : ℝ × ℝ | ω.1 ∈ Ioo c 1}ᶜ) :=
      funext fun h => by rw [Measure.restrict_apply (measurable_prodMk_left ms.compl)]; rfl
    rw [e]; exact this

section basis
variable (b : OrthonormalBasis (Fin 3) ℝ E)

theorem inner_pole (ω : ℝ × ℝ) (x : E) : ⟪pole b ω, x⟫_ℝ = ω.1 * ⟪b 0, x⟫_ℝ + √(1 - ω.1 ^ 2) * (cos ω.2 * ⟪b 1, x⟫_ℝ + sin ω.2 * ⟪b 2, x⟫_ℝ) := by
  unfold pole; rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]; ring

theorem ii (i : Fin 3) : ⟪b i, b i⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, b.norm_eq_one]; norm_num

theorem pole_zero (ω : ℝ × ℝ) : ⟪b 0, pole b ω⟫_ℝ = ω.1 := by
  have o := b.orthonormal
  rw [real_inner_comm, inner_pole, ii b, o.2 (by decide : (1 : Fin 3) ≠ 0), o.2 (by decide : (2 : Fin 3) ≠ 0)]; ring

theorem norm_eq (x : E) : ‖x‖ ^ 2 = ⟪b 0, x⟫_ℝ ^ 2 + ⟪b 1, x⟫_ℝ ^ 2 + ⟪b 2, x⟫_ℝ ^ 2 := by
  have := b.sum_sq_norm_inner_right x
  rw [Fin.sum_univ_three] at this; simp only [Real.norm_eq_abs, sq_abs] at this; exact this.symm

theorem pole_norm {ω : ℝ × ℝ} (h : ω.1 ∈ Ioo c 1) : ‖pole b ω‖ = 1 := by
  have o := b.orthonormal
  have c0 := c_pos
  have r : 0 ≤ 1 - ω.1 ^ 2 := by nlinarith [h.1, h.2]
  have n := norm_eq b (pole b ω)
  rw [pole_zero, real_inner_comm, inner_pole, real_inner_comm (pole b ω) (b 2), inner_pole, ii b, ii b, o.2 (by decide : (0 : Fin 3) ≠ 1), o.2 (by decide : (2 : Fin 3) ≠ 1),
    o.2 (by decide : (0 : Fin 3) ≠ 2), o.2 (by decide : (1 : Fin 3) ≠ 2)] at n
  have s : √(1 - ω.1 ^ 2) ^ 2 = 1 - ω.1 ^ 2 := Real.sq_sqrt r
  have t := Real.sin_sq_add_cos_sq ω.2
  have : ‖pole b ω‖ ^ 2 = 1 := by rw [n]; linear_combination (sin ω.2 ^ 2 + cos ω.2 ^ 2) * s + (1 - ω.1 ^ 2) * t
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

theorem pole_meas : Measurable (pole b) := by unfold pole; fun_prop

theorem cap_meas (x : E) : MeasurableSet {ω | c < |⟪pole b ω, x⟫_ℝ|} := by
  refine measurableSet_lt measurable_const ?_
  simp_rw [inner_pole]; fun_prop

/-- **Azimuths**: at a fixed height the cap about `x` contains an arc of length `2 arccos m`. -/
theorem arc {x : E} (hx : ‖x‖ = 1) {a : ℝ} (a0 : 0 < a) (a1 : a < π / 2) (xa : ⟪b 0, x⟫_ℝ = cos a) {h : ℝ} (hh : h ∈ Ioo c 1) :
    ENNReal.ofReal (2 * arccos (m h a)) ≤ volume ({p | (h, p) ∈ {ω | c < |⟪pole b ω, x⟫_ℝ|}} ∩ Ioc (-π) π) := by
  have pp := Real.pi_pos
  have sa := sin_pos' a0 a1.le
  have rr : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2, c_pos]
  have rs : 0 < √(1 - h ^ 2) := Real.sqrt_pos.2 rr
  -- the azimuth of `x`
  obtain ⟨q, q1, q2⟩ : ∃ q, ⟪b 1, x⟫_ℝ = sin a * cos q ∧ ⟪b 2, x⟫_ℝ = sin a * sin q := by
    have n := norm_eq b x
    rw [hx, xa] at n
    let z : ℂ := ⟨⟪b 1, x⟫_ℝ, ⟪b 2, x⟫_ℝ⟩
    have nz : ‖z‖ = sin a := by
      have : ‖z‖ ^ 2 = sin a ^ 2 := by rw [Complex.sq_norm, Complex.normSq_mk, Real.sin_sq]; linarith
      exact (pow_left_inj₀ (norm_nonneg _) sa.le two_ne_zero).1 this
    refine ⟨z.arg, ?_, ?_⟩
    · rw [← nz]; exact (Complex.norm_mul_cos_arg z).symm
    · rw [← nz]; exact (Complex.norm_mul_sin_arg z).symm
  let A : Set ℝ := {p | c < h * cos a + √(1 - h ^ 2) * (sin a * cos (p - q))}
  have mA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have sub : A ∩ Ioc (-π) π ⊆ {p | (h, p) ∈ {ω | c < |⟪pole b ω, x⟫_ℝ|}} ∩ Ioc (-π) π := by
    refine inter_subset_inter_left _ fun p hp => ?_
    change c < |⟪pole b (h, p), x⟫_ℝ|
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    rw [inner_pole, xa, q1, q2]
    have hp : c < h * cos a + √(1 - h ^ 2) * (sin a * cos (p - q)) := hp
    rw [Real.cos_sub] at hp
    refine hp.trans_le (le_of_eq ?_); ring
  refine le_trans ?_ (measure_mono sub)
  -- rotate the circle
  have T : 0 < 2 * π := by linarith
  have inv : volume (A ∩ Ioc (-π) π) = volume (A ∩ Ioc (q - π) (q + π)) := by
    have f1 := isAddFundamentalDomain_Ioc T (-π)
    have f2 := isAddFundamentalDomain_Ioc T (q - π)
    rw [show -π + 2 * π = π by ring] at f1; rw [show q - π + 2 * π = q + π by ring] at f2
    refine f1.measure_set_eq f2 mA fun g => ?_
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 g.2
    ext p
    have e : (g +ᵥ p : ℝ) = p + n * (2 * π) := by
      change (g : AddSubgroup.zmultiples (2 * π)).1 + p = _
      rw [← hn, zsmul_eq_mul]; ring
    change (g +ᵥ p : ℝ) ∈ A ↔ _
    rw [e]
    simp only [A, mem_ofPred_eq]
    rw [show p + n * (2 * π) - q = p - q + n * (2 * π) by ring, Real.cos_add_int_mul_two_pi]
  rw [inv]
  have int : Ioo (q - arccos (m h a)) (q + arccos (m h a)) ⊆ A ∩ Ioc (q - π) (q + π) := fun p hp => by
    have ab : |p - q| < arccos (m h a) := by rw [abs_lt]; constructor <;> linarith [hp.1, hp.2]
    have ap := Real.arccos_le_pi (m h a)
    have mm : m h a < cos (p - q) := by
      have lt := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) ap ab
      rw [Real.cos_abs] at lt
      have m1 : m h a < 1 := by
        by_contra k; rw [Real.arccos_of_one_le (not_lt.1 k)] at ab; exact absurd ab (not_lt.2 (abs_nonneg _))
      rcases le_total (-1) (m h a) with k | k
      · rwa [Real.cos_arccos k m1.le] at lt
      · rw [Real.arccos_of_le_neg_one k, Real.cos_pi] at lt; linarith
    refine ⟨?_, by linarith [hp.1], by linarith [hp.2]⟩
    change c < _
    unfold m at mm; rw [div_lt_iff₀ (mul_pos rs sa)] at mm; linarith
  refine le_trans (le_of_eq ?_) (measure_mono int)
  rw [Real.volume_Ioo]; congr 1; ring

/-- **(1)** before normalisation. -/
theorem cap_mass {x : E} (hx : ‖x‖ = 1) (h0 : ⟪b 0, x⟫_ℝ ≠ 0) : ENNReal.ofReal (2 * π * J * (11 / 13 * ⟪b 0, x⟫_ℝ ^ 2)) < ν {ω | c < |⟪pole b ω, x⟫_ℝ|} := by
  have pp := Real.pi_pos
  have j := J_pos
  -- orient `x`
  wlog pos : 0 < ⟪b 0, x⟫_ℝ generalizing x
  · have := this (x := -x) (by rwa [norm_neg]) (by rwa [inner_neg_right, neg_ne_zero]) (by rw [inner_neg_right]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 pos) h0))
    simpa only [inner_neg_right, neg_sq, abs_neg] using this
  have n := norm_eq b x
  rw [hx] at n
  have le1 : ⟪b 0, x⟫_ℝ ≤ 1 := by nlinarith [sq_nonneg ⟪b 1, x⟫_ℝ, sq_nonneg ⟪b 2, x⟫_ℝ]
  rcases le1.eq_or_lt with e | lt
  · -- `x` is the prescribed direction
    have full : ν {ω | c < |⟪pole b ω, x⟫_ℝ|} = ν univ := by
      refine measure_congr ?_
      filter_upwards [ν_good] with ω hω
      have x1 : ⟪b 1, x⟫_ℝ = 0 := by nlinarith [sq_nonneg ⟪b 1, x⟫_ℝ, sq_nonneg ⟪b 2, x⟫_ℝ]
      have x2 : ⟪b 2, x⟫_ℝ = 0 := by nlinarith [sq_nonneg ⟪b 1, x⟫_ℝ, sq_nonneg ⟪b 2, x⟫_ℝ]
      refine propext ⟨fun _ => trivial, fun _ => ?_⟩
      change c < |⟪pole b ω, x⟫_ℝ|
      rw [inner_pole, e, x1, x2, mul_one, mul_zero, mul_zero, add_zero, mul_zero, add_zero, abs_of_pos (c_pos.trans hω.1)]; exact hω.1
    rw [full, ν_univ, e]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith [mul_pos pp j])
  · set a := arccos ⟪b 0, x⟫_ℝ with ha
    have xa : ⟪b 0, x⟫_ℝ = cos a := (Real.cos_arccos (by linarith) le1).symm
    have a0 : 0 < a := Real.arccos_pos.2 lt
    have a1 : a < π / 2 := Real.arccos_lt_pi_div_two.2 pos
    rw [ν_apply (cap_meas b x)]
    calc ENNReal.ofReal (2 * π * J * (11 / 13 * ⟪b 0, x⟫_ℝ ^ 2)) ≤ ENNReal.ofReal 2 * ENNReal.ofReal (π * J * B a) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (B_ge a0 a1.le) (mul_pos pp j).le
          rw [xa]; linarith
      _ < ENNReal.ofReal 2 * ∫⁻ h in Ioo c 1, ENNReal.ofReal (f h) * ENNReal.ofReal (arccos (m h a)) := ENNReal.mul_lt_mul_right (by simp) (by simp) (mass a0 a1)
      _ ≤ _ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono' measurableSet_Ioo fun h hh => ?_
          have := arc b hx a0 a1 xa hh
          rw [ENNReal.ofReal_mul (by norm_num)] at this
          calc _ = ENNReal.ofReal (f h) * (ENNReal.ofReal 2 * ENNReal.ofReal (arccos (m h a))) := by ring
            _ ≤ _ := by gcongr
end basis

theorem exists_basis {u : E} (hu : ‖u‖ = 1) : ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 0 = u := by
  have o : Orthonormal ℝ (({0} : Set (Fin 3)).restrict fun _ => u) := by
    refine ⟨fun _ => hu, fun i j ij => absurd (Subtype.ext (i.2.trans j.2.symm)) ij⟩
  obtain ⟨b, hb⟩ := o.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 rfl⟩

/-- **The theorem of 107zzh**: for every direction `u` there is a random unit pole whose open cap contains `u` almost surely and contains every `x` not perpendicular to `u` with probability more than `11/13 (u · x) ^ 2`. -/
theorem random_cap {u : E} (hu : ‖u‖ = 1) : ∃ (P : Measure (ℝ × ℝ)) (q : ℝ × ℝ → E), IsProbabilityMeasure P ∧ Measurable q ∧ (∀ᵐ ω ∂P, ‖q ω‖ = 1 ∧ 1 / √2 < |⟪q ω, u⟫_ℝ|) ∧
    ∀ x : E, ‖x‖ = 1 → ⟪u, x⟫_ℝ ≠ 0 → ENNReal.ofReal (11 / 13 * ⟪u, x⟫_ℝ ^ 2) < P {ω | 1 / √2 < |⟪q ω, x⟫_ℝ|} := by
  have pp := Real.pi_pos
  have j := J_pos
  obtain ⟨b, hb⟩ := exists_basis hu
  have ce : 1 / √2 = c := by have : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); unfold c; field_simp; linarith
  have tot : 0 < 2 * π * J := by positivity
  have n0 : ν univ ≠ 0 := by rw [ν_univ]; exact (ENNReal.ofReal_pos.2 tot).ne'
  have nt : ν univ ≠ ⊤ := by rw [ν_univ]; exact ENNReal.ofReal_ne_top
  rw [ce]
  refine ⟨(ν univ)⁻¹ • ν, pole b, ⟨by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel n0 nt]⟩, pole_meas b, ?_, fun x hx ux => ?_⟩
  · refine Measure.ae_smul_measure ?_ _
    filter_upwards [ν_good] with ω hω
    exact ⟨pole_norm b hω, by rw [← hb, real_inner_comm, pole_zero, abs_of_pos (c_pos.trans hω.1)]; exact hω.1⟩
  · subst hb
    have k := cap_mass b hx ux
    rw [Measure.smul_apply, smul_eq_mul, mul_comm (ν univ)⁻¹, ← div_eq_mul_inv, ENNReal.lt_div_iff_mul_lt (Or.inl n0) (Or.inl nt), ν_univ, ← ENNReal.ofReal_mul (by positivity)]
    convert k using 2; ring

/-- The base `b` has a ray in the open cap about `q`. -/
def Hit (q : E) (b : Fin 3 → E) : Prop := ∃ j, 1 / √2 < |⟪q, b j⟫_ℝ|

/-- At most one ray of a base lies in an open cap. -/
theorem one_hit {q : E} (hq : ‖q‖ = 1) {b : Fin 3 → E} (o : Orthonormal ℝ b) {i j : Fin 3} (hi : 1 / √2 < |⟪q, b i⟫_ℝ|) (hj : 1 / √2 < |⟪q, b j⟫_ℝ|) : i = j := by
  by_contra ij
  have bes := o.sum_inner_products_le (x := q) (s := {i, j})
  rw [Finset.sum_pair ij, hq] at bes
  simp only [Real.norm_eq_abs, sq_abs] at bes
  have sq : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have p : 0 ≤ 1 / √2 := by positivity
  have a := pow_lt_pow_left₀ hi p two_ne_zero; have b' := pow_lt_pow_left₀ hj p two_ne_zero
  rw [sq, sq_abs, real_inner_comm] at a b'
  linarith

open Classical in
/-- **Thirteen required bases off a prescribed ray**: with natural multiplicities of total at most 13 on the bases that omit `u`, one open cap contains `u` and misses a total of at most one; every base through `u` is hit. -/
theorem thirteen {u : E} (hu : ‖u‖ = 1) {ι : Type} [Fintype ι] (b : ι → Fin 3 → E) (o : ∀ i, Orthonormal ℝ (b i)) (wt : ι → ℕ)
    (T : ∑ i with ∀ j, b i j ≠ u ∧ b i j ≠ -u, wt i ≤ 13) : ∃ q : E, ‖q‖ = 1 ∧ 1 / √2 < |⟪q, u⟫_ℝ| ∧ (∑ i with ¬Hit q (b i), wt i ≤ 1) ∧ ∀ i, (∃ j, b i j = u ∨ b i j = -u) → Hit q (b i) := by
  obtain ⟨P, q, hP, mq, good, prob⟩ := random_cap hu
  have through : ∀ ω, 1 / √2 < |⟪q ω, u⟫_ℝ| → ∀ i, (∃ j, b i j = u ∨ b i j = -u) → Hit (q ω) (b i) := by
    rintro ω h i ⟨j, e | e⟩
    exacts [⟨j, by rw [e]; exact h⟩, ⟨j, by rw [e, inner_neg_right, abs_neg]; exact h⟩]
  set I := Finset.univ.filter fun i => ∀ j, b i j ≠ u ∧ b i j ≠ -u with hI
  set W := ∑ i ∈ I, wt i with hW
  by_contra no
  -- every good pole misses at least two
  have miss : ∀ ω, ‖q ω‖ = 1 ∧ 1 / √2 < |⟪q ω, u⟫_ℝ| → 2 ≤ ∑ i ∈ I with ¬Hit (q ω) (b i), wt i := fun ω h => by
    by_contra k
    refine no ⟨q ω, h.1, h.2, ?_, through ω h.2⟩
    have : (Finset.univ.filter fun i => ¬Hit (q ω) (b i)) = I.filter fun i => ¬Hit (q ω) (b i) := by
      ext i
      simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h' => ⟨fun j => ⟨fun e => h' (through ω h.2 i ⟨j, Or.inl e⟩), fun e => h' (through ω h.2 i ⟨j, Or.inr e⟩)⟩, h'⟩, fun h' => h'.2⟩
    rw [this]; omega
  let ev : ι → Fin 3 → Set (ℝ × ℝ) := fun i j => {ω | 1 / √2 < |⟪q ω, b i j⟫_ℝ|}
  have mev : ∀ i j, MeasurableSet (ev i j) := fun i j => measurableSet_lt measurable_const (by fun_prop)
  let X : ℝ × ℝ → ℝ := fun ω => ∑ i ∈ I, (wt i : ℝ) * ∑ j, (ev i j).indicator (fun _ => (1 : ℝ)) ω
  have int1 : ∀ i j, Integrable ((ev i j).indicator fun _ => (1 : ℝ)) P := fun i j => (integrable_const 1).indicator (mev i j)
  have up : (∫ ω, X ω ∂P) ≤ W - 2 := by
    have : (∫ ω, X ω ∂P) ≤ ∫ _, ((W : ℝ) - 2) ∂P := by
      refine integral_mono_ae (integrable_finset_sum _ fun i _ => (integrable_finset_sum _ fun j _ => int1 i j).const_mul _) (integrable_const _) ?_
      filter_upwards [good] with ω hω
      have s : ∀ i, (∑ j, (ev i j).indicator (fun _ => (1 : ℝ)) ω) ≤ if Hit (q ω) (b i) then 1 else 0 := fun i => by
        split_ifs with hh
        · obtain ⟨j, hj⟩ := hh
          rw [Finset.sum_eq_single j (fun k _ kj => indicator_of_notMem (s := ev i k) (fun hk => kj (one_hit hω.1 (o i) hk hj)) _) (by simp)]
          exact indicator_le_self' (fun _ _ => zero_le_one) _
        · exact (Finset.sum_eq_zero fun j _ => indicator_of_notMem (s := ev i j) (fun hj => hh ⟨j, hj⟩) _).le
      have a : X ω ≤ ∑ i ∈ I, (wt i : ℝ) * if Hit (q ω) (b i) then 1 else 0 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (s i) (Nat.cast_nonneg _)
      have split : (∑ i ∈ I, (wt i : ℝ) * if Hit (q ω) (b i) then 1 else 0) + ((∑ i ∈ I with ¬Hit (q ω) (b i), wt i : ℕ) : ℝ) = W := by
        rw [Finset.sum_filter (s := I) (fun i => ¬Hit (q ω) (b i)), hW]; push_cast; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hh : Hit (q ω) (b i) <;> simp [hh]
      have two : (2 : ℝ) ≤ ((∑ i ∈ I with ¬Hit (q ω) (b i), wt i : ℕ) : ℝ) := by exact_mod_cast miss ω hω
      linarith
    simpa using this
  have val : (∫ ω, X ω ∂P) = ∑ i ∈ I, (wt i : ℝ) * ∑ j, P.real (ev i j) := by
    simp only [X]
    rw [integral_finset_sum _ fun i _ => (integrable_finset_sum _ fun j _ => int1 i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_finset_sum _ fun j _ => int1 i j]
    congr 1; exact Finset.sum_congr rfl fun j _ => integral_indicator_one (mev i j)
  have each : ∀ i, 11 / 13 < ∑ j, P.real (ev i j) := fun i => by
    have n : ∑ j, ⟪u, b i j⟫_ℝ ^ 2 = 1 := by
      have sp : ⊤ ≤ Submodule.span ℝ (range (b i)) := by
        rw [(o i).linearIndependent.span_eq_top_of_card_eq_finrank (by simp)]
      have := (OrthonormalBasis.mk (o i) sp).sum_sq_norm_inner_left u
      simpa [hu] using this
    have t : ∀ j, ⟪u, b i j⟫_ℝ ≠ 0 → 11 / 13 * ⟪u, b i j⟫_ℝ ^ 2 < P.real (ev i j) := fun j z =>
      (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)).1 (prob (b i j) ((o i).1 j) z)
    have t' : ∀ j, 11 / 13 * ⟪u, b i j⟫_ℝ ^ 2 ≤ P.real (ev i j) := fun j => by
      by_cases z : ⟪u, b i j⟫_ℝ = 0
      · rw [z]; simp
      · exact (t j z).le
    obtain ⟨j, hj⟩ : ∃ j, ⟪u, b i j⟫_ℝ ≠ 0 := by
      by_contra k; push Not at k; simp [k] at n
    calc (11 / 13 : ℝ) = ∑ j, 11 / 13 * ⟪u, b i j⟫_ℝ ^ 2 := by rw [← Finset.mul_sum, n, mul_one]
      _ < _ := Finset.sum_lt_sum (fun j _ => t' j) ⟨j, Finset.mem_univ j, t j hj⟩
  have W2 : (2 : ℝ) ≤ W := by
    have : 0 ≤ ∫ ω, X ω ∂P := integral_nonneg fun ω => Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    linarith
  obtain ⟨i, iI, hi⟩ : ∃ i ∈ I, 0 < wt i := by
    by_contra k; push Not at k
    have : W = 0 := Finset.sum_eq_zero fun i hi => Nat.le_zero.1 (k i hi)
    rw [this] at W2; norm_num at W2
  have low2 : 11 / 13 * (W : ℝ) < ∫ ω, X ω ∂P := by
    rw [val, hW]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (each i).le (Nat.cast_nonneg _)) ⟨i, iI, ?_⟩
    rw [mul_comm]; exact mul_lt_mul_of_pos_left (each i) (by exact_mod_cast hi)
  have T' : (W : ℝ) ≤ 13 := by exact_mod_cast T
  linarith
end CapThrough
