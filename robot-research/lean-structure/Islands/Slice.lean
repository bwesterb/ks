import Islands.Numbers

/-! # The part of a sector in which one coordinate is the largest: slices at constant height -/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Islands

open TriangleRules (E)
open StarBases Polygon CapRule Independent
open TenBases (ballMeasure)

/-- **Slices.**  Directions with `⟪p,a⟫ > 0` whose (height, azimuth) lies in `P`, heights in `[s, t]`,
the slice of `P` at height `y` of length at most `w y`: at most the share `(1/4π) ∫ w`. -/
lemma sh_slices {a b c : E} (h : Frame a b c) {A : Set E} {P : Set (ℝ × ℝ)} (mP : MeasurableSet P)
    {w : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (cw : ContinuousOn w (Icc s t)) (w0 : ∀ y ∈ Icc s t, 0 ≤ w y)
    (h1 : ∀ q ∈ P, q.1 ∈ Icc s t) (hw : ∀ y ∈ Icc s t, volume (Prod.mk y ⁻¹' P) ≤ ENNReal.ofReal (w y))
    (hA : ∀ p ∈ A, 0 < ⟪p, a⟫_ℝ ∧ (ht a p, an b c p) ∈ P) :
    sh A ≤ 1 / (4 * Real.pi) * ∫ y in s..t, w y := by
  have hπ := Real.pi_pos
  have i0 : 0 ≤ ∫ y in s..t, w y := intervalIntegral.integral_nonneg hst w0
  have v : volume P ≤ ENNReal.ofReal (∫ y in s..t, w y) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply mP, intervalIntegral.integral_of_le hst,
      ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal
        (cw.integrableOn_compact isCompact_Icc)
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall w0)),
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Icc s t
    · rw [indicator_of_mem hy]; exact hw y hy
    · rw [indicator_of_notMem hy]
      have : Prod.mk y ⁻¹' P = ∅ := by
        ext z; simp only [mem_empty_iff_false, iff_false]; exact fun hz => hy (h1 _ hz)
      rw [this, measure_empty]
  have m : ballMeasure A ≤ ENNReal.ofReal (1 / 3 * ∫ y in s..t, w y) := by
    refine (measure_mono (t := {p | 0 < ⟪p, a⟫_ℝ ∧ (ht a p, an b c p) ∈ P}) hA).trans ?_
    rw [ball_cyl h mP, ENNReal.ofReal_mul (by norm_num)]
    gcongr
    exact (measure_mono inter_subset_left).trans v
  have r : ballMeasure.real A ≤ 1 / 3 * ∫ y in s..t, w y :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) m
  unfold sh
  rw [div_le_iff₀ ball_pos]
  refine r.trans (le_of_eq ?_)
  field_simp

/-- The third of the positive octant in which the first coordinate is largest, inside the gap. -/
def Top (a b c : E) : Set E := {p | (0 < ⟪p, a⟫_ℝ ∧ 0 < ⟪p, b⟫_ℝ ∧ 0 < ⟪p, c⟫_ℝ) ∧
  ⟪p, b⟫_ℝ ≤ ⟪p, a⟫_ℝ ∧ ⟪p, c⟫_ℝ ≤ ⟪p, a⟫_ℝ ∧ 2 * ⟪p, a⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2}

/-- Heights and azimuths in `Top`. -/
lemma top_coord {a b c : E} (h : Frame a b c) {p : E} (hp : p ∈ Top a b c) :
    ht a p ∈ Icc (1 / √3) (1 / √2) ∧ lo (ht a p) ≤ an b c p ∧ an b c p ≤ Real.pi / 2 - lo (ht a p) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h4', h5⟩ := hp
  have hπ := Real.pi_pos
  have p0 : p ≠ 0 := by rintro rfl; simp at h1
  have np := norm_pos_iff.2 p0
  have n1 := h.norm_sq p
  obtain ⟨e1, e2⟩ := polar_an h p0
  have ea : ⟪p, a⟫_ℝ = ‖p‖ * ht a p := by unfold ht; field_simp
  have t0 : 0 < ht a p := div_pos h1 np
  have q1 : ht a p ∈ Icc (1 / √3) (1 / √2) := by
    have : 0 < ‖p‖ ^ 2 := by positivity
    rw [ea, mul_pow] at h5
    constructor
    · refine s0_le t0.le ?_
      have : ‖p‖ ^ 2 ≤ 3 * (‖p‖ ^ 2 * ht a p ^ 2) := by
        rw [← mul_pow, ← ea]; nlinarith
      nlinarith
    · rw [← sq_le_sq₀ t0.le (by positivity), inv_sqrt_two_sq]; nlinarith
  refine ⟨q1, ?_⟩
  set t := ht a p
  set η := an b c p with hη
  have t2 : 2 * t ^ 2 ≤ 1 := by
    have := (sq_le_sq₀ t0.le (by positivity)).2 q1.2
    rw [inv_sqrt_two_sq] at this; linarith
  set ρ := √(1 - t ^ 2)
  have ρ0 : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have cη : 0 < Real.cos η := by rw [e1] at h2; exact (mul_pos_iff_of_pos_left (by positivity)).1 h2
  have sη : 0 < Real.sin η := by rw [e2] at h3; exact (mul_pos_iff_of_pos_left (by positivity)).1 h3
  have η0 : 0 ≤ η := by
    by_contra hn
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_le.1 hn).le (Complex.neg_pi_lt_arg _).le
    linarith
  have η1 : η ≤ Real.pi / 2 := by
    by_contra hn
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_le.1 hn).le (by
      linarith [Complex.arg_le_pi (⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩ : ℂ),
        show η = Complex.arg (⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩ : ℂ) from rfl])
    linarith
  constructor
  · by_contra hn
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two η0 (lo_lt t).le (not_le.1 hn)
    rw [cos_lo t0 t2, div_lt_iff₀ ρ0] at this
    rw [e1, ea] at h4
    nlinarith
  · by_contra hn
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (x := Real.pi / 2 - η) (y := lo t) (by linarith)
      (lo_lt t).le (by linarith)
    rw [Real.cos_pi_div_two_sub, cos_lo t0 t2, div_lt_iff₀ ρ0] at this
    rw [e2, ea] at h4'
    nlinarith

/-- **One blocker**: its cap meets every slice of `Top` in an arc of half-length `al` around a fixed
azimuth. -/
lemma arc {a b c u : E} (h : Frame a b c) (nu : ‖u‖ = 1) (ua : ⟪u, a⟫_ℝ = 0) :
    ∃ φ : ℝ, ∀ p ∈ Top a b c, Near p u → |an b c p - φ| ≤ al (ht a p) := by
  have hπ := Real.pi_pos
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ac
  have far : ∀ p ∈ Top a b c, ¬Near p b ∧ ¬Near p c := by
    rintro p ⟨⟨h1, h2, h3⟩, h4, h4', h5⟩
    rw [near_unit h.nb, near_unit h.nc, not_lt, not_lt]
    constructor <;> nlinarith
  by_cases s : 0 < ⟪u, b⟫_ℝ * ⟪u, c⟫_ℝ
  swap
  · refine ⟨0, fun p hp hn => absurd ?_ s⟩
    have := sign_rule h.na h.nb h.nc nu h.ab h.ac h.bc ua (far p hp).1 (far p hp).2 hn
    exact (mul_pos_iff_of_pos_left (mul_pos hp.1.2.1 hp.1.2.2)).1 this
  obtain ⟨g, hg, g0⟩ := sign_split (⟪u, c⟫_ℝ) (right_ne_zero_of_mul s.ne')
  have g2 : g * g = 1 := by rcases hg with rfl | rfl <;> norm_num
  have a1 : ⟪u, b⟫_ℝ ^ 2 + ⟪u, c⟫_ℝ ^ 2 = 1 := by
    have := h.norm_sq u; rw [nu, ua] at this; linarith
  have pos : 0 < g * ⟪u, b⟫_ℝ := by
    have k : 0 < (g * ⟪u, c⟫_ℝ) * (g * ⟪u, b⟫_ℝ) := by
      rw [show (g * ⟪u, c⟫_ℝ) * (g * ⟪u, b⟫_ℝ) = g * g * (⟪u, b⟫_ℝ * ⟪u, c⟫_ℝ) by ring, g2, one_mul]; exact s
    exact (mul_pos_iff_of_pos_left g0).1 k
  have g1 : g * ⟪u, c⟫_ℝ ≤ 1 := by
    have : (g * ⟪u, c⟫_ℝ) ^ 2 ≤ 1 := by rw [mul_pow, sq g, g2]; nlinarith [sq_nonneg (⟪u, b⟫_ℝ)]
    nlinarith
  refine ⟨Real.arcsin (g * ⟪u, c⟫_ℝ), fun p hp hn => ?_⟩
  set φ := Real.arcsin (g * ⟪u, c⟫_ℝ) with hφ
  have φ0 : 0 ≤ φ := Real.arcsin_nonneg.2 g0.le
  have φ1 : φ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have c1 : Real.cos φ = g * ⟪u, b⟫_ℝ := by
    rw [Real.cos_arcsin, show 1 - (g * ⟪u, c⟫_ℝ) ^ 2 = (g * ⟪u, b⟫_ℝ) ^ 2 by
      rw [mul_pow, mul_pow, sq g, g2]; linarith, Real.sqrt_sq pos.le]
  have s1 : Real.sin φ = g * ⟪u, c⟫_ℝ := Real.sin_arcsin (by linarith) g1
  obtain ⟨q1, l1, l2⟩ := top_coord h hp
  have h1 := hp.1.1
  have p0 : p ≠ 0 := by rintro rfl; simp at h1
  have np := norm_pos_iff.2 p0
  obtain ⟨e1, e2⟩ := polar_an h p0
  have t0 : 0 < ht a p := div_pos h1 np
  have lo0 := lo_nonneg t0.le
  set t := ht a p
  set η := an b c p
  have t2 : 2 * t ^ 2 ≤ 1 := by
    have := (sq_le_sq₀ t0.le (by positivity)).2 q1.2
    rw [inv_sqrt_two_sq] at this; linarith
  set ρ := √(1 - t ^ 2)
  have ρ0 : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have r2 : 0 < √2 := by positivity
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ca' : Real.cos (al t) = 1 / (√2 * ρ) := by rw [cos_al t2, Real.sqrt_mul (by norm_num)]
  have h7 : ‖p‖ ^ 2 < 2 * (‖p‖ * ρ * Real.cos (η - φ)) ^ 2 := by
    have f := norm_sq_frame h.na h.nb h.nc h.ab h.ac h.bc p u
    rw [ua, mul_zero, zero_add] at f
    have e3 : ‖p‖ * ρ * Real.cos (η - φ) = g * ⟪p, u⟫_ℝ := by
      rw [Real.cos_sub, c1, s1, f, e1, e2]; ring
    rw [e3, mul_pow, sq g, g2]
    have := (near_unit nu).1 hn
    linarith
  by_contra hc
  have b1 : |η - φ| ≤ Real.pi / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (al_nonneg t) b1 (not_le.1 hc)
  rw [Real.cos_abs, ca', lt_div_iff₀ (by positivity)] at this
  have k0 : 0 ≤ Real.cos (η - φ) := by
    rw [← Real.cos_abs]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (η - φ)], b1⟩
  have k : (Real.cos (η - φ) * (√2 * ρ)) ^ 2 < 1 := pow_lt_one₀ (by positivity) this two_ne_zero
  have : 0 < ‖p‖ ^ 2 := by positivity
  have : 2 * (‖p‖ * ρ * Real.cos (η - φ)) ^ 2 = ‖p‖ ^ 2 * (Real.cos (η - φ) * (√2 * ρ)) ^ 2 := by
    linear_combination -(‖p‖ * ρ * Real.cos (η - φ)) ^ 2 * s2
  nlinarith

/-- **A third of the sector**: `K` blockers of the axis `a` cover at most half of `third |K|` in `Top`. -/
lemma sh_top {a b c : E} (h : Frame a b c) (K : Finset E) (hK : ∀ u ∈ K, ‖u‖ = 1 ∧ ⟪u, a⟫_ℝ = 0) :
    sh {p | p ∈ Top a b c ∧ ∃ u ∈ K, Near p u} ≤ third K.card / 2 := by
  have hπ := Real.pi_pos
  have ch : ∀ u : E, ∃ φ : ℝ, u ∈ K → ∀ p ∈ Top a b c, Near p u → |an b c p - φ| ≤ al (ht a p) := by
    intro u
    by_cases hu : u ∈ K
    · obtain ⟨φ, hφ⟩ := arc h (hK u hu).1 (hK u hu).2; exact ⟨φ, fun _ => hφ⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose φ hφ using ch
  let P : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (1 / √3) (1 / √2) ∧ q.2 ∈ Icc (lo q.1) (Real.pi / 2 - lo q.1)} ∩
    ⋃ u ∈ K, {q | |q.2 - φ u| ≤ al q.1}
  have mP : MeasurableSet P := by
    have l1 : Measurable fun q : ℝ × ℝ => lo q.1 := measurable_lo.comp measurable_fst
    have l2 : Measurable fun q : ℝ × ℝ => al q.1 := measurable_al.comp measurable_fst
    have m1 : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Icc (1 / √3) (1 / √2)} := measurable_fst measurableSet_Icc
    have m2 : MeasurableSet {q : ℝ × ℝ | lo q.1 ≤ q.2} := measurableSet_le l1 measurable_snd
    have m3 : MeasurableSet {q : ℝ × ℝ | q.2 ≤ Real.pi / 2 - lo q.1} :=
      measurableSet_le measurable_snd (measurable_const.sub l1)
    exact (m1.inter (m2.inter m3)).inter (Finset.measurableSet_biUnion _ fun u _ =>
      measurableSet_le (by fun_prop) l2)
  refine (sh_slices h mP (w := fun t => 2 * hh K.card t) s0_le_c
    (continuousOn_const.mul (hh_cont _ s0_pos)) (fun y hy => mul_nonneg (by norm_num) (hh_nonneg _ hy.1))
    (fun q hq => hq.1.1) (fun y hy => ?_) ?_).trans (le_of_eq ?_)
  · -- the length of a slice
    unfold hh
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_min]
    refine le_min ?_ ?_
    · refine (measure_mono (t := Icc (lo y) (Real.pi / 2 - lo y)) fun z hz => hz.1.2).trans ?_
      rw [Real.volume_Icc]; refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); unfold wd; ring
    · refine (measure_mono (t := ⋃ u ∈ K, Icc (φ u - al y) (φ u + al y)) fun z hz => ?_).trans ?_
      · obtain ⟨u, hu, hz⟩ := mem_iUnion₂.1 hz.2
        have := abs_le.1 (show |z - φ u| ≤ al y from hz)
        exact mem_iUnion₂.2 ⟨u, hu, by linarith [this.1], by linarith [this.2]⟩
      · refine (measure_biUnion_finset_le _ _).trans ?_
        simp only [Real.volume_Icc, show ∀ x : ℝ, x + al y - (x - al y) = 2 * al y from fun x => by ring]
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · rintro p ⟨hp, u, hu, hn⟩
    obtain ⟨q1, l1, l2⟩ := top_coord h hp
    exact ⟨hp.1.1, ⟨q1, l1, l2⟩, mem_iUnion₂.2 ⟨u, hu, hφ u hu p hp hn⟩⟩
  · rw [intervalIntegral.integral_const_mul, third_eq]; field_simp; ring

end Islands
