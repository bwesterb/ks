import PromotedCentres.Statement
import WeightedWinners.Angular

/-!
# The heights at which a ray wins and is beaten  (math-model 043, section 5)

`WeightedWinners.wave r s = r cos s / √(1 + r² cos² s)`.  Its second derivative is at most `C` (`wave''_abs`), and
`|wave|` is concave between two zeros.  `loss_le`: the share of a ray is at most the mean over the azimuth of the
length of the interval between "wins" and "is beaten"; here with weights at the two mates.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace PromotedCentres

open TriangleRules (E)
open StarBases PatternRule Polygon Mates SharedWinner WeightedWinners

/-! ### Curvature -/

lemma wave''_abs {r C : ℝ} (r0 : 0 ≤ r) (C0 : 0 ≤ C)
    (h : ∀ w, 0 ≤ w → w ≤ r ^ 2 → w * (1 + 3 * r ^ 2 - 2 * w) ^ 2 ≤ C ^ 2 * (1 + w) ^ 5) (s : ℝ) : |wave'' r s| ≤ C := by
  have p := root_pos (r * Real.cos s)
  have q : √(1 + (r * Real.cos s) ^ 2) ^ 2 = 1 + (r * Real.cos s) ^ 2 := Real.sq_sqrt (by positivity)
  unfold wave''
  set R := √(1 + (r * Real.cos s) ^ 2)
  set y := r * Real.cos s with hy
  have hy2 : y ^ 2 ≤ r ^ 2 := by
    rw [hy, mul_pow]; nlinarith [Real.cos_sq_le_one s, sq_nonneg r]
  rw [abs_div, abs_of_pos (pow_pos p 5), div_le_iff₀ (pow_pos p 5), abs_neg]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have e : (C * R ^ 5) ^ 2 = C ^ 2 * (1 + y ^ 2) ^ 5 := by rw [← q]; ring
  rw [e, mul_pow]
  exact h _ (sq_nonneg _) hy2

lemma curve_low (s : ℝ) : |wave'' (200 / 219) s| ≤ 885 / 1000 := by
  refine wave''_abs (by norm_num) (by norm_num) (fun w w0 w1 => ?_) s
  nlinarith [sq_nonneg (w - 1 / 5), mul_nonneg w0 (sq_nonneg (w - 1 / 5)), mul_nonneg (pow_nonneg w0 2) (sq_nonneg (w - 1 / 5)),
    mul_nonneg (pow_nonneg w0 3) (sq_nonneg (w - 1 / 5)), pow_nonneg w0 3, pow_nonneg w0 4, pow_nonneg w0 5]

lemma curve_one (s : ℝ) : |wave'' 1 s| ≤ 1025 / 1000 := by
  refine wave''_abs (by norm_num) (by norm_num) (fun w w0 w1 => ?_) s
  nlinarith [sq_nonneg (w - 1 / 5), mul_nonneg w0 (sq_nonneg (w - 1 / 5)), mul_nonneg (pow_nonneg w0 2) (sq_nonneg (w - 1 / 5)),
    mul_nonneg (pow_nonneg w0 3) (sq_nonneg (w - 1 / 5)), pow_nonneg w0 3, pow_nonneg w0 4, pow_nonneg w0 5]

lemma curve_high (s : ℝ) : |wave'' (219 / 200) s| ≤ 1195 / 1000 := by
  refine wave''_abs (by norm_num) (by norm_num) (fun w w0 w1 => ?_) s
  nlinarith [sq_nonneg (w - 1 / 5), mul_nonneg w0 (sq_nonneg (w - 1 / 5)), mul_nonneg (pow_nonneg w0 2) (sq_nonneg (w - 1 / 5)),
    mul_nonneg (pow_nonneg w0 3) (sq_nonneg (w - 1 / 5)), pow_nonneg w0 3, pow_nonneg w0 4, pow_nonneg w0 5]

/-- Between two zeros `wave` is concave: chords lie below. -/
lemma chord_below {r : ℝ} (r0 : 0 ≤ r) {a b t : ℝ} (ha : -(Real.pi / 2) ≤ a) (hb : b ≤ Real.pi / 2) (hab : a ≤ b)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) : (1 - t) * wave r a + t * wave r b ≤ wave r ((1 - t) * a + t * b) := by
  have cc : ConcaveOn ℝ (Icc (-(Real.pi / 2)) (Real.pi / 2)) (wave r) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (continuous_wave r).continuousOn
      (fun x _ => (hasDerivAt_wave r x).hasDerivWithinAt) (fun x _ => (hasDerivAt_wave' r x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have c0 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hx.1.le hx.2.le
    have c1 := Real.cos_sq_le_one x
    unfold wave''
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have : 0 ≤ 1 + 3 * r ^ 2 - 2 * (r * Real.cos x) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg r]
    have := mul_nonneg (mul_nonneg r0 c0) this
    linarith
  have := cc.2 (x := a) (y := b) ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ (sub_nonneg.2 t1) t0 (by ring)
  simpa only [smul_eq_mul] using this

/-! ### The mean over the azimuth -/

variable {ι κ : Type*}

/-- The least height at which `a` wins a base with the weights `ρ`, `σ` at the mates, at azimuth distance `s`. -/
noncomputable def glow (ρ σ s : ℝ) : ℝ := max |wave ρ s| |wave σ (s + Real.pi / 2)|

lemma glow_nonneg (ρ σ s : ℝ) : 0 ≤ glow ρ σ s := (abs_nonneg _).trans (le_max_left _ _)

lemma continuous_glow (ρ σ : ℝ) : Continuous (glow ρ σ) := by
  unfold glow
  have := continuous_wave ρ
  have := continuous_wave σ
  fun_prop

lemma glow_per (ρ σ s : ℝ) : glow ρ σ (s + Real.pi) = glow ρ σ s := by
  unfold glow
  rw [wave_per, show s + Real.pi + Real.pi / 2 = s + Real.pi / 2 + Real.pi by ring, wave_per]

def LPairs (a b c : E) (ρ σ : ℝ) (Φ : ι → ℝ) (Θ : κ → ℝ) (r : κ → ℝ) : Set (E × ℝ) :=
  {q | (∃ i, ρ ^ 2 * ⟪q.1, at' b c (q.2 - Φ i)⟫_ℝ ^ 2 < ⟪q.1, a⟫_ℝ ^ 2 ∧
      σ ^ 2 * ⟪q.1, at' b c (q.2 - (Φ i + Real.pi / 2))⟫_ℝ ^ 2 < ⟪q.1, a⟫_ℝ ^ 2) ∧
    ∃ k, ⟪q.1, a⟫_ℝ ^ 2 < r k ^ 2 * ⟪q.1, at' b c (q.2 - Θ k)⟫_ℝ ^ 2}

variable [Finite ι] [Finite κ] {a b c : E} {ρ σ : ℝ}

lemma measurable_LPairs (Φ : ι → ℝ) (Θ : κ → ℝ) (r : κ → ℝ) : MeasurableSet (LPairs a b c ρ σ Φ Θ r) := by
  have h : ∀ φ : ℝ, Continuous fun q : E × ℝ => ⟪q.1, at' b c (q.2 - φ)⟫_ℝ ^ 2 := by
    intro φ; unfold at'; fun_prop
  have h' : Continuous fun q : E × ℝ => ⟪q.1, a⟫_ℝ ^ 2 := by fun_prop
  unfold LPairs
  simp only [ofPred_and, ofPred_exists]
  exact (MeasurableSet.iUnion fun i => (measurableSet_lt ((h _).measurable.const_mul _) h'.measurable).inter
    (measurableSet_lt ((h _).measurable.const_mul _) h'.measurable)).inter
    (MeasurableSet.iUnion fun k => measurableSet_lt h'.measurable ((h _).measurable.const_mul _))

lemma turn_average (h : Frame a b c) (Φ : ι → ℝ) (Θ : κ → ℝ) (r : κ → ℝ) :
    ENNReal.ofReal Real.pi * dir (Loss a b c ρ σ Φ Θ r) =
      ∫⁻ p, volume.restrict (Ioc 0 Real.pi) {τ | (p, τ) ∈ LPairs a b c ρ σ Φ Θ r} ∂dir := by
  have m := measurable_LPairs (a := a) (b := b) (c := c) (ρ := ρ) (σ := σ) Φ Θ r
  have e : ∀ τ : ℝ, dir {p | (p, τ) ∈ LPairs a b c ρ σ Φ Θ r} = dir (Loss a b c ρ σ Φ Θ r) := by
    intro τ
    have mL : MeasurableSet (Loss a b c ρ σ Φ Θ r) := by
      unfold Loss
      simp only [ofPred_and, ofPred_exists]
      exact (MeasurableSet.iUnion fun i => (measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))).inter
        (MeasurableSet.iUnion fun k => measurableSet_lt (by fun_prop) (by fun_prop))
    rw [← (dir_preserving (refl (at' b c (τ / 2)))).measure_preimage mL.nullMeasurableSet]
    congr 1; ext p
    simp only [LPairs, Loss, mem_ofPred_eq, mem_preimage, inner_refl_at h, inner_refl_pole h, neg_sq]
  have h1 := Measure.prod_apply (μ := dir) (ν := volume.restrict (Ioc 0 Real.pi)) m
  have h2 := Measure.prod_apply_symm (μ := dir) (ν := volume.restrict (Ioc 0 Real.pi)) m
  rw [h1] at h2
  refine Eq.trans ?_ h2.symm
  have : ∀ τ : ℝ, dir ((fun p => (p, τ)) ⁻¹' LPairs a b c ρ σ Φ Θ r) = dir (Loss a b c ρ σ Φ Θ r) := e
  simp only [this, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  exact mul_comm _ _

/-- **The mean over the azimuth.** -/
theorem loss_le (h : Frame a b c) (Φ : ι → ℝ) (Θ : κ → ℝ) (r : κ → ℝ) {B M : ℝ → ℝ}
    (cB : Continuous B) (cM : Continuous M) (pB : ∀ u, B (u + Real.pi) = B u)
    (pM : ∀ u, M (u + Real.pi) = M u) (hM : ∀ u i, M u ≤ glow ρ σ (u - Φ i))
    (hB : ∀ u k, |wave (r k) (u - Θ k)| ≤ B u) :
    Real.pi * dir.real (Loss a b c ρ σ Φ Θ r) ≤ ∫ u in (0:ℝ)..Real.pi, max (B u - M u) 0 := by
  have hπ := Real.pi_pos
  let D : Set (ℝ × ℝ) := {q | M q.2 < q.1 ∧ q.1 < B q.2}
  have mD : MeasurableSet D := by
    unfold D; rw [ofPred_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))
  let G : ℝ → ℝ≥0∞ := fun z => volume.restrict (Ioc 0 Real.pi) {u | (z, u) ∈ D}
  have mG : Measurable G := measurable_measure_prodMk_left mD
  have cont : Continuous fun u => max (B u - M u) 0 := by fun_prop
  have step : ENNReal.ofReal Real.pi * dir (Loss a b c ρ σ Φ Θ r) ≤
      ENNReal.ofReal (∫ u in (0:ℝ)..Real.pi, max (B u - M u) 0) := by
    rw [turn_average h Φ Θ r]
    calc _ ≤ ∫⁻ p, G (ht a p) ∂dir := by
          refine lintegral_mono_ae ?_
          have hne : ∀ᵐ p ∂dir, p ≠ 0 := TakeOver.dir_ac.ae_le (Measure.ae_ne volume 0)
          filter_upwards [hne] with p hp
          have n := norm_pos_iff.2 hp
          set z := ht a p with hz
          obtain ⟨z0, z1⟩ := ht_mem h.na p
          rw [← hz] at z0 z1
          have hz2 : ⟪p, a⟫_ℝ ^ 2 = z ^ 2 * ‖p‖ ^ 2 := by
            rw [hz, ht, div_pow, sq_abs]; field_simp
          set w : ℂ := ⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩ with hw
          set α := Complex.arg w with hα
          have b1 : ⟪p, b⟫_ℝ = ‖w‖ * Real.cos α := (Complex.norm_mul_cos_arg w).symm
          have c1 : ⟪p, c⟫_ℝ = ‖w‖ * Real.sin α := (Complex.norm_mul_sin_arg w).symm
          have sq := norm_sq' h p
          have r2 : ‖w‖ ^ 2 = (1 - z ^ 2) * ‖p‖ ^ 2 := by
            have := Real.sin_sq_add_cos_sq α
            have : ‖w‖ ^ 2 = ⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2 := by
              rw [b1, c1]; linear_combination -‖w‖ ^ 2 * this
            rw [this]; linarith
          have in1 : ∀ t : ℝ, ⟪p, at' b c t⟫_ℝ ^ 2 = ‖p‖ ^ 2 * ((1 - z ^ 2) * Real.cos (t - α) ^ 2) := by
            intro t; rw [inner_at, b1, c1, Real.cos_sub]; linear_combination
              (Real.cos t * Real.cos α + Real.sin t * Real.sin α) ^ 2 * r2
          have n2 : 0 < ‖p‖ ^ 2 := by positivity
          have win : ∀ ρ s : ℝ, ρ ^ 2 * ⟪p, at' b c s⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ↔ |wave ρ (s - α)| < z := by
            intro ρ s
            rw [in1, hz2, mul_comm (z ^ 2), mul_left_comm, mul_lt_mul_iff_right₀ n2]
            have := lt_height (y := ρ * Real.cos (s - α)) z0 z1
            rw [← wave, mul_pow, mul_left_comm] at this
            exact this
          have beat : ∀ (k : κ) (s : ℝ), ⟪p, a⟫_ℝ ^ 2 < r k ^ 2 * ⟪p, at' b c s⟫_ℝ ^ 2 ↔
              z < |wave (r k) (s - α)| := by
            intro k s
            rw [in1, hz2, mul_comm (z ^ 2), mul_left_comm, mul_lt_mul_iff_right₀ n2]
            have := height_lt (y := r k * Real.cos (s - α)) z0 z1
            rw [← wave, mul_pow, mul_left_comm] at this
            exact this
          refine (measure_mono (t := {τ | τ - α ∈ {u | (z, u) ∈ D}}) ?_).trans_eq
            (vol_shift (measurable_prodMk_left mD) (fun u => ?_) α)
          · rintro τ ⟨⟨i, h1, h2⟩, k, h3⟩
            rw [win] at h1 h2
            rw [beat] at h3
            refine ⟨(hM (τ - α) i).trans_lt (max_lt ?_ ?_), h3.trans_le ?_⟩
            · rwa [show τ - α - Φ i = τ - Φ i - α by ring]
            · have : |wave σ (τ - (Φ i + Real.pi / 2) - α)| = |wave σ (τ - α - Φ i + Real.pi / 2)| := by
                rw [← wave_per]; congr 2; ring
              rwa [this] at h2
            · rw [show τ - Θ k - α = τ - α - Θ k by ring]; exact hB _ _
          · show (M (u + Real.pi) < z ∧ z < B (u + Real.pi)) ↔ (M u < z ∧ z < B u)
            rw [pB, pM]
      _ = ∫⁻ z in Icc 0 1, G z := by rw [← map_ht h.na, lintegral_map mG (measurable_ht a)]
      _ ≤ ∫⁻ z, G z := setLIntegral_le_lintegral _ _
      _ = ∫⁻ u in Ioc 0 Real.pi, volume {z | (z, u) ∈ D} := by
          have h1 := Measure.prod_apply (μ := (volume : Measure ℝ))
            (ν := volume.restrict (Ioc 0 Real.pi)) mD
          have h2 := Measure.prod_apply_symm (μ := (volume : Measure ℝ))
            (ν := volume.restrict (Ioc 0 Real.pi)) mD
          exact h1.symm.trans h2
      _ ≤ ∫⁻ u in Ioc 0 Real.pi, ENNReal.ofReal (max (B u - M u) 0) := by
          refine lintegral_mono fun u => ?_
          refine (measure_mono (t := Ioo (M u) (B u)) fun z hz => hz).trans ?_
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ = _ := by
          rw [intervalIntegral.integral_of_le hπ.le, ofReal_integral_eq_lintegral_ofReal
            (cont.integrableOn_Ioc) (.of_forall fun u => le_max_right _ _)]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top step
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le, ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg hπ.le fun u _ => le_max_right _ _)] at this

/-- From a grid with the step `π / n`, unit `10⁻⁸`, to the share. -/
lemma share_grid {κ : Type} [Fintype κ] [Nonempty κ] {θ r : κ → ℝ} {ι : Type} [Finite ι] (h : Frame a b c) (Φ : ι → ℝ)
    {M : ℝ → ℝ} (cM : Continuous M) (pM : ∀ u, M (u + Real.pi) = M u) (hM : ∀ u i, M u ≤ glow ρ σ (u - Φ i)) {n : ℕ} {K : ℝ}
    (hn : 0 < n) (H : ∀ u, ∑ j ∈ Finset.range n, (10:ℝ) ^ 8 * max (top r θ (u + j * hh n) - M (u + j * hh n)) 0 ≤ (n:ℝ) * K) :
    dir.real (Loss a b c ρ σ Φ θ r) ≤ K / 10 ^ 8 := by
  have cT := continuous_top r θ
  have h1 := loss_le h Φ θ r cT cM (top_per r θ) pM hM
    (fun u k => Finset.le_sup' (fun k => |wave (r k) (u - θ k)|) (Finset.mem_univ k))
  have h2 := mean_le (f := fun u => max (top r θ u - M u) 0) (by fun_prop)
    (fun u => by simp only [top_per, pM]) hn (K := K / 10 ^ 8) (fun u => by
      have := H u
      rw [← Finset.mul_sum] at this
      unfold hh at this
      rw [mul_div_assoc', le_div_iff₀ (by norm_num), mul_comm]; exact this)
  exact le_of_mul_le_mul_left (h1.trans h2) Real.pi_pos

end PromotedCentres
