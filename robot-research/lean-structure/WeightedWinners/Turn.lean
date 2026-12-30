import WeightedWinners.Wave

/-!
# The share of a beaten winner as a mean over the azimuth

`WLoss a b c Φ Θ r`: `a` wins one of the bases with horizontal rays at the azimuths `φ, φ + π/2`, and is
beaten by the ray at the azimuth `θ k` when the strength of that ray is multiplied by `r k`.
`wloss_le`: its share is at most the mean over the azimuth of the length of the interval of heights
between "wins" and "is beaten".
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace WeightedWinners

open TriangleRules (E)
open StarBases PatternRule Polygon Mates SharedWinner

variable {ι κ : Type*}

/-- The least height at which `a` wins the base at azimuth distance `s`. -/
noncomputable def low (s : ℝ) : ℝ := max |wave 1 s| |wave 1 (s + Real.pi / 2)|

def WPairs (a b c : E) (Φ : ι → ℝ) (Θ : κ → ℝ) (r : κ → ℝ) : Set (E × ℝ) :=
  {q | (∃ i, ⟪q.1, at' b c (q.2 - Φ i)⟫_ℝ ^ 2 < ⟪q.1, a⟫_ℝ ^ 2 ∧
      ⟪q.1, at' b c (q.2 - (Φ i + Real.pi / 2))⟫_ℝ ^ 2 < ⟪q.1, a⟫_ℝ ^ 2) ∧
    ∃ k, ⟪q.1, a⟫_ℝ ^ 2 < r k ^ 2 * ⟪q.1, at' b c (q.2 - Θ k)⟫_ℝ ^ 2}

variable [Finite ι] [Finite κ] {a b c : E}

lemma measurable_WPairs (Φ : ι → ℝ) (Θ : κ → ℝ) (r : κ → ℝ) : MeasurableSet (WPairs a b c Φ Θ r) := by
  have h : ∀ φ : ℝ, Continuous fun q : E × ℝ => ⟪q.1, at' b c (q.2 - φ)⟫_ℝ ^ 2 := by
    intro φ; unfold at'; fun_prop
  have h' : Continuous fun q : E × ℝ => ⟪q.1, a⟫_ℝ ^ 2 := by fun_prop
  unfold WPairs
  simp only [ofPred_and, ofPred_exists]
  exact (MeasurableSet.iUnion fun i => (measurableSet_lt (h _).measurable h'.measurable).inter
    (measurableSet_lt (h _).measurable h'.measurable)).inter
    (MeasurableSet.iUnion fun k => measurableSet_lt h'.measurable ((h _).measurable.const_mul _))

lemma wturn_average (h : Frame a b c) (Φ : ι → ℝ) (Θ : κ → ℝ) (r : κ → ℝ) :
    ENNReal.ofReal Real.pi * dir (WLoss a b c Φ Θ r) =
      ∫⁻ p, volume.restrict (Ioc 0 Real.pi) {τ | (p, τ) ∈ WPairs a b c Φ Θ r} ∂dir := by
  have m := measurable_WPairs (a := a) (b := b) (c := c) Φ Θ r
  have e : ∀ τ : ℝ, dir {p | (p, τ) ∈ WPairs a b c Φ Θ r} = dir (WLoss a b c Φ Θ r) := by
    intro τ
    have mL : MeasurableSet (WLoss a b c Φ Θ r) := by
      unfold WLoss
      simp only [ofPred_and, ofPred_exists]
      exact (MeasurableSet.iUnion fun i => (measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))).inter
        (MeasurableSet.iUnion fun k => measurableSet_lt (by fun_prop) (by fun_prop))
    rw [← (dir_preserving (refl (at' b c (τ / 2)))).measure_preimage mL.nullMeasurableSet]
    congr 1; ext p
    simp only [WPairs, WLoss, mem_ofPred_eq, mem_preimage, inner_refl_at h, inner_refl_pole h, neg_sq]
  have h1 := Measure.prod_apply (μ := dir) (ν := volume.restrict (Ioc 0 Real.pi)) m
  have h2 := Measure.prod_apply_symm (μ := dir) (ν := volume.restrict (Ioc 0 Real.pi)) m
  rw [h1] at h2
  refine Eq.trans ?_ h2.symm
  have : ∀ τ : ℝ, dir ((fun p => (p, τ)) ⁻¹' WPairs a b c Φ Θ r) = dir (WLoss a b c Φ Θ r) := e
  simp only [this, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  exact mul_comm _ _

/-- A set with period `π` has the same length in a period after a translation. -/
lemma vol_shift {P : Set ℝ} (mP : MeasurableSet P) (per : ∀ u, u + Real.pi ∈ P ↔ u ∈ P) (α : ℝ) :
    volume.restrict (Ioc 0 Real.pi) {τ | τ - α ∈ P} = volume.restrict (Ioc 0 Real.pi) P := by
  have hπ := Real.pi_pos
  have perz : ∀ (n : ℤ) u, u + n * Real.pi ∈ P ↔ u ∈ P := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => intro u; rw [← ih u, ← per (u + (k:ℤ) * Real.pi)]; push_cast; ring_nf
    | pred k ih =>
      intro u
      rw [← ih u, ← per (u + ((-(k:ℤ) - 1 : ℤ) : ℝ) * Real.pi)]; push_cast; ring_nf
  let S : Set C := {y | ∃ u : ℝ, (u : C) = y ∧ u ∈ P}
  have pre : (fun u : ℝ => (u : C)) ⁻¹' S = P := by
    ext u; constructor
    · rintro ⟨v, hv, hP⟩
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff Real.pi (x := v - u)).1 (by
        rw [AddCircle.coe_sub, hv, sub_self])
      rw [zsmul_eq_mul] at hm
      rw [← perz m u, hm]; simpa using hP
    · intro h; exact ⟨u, rfl, h⟩
  have mS : MeasurableSet S := measurableSet_quotient.2 (by
    show MeasurableSet ((fun u : ℝ => (u : C)) ⁻¹' S); rw [pre]; exact mP)
  have mp := AddCircle.measurePreserving_mk Real.pi 0
  rw [zero_add] at mp
  have mp2 := measurePreserving_sub_right (volume : Measure C) (α : C)
  have e1 : {τ : ℝ | τ - α ∈ P} = (fun τ : ℝ => (τ : C)) ⁻¹' ((fun y : C => y - (α : C)) ⁻¹' S) := by
    ext τ
    show τ - α ∈ P ↔ ((τ : C) - (α : C)) ∈ S
    rw [← AddCircle.coe_sub, ← pre]; rfl
  conv_rhs => rw [← pre]
  rw [e1, mp.measure_preimage (mp2.measurable mS).nullMeasurableSet,
    mp2.measure_preimage mS.nullMeasurableSet, mp.measure_preimage mS.nullMeasurableSet]

/-- `|wave|` as the height at which two strengths are equal. -/
lemma lt_height {z y : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    (1 - z ^ 2) * y ^ 2 < z ^ 2 ↔ |y / √(1 + y ^ 2)| < z := by
  have p := root_pos y
  have q : √(1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  rw [← abs_of_nonneg z0, ← sq_lt_sq, abs_of_nonneg z0, div_pow, q, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

lemma height_lt {z y : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    z ^ 2 < (1 - z ^ 2) * y ^ 2 ↔ z < |y / √(1 + y ^ 2)| := by
  have p := root_pos y
  have q : √(1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  rw [← abs_of_nonneg z0, ← sq_lt_sq, abs_of_nonneg z0, div_pow, q, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **The mean over the azimuth.** -/
theorem wloss_le (h : Frame a b c) (Φ : ι → ℝ) (Θ : κ → ℝ) (r : κ → ℝ) {B M : ℝ → ℝ}
    (cB : Continuous B) (cM : Continuous M) (pB : ∀ u, B (u + Real.pi) = B u)
    (pM : ∀ u, M (u + Real.pi) = M u) (hM : ∀ u i, M u ≤ low (u - Φ i))
    (hB : ∀ u k, |wave (r k) (u - Θ k)| ≤ B u) :
    Real.pi * dir.real (WLoss a b c Φ Θ r) ≤ ∫ u in (0:ℝ)..Real.pi, max (B u - M u) 0 := by
  have hπ := Real.pi_pos
  let D : Set (ℝ × ℝ) := {q | M q.2 < q.1 ∧ q.1 < B q.2}
  have mD : MeasurableSet D := by
    unfold D; rw [ofPred_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))
  let G : ℝ → ℝ≥0∞ := fun z => volume.restrict (Ioc 0 Real.pi) {u | (z, u) ∈ D}
  have mG : Measurable G := measurable_measure_prodMk_left mD
  have cont : Continuous fun u => max (B u - M u) 0 := by fun_prop
  have step : ENNReal.ofReal Real.pi * dir (WLoss a b c Φ Θ r) ≤
      ENNReal.ofReal (∫ u in (0:ℝ)..Real.pi, max (B u - M u) 0) := by
    rw [wturn_average h Φ Θ r]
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
          have win : ∀ s : ℝ, ⟪p, at' b c s⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ↔ |wave 1 (s - α)| < z := by
            intro s
            rw [in1, hz2, mul_comm (z ^ 2), mul_lt_mul_iff_right₀ n2]
            have := lt_height (y := 1 * Real.cos (s - α)) z0 z1
            rw [← wave, one_mul] at this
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
            · have e : wave 1 (τ - (Φ i + Real.pi / 2) - α) = - wave 1 (τ - α - Φ i + Real.pi / 2) := by
                have : τ - α - Φ i + Real.pi / 2 = τ - (Φ i + Real.pi / 2) - α + Real.pi := by ring
                rw [this, wave, wave, Real.cos_add_pi]; ring_nf
              rwa [e, abs_neg] at h2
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

/-- **Averaging over `n` turns**: a bound for the mean over `n` equally spaced azimuths, for every
starting point, bounds the share. -/
theorem mean_le {f : ℝ → ℝ} (cf : Continuous f) (pf : ∀ u, f (u + Real.pi) = f u) {n : ℕ} (hn : 0 < n)
    {K : ℝ} (hK : ∀ u, ∑ j ∈ Finset.range n, f (u + j * (Real.pi / n)) ≤ n * K) :
    ∫ u in (0:ℝ)..Real.pi, f u ≤ Real.pi * K := by
  have hπ := Real.pi_pos
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have per : Function.Periodic f Real.pi := pf
  have e : ∀ j : ℕ, ∫ u in (0:ℝ)..Real.pi, f (u + j * (Real.pi / n)) = ∫ u in (0:ℝ)..Real.pi, f u := by
    intro j
    rw [intervalIntegral.integral_comp_add_right (fun u => f u), zero_add, add_comm Real.pi]
    have := per.intervalIntegral_add_eq (j * (Real.pi / n)) 0
    simpa using this
  have s : ∫ u in (0:ℝ)..Real.pi, ∑ j ∈ Finset.range n, f (u + j * (Real.pi / n)) =
      n * ∫ u in (0:ℝ)..Real.pi, f u := by
    rw [intervalIntegral.integral_finsetSum fun j _ => (Continuous.intervalIntegrable (by fun_prop) _ _),
      Finset.sum_congr rfl fun j _ => e j]
    simp
  have m := intervalIntegral.integral_mono_on hπ.le
    (Continuous.intervalIntegrable (by fun_prop) _ _) (intervalIntegrable_const (μ := volume) (c := (n:ℝ) * K))
    (fun u _ => hK u)
  rw [s, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at m
  refine le_of_mul_le_mul_left (m.trans_eq ?_) n0
  ring

end WeightedWinners
