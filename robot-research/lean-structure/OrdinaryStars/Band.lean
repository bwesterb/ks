import WeightedWinners.Main
import ThreeStars.Costs

/-!
# The price of an ordinary comparison: section 5 of 056s, "high centre costs"

`band_le`: the directions `p` at which the ray `a` is at least as strong as a winner must be, loses to a ray `u ⟂ a` in the ordinary
comparison, and does not lose with the factor `1/1.05`, have probability at most `0.0096`; so `wloss_restore`: with the factor 1 instead
of `1/1.05` for one blocker the probability cost rises by at most 96000 (text: less than 97000), scale `10⁷`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace OrdinaryStars

open TriangleRules (E)
open StarBases PatternRule Polygon Mates SharedWinner WeightedWinners

variable {a b c : E}

/-- `ρ = 1/1.05`. -/
noncomputable def rho : ℝ := 1 / (21 / 20)

theorem rho_eq : rho = 20 / 21 := by norm_num [rho]

/-- Strong enough to win a base, beaten by the ray at the azimuth `θ`, not beaten with the factor `ρ`. -/
def Band (a b c : E) (θ : ℝ) : Set E :=
  {p | ‖p‖ ^ 2 ≤ 3 * ⟪p, a⟫_ℝ ^ 2 ∧ rho ^ 2 * ⟪p, at' b c θ⟫_ℝ ^ 2 ≤ ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, a⟫_ℝ ^ 2 < ⟪p, at' b c θ⟫_ℝ ^ 2}

/-- The length of the interval of heights at the azimuth distance `s`. -/
noncomputable def gap (s : ℝ) : ℝ := max (|wave 1 s| - max |wave rho s| (1 / √3)) 0

theorem abs_wave {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : |wave r s| = r * |Real.cos s| / √(1 + r ^ 2 * |Real.cos s| ^ 2) := by
  unfold wave; rw [abs_div, abs_mul, abs_of_nonneg hr, abs_of_pos (root_pos _), mul_pow, sq_abs]

/-- The function `c/√(1+c²)` minus the same at `ρ c`: at most 0.0192. -/
theorem wave_diff {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    1 * c / √(1 + 1 ^ 2 * c ^ 2) - rho * c / √(1 + rho ^ 2 * c ^ 2) ≤ 192 / 10000 := by
  rw [rho_eq, one_mul, one_pow, one_mul]
  have pA : 0 < 1 + c ^ 2 := by positivity
  have pB : 0 < 1 + (20 / 21 : ℝ) ^ 2 * c ^ 2 := by positivity
  set A := √(1 + c ^ 2) with hA
  set B := √(1 + (20 / 21 : ℝ) ^ 2 * c ^ 2) with hB
  have A0 : 0 < A := Real.sqrt_pos.2 pA
  have B0 : 0 < B := Real.sqrt_pos.2 pB
  have A2 : A ^ 2 = 1 + c ^ 2 := Real.sq_sqrt pA.le
  have B2 : B ^ 2 = 1 + (20 / 21 : ℝ) ^ 2 * c ^ 2 := Real.sq_sqrt pB.le
  have hBA : 976 / 1000 * A ≤ B := by
    refine le_of_sq_le_sq ?_ B0.le
    rw [mul_pow, A2, B2]; nlinarith
  -- `c ≤ 0.385 A³`
  have hc : c ≤ 385 / 1000 * A ^ 3 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (385 / 1000 * A ^ 3) ^ 2 = (385 / 1000) ^ 2 * (1 + c ^ 2) ^ 3 := by rw [← A2]; ring
    rw [this]
    nlinarith [mul_nonneg (sq_nonneg (2 * c ^ 2 - 1)) (show (0:ℝ) ≤ c ^ 2 + 4 by positivity), show (0:ℝ) ≤ (1 + c ^ 2) ^ 3 by positivity]
  rw [div_sub_div _ _ A0.ne' B0.ne', div_le_iff₀ (by positivity)]
  have e : (B - 20 / 21 * A) * (B + 20 / 21 * A) = 41 / 441 := by
    have : (B - 20 / 21 * A) * (B + 20 / 21 * A) = B ^ 2 - (20 / 21) ^ 2 * A ^ 2 := by ring
    rw [this, A2, B2]; ring
  have pS : 0 < B + 20 / 21 * A := by positivity
  have key : c * (41 / 441) ≤ 192 / 10000 * (A * B) * (B + 20 / 21 * A) := by
    have h1 : A * (976 / 1000 * A) * (976 / 1000 * A + 20 / 21 * A) ≤ (A * B) * (B + 20 / 21 * A) := by gcongr
    have h2 : A * (976 / 1000 * A) * (976 / 1000 * A + 20 / 21 * A) = 976 / 1000 * (976 / 1000 + 20 / 21) * A ^ 3 := by ring
    rw [h2] at h1
    have : 0 < A ^ 3 := by positivity
    nlinarith
  have : (c * B - A * (20 / 21 * c)) * (B + 20 / 21 * A) ≤ 192 / 10000 * (A * B) * (B + 20 / 21 * A) := by
    calc _ = c * ((B - 20 / 21 * A) * (B + 20 / 21 * A)) := by ring
      _ ≤ _ := by rw [e]; exact key
  exact le_of_mul_le_mul_right this pS

theorem gap_le (s : ℝ) : gap s ≤ 192 / 10000 := by
  refine max_le ?_ (by norm_num)
  have h1 := wave_diff (abs_nonneg (Real.cos s)) (Real.abs_cos_le_one s)
  rw [← abs_wave zero_le_one, ← abs_wave (by rw [rho_eq]; norm_num)] at h1
  linarith [le_max_left |wave rho s| (1 / √3)]

/-- No interval at the azimuth distances beyond 45 degrees. -/
theorem gap_zero {s : ℝ} (hs : 2 * Real.cos s ^ 2 ≤ 1) : gap s = 0 := by
  refine max_eq_right (sub_nonpos.2 (le_trans ?_ (le_max_right _ _)))
  rw [abs_wave zero_le_one, one_mul, one_pow, one_mul, sq_abs]
  have h3 : (0:ℝ) < √3 := by positivity
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) h3, one_mul]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]; linarith

theorem continuous_gap : Continuous gap := by
  unfold gap
  have := continuous_wave 1
  have := continuous_wave rho
  fun_prop

theorem gap_per (s : ℝ) : gap (s + Real.pi) = gap s := by unfold gap; rw [wave_per, wave_per]

/-- **The mean of the interval lengths**: at most half of 0.0192. -/
theorem mean_gap : ∫ u in (0:ℝ)..Real.pi, gap u ≤ Real.pi * (96 / 10000) := by
  refine mean_le continuous_gap gap_per (n := 2) (by norm_num) fun u => ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have e : u + ((1 : ℕ) : ℝ) * (Real.pi / ((2 : ℕ) : ℝ)) = u + Real.pi / 2 := by push_cast; ring
  rw [e, Nat.cast_zero, zero_mul, add_zero]
  have s1 := Real.sin_sq_add_cos_sq u
  have h1 := gap_le u
  have h2 := gap_le (u + Real.pi / 2)
  rcases le_total (2 * Real.cos u ^ 2) 1 with k | k
  · rw [gap_zero k]; push_cast; linarith
  · rw [gap_zero (s := u + Real.pi / 2) (by rw [Real.cos_add_pi_div_two, neg_sq]; linarith)]; push_cast; linarith

/-! ### From heights to directions -/

def BPairs (a b c : E) (θ : ℝ) : Set (E × ℝ) :=
  {q | ‖q.1‖ ^ 2 ≤ 3 * ⟪q.1, a⟫_ℝ ^ 2 ∧ rho ^ 2 * ⟪q.1, at' b c (q.2 - θ)⟫_ℝ ^ 2 ≤ ⟪q.1, a⟫_ℝ ^ 2 ∧
    ⟪q.1, a⟫_ℝ ^ 2 < ⟪q.1, at' b c (q.2 - θ)⟫_ℝ ^ 2}

lemma measurable_BPairs (θ : ℝ) : MeasurableSet (BPairs a b c θ) := by
  have h : Continuous fun q : E × ℝ => ⟪q.1, at' b c (q.2 - θ)⟫_ℝ ^ 2 := by unfold at'; fun_prop
  have h' : Continuous fun q : E × ℝ => ⟪q.1, a⟫_ℝ ^ 2 := by fun_prop
  have h'' : Continuous fun q : E × ℝ => ‖q.1‖ ^ 2 := by fun_prop
  unfold BPairs
  simp only [ofPred_and]
  exact (measurableSet_le h''.measurable (h'.measurable.const_mul _)).inter
    ((measurableSet_le (h.measurable.const_mul _) h'.measurable).inter (measurableSet_lt h'.measurable h.measurable))

lemma measurable_Band (θ : ℝ) : MeasurableSet (Band a b c θ) := by
  unfold Band
  simp only [ofPred_and]
  exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop)))

lemma turn_average (h : Frame a b c) (θ : ℝ) : ENNReal.ofReal Real.pi * dir (Band a b c θ) =
    ∫⁻ p, volume.restrict (Ioc 0 Real.pi) {τ | (p, τ) ∈ BPairs a b c θ} ∂dir := by
  have m := measurable_BPairs (a := a) (b := b) (c := c) θ
  have e : ∀ τ : ℝ, dir {p | (p, τ) ∈ BPairs a b c θ} = dir (Band a b c θ) := by
    intro τ
    rw [← (dir_preserving (refl (at' b c (τ / 2)))).measure_preimage (measurable_Band θ).nullMeasurableSet]
    congr 1; ext p
    simp only [BPairs, Band, mem_ofPred_eq, mem_preimage, inner_refl_at h, inner_refl_pole h, neg_sq, LinearIsometryEquiv.norm_map]
  have h1 := Measure.prod_apply (μ := dir) (ν := volume.restrict (Ioc 0 Real.pi)) m
  have h2 := Measure.prod_apply_symm (μ := dir) (ν := volume.restrict (Ioc 0 Real.pi)) m
  rw [h1] at h2
  refine Eq.trans ?_ h2.symm
  have : ∀ τ : ℝ, dir ((fun p => (p, τ)) ⁻¹' BPairs a b c θ) = dir (Band a b c θ) := e
  simp only [this, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  exact mul_comm _ _

/-- **The share of the band is at most 0.0096.** -/
theorem band_le (h : Frame a b c) (θ : ℝ) : dir.real (Band a b c θ) ≤ 96 / 10000 := by
  have hπ := Real.pi_pos
  let D : Set (ℝ × ℝ) := {q | max |wave rho (q.2 - θ)| (1 / √3) ≤ q.1 ∧ q.1 < |wave 1 (q.2 - θ)|}
  have cw1 := continuous_wave 1
  have cwr := continuous_wave rho
  have mD : MeasurableSet D := by
    unfold D; rw [ofPred_and]
    exact (measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop))
  let G : ℝ → ℝ≥0∞ := fun z => volume.restrict (Ioc 0 Real.pi) {u | (z, u) ∈ D}
  have mG : Measurable G := measurable_measure_prodMk_left mD
  have cont : Continuous fun u => gap (u - θ) := by have := continuous_gap; fun_prop
  have step : ENNReal.ofReal Real.pi * dir (Band a b c θ) ≤ ENNReal.ofReal (∫ u in (0:ℝ)..Real.pi, gap (u - θ)) := by
    rw [turn_average h θ]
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
          have beat : ∀ (r s : ℝ), ⟪p, a⟫_ℝ ^ 2 < r ^ 2 * ⟪p, at' b c s⟫_ℝ ^ 2 ↔ z < |wave r (s - α)| := by
            intro r s
            rw [in1, hz2, mul_comm (z ^ 2), mul_left_comm, mul_lt_mul_iff_right₀ n2]
            have := height_lt (y := r * Real.cos (s - α)) z0 z1
            rw [← wave, mul_pow, mul_left_comm] at this
            exact this
          refine (measure_mono (t := {τ | τ - α ∈ {u | (z, u) ∈ D}}) ?_).trans_eq
            (vol_shift (measurable_prodMk_left mD) (fun u => ?_) α)
          · rintro τ ⟨h1, h2, h3⟩
            have h3 : ⟪p, a⟫_ℝ ^ 2 < 1 ^ 2 * ⟪p, at' b c (τ - θ)⟫_ℝ ^ 2 := by rw [one_pow, one_mul]; exact h3
            have h2 := not_lt.2 h2
            rw [beat] at h2 h3
            rw [show τ - θ - α = τ - α - θ by ring] at h2 h3
            refine ⟨max_le (not_lt.1 h2) ?_, h3⟩
            have h1 : ‖p‖ ^ 2 ≤ 3 * ⟪p, a⟫_ℝ ^ 2 := h1
            rw [hz2] at h1
            have : 1 / 3 ≤ z ^ 2 := by
              by_contra hn; push Not at hn; nlinarith
            rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one, ← Real.sqrt_sq z0]
            exact Real.sqrt_le_sqrt this
          · show (max |wave rho (u + Real.pi - θ)| (1 / √3) ≤ z ∧ z < |wave 1 (u + Real.pi - θ)|) ↔
              (max |wave rho (u - θ)| (1 / √3) ≤ z ∧ z < |wave 1 (u - θ)|)
            rw [show u + Real.pi - θ = u - θ + Real.pi by ring, wave_per, wave_per]
      _ = ∫⁻ z in Icc 0 1, G z := by rw [← map_ht h.na, lintegral_map mG (measurable_ht a)]
      _ ≤ ∫⁻ z, G z := setLIntegral_le_lintegral _ _
      _ = ∫⁻ u in Ioc 0 Real.pi, volume {z | (z, u) ∈ D} := by
          have h1 := Measure.prod_apply (μ := (volume : Measure ℝ)) (ν := volume.restrict (Ioc 0 Real.pi)) mD
          have h2 := Measure.prod_apply_symm (μ := (volume : Measure ℝ)) (ν := volume.restrict (Ioc 0 Real.pi)) mD
          exact h1.symm.trans h2
      _ ≤ ∫⁻ u in Ioc 0 Real.pi, ENNReal.ofReal (gap (u - θ)) := by
          refine lintegral_mono fun u => ?_
          refine (measure_mono (t := Ico (max |wave rho (u - θ)| (1 / √3)) |wave 1 (u - θ)|) fun z hz => hz).trans ?_
          rw [Real.volume_Ico]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ = _ := by
          rw [intervalIntegral.integral_of_le hπ.le, ofReal_integral_eq_lintegral_ofReal
            (cont.integrableOn_Ioc) (.of_forall fun u => le_max_right _ _)]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top step
  have nn : 0 ≤ ∫ u in (0:ℝ)..Real.pi, gap (u - θ) := intervalIntegral.integral_nonneg hπ.le fun u _ => le_max_right _ _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le, ENNReal.toReal_ofReal nn] at this
  have per : Function.Periodic gap Real.pi := gap_per
  have e : ∫ u in (0:ℝ)..Real.pi, gap (u - θ) = ∫ u in (0:ℝ)..Real.pi, gap u := by
    rw [intervalIntegral.integral_comp_sub_right (fun u => gap u), zero_sub]
    have := per.intervalIntegral_add_eq (-θ) 0
    rw [show Real.pi - θ = -θ + Real.pi by ring]
    simpa using this
  rw [e] at this
  exact le_of_mul_le_mul_left (this.trans mean_gap) hπ

/-- **Restoring the ordinary comparison with one blocker** `k₀` raises the probability by at most 0.0096. -/
theorem wloss_restore {ι κ : Type*} (h : Frame a b c) (Φ : ι → ℝ) (Θ : κ → ℝ) {r r' : κ → ℝ} (k₀ : κ) (h0 : r k₀ = 1)
    (h0' : r' k₀ = rho) (hr : ∀ k, k ≠ k₀ → r k = r' k) :
    dir.real (WLoss a b c Φ Θ r) ≤ dir.real (WLoss a b c Φ Θ r') + 96 / 10000 := by
  have sub : WLoss a b c Φ Θ r ⊆ WLoss a b c Φ Θ r' ∪ Band a b c (Θ k₀) := by
    rintro p ⟨⟨i, h1, h2⟩, k, h3⟩
    by_cases hk : p ∈ WLoss a b c Φ Θ r'
    · exact Or.inl hk
    refine Or.inr ?_
    have key : k = k₀ := by
      by_contra hne; exact hk ⟨⟨i, h1, h2⟩, k, by rw [← hr k hne]; exact h3⟩
    subst key
    have h4 : ¬⟪p, a⟫_ℝ ^ 2 < rho ^ 2 * ⟪p, at' b c (Θ k)⟫_ℝ ^ 2 := fun k' => hk ⟨⟨i, h1, h2⟩, k, by rw [h0']; exact k'⟩
    rw [h0, one_pow, one_mul] at h3
    refine ⟨?_, not_lt.1 h4, h3⟩
    have sq := norm_sq' h p
    have s1 := Real.sin_sq_add_cos_sq (Φ i)
    rw [inner_at] at h1 h2
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h2
    nlinarith
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl (band_le h _)))

end OrdinaryStars
