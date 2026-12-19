import TenBases.Core
import TenBases.PairBound
import TenBases.ConeBound
import TenBases.Table

/-! Proofs of the statements of `TenBases/Statement.lean`. -/

open MeasureTheory
open scoped InnerProductSpace ENNReal Classical

namespace TenBases

/-- The inequality `μ(ℝ³) ≤ T Z + (E' + S2) Q`. -/
theorem inequality : InequalityTheorem :=
  fun μ t Z Q hμ _ hKS => inequality' μ t Z Q hμ hKS

/-- The counting bound `E' + S2 ≤ C(T,2) + ⌊3T/2⌋`. -/
theorem counting : CountingTheorem :=
  fun _ h0 hR => counting' h0 hR

lemma bases_mono {S' S : Finset E} (h : S' ⊆ S) : bases S' ⊆ bases S := by
  intro b hb
  obtain ⟨h1, h2, h3⟩ := mem_bases.mp hb
  exact mem_bases.mpr ⟨h1.trans h, h2, h3⟩

/-- Reduction to distinct rays: a Kochen-Specker system contains one whose vectors span
distinct rays (keep one vector on each ray). -/
lemma exists_raysDistinct {S : Finset E} (hKS : IsKS S) :
    ∃ S' ⊆ S, IsKS S' ∧ RaysDistinct S' := by
  obtain ⟨h0, hnc⟩ := hKS
  let P : E → E → Prop := fun v w => w ∈ S ∧ ∃ r : ℝ, r ≠ 0 ∧ w = r • v
  let rep : E → E := fun v => Classical.epsilon (P v)
  have hrep : ∀ v ∈ S, P v (rep v) := fun v hv =>
    Classical.epsilon_spec (p := P v) ⟨v, hv, 1, one_ne_zero, (one_smul _ _).symm⟩
  have hPeq : ∀ v v' : E, ∀ s : ℝ, s ≠ 0 → v' = s • v → rep v' = rep v := by
    intro v v' s hs hv'
    have : P v' = P v := by
      funext w
      apply propext
      constructor
      · rintro ⟨hw, r, hr, rfl⟩
        exact ⟨hw, r * s, mul_ne_zero hr hs, by rw [hv', smul_smul]⟩
      · rintro ⟨hw, r, hr, rfl⟩
        exact ⟨hw, r / s, div_ne_zero hr hs, by rw [hv', smul_smul, div_mul_cancel₀ _ hs]⟩
    simp only [rep, this]
  have hinner : ∀ v ∈ S, ∀ w ∈ S, ⟪v, w⟫_ℝ = 0 → ⟪rep v, rep w⟫_ℝ = 0 := by
    intro v hv w hw h
    obtain ⟨-, r, -, hr⟩ := hrep v hv
    obtain ⟨-, r', -, hr'⟩ := hrep w hw
    rw [hr, hr', inner_smul_left, inner_smul_right, h]
    simp
  refine ⟨S.image rep, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact (hrep v hv).1
  · intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact h0 _ (hrep v hv).1
  · rintro ⟨f', hf1, hf2⟩
    apply hnc
    refine ⟨fun v => f' (rep v), ?_, ?_⟩
    · intro v hv w hw h
      exact hf1 _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hw)
        (hinner v hv w hw h)
    · intro b hb
      obtain ⟨hbS, hb3, hbo⟩ := mem_bases.mp hb
      have hinj : Set.InjOn rep b := by
        intro v hv w hw hvw
        by_contra hne
        have h1 := hinner v (hbS hv) w (hbS hw) (hbo v hv w hw hne)
        rw [← hvw] at h1
        exact h0 _ (hrep v (hbS hv)).1 (inner_self_eq_zero.mp h1)
      have hb' : b.image rep ∈ bases (S.image rep) := by
        refine mem_bases.mpr ⟨Finset.image_subset_image hbS, ?_, ?_⟩
        · rw [Finset.card_image_of_injOn hinj, hb3]
        · intro z hz z' hz' hne
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz'
          have hvw : v ≠ w := fun h => hne (by rw [h])
          exact hinner v (hbS hv) w (hbS hw) (hbo v hv w hw hvw)
      obtain ⟨z, hz, hfz⟩ := hf2 _ hb'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨v, hv, hfz⟩
  · intro z hz z' hz' r hzz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz'
    obtain ⟨hvS, a, ha, hav⟩ := hrep v hv
    obtain ⟨hwS, c, hc, hcw⟩ := hrep w hw
    have hr : r ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hzz
      exact h0 _ hwS hzz
    apply hPeq v w (r * a / c) (div_ne_zero (mul_ne_zero hr ha) hc)
    have h1 : c • w = (r * a) • v := by rw [← hcw, hzz, hav, smul_smul]
    calc w = c⁻¹ • (c • w) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = (r * a / c) • v := by rw [h1, smul_smul]; congr 1; field_simp

/-- If the measure hypotheses hold with `9 Z + 49 Q < μ(ℝ³)`, a Kochen-Specker system has at
least 10 bases. -/
theorem ten_bases_of_measureHyp : ParametrisedTheorem := by
  intro μ t Z Q hμ hlt S hKS
  obtain ⟨S', hsub, hKS', hR'⟩ := exists_raysDistinct hKS
  have hT : (bases S').card ≤ (bases S).card := Finset.card_le_card (bases_mono hsub)
  by_contra hcon
  have hT9 : (bases S').card ≤ 9 := by omega
  have hineq := inequality' μ t Z Q hμ hKS'
  have hcount := counting' hKS'.1 hR'
  have h49 : E' S' + S2 S' ≤ 49 := by
    have h1 : ((bases S').card).choose 2 ≤ Nat.choose 9 2 := Nat.choose_le_choose 2 hT9
    have h2 : Nat.choose 9 2 = 36 := by decide
    omega
  have : μ Set.univ ≤ 9 * Z + 49 * Q := by
    refine hineq.trans ?_
    gcongr
    · exact_mod_cast hT9
    · exact_mod_cast h49
  exact absurd hlt (not_lt.mpr this)

lemma Q0_nonneg : 0 ≤ Q0 := by unfold Q0; positivity

lemma Z0_nonneg : 0 ≤ Z0 := by
  have h : 2 / 3 ≤ Real.sqrt t0 := by
    apply Real.le_sqrt_of_sq_le
    unfold t0; norm_num
  have := Q0_nonneg
  unfold Z0
  have hpi := Real.pi_pos
  nlinarith [mul_nonneg hpi.le (sub_nonneg.mpr h)]

/-- The measure hypotheses hold for Lebesgue measure on the unit ball at `t = 607/1250`. -/
theorem measureHyp_t0 : MeasureTheorem :=
  ⟨⟨measure_Z_of measure_Q, measure_Q, measure_S⟩, ballMeasure_univ, constants_lt⟩

/-- The inequality at `t = 607/1250`. -/
theorem inequality_t0 : InequalityT0Theorem := by
  intro S hKS
  have h := inequality' ballMeasure t0 _ _ measureHyp_t0.1 hKS
  rw [ballMeasure_univ] at h
  have hpi : (0 : ℝ) < 4 / 3 * Real.pi := by positivity
  have h2 : ((bases S).card : ℝ≥0∞) * ENNReal.ofReal Z0 + ((E' S + S2 S : ℕ) : ℝ≥0∞) * ENNReal.ofReal Q0
      = ENNReal.ofReal ((bases S).card * Z0 + (E' S + S2 S : ℕ) * Q0) := by
    rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) Z0_nonneg)
      (mul_nonneg (Nat.cast_nonneg _) Q0_nonneg),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [h2] at h
  have h3 := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) Z0_nonneg)
      (mul_nonneg (Nat.cast_nonneg _) Q0_nonneg))).mp h
  rw [mul_div_assoc', mul_div_assoc', ← add_div, le_div_iff₀ hpi, one_mul]
  exact h3

/-- **A Kochen-Specker system in ℝ³ has at least 10 bases.** -/
theorem ten_bases : TenBasesTheorem := by
  intro S hKS
  refine ten_bases_of_measureHyp ballMeasure t0 (ENNReal.ofReal Z0) (ENNReal.ofReal Q0)
    measureHyp_t0.1 ?_ S hKS
  rw [ballMeasure_univ]
  have : (9 : ℝ≥0∞) * ENNReal.ofReal Z0 + 49 * ENNReal.ofReal Q0
      = ENNReal.ofReal (9 * Z0 + 49 * Q0) := by
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) Z0_nonneg)
      (mul_nonneg (by norm_num) Q0_nonneg),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [this]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr constants_lt

/-- A Kochen-Specker system with exactly 10 bases has `E' + S2 ≥ 39`. -/
theorem lower_bound_ten : LowerBoundTenTheorem := lower_bound_10

/-- Lower bounds on `E' + S2` for 11 to 17 bases. -/
theorem lower_bound_table : LowerBoundTableTheorem := fun S hKS =>
  ⟨lower_bound_11 S hKS, lower_bound_12 S hKS, lower_bound_13 S hKS, lower_bound_14 S hKS,
    lower_bound_15 S hKS, lower_bound_16 S hKS, lower_bound_17 S hKS⟩

end TenBases
