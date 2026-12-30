import TwoAverages.Statement
import WeightedWinners.Turn
import SharedWinner.Height

/-!
# The height and the azimuth of a random direction

`polar`: a set of directions that is described by the height `z = |cos (angle to a)|` and the azimuth `u` has the
probability `(1/π) ∫_0^π length {z}`.  With it the probability of the events of the second experiment.
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace TwoAverages

open TriangleRules (E)
open StarBases PatternRule Polygon Mates SharedWinner WeightedWinners

variable {a b c : E}

/-- `α` is the azimuth of the direction `p`. -/
def Az (a b c p : E) (α : ℝ) : Prop :=
  ∀ t : ℝ, ⟪p, at' b c t⟫_ℝ ^ 2 = ‖p‖ ^ 2 * ((1 - ht a p ^ 2) * Real.cos (t - α) ^ 2)

lemma ht_sq {p : E} (hp : p ≠ 0) : ⟪p, a⟫_ℝ ^ 2 = ‖p‖ ^ 2 * ht a p ^ 2 := by
  have := norm_pos_iff.2 hp
  rw [ht, div_pow, sq_abs]; field_simp

noncomputable def azim (b c p : E) : ℝ := Complex.arg ⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩

lemma az_azim (h : Frame a b c) {p : E} (hp : p ≠ 0) : Az a b c p (azim b c p) := by
  set z := ht a p with hz
  set w : ℂ := ⟨⟪p, b⟫_ℝ, ⟪p, c⟫_ℝ⟩ with hw
  have b1 : ⟪p, b⟫_ℝ = ‖w‖ * Real.cos (azim b c p) := (Complex.norm_mul_cos_arg w).symm
  have c1 : ⟪p, c⟫_ℝ = ‖w‖ * Real.sin (azim b c p) := (Complex.norm_mul_sin_arg w).symm
  have sq := norm_sq' h p
  have r2 : ‖w‖ ^ 2 = (1 - z ^ 2) * ‖p‖ ^ 2 := by
    have := Real.sin_sq_add_cos_sq (azim b c p)
    have : ‖w‖ ^ 2 = ⟪p, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2 := by
      rw [b1, c1]; linear_combination -‖w‖ ^ 2 * this
    rw [ht_sq hp] at sq
    rw [this]; linarith
  intro t
  rw [inner_at, b1, c1, Real.cos_sub, ← hz]
  linear_combination (Real.cos t * Real.cos (azim b c p) + Real.sin t * Real.sin (azim b c p)) ^ 2 * r2

lemma measurable_azim : Measurable (azim b c) := by
  have : Measurable fun p : E => (⟪p, b⟫_ℝ : ℂ) + (⟪p, c⟫_ℝ : ℂ) * Complex.I := by fun_prop
  have h := Complex.measurable_arg.comp this
  convert h using 1
  ext p
  simp only [Function.comp, azim]
  congr 1
  apply Complex.ext <;> simp

/-- **The mean over height and azimuth.** -/
theorem polar (h : Frame a b c) {A : Set E} (mA : MeasurableSet A) {P : Set (ℝ × ℝ)} (mP : MeasurableSet P)
    (per : ∀ z u, (z, u + Real.pi) ∈ P ↔ (z, u) ∈ P)
    (char : ∀ p ≠ 0, ∀ α, Az a b c p α → (p ∈ A ↔ (ht a p, α) ∈ P)) :
    ENNReal.ofReal Real.pi * dir A = ∫⁻ u in Ioc 0 Real.pi, volume {z | z ∈ Icc 0 1 ∧ (z, u) ∈ P} := by
  have hne : ∀ᵐ p ∂dir, p ≠ 0 := TakeOver.dir_ac.ae_le (Measure.ae_ne volume 0)
  let Q : Set (E × ℝ) := {q | (ht a q.1, q.2 - azim b c q.1) ∈ P}
  have mQ : MeasurableSet Q := by
    have : Measurable fun q : E × ℝ => (ht a q.1, q.2 - azim b c q.1) :=
      ((measurable_ht a).comp measurable_fst).prodMk (measurable_snd.sub (measurable_azim.comp measurable_fst))
    exact this mP
  have e : ∀ τ : ℝ, dir ((fun p => (p, τ)) ⁻¹' Q) = dir A := by
    intro τ
    rw [← (dir_preserving (refl (at' b c (τ / 2)))).measure_preimage mA.nullMeasurableSet]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hne] with p hp
    have n : ‖refl (at' b c (τ / 2)) p‖ = ‖p‖ := LinearIsometryEquiv.norm_map _ _
    have hh : ht a (refl (at' b c (τ / 2)) p) = ht a p := by unfold ht; rw [n, inner_refl_pole h]
    have hr : refl (at' b c (τ / 2)) p ≠ 0 := by rw [← norm_ne_zero_iff, n]; exact norm_ne_zero_iff.2 hp
    have := char _ hr (τ - azim b c p) (fun t => by
      rw [inner_refl_at h, neg_sq, az_azim h hp, n, hh,
        show τ - t - azim b c p = -(t - (τ - azim b c p)) by ring, Real.cos_neg])
    rw [hh] at this
    exact this.symm
  let G : ℝ → ℝ≥0∞ := fun z => volume.restrict (Ioc 0 Real.pi) {u | (z, u) ∈ P}
  have mG : Measurable G := measurable_measure_prodMk_left mP
  have h1 := Measure.prod_apply (μ := dir) (ν := volume.restrict (Ioc 0 Real.pi)) mQ
  have h2 := Measure.prod_apply_symm (μ := dir) (ν := volume.restrict (Ioc 0 Real.pi)) mQ
  rw [h1] at h2
  simp only [e, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero] at h2
  rw [mul_comm, ← h2]
  have e2 : ∀ p : E, volume.restrict (Ioc 0 Real.pi) (Prod.mk p ⁻¹' Q) = G (ht a p) := fun p =>
    vol_shift (P := {u | (ht a p, u) ∈ P}) (measurable_prodMk_left mP) (fun u => per _ _) (azim b c p)
  simp only [e2]
  rw [← lintegral_map mG (measurable_ht a), map_ht h.na]
  have h3 := Measure.prod_apply (μ := volume.restrict (Icc (0:ℝ) 1)) (ν := volume.restrict (Ioc 0 Real.pi)) mP
  have h4 := Measure.prod_apply_symm (μ := volume.restrict (Icc (0:ℝ) 1)) (ν := volume.restrict (Ioc 0 Real.pi)) mP
  refine (h3.symm.trans h4).trans (lintegral_congr fun u => ?_)
  rw [Measure.restrict_apply (measurable_prodMk_right mP), inter_comm]; rfl

/-- `(√3)⁻¹ < z`, and `z` at most `L u` higher. -/
theorem polar_len (h : Frame a b c) {A : Set E} (mA : MeasurableSet A) {L : ℝ → ℝ} (cL : Continuous L)
    (pL : ∀ u, L (u + Real.pi) = L u) (L0 : ∀ u, 0 ≤ L u) (L1 : ∀ u, z1 + L u ≤ 1)
    (char : ∀ p ≠ 0, ∀ α, Az a b c p α → (p ∈ A ↔ z1 < ht a p ∧ ht a p < z1 + L α)) :
    Real.pi * dir.real A = ∫ u in (0:ℝ)..Real.pi, L u := by
  have hπ := Real.pi_pos
  have mP : MeasurableSet {q : ℝ × ℝ | z1 < q.1 ∧ q.1 < z1 + L q.2} := by
    rw [ofPred_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_lt (by fun_prop) (by fun_prop))
  have H := polar h mA (P := {q | z1 < q.1 ∧ q.1 < z1 + L q.2}) mP
    (fun z u => by simp only [mem_ofPred_eq, pL]) char
  have e : ∀ u, volume {z | z ∈ Icc 0 1 ∧ (z, u) ∈ {q : ℝ × ℝ | z1 < q.1 ∧ q.1 < z1 + L q.2}} = ENNReal.ofReal (L u) := by
    intro u
    have : {z | z ∈ Icc 0 1 ∧ (z, u) ∈ {q : ℝ × ℝ | z1 < q.1 ∧ q.1 < z1 + L q.2}} = Ioo z1 (z1 + L u) := by
      ext z
      simp only [mem_ofPred_eq, mem_Icc, mem_Ioo, and_iff_right_iff_imp]
      intro hz
      exact ⟨(z1_pos.trans hz.1).le, hz.2.le.trans (L1 u)⟩
    rw [this, Real.volume_Ioo, add_sub_cancel_left]
  simp only [e] at H
  rw [← ofReal_integral_eq_lintegral_ofReal cL.integrableOn_Ioc (.of_forall L0)] at H
  have := congrArg ENNReal.toReal H
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hπ.le, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ioc fun u _ => L0 u), ← intervalIntegral.integral_of_le hπ.le] at this

/-! ### The height at which two orthogonal rays are candidates -/

/-- `√(1 - 1/(3 cos² u)) - 1/√3`, continued by 0 where `cos² u ≤ 1/2`. -/
noncomputable def kk (u : ℝ) : ℝ := √(1 - 1 / (3 * max (Real.cos u ^ 2) (1 / 2))) - z1

lemma kk_mono {u v : ℝ} (h : Real.cos u ^ 2 ≤ Real.cos v ^ 2) : kk u ≤ kk v := by
  unfold kk
  have p : (0:ℝ) < max (Real.cos u ^ 2) (1 / 2) := lt_max_of_lt_right (by norm_num)
  gcongr

lemma root_third : √(1 - 1 / (3 * (1 / 2)) : ℝ) = z1 := by
  rw [show (1 - 1 / (3 * (1 / 2)) : ℝ) = z1 ^ 2 by rw [z1_sq]; norm_num, Real.sqrt_sq z1_pos.le]

lemma kk_zero {u : ℝ} (h : Real.cos u ^ 2 ≤ 1 / 2) : kk u = 0 := by
  unfold kk; rw [max_eq_right h, root_third, sub_self]

lemma kk_nonneg (u : ℝ) : 0 ≤ kk u := by
  unfold kk
  rw [sub_nonneg, ← root_third]
  gcongr; exact le_max_right _ _

lemma kk_le (u : ℝ) : z1 + kk u ≤ 1 := by
  unfold kk
  rw [add_sub_cancel]
  refine Real.sqrt_le_one.2 ?_
  have : 0 ≤ 1 / (3 * max (Real.cos u ^ 2) (1 / 2)) := by positivity
  linarith

lemma continuous_kk : Continuous kk := by
  unfold kk
  refine (Real.continuous_sqrt.comp ?_).sub continuous_const
  refine continuous_const.sub (Continuous.div continuous_const (by fun_prop) fun u => ?_)
  have p : (0:ℝ) < max (Real.cos u ^ 2) (1 / 2) := lt_max_of_lt_right (by norm_num)
  positivity

lemma kk_per (u : ℝ) : kk (u + Real.pi) = kk u := by unfold kk; rw [Real.cos_add_pi, neg_sq]
lemma kk_neg (u : ℝ) : kk (-u) = kk u := by unfold kk; rw [Real.cos_neg]

/-- `a` is a candidate. -/
lemma cand_pole {p : E} (hp : p ≠ 0) : Cand p a ↔ z1 < ht a p := by
  have n := norm_pos_iff.2 hp
  have h0 : 0 ≤ ht a p := by unfold ht; positivity
  unfold Cand
  rw [ht_sq hp, ← pow_lt_pow_iff_left₀ z1_pos.le h0 two_ne_zero, z1_sq]
  have : (0:ℝ) < ‖p‖ ^ 2 := by positivity
  constructor
  · intro h
    by_contra hc
    nlinarith
  · intro h; nlinarith

/-- A ray at the azimuth `t`, when `a` is a candidate. -/
lemma cand_at (ha : ‖a‖ = 1) {p : E} (hp : p ≠ 0) {α : ℝ} (hα : Az a b c p α) (t : ℝ) (h1 : z1 < ht a p) :
    Cand p (at' b c t) ↔ ht a p < z1 + kk (t - α) := by
  have n := norm_pos_iff.2 hp
  obtain ⟨h0, h2⟩ := ht_mem ha p
  have n2 : (0:ℝ) < ‖p‖ ^ 2 := by positivity
  have hz := (pow_lt_pow_iff_left₀ z1_pos.le h0 two_ne_zero).2 h1
  rw [z1_sq] at hz
  unfold Cand kk
  rw [hα t, add_sub_cancel, show 3 * (‖p‖ ^ 2 * ((1 - ht a p ^ 2) * Real.cos (t - α) ^ 2)) =
    ‖p‖ ^ 2 * (3 * ((1 - ht a p ^ 2) * Real.cos (t - α) ^ 2)) by ring, lt_mul_iff_one_lt_right n2]
  generalize ht a p = z at *
  have C0 := sq_nonneg (Real.cos (t - α))
  generalize Real.cos (t - α) ^ 2 = C at *
  rcases le_or_gt C (1 / 2) with hC | hC
  · rw [max_eq_right hC, root_third]
    refine ⟨fun h => ?_, fun h => absurd h1 (not_lt.2 h.le)⟩
    nlinarith
  · rw [max_eq_left hC.le, Real.lt_sqrt h0]
    have p3 : 0 < 3 * C := by linarith
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ p3]
    constructor <;> intro h <;> nlinarith

lemma measurable_cand (y : E) : MeasurableSet {p | Cand p y} := measurableSet_lt (by fun_prop) (by fun_prop)

/-! ### The events -/

/-- `h₀` for orthogonal rays. -/
theorem pair_real (h : Frame a b c) (t : ℝ) :
    Real.pi * dir.real {p | Cand p a ∧ Cand p (at' b c t)} = ∫ u in (0:ℝ)..Real.pi, kk (t - u) := by
  refine polar_len h ((measurable_cand a).inter (measurable_cand _)) (continuous_kk.comp (by fun_prop)) (fun u => ?_)
    (fun u => kk_nonneg _) (fun u => kk_le _) fun p hp α hα => ?_
  · rw [← kk_per (t - (u + Real.pi))]; congr 1; ring
  · show Cand p a ∧ _ ↔ _
    rw [cand_pole hp]
    exact and_congr_right fun h1 => cand_at h.na hp hα t h1

/-- The marks: the highest of the `kk`. -/
noncomputable def sup' (Θ : Finset ℝ) (h : Θ.Nonempty) (u : ℝ) : ℝ := Θ.sup' h fun t => kk (t - u)

/-- The event of a candidate, a candidate mate and a candidate mark at one of the azimuths `Θ`. -/
theorem both_real (h : Frame a b c) (Θ : Finset ℝ) (ne : Θ.Nonempty) :
    Real.pi * dir.real {p | Cand p a ∧ (Cand p b ∨ Cand p c) ∧ ∃ t ∈ Θ, Cand p (at' b c t)} =
      ∫ u in (0:ℝ)..Real.pi, min (max (kk (0 - u)) (kk (Real.pi / 2 - u))) (sup' Θ ne u) := by
  have cs : Continuous (sup' Θ ne) :=
    Continuous.finset_sup'_apply _ fun t _ => continuous_kk.comp (by fun_prop)
  have ps : ∀ t u, kk (t - (u + Real.pi)) = kk (t - u) := fun t u => by
    rw [← kk_per (t - (u + Real.pi))]; congr 1; ring
  have m : MeasurableSet {p : E | Cand p a ∧ (Cand p b ∨ Cand p c) ∧ ∃ t ∈ Θ, Cand p (at' b c t)} := by
    refine (measurable_cand a).inter (((measurable_cand b).union (measurable_cand c)).inter ?_)
    have : {p : E | ∃ t ∈ Θ, Cand p (at' b c t)} = ⋃ t ∈ Θ, {p | Cand p (at' b c t)} := by ext; simp
    change MeasurableSet {p : E | ∃ t ∈ Θ, Cand p (at' b c t)}
    rw [this]
    exact Finset.measurableSet_biUnion _ fun t _ => measurable_cand _
  refine polar_len h m (((continuous_kk.comp (by fun_prop)).max (continuous_kk.comp (by fun_prop))).min cs) (fun u => ?_)
    (fun u => ?_) (fun u => ?_) fun p hp α hα => ?_
  · simp only [sup', ps]
  · obtain ⟨t, ht⟩ := ne
    exact le_min (le_max_of_le_left (kk_nonneg _)) ((kk_nonneg _).trans (Finset.le_sup' (fun t => kk (t - u)) ht))
  · have : max (kk (0 - u)) (kk (Real.pi / 2 - u)) ≤ 1 - z1 :=
      max_le (by linarith [kk_le (0 - u)]) (by linarith [kk_le (Real.pi / 2 - u)])
    linarith [min_le_left (max (kk (0 - u)) (kk (Real.pi / 2 - u))) (sup' Θ ne u)]
  · show Cand p a ∧ _ ↔ _
    rw [cand_pole hp]
    refine and_congr_right fun h1 => ?_
    have c1 := cand_at h.na hp hα 0 h1
    have c2 := cand_at h.na hp hα (Real.pi / 2) h1
    have e1 : at' b c 0 = b := by simp [at']
    have e2 : at' b c (Real.pi / 2) = c := by simp [at']
    rw [e1] at c1; rw [e2] at c2
    rw [c1, c2, ← sub_lt_iff_lt_add', ← sub_lt_iff_lt_add', ← sub_lt_iff_lt_add', lt_min_iff, lt_max_iff, sup',
      Finset.lt_sup'_iff]
    refine and_congr_right fun _ => exists_congr fun t => and_congr_right fun _ => ?_
    rw [cand_at h.na hp hα t h1, sub_lt_iff_lt_add']

end TwoAverages
