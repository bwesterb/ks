import EveryDirection.Counts
import EveryDirection.Fourteen

/-!
# Every direction works through fourteen bases (math-model 039e): the main theorems

All definitions and statements are in `Statement.lean`.  Here: the eigenvector form of (3), the table, the radius version,
clusters, the main theorem.  Elsewhere: `sameCost`, `generalRule`, `matrixForm` (`Quadratic.lean`), `islandArea`,
`throughout` (`Cells.lean`), `everyDirectionAvoiding` (`Fourteen.lean`).
-/

open MeasureTheory Set
open Polygon PatternRule
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands Exchange

namespace EveryDirection

open StarBases (gap g c45 un norm_un)
open OverlapIslands (c45_bounds)

variable {V : Type} {x : V → E} {T Q : Finset (Finset V)}

/-! ### The best direction -/

/-- `form P Z` as a continuous linear map. -/
noncomputable def formL (P Z : Finset E) : E →L[ℝ] E :=
  ∑ y ∈ P, (‖y‖ ^ 2)⁻¹ • (innerSL ℝ y).smulRight y - ∑ z ∈ Z, (‖z‖ ^ 2)⁻¹ • (innerSL ℝ z).smulRight z

lemma formL_apply (P Z : Finset E) (v : E) : formL P Z v = form P Z v := by
  unfold formL form
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_smul]
  congr 1 <;> exact Finset.sum_congr rfl fun y _ => by rw [div_eq_inv_mul]

lemma form_inner (P Z : Finset E) (v w : E) : ⟪form P Z v, w⟫_ℝ =
    ∑ y ∈ P, ⟪y, v⟫_ℝ * ⟪y, w⟫_ℝ / ‖y‖ ^ 2 - ∑ z ∈ Z, ⟪z, v⟫_ℝ * ⟪z, w⟫_ℝ / ‖z‖ ^ 2 := by
  unfold form
  rw [inner_sub_left, sum_inner, sum_inner]
  congr 1 <;> exact Finset.sum_congr rfl fun y _ => by rw [inner_smul_left]; simp; ring

lemma form_unit (P Z : Finset E) {p : E} (hp : ‖p‖ = 1) : ⟪form P Z p, p⟫_ℝ = ∑ y ∈ P, cs p y - ∑ z ∈ Z, cs p z := by
  rw [form_inner]
  congr 1 <;> exact Finset.sum_congr rfl fun y _ => by unfold cs; rw [hp, real_inner_comm]; ring

theorem bestDirection : BestDirection := by
  intro P Z hP hZ
  have sa : IsSelfAdjoint (formL P Z) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro v w
    show ⟪formL P Z v, w⟫_ℝ = ⟪v, formL P Z w⟫_ℝ
    rw [formL_apply, formL_apply, form_inner, real_inner_comm, form_inner]
    congr 1 <;> exact Finset.sum_congr rfl fun y _ => by ring
  have ne : (Metric.sphere (0:E) 1).Nonempty := ⟨EuclideanSpace.single 0 1, by simp⟩
  have cont : Continuous fun v : E => ⟪formL P Z v, v⟫_ℝ := by fun_prop
  obtain ⟨p, hp, hmax⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn ne cont.continuousOn
  have np : ‖p‖ = 1 := by simpa using hp
  have p0 : p ≠ 0 := by rintro rfl; simp at np
  have ev := sa.hasEigenvector_of_isMaxOn p0 (by rw [np]; exact hmax)
  set μ : ℝ := (⨆ v : { v : E // v ≠ 0 }, (formL P Z).rayleighQuotient v : ℝ)
  have e : form P Z p = μ • p := by rw [← formL_apply]; exact ev.apply_eq_smul
  have eμ : ∑ y ∈ P, cs p y - ∑ z ∈ Z, cs p z = μ := by
    rw [← form_unit P Z np, e, inner_smul_left, real_inner_self_eq_norm_sq, np]; simp
  refine ⟨μ, p, np, e, fun p' hp' => ?_, fun {V} x T Q h hQ => ?_⟩
  · have : ⟪formL P Z p', p'⟫_ℝ ≤ ⟪formL P Z p, p⟫_ℝ := hmax (show p' ∈ Metric.sphere (0:E) 1 by simpa using hp')
    rw [formL_apply, formL_apply, form_unit P Z hp', form_unit P Z np, eμ] at this
    exact this
  · have r := generalRule x T Q P Z h hQ hP hZ p np
    refine le_trans (le_of_eq ?_) r
    rw [← eμ]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul]
    ring

/-! ### Counts -/

theorem table : Table := by
  obtain ⟨c1, c2⟩ := c45_bounds
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine row_of (.inr ⟨5, rfl, ?_, ?_⟩) (.inr ⟨18, rfl, ?_, ?_⟩) (.inr ⟨8, rfl, ?_, ?_⟩) (.inr ⟨3, rfl, ?_, ?_⟩) <;>
      (try unfold StarBases.g) <;> (try unfold ca) <;> (try unfold cb) <;> norm_num <;> linarith
  · refine row_of (.inr ⟨3, rfl, ?_, ?_⟩) (.inr ⟨14, rfl, ?_, ?_⟩) (.inr ⟨5, rfl, ?_, ?_⟩) (.inr ⟨1, rfl, ?_, ?_⟩) <;>
      (try unfold StarBases.g) <;> (try unfold ca) <;> (try unfold cb) <;> norm_num <;> linarith
  · refine row_of (.inr ⟨1, rfl, ?_, ?_⟩) (.inr ⟨10, rfl, ?_, ?_⟩) (.inr ⟨3, rfl, ?_, ?_⟩) (.inl rfl) <;>
      (try unfold StarBases.g) <;> (try unfold ca) <;> (try unfold cb) <;> norm_num <;> linarith
  · have r : Row 14 0 7 2 0 := by
      refine row_of (.inl rfl) (.inr ⟨6, rfl, ?_, ?_⟩) (.inr ⟨1, rfl, ?_, ?_⟩) (.inl rfl) <;>
        (try unfold StarBases.g) <;> (try unfold ca) <;> (try unfold cb) <;> norm_num <;> linarith
    intro V x T Q h hQ hn
    obtain ⟨-, r2, r3, r4⟩ := r x T Q h hQ hn
    refine ⟨fun y hy => ?_, r2, r3, r4⟩
    by_contra hN
    have a := everyDirectionAvoiding x T Q h hQ hn y hy
    have b := region_area h Q {y} ∅
    rw [show (good x T Q {y} ∅).ncard = 0 by omega] at b
    norm_num at b; linarith
  · refine row_of (.inl rfl) (.inr ⟨2, rfl, ?_, ?_⟩) (.inl rfl) (.inl rfl) <;>
      (try unfold StarBases.g) <;> (try unfold ca) <;> (try unfold cb) <;> norm_num <;> linarith

lemma triples_empty : Triples x ∅ := fun _ h => by simp at h

theorem twelveBasis : TwelveBasis := by
  intro V x T h hT t ht
  refine ⟨fun v hv => ?_, fun v hv w hw hne => ?_⟩
  · have := (table.2.1 x T ∅ h triples_empty (by simpa using hT)).1 (x v) (h.ne_zero v)
    refine this.trans (ncard_le_ncard ?_ ((isl_finite h).subset fun _ hI => hI.1))
    rintro I ⟨hI, pos⟩
    refine ⟨hI, fun q hq => ?_⟩
    have : (I ∩ region x T ∅ {x v} ∅).Nonempty := by
      by_contra hn; rw [not_nonempty_iff_eq_empty.1 hn] at pos; simp at pos
    obtain ⟨r, hr, hr'⟩ := this
    exact ((throughout x T h I hI q hq r hr).2.2 v ⟨t, ht, hv⟩).1.2 (hr'.2.2.1 (x v) (by simp))
  · rw [disjoint_left]
    rintro I ⟨hI, h1⟩ ⟨-, h2⟩
    obtain ⟨p, hp, rfl⟩ := hI
    have m := Islands.mem_island hp
    exact StarBases.near_not_orth (h.ne_zero v) (h.ne_zero w) (h1 p m) (h2 p m) ((h.triples t ht).isClique hv hw hne).2

lemma nonempty_of_pos {A : Set E} {f : E → ℝ} (h : 0 < ∫ q in A, f q ∂dir) : A.Nonempty := by
  by_contra hn; rw [not_nonempty_iff_eq_empty.1 hn] at h; simp at h

theorem oneAndZero : OneAndZero := by
  intro V x T Q h hQ y z hy hz
  obtain ⟨c1, c2⟩ := c45_bounds
  refine ⟨fun hn hk => ?_, fun hn hk => ?_⟩
  · obtain ⟨p, -, hm⟩ := mass_pair h hQ hn hy hz hk (ρ := 0.63196) (by norm_num) (by norm_num)
    refine nonempty_of_pos (lt_of_lt_of_le ?_ hm)
    unfold cb StarBases.g; push_cast; linarith
  · obtain ⟨p, -, hm⟩ := mass_pair h hQ hn hy hz hk (ρ := 0.85958) (by norm_num) (by norm_num)
    refine nonempty_of_pos (lt_of_lt_of_le ?_ hm)
    unfold cb StarBases.g; push_cast; linarith

/-- A selected ray excludes all rays orthogonal to it. -/
lemma far_of_near {q y z : E} (hy : y ≠ 0) (hz : z ≠ 0) (o : ⟪y, z⟫_ℝ = 0) (h : Near q y) : Far q z := by
  have b := StarBases.bessel_two (un y) (un z) (norm_un hy) (norm_un hz) (StarBases.inner_un o) q
  have ny := norm_pos_iff.2 hy
  have nz := norm_pos_iff.2 hz
  unfold un at b
  rw [inner_smul_right, inner_smul_right, mul_pow, mul_pow] at b
  have h' : ‖q‖ ^ 2 / 2 < ‖y‖⁻¹ ^ 2 * ⟪q, y⟫_ℝ ^ 2 := by
    unfold Near at h
    rw [inv_pow, inv_mul_eq_div, lt_div_iff₀ (by positivity)]; linarith
  have : ‖z‖⁻¹ ^ 2 * ⟪q, z⟫_ℝ ^ 2 < ‖q‖ ^ 2 / 2 := by linarith
  rw [inv_pow, inv_mul_eq_div, div_lt_iff₀ (by positivity)] at this
  unfold Far; linarith

theorem freeZeros : FreeZeros := fun _ _ _ _ hy _ hq _ hz o => far_of_near hy hz o (hq.2.2.1 _ (by simp))

/-! ### Radius and clusters -/

theorem radius : Radius := by
  intro V x T Q h hQ p hp d d0 d1
  have mR := measurable_region x T Q ∅ ∅
  have mC := measurable_capT d p
  have iw := wt_int hp
  have e : {q ∈ region x T Q ∅ ∅ | d * ‖q‖ < |⟪q, p⟫_ℝ|} = region x T Q ∅ ∅ ∩ capT d p := by
    ext q
    have : d * ‖q‖ < |⟪q, p⟫_ℝ| ↔ d ^ 2 * ‖q‖ ^ 2 < ⟪q, p⟫_ℝ ^ 2 := by
      rw [← mul_pow, ← sq_abs ⟪q, p⟫_ℝ, sq_lt_sq₀ (by positivity) (abs_nonneg _)]
    exact and_congr_right fun _ => this
  have r := generalRule x T Q ∅ ∅ h hQ (by simp) (by simp) p hp
  rw [Finset.sum_empty, Finset.sum_empty, ← integral_inter_add_sdiff mC iw.integrableOn] at r
  have c : ∫ q in region x T Q ∅ ∅ \ capT d p, wt p q ∂dir ≤ ∫ q in (capT d p)ᶜ, wt p q ∂dir :=
    setIntegral_mono_set iw.integrableOn (.of_forall fun q => wt_nonneg p q) (Filter.Eventually.of_forall fun q hq => hq.2)
  have t := integral_add_compl mC iw
  rw [(top_wt hp d0 d1).1, (sameCost p hp).1] at t
  rw [e]; linarith

/-- Lines at a sum of angles below 45 degrees. -/
lemma near_of_ang {q p y : E} (hq : q ≠ 0) (hy : y ≠ 0) (h : ang q p + ang p y < Real.pi / 4) : Near q y := by
  have hπ := Real.pi_pos
  have sign : ∀ v w : E, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ InnerProductGeometry.angle (σ • v) w = ang v w := by
    intro v w
    rcases le_or_gt 0 ⟪v, w⟫_ℝ with k | k
    · exact ⟨1, .inl rfl, by rw [one_smul]; unfold ang InnerProductGeometry.angle; rw [abs_of_nonneg k]⟩
    · refine ⟨-1, .inr rfl, ?_⟩
      unfold ang InnerProductGeometry.angle
      rw [inner_smul_left, norm_smul, abs_of_neg k]; simp
  obtain ⟨σ, hσ, e1⟩ := sign q p
  obtain ⟨τ, hτ, e2⟩ := sign y p
  have e2' : InnerProductGeometry.angle p (τ • y) = ang p y := by
    rw [InnerProductGeometry.angle_comm, e2]; unfold ang; rw [real_inner_comm, mul_comm]
  have t := InnerProductGeometry.angle_le_angle_add_angle (σ • q) p (τ • y)
  rw [e1, e2'] at t
  have lt : InnerProductGeometry.angle (σ • q) (τ • y) < Real.pi / 4 := by linarith
  have c := Real.cos_lt_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _) (by linarith) lt
  have nq := norm_pos_iff.2 hq
  have ny := norm_pos_iff.2 hy
  have n1 : ‖σ • q‖ = ‖q‖ := by rcases hσ with rfl | rfl <;> simp
  have n2 : ‖τ • y‖ = ‖y‖ := by rcases hτ with rfl | rfl <;> simp
  rw [InnerProductGeometry.cos_angle, n1, n2, lt_div_iff₀ (by positivity), Real.cos_pi_div_four] at c
  have s : ⟪σ • q, τ • y⟫_ℝ ^ 2 = ⟪q, y⟫_ℝ ^ 2 := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp
  have := pow_lt_pow_left₀ c (by positivity) two_ne_zero
  rw [s, mul_pow, div_pow, Real.sq_sqrt (by norm_num), mul_pow] at this
  unfold Near; linarith

/-- `cos θ` from `cos (θ/16)`. -/
lemma cos_upper {θ u : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hu : 1 - (θ / 16) ^ 2 / 2 + (θ / 16) ^ 4 * (5 / 96) ≤ u) :
    Real.cos θ ≤ 2 * (2 * (2 * (2 * u ^ 2 - 1) ^ 2 - 1) ^ 2 - 1) ^ 2 - 1 := by
  have hπ := Real.pi_gt_three
  have b := (abs_le.1 (Real.cos_bound (x := θ / 16) (by rw [abs_of_nonneg (by positivity)]; linarith))).2
  rw [abs_of_nonneg (show 0 ≤ θ / 16 by positivity)] at b
  have step : ∀ {t v : ℝ}, 0 ≤ t → t ≤ 1 → Real.cos t ≤ v → Real.cos (2 * t) ≤ 2 * v ^ 2 - 1 := by
    intro t v t0 t1 hv
    have : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [Real.cos_two_mul]
    linarith [pow_le_pow_left₀ this hv 2]
  have s1 := step (t := θ / 16) (by linarith) (by linarith) (show Real.cos (θ / 16) ≤ u by linarith)
  have s2 := step (by linarith) (by linarith) s1
  have s3 := step (by linarith) (by linarith) s2
  have s4 := step (by linarith) (by linarith) s3
  rwa [show 2 * (2 * (2 * (2 * (θ / 16)))) = θ by ring] at s4

lemma arccos_lt {B θ w : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) (hw : Real.cos θ ≤ w) (w0 : 0 ≤ w) (hB : w ^ 3 < B) :
    Real.arccos (B ^ (1 / 3 : ℝ)) < θ := by
  have hπ := Real.pi_gt_three
  have B0 : 0 ≤ B := (pow_nonneg w0 3).trans hB.le
  have lt : w < B ^ (1 / 3 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg B0 _) ?_
    rw [← Real.rpow_natCast (B ^ (1 / 3 : ℝ)), ← Real.rpow_mul B0]; norm_num; exact hB
  by_contra hn
  push Not at hn
  rcases le_or_gt (B ^ (1 / 3 : ℝ)) 1 with k | k
  · have := Real.cos_le_cos_of_nonneg_of_le_pi h0.le (Real.arccos_le_pi _) hn
    rw [Real.cos_arccos (by linarith) k] at this; linarith
  · rw [Real.arccos_of_one_le k.le] at hn; linarith

lemma room (C : Finset E) (p : E) {α : ℝ} (hα : α < Real.pi / 2) (h : ∀ y ∈ C, ang p y + α < Real.pi / 4) :
    ∃ φ, α < φ ∧ φ < Real.pi / 2 ∧ ∀ y ∈ C, ang p y + φ < Real.pi / 4 := by
  induction C using Finset.induction_on with
  | empty => obtain ⟨φ, h1, h2⟩ := exists_between hα; exact ⟨φ, h1, h2, by simp⟩
  | insert y C _ ih =>
    obtain ⟨φ, h1, h2, h3⟩ := ih fun z hz => h z (Finset.mem_insert_of_mem hz)
    have hy := h y (Finset.mem_insert_self _ _)
    obtain ⟨ψ, k1, k2⟩ := exists_between (show α < min φ (Real.pi / 4 - ang p y) from lt_min h1 (by linarith))
    have k3 := k2.trans_le (min_le_left _ _)
    have k4 := k2.trans_le (min_le_right _ _)
    refine ⟨ψ, k1, by linarith, fun z hz => ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · linarith
    · linarith [h3 z hz]

theorem clusters : Clusters := by
  obtain ⟨c1, c2⟩ := c45_bounds
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V x T Q h hQ hn p hp C hC
    have cost := cost_le (T := T) (Q := Q) hn
    set B := 2 - ((T.card : ℝ) + Q.card) * g with hB
    have B0 : 0 < B := by
      have : (16:ℝ) * g < 2 := by unfold StarBases.g; linarith
      push_cast at cost; linarith
    set β := B ^ (1 / 3 : ℝ) with hβ
    have β0 : 0 < β := Real.rpow_pos_of_pos B0 _
    have β3 : β ^ 3 = B := by rw [hβ, ← Real.rpow_natCast, ← Real.rpow_mul B0.le]; norm_num
    obtain ⟨φ, f1, f2, f3⟩ := room C p (Real.arccos_lt_pi_div_two.2 β0) fun y hy => (hC y hy).2
    have φ0 : 0 ≤ φ := (Real.arccos_nonneg _).trans f1.le
    have d0 : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, f2.le⟩
    have dβ : Real.cos φ < β := by
      rcases le_or_gt β 1 with k | k
      · have := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg β) (by linarith) f1
        rwa [Real.cos_arccos (by linarith) k] at this
      · exact (Real.cos_le_one φ).trans_lt k
    have r := radius x T Q h hQ (un p) (norm_un hp) (Real.cos φ) d0 (Real.cos_le_one φ)
    have pos : 0 < B - Real.cos φ ^ 3 := by rw [← β3]; linarith [pow_lt_pow_left₀ dβ d0 (three_ne_zero)]
    obtain ⟨q, hq, hd⟩ := nonempty_of_pos (pos.trans_le r)
    have q0 := single_ne h hq.1
    have nq := norm_pos_iff.2 q0
    have np := norm_pos_iff.2 hp
    refine ⟨q, hq.1, hq.2.1, fun y hy => near_of_ang q0 (hC y hy).1 (p := p) ?_, by simp⟩
    have a : ang q p ≤ φ := by
      unfold ang
      rw [← Real.arccos_cos φ0 (by linarith)]
      refine Real.arccos_le_arccos ?_
      rw [le_div_iff₀ (by positivity)]
      unfold un at hd
      rw [inner_smul_right, abs_mul, abs_inv, abs_norm, inv_mul_eq_div, lt_div_iff₀ np] at hd
      linarith
    linarith [f3 y hy]
  · have hπ : (0:ℝ) < 29.19 / 180 * Real.pi := by positivity
    refine arccos_lt (w := 0.87304) hπ (by linarith) ?_ (by norm_num) ?_
    · refine (cos_upper (u := 0.9994932205) hπ.le (by linarith) ?_).trans (by norm_num)
      nlinarith [pow_le_pow_left₀ (by positivity) (show 29.19 / 180 * Real.pi / 16 ≤ 0.0318414 by linarith) 4,
        pow_le_pow_left₀ (by norm_num) (show 0.0318413 ≤ 29.19 / 180 * Real.pi / 16 by linarith) 2]
    · unfold StarBases.g; norm_num; linarith
  · have hπ : (0:ℝ) < 35.28 / 180 * Real.pi := by positivity
    refine arccos_lt (w := 0.81638) hπ (by linarith) ?_ (by norm_num) ?_
    · refine (cos_upper (u := 0.99925972) hπ.le (by linarith) ?_).trans (by norm_num)
      nlinarith [pow_le_pow_left₀ (by positivity) (show 35.28 / 180 * Real.pi / 16 ≤ 0.0384846 by linarith) 4,
        pow_le_pow_left₀ (by norm_num) (show 0.0384845 ≤ 35.28 / 180 * Real.pi / 16 by linarith) 2]
    · unfold StarBases.g; norm_num; linarith
  · have hπ : (0:ℝ) < 41.37 / 180 * Real.pi := by positivity
    refine arccos_lt (w := 0.75052) hπ (by linarith) ?_ (by norm_num) ?_
    · refine (cos_upper (u := 0.99898218) hπ.le (by linarith) ?_).trans (by norm_num)
      nlinarith [pow_le_pow_left₀ (by positivity) (show 41.37 / 180 * Real.pi / 16 ≤ 0.0451277 by linarith) 4,
        pow_le_pow_left₀ (by norm_num) (show 0.0451276 ≤ 41.37 / 180 * Real.pi / 16 by linarith) 2]
    · unfold StarBases.g; norm_num; linarith

/-! ### Fourteen bases -/

theorem everyDirectionWorks : EveryDirectionWorks := by
  intro V x T h hT p hp
  have a := everyDirectionAvoiding x T ∅ h triples_empty (by simpa using hT) p hp
  have : (region x T ∅ {p} ∅).Nonempty := by
    by_contra hn; rw [not_nonempty_iff_eq_empty.1 hn] at a; simp at a; linarith
  obtain ⟨q, hq⟩ := this
  exact ⟨q, single_ne h hq.1, hq.2.2.1 p (by simp), hq.1⟩

theorem everyDirectionUncolourable : EveryDirectionUncolourable := fun x T h =>
  everyDirectionWorks x T (noCap_of_uncolourable h)

theorem planeOff : PlaneOff := by
  intro V x T h hT p hp
  obtain ⟨q, q0, hq, c⟩ := everyDirectionWorks x T h hT p hp
  exact ⟨q, q0, fun z hz o => far_of_near hp hz o hq, c⟩

end EveryDirection
