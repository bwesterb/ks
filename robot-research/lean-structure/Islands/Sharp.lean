import Islands.Main

/-!
# `F(k)` is the exact maximum for `k` blockers on every axis (math-model 038, "Optimal placements")
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Islands

open TriangleRules (E)
open StarBases Polygon CapRule Independent
open TenBases (ballMeasure)

/-- **`F(k)` is attained.**  For every orthonormal base `a, b, c` and `k ≥ 1` there are `k` rays orthogonal to
`a`, `k` to `b` and `k` to `c`, such that the directions in the gap and in the sector of `a + b + c` that
are near one of each kind have exactly the share `F(k)`.  So `F(k)` cannot be replaced by a smaller number
in the local bound with equal numbers. -/
def Attained : Prop :=
  ∀ (a b c : E), ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → ⟪a, b⟫_ℝ = 0 → ⟪a, c⟫_ℝ = 0 → ⟪b, c⟫_ℝ = 0 →
    ∀ k : ℕ, 1 ≤ k → ∃ A B C : Finset E, (A.card = k ∧ B.card = k ∧ C.card = k) ∧
      (∀ u ∈ A, u ≠ 0 ∧ ⟪u, a⟫_ℝ = 0) ∧ (∀ u ∈ B, u ≠ 0 ∧ ⟪u, b⟫_ℝ = 0) ∧
      (∀ u ∈ C, u ≠ 0 ∧ ⟪u, c⟫_ℝ = 0) ∧
      sh {p | p ∈ gap a b c ∧ 0 < (⟪a + b + c, a⟫_ℝ * ⟪a + b + c, b⟫_ℝ) * (⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ) ∧
        0 < (⟪a + b + c, a⟫_ℝ * ⟪a + b + c, c⟫_ℝ) * (⟪p, a⟫_ℝ * ⟪p, c⟫_ℝ) ∧ (∃ u ∈ A, Near p u) ∧
        (∃ u ∈ B, Near p u) ∧ ∃ u ∈ C, Near p u} = F k

/-- Slices from below. -/
lemma sh_slices_ge {a b c : E} (h : Frame a b c) {P : Set (ℝ × ℝ)} (mP : MeasurableSet P)
    {w : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hs : 0 ≤ s) (ht' : t ≤ 1) (cw : ContinuousOn w (Icc s t))
    (w0 : ∀ y ∈ Icc s t, 0 ≤ w y) (hP : ∀ q ∈ P, q.2 ∈ Ioo (-Real.pi) Real.pi)
    (hw : ∀ y ∈ Ioo s t, ENNReal.ofReal (w y) ≤ volume (Prod.mk y ⁻¹' P)) :
    1 / (4 * Real.pi) * ∫ y in s..t, w y ≤ sh {p | 0 < ⟪p, a⟫_ℝ ∧ (ht a p, an b c p) ∈ P} := by
  have hπ := Real.pi_pos
  have v : ENNReal.ofReal (∫ y in s..t, w y) ≤ volume (P ∩ Ioo (0:ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (mP.inter (measurableSet_Ioo.prod measurableSet_Ioo)),
      intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal
        ((cw.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun y hy => w0 y (Ioo_subset_Icc_self hy))),
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Ioo s t
    · rw [indicator_of_mem hy]
      exact (hw y hy).trans (measure_mono fun z hz => ⟨hz, ⟨hs.trans_lt hy.1, hy.2.trans_le ht'⟩, hP _ hz⟩)
    · rw [indicator_of_notMem hy]; exact bot_le
  have m := ball_cyl h mP
  rw [sh_eq] at m
  have m2 : ENNReal.ofReal (1 / 3 * ∫ y in s..t, w y) ≤ ENNReal.ofReal (4 / 3 * Real.pi *
      sh {p | 0 < ⟪p, a⟫_ℝ ∧ (ht a p, an b c p) ∈ P}) := by
    rw [m, ENNReal.ofReal_mul (by norm_num)]; gcongr
  have := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (sh_nonneg _))).1 m2
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

/-- The angles: `π/4 + (2j + 1 - k) b`. -/
noncomputable def ang (k : ℕ) (b : ℝ) (j : ℕ) : ℝ := Real.pi / 4 + (2 * (j:ℝ) + 1 - k) * b

/-- The slices. -/
def Str (k : ℕ) (b : ℝ) : Set (ℝ × ℝ) := {q | q.1 ∈ Ioo (1 / √3) (1 / √2) ∧
  q.2 ∈ Ioo (lo q.1) (Real.pi / 2 - lo q.1)} ∩ ⋃ j ∈ Finset.range k, {q | |q.2 - ang k b j| < al q.1}

lemma measurable_Str (k : ℕ) (b : ℝ) : MeasurableSet (Str k b) := by
  have l1 : Measurable fun q : ℝ × ℝ => lo q.1 := measurable_lo.comp measurable_fst
  have l2 : Measurable fun q : ℝ × ℝ => al q.1 := measurable_al.comp measurable_fst
  have m1 : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Ioo (1 / √3) (1 / √2)} := measurable_fst measurableSet_Ioo
  have m2 : MeasurableSet {q : ℝ × ℝ | lo q.1 < q.2} := measurableSet_lt l1 measurable_snd
  have m3 : MeasurableSet {q : ℝ × ℝ | q.2 < Real.pi / 2 - lo q.1} :=
    measurableSet_lt measurable_snd (measurable_const.sub l1)
  exact (m1.inter (m2.inter m3)).inter (Finset.measurableSet_biUnion _ fun u _ =>
    measurableSet_lt (by fun_prop) l2)

/-- **The arcs tile**: every slice has the full length `2 min(w, kβ)`. -/
lemma slice_len {k : ℕ} (hk : 1 ≤ k) {m : ℝ} (hm : 1 / √3 ≤ m) (hm' : m < 1 / √2) (cr : wd m = k * al m) {y : ℝ}
    (hy : y ∈ Ioo (1 / √3) (1 / √2)) :
    ENNReal.ofReal (2 * hh k y) ≤ volume (Prod.mk y ⁻¹' Str k (al m)) := by
  have m0 : 0 < m := s0_pos.trans_le hm
  have y0 : 0 < y := s0_pos.trans hy.1
  have wm : 0 < 1 - 2 * m ^ 2 := by
    have := (sq_lt_sq₀ m0.le (by positivity)).2 hm'
    rw [inv_sqrt_two_sq] at this; linarith
  have b0 : 0 < al m := Real.arctan_pos.2 (Real.sqrt_pos.2 wm)
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have two : ENNReal.ofReal (2 * hh k y) = min (ENNReal.ofReal (2 * wd y)) (ENNReal.ofReal (2 * (k * al y))) := by
    unfold hh; rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_min]
  rw [two]
  rcases lt_or_ge y m with h | h
  · -- below the switch the arcs cover everything
    refine (min_le_left _ _).trans ?_
    have aa : al m < al y := by
      unfold al
      exact Real.arctan_strictMono (Real.sqrt_lt_sqrt wm.le (by nlinarith))
    have ww : wd y ≤ k * al m := by rw [← cr]; unfold wd; linarith [lo_anti y0 h.le]
    rw [show 2 * wd y = (Real.pi / 2 - lo y) - lo y by unfold wd; ring, ← Real.volume_Ioo]
    refine measure_mono fun z hz => ⟨⟨hy, hz⟩, ?_⟩
    have z1 : -(k * al m) < z - Real.pi / 4 := by have := hz.1; unfold wd at ww; linarith
    have z2 : z - Real.pi / 4 < k * al m := by have := hz.2; unfold wd at ww; linarith
    set r := (z - Real.pi / 4 + k * al m) / (2 * al m) with hr
    have e : z - Real.pi / 4 + k * al m = r * (2 * al m) := by rw [hr]; field_simp
    have r0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
    have r1 : r < k := by rw [hr, div_lt_iff₀ (by linarith)]; linarith
    have f1 := Nat.floor_le r0
    have f2 := Nat.lt_floor_add_one r
    refine mem_iUnion₂.2 ⟨⌊r⌋₊, Finset.mem_range.2 ((Nat.floor_lt r0).2 r1), ?_⟩
    have e2 : z - ang k (al m) ⌊r⌋₊ = (2 * (r - ⌊r⌋₊) - 1) * al m := by unfold ang; linear_combination e
    show |z - ang k (al m) ⌊r⌋₊| < al y
    rw [e2, abs_lt]
    constructor <;> nlinarith
  · -- above the switch they are disjoint
    refine (min_le_right _ _).trans ?_
    have aa : al y ≤ al m := al_anti m0.le h
    have ww : k * al m ≤ wd y := by rw [← cr]; unfold wd; linarith [lo_anti m0 h]
    have sub : (⋃ j ∈ Finset.range k, Ioo (ang k (al m) j - al y) (ang k (al m) j + al y)) ⊆
        Prod.mk y ⁻¹' Str k (al m) := by
      intro z hz
      obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
      have hj' : (j:ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hj
      have j0 : (0:ℝ) ≤ j := j.cast_nonneg
      have u1 : (2 * (j:ℝ) + 1 - k) * al m ≤ (k - 1) * al m := mul_le_mul_of_nonneg_right (by linarith) b0.le
      have u2 : -((k - 1) * al m) ≤ (2 * (j:ℝ) + 1 - k) * al m := by
        rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (by linarith) b0.le
      have h1 := hz.1
      have h2 := hz.2
      unfold ang at h1 h2
      unfold wd at ww
      refine ⟨⟨hy, by show lo y < z; linarith, by show z < Real.pi / 2 - lo y; linarith⟩,
        mem_iUnion₂.2 ⟨j, hj, show |z - ang k (al m) j| < al y from abs_lt.2 ⟨?_, ?_⟩⟩⟩
      · show -al y < z - ang k (al m) j; linarith [hz.1]
      · show z - ang k (al m) j < al y; linarith [hz.2]
    refine le_trans (le_of_eq ?_) (measure_mono sub)
    rw [measure_biUnion_finset ?_ fun _ _ => measurableSet_Ioo]
    · simp only [Real.volume_Ioo, show ∀ x : ℝ, x + al y - (x - al y) = 2 * al y from fun x => by ring]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1; ring
    · intro i _ j _ hij
      have key : ∀ i j : ℕ, i < j → Disjoint (Ioo (ang k (al m) i - al y) (ang k (al m) i + al y))
          (Ioo (ang k (al m) j - al y) (ang k (al m) j + al y)) := by
        intro i j hij
        rw [disjoint_left]
        intro z h1 h2
        have : (i:ℝ) + 1 ≤ j := by exact_mod_cast hij
        have h3 := h1.2
        have h4 := h2.1
        unfold ang at h3 h4
        nlinarith [mul_le_mul_of_nonneg_right this b0.le]
      rcases lt_or_gt_of_ne hij with h | h
      · exact key i j h
      · exact (key j i h).symm

/-- The blocker with the angle `φ` between `y` and `z`. -/
noncomputable def vec (y z : E) (φ : ℝ) : E := Real.cos φ • y + Real.sin φ • z

lemma inner_vec (p y z : E) (φ : ℝ) :
    ⟪p, vec y z φ⟫_ℝ = Real.cos φ * ⟪p, y⟫_ℝ + Real.sin φ * ⟪p, z⟫_ℝ := by
  unfold vec; rw [inner_add_right, inner_smul_right, inner_smul_right]

lemma norm_vec {y z : E} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (h : ⟪y, z⟫_ℝ = 0) (φ : ℝ) : ‖vec y z φ‖ = 1 := by
  have : ‖vec y z φ‖ ^ 2 = 1 := by
    unfold vec
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, h, hy, hz]
    simp [Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (vec y z φ)]

/-- Near a blocker of the family between `y` and `z`. -/
def Hit (k : ℕ) (b : ℝ) (y z p : E) : Prop := ∃ j < k, Near p (vec y z (ang k b j))

/-- The part of the sector with `a` largest that the slices describe. -/
def Part (k : ℕ) (β : ℝ) (a b c : E) : Set E := {p | 0 < ⟪p, a⟫_ℝ ∧ (ht a p, an b c p) ∈ Str k β}

lemma measurable_Part (k : ℕ) (β : ℝ) (a b c : E) : MeasurableSet (Part k β a b c) :=
  (measurable_side a).inter (((measurable_ht a).prodMk (measurable_an b c)) (measurable_Str k β))

lemma part_spec {k : ℕ} {β : ℝ} {a b c p : E} (h : Frame a b c) (hp : p ∈ Part k β a b c) :
    (0 < ⟪p, b⟫_ℝ ∧ ⟪p, b⟫_ℝ < ⟪p, a⟫_ℝ) ∧ (0 < ⟪p, c⟫_ℝ ∧ ⟪p, c⟫_ℝ < ⟪p, a⟫_ℝ) ∧
      2 * ⟪p, a⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 ∧ Hit k β b c p := by
  obtain ⟨h1, ⟨q1, l1, l2⟩, hU⟩ := hp
  obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hU
  replace hz : |an b c p - ang k β j| < al (ht a p) := hz
  replace l1 : lo (ht a p) < an b c p := l1
  replace l2 : an b c p < Real.pi / 2 - lo (ht a p) := l2
  replace q1 : ht a p ∈ Ioo (1 / √3) (1 / √2) := q1
  have hπ := Real.pi_pos
  have p0 : p ≠ 0 := by rintro rfl; simp at h1
  have np := norm_pos_iff.2 p0
  obtain ⟨e1, e2⟩ := polar_an h p0
  have ea : ⟪p, a⟫_ℝ = ‖p‖ * ht a p := by unfold ht; field_simp
  have t0 : 0 < ht a p := div_pos h1 np
  have lo0 := lo_nonneg t0.le
  set t := ht a p
  set η := an b c p
  have t2 : 2 * t ^ 2 < 1 := by
    have := (sq_lt_sq₀ t0.le (by positivity)).2 q1.2
    rw [inv_sqrt_two_sq] at this; linarith
  set ρ := √(1 - t ^ 2)
  have ρ0 : 0 < ρ := Real.sqrt_pos.2 (by linarith)
  have cη : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sη : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have pb : 0 < ⟪p, b⟫_ℝ := by rw [e1]; positivity
  have pc : 0 < ⟪p, c⟫_ℝ := by rw [e2]; positivity
  refine ⟨⟨pb, ?_⟩, ⟨pc, ?_⟩, ?_, j, Finset.mem_range.1 hj, ?_⟩
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two lo0 (by linarith) l1
    rw [cos_lo t0 t2.le, lt_div_iff₀ ρ0] at this
    rw [e1, ea]; nlinarith
  · have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (x := lo t) (y := Real.pi / 2 - η) lo0 (by linarith)
      (by linarith)
    rw [Real.cos_pi_div_two_sub, cos_lo t0 t2.le, lt_div_iff₀ ρ0] at this
    rw [e2, ea]; nlinarith
  · rw [ea, mul_pow]; nlinarith [sq_nonneg ‖p‖]
  · rw [near_unit (norm_vec h.nb h.nc h.bc _), inner_vec, e1, e2]
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg _) (al_lt t).le hz
    have r2 : 0 < √2 := by positivity
    have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [Real.cos_abs, cos_al t2.le, Real.sqrt_mul (by norm_num), div_lt_iff₀ (by positivity)] at this
    have k1 := one_lt_pow₀ this two_ne_zero
    have e4 : (Real.cos (ang k β j) * (‖p‖ * ρ * Real.cos η) + Real.sin (ang k β j) * (‖p‖ * ρ * Real.sin η)) ^ 2 =
        1 / 2 * ‖p‖ ^ 2 * (Real.cos (η - ang k β j) * (√2 * ρ)) ^ 2 := by
      rw [Real.cos_sub, mul_pow _ (√2 * ρ), mul_pow √2, s2]; ring
    rw [e4]
    have : 0 < 1 / 2 * ‖p‖ ^ 2 := by positivity
    nlinarith

/-- Exchanging the two axes: the list of angles is symmetric. -/
lemma Hit.swap {k : ℕ} {β : ℝ} {y z p : E} (h : Hit k β y z p) : Hit k β z y p := by
  obtain ⟨j, hj, h⟩ := h
  refine ⟨k - 1 - j, by omega, ?_⟩
  have : ang k β (k - 1 - j) = Real.pi / 2 - ang k β j := by
    unfold ang
    rw [show k - 1 - j = k - (1 + j) by omega, Nat.cast_sub (by omega)]
    push_cast; ring
  rw [this]
  unfold vec at h ⊢
  rwa [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm]

/-- A larger coordinate is still near. -/
lemma Hit.mono {k : ℕ} {β : ℝ} (hβ : ∀ j < k, 0 ≤ Real.cos (ang k β j) ∧ 0 ≤ Real.sin (ang k β j)) {x y z p : E}
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (nz : ‖z‖ = 1) (xz : ⟪x, z⟫_ℝ = 0) (yz : ⟪y, z⟫_ℝ = 0)
    (h0 : 0 ≤ ⟪p, y⟫_ℝ) (h1 : ⟪p, y⟫_ℝ ≤ ⟪p, x⟫_ℝ) (h2 : 0 ≤ ⟪p, z⟫_ℝ) (h : Hit k β y z p) : Hit k β x z p := by
  obtain ⟨j, hj, h⟩ := h
  refine ⟨j, hj, ?_⟩
  obtain ⟨c0, s0⟩ := hβ j hj
  rw [near_unit (norm_vec nx nz xz _), inner_vec]
  rw [near_unit (norm_vec ny nz yz _), inner_vec] at h
  refine h.trans_le (pow_le_pow_left₀ (by positivity) ?_ 2)
  linarith [mul_le_mul_of_nonneg_left h1 c0]

lemma sq_step {u v n : ℝ} (h0 : 0 < u) (h1 : u < v) (h2 : 2 * v ^ 2 ≤ n) : 2 * u ^ 2 ≤ n := by nlinarith

/-- Three disjoint measurable sets on one side of a plane, with their mirror images. -/
lemma six_parts {S1 S2 S3 R : Set E} {a : E} (m1 : MeasurableSet S1) (m2 : MeasurableSet S2) (m3 : MeasurableSet S3)
    (d12 : Disjoint S1 S2) (d13 : Disjoint S1 S3) (d23 : Disjoint S2 S3) (p1 : ∀ p ∈ S1, 0 < ⟪p, a⟫_ℝ)
    (p2 : ∀ p ∈ S2, 0 < ⟪p, a⟫_ℝ) (p3 : ∀ p ∈ S3, 0 < ⟪p, a⟫_ℝ) (i1 : S1 ⊆ R) (i2 : S2 ⊆ R) (i3 : S3 ⊆ R)
    (nR : ∀ p, -p ∈ R → p ∈ R) : 2 * (sh S1 + sh S2 + sh S3) ≤ sh R := by
  have mS : MeasurableSet (S1 ∪ S2 ∪ S3) := (m1.union m2).union m3
  have pos : ∀ p ∈ S1 ∪ S2 ∪ S3, 0 < ⟪p, a⟫_ℝ := by
    rintro p ((hp | hp) | hp)
    · exact p1 p hp
    · exact p2 p hp
    · exact p3 p hp
  have dn : Disjoint (S1 ∪ S2 ∪ S3) {p | -p ∈ S1 ∪ S2 ∪ S3} := disjoint_left.2 fun p h1 h2 => by
    have h3 := pos _ h2; rw [inner_neg_left] at h3; linarith [pos p h1]
  have sub : S1 ∪ S2 ∪ S3 ⊆ R := union_subset (union_subset i1 i2) i3
  have sub' : {p | -p ∈ S1 ∪ S2 ∪ S3} ⊆ R := fun p hp => nR p (sub hp)
  have tot := sh_mono (union_subset sub sub')
  rw [sh_union dn (measurable_neg mS), sh_neg, sh_union (disjoint_union_left.2 ⟨d13, d23⟩) m3, sh_union d12 m2] at tot
  linarith

/-- **`F(k)` is attained** (math-model 038, "Optimal placements"). -/
theorem attained : Attained := by
  classical
  intro a b c na nb nc ab ac bc k hk
  have h : Frame a b c := ⟨na, nb, nc, ab, ac, bc⟩
  have hπ := Real.pi_pos
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ac
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
  -- the switch
  obtain ⟨s, ⟨s0, s1⟩, e, -, -⟩ := closedForm k hk
  set m := √((1 - s ^ 2) / 2) with hm
  have m0 : 0 < m := Real.sqrt_pos.2 (by nlinarith)
  have m2 : m ^ 2 = (1 - s ^ 2) / 2 := Real.sq_sqrt (by nlinarith)
  have a0 : 0 < Real.arctan s := Real.arctan_pos.2 s0
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have sm : s ≤ m := by
    have : Real.arctan (s / m) ≤ Real.arctan 1 := by rw [Real.arctan_one]; nlinarith
    have := Real.arctan_strictMono.le_iff_le.1 this
    rwa [div_le_one m0] at this
  have hm1 : 1 / √3 ≤ m := s0_le m0.le (by nlinarith)
  have hm2 : m < 1 / √2 := by
    rw [← sq_lt_sq₀ m0.le (by positivity), inv_sqrt_two_sq]; nlinarith
  have w : √(1 - 2 * m ^ 2) = s := by rw [show 1 - 2 * m ^ 2 = s ^ 2 by linarith, Real.sqrt_sq s0.le]
  have e1 : al m = Real.arctan s := by unfold al; rw [w]
  have e2 : lo m = Real.arctan (s / m) := by unfold lo; rw [w]
  have cr : wd m = k * al m := by unfold wd; rw [e1, e2]; linarith
  have b0 : 0 < al m := by rw [e1]; exact a0
  have kb : k * al m ≤ Real.pi / 4 := by rw [← cr]; unfold wd; linarith [lo_nonneg m0.le]
  set β := al m
  have rng : ∀ j < k, 0 < ang k β j ∧ ang k β j < Real.pi / 2 := by
    intro j hj
    have hj' : (j:ℝ) + 1 ≤ k := by exact_mod_cast hj
    have j0 : (0:ℝ) ≤ j := j.cast_nonneg
    have u1 : (2 * (j:ℝ) + 1 - k) * β ≤ (k - 1) * β := mul_le_mul_of_nonneg_right (by linarith) b0.le
    have u2 : -((k - 1) * β) ≤ (2 * (j:ℝ) + 1 - k) * β := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (by linarith) b0.le
    unfold ang; constructor <;> linarith
  have hβ : ∀ j < k, 0 ≤ Real.cos (ang k β j) ∧ 0 ≤ Real.sin (ang k β j) := fun j hj =>
    ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [(rng j hj).1], (rng j hj).2.le⟩,
      Real.sin_nonneg_of_nonneg_of_le_pi (rng j hj).1.le (by linarith [(rng j hj).2])⟩
  -- the share of one part
  have part : ∀ {a b c : E}, Frame a b c → third k / 2 ≤ sh (Part k β a b c) := by
    intro a b c h
    have := sh_slices_ge h (measurable_Str k β) (w := fun t => 2 * hh k t) s0_le_c s0_pos.le
      (by rw [← sq_le_sq₀ (by positivity) (by norm_num), inv_sqrt_two_sq]; norm_num)
      (continuousOn_const.mul (hh_cont _ s0_pos)) (fun y hy => mul_nonneg (by norm_num) (hh_nonneg _ hy.1))
      (fun q hq => by
        obtain ⟨⟨h1, h2, h3⟩, -⟩ := hq
        have := lo_nonneg (s0_pos.trans h1.1).le
        exact ⟨by linarith, by linarith⟩) (fun y hy => slice_len hk hm1 hm2 cr hy)
    refine le_trans (le_of_eq ?_) this
    rw [intervalIntegral.integral_const_mul, third_eq]; field_simp; ring
  have f1 : Frame b a c := ⟨nb, na, nc, ba, bc, ac⟩
  have f2 : Frame c a b := ⟨nc, na, nb, ca, cb, ab⟩
  let W : E → E → Finset E := fun y z => (Finset.range k).image fun j => vec y z (ang k β j)
  have cW : ∀ y z : E, ‖y‖ = 1 → ⟪y, z⟫_ℝ = 0 → (W y z).card = k := by
    intro y z ny yz
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj eq
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    have := congrArg (fun v => ⟪y, v⟫_ℝ) eq
    simp only [inner_vec, yz, real_inner_self_eq_norm_sq, ny] at this
    have := Real.injOn_cos ⟨(rng i hi).1.le, by linarith [(rng i hi).2]⟩ ⟨(rng j hj).1.le, by linarith [(rng j hj).2]⟩
      (by linarith : Real.cos (ang k β i) = Real.cos (ang k β j))
    unfold ang at this
    have h3 : (2 * ((i:ℝ) - j)) * β = 0 := by linarith
    have := (mul_eq_zero.1 h3).resolve_right b0.ne'
    exact_mod_cast (by linarith : (i:ℝ) = j)
  have oW : ∀ x y z : E, ‖y‖ = 1 → ‖z‖ = 1 → ⟪y, z⟫_ℝ = 0 → ⟪x, y⟫_ℝ = 0 → ⟪x, z⟫_ℝ = 0 →
      ∀ u ∈ W y z, u ≠ 0 ∧ ⟪u, x⟫_ℝ = 0 := by
    intro x y z ny nz yz xy xz u hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨ne_of_norm_one (norm_vec ny nz yz _), by rw [real_inner_comm, inner_vec, xy, xz]; ring⟩
  have hW : ∀ y z p : E, Hit k β y z p → ∃ u ∈ W y z, Near p u := by
    rintro y z p ⟨j, hj, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 hj), h⟩
  refine ⟨W b c, W a c, W a b, ⟨cW b c nb bc, cW a c na ac, cW a b na ab⟩, oW a b c nb nc bc ab ac,
    oW b a c na nc ac ba bc, oW c a b na nb ab ca cb, ?_⟩
  have r1 : ⟪a + b + c, a⟫_ℝ = 1 := by rw [inner_add_left, inner_add_left, ba, ca, real_inner_self_eq_norm_sq, na]; norm_num
  have r2 : ⟪a + b + c, b⟫_ℝ = 1 := by rw [inner_add_left, inner_add_left, ab, cb, real_inner_self_eq_norm_sq, nb]; norm_num
  have r3 : ⟪a + b + c, c⟫_ℝ = 1 := by rw [inner_add_left, inner_add_left, ac, bc, real_inner_self_eq_norm_sq, nc]; norm_num
  have up := localBound a b c (a + b + c) (W b c) (W a c) (W a b) (ne_of_norm_one na) (ne_of_norm_one nb)
    (ne_of_norm_one nc) ab ac bc (oW a b c nb nc bc ab ac) (oW b a c na nc ac ba bc) (oW c a b na nb ab ca cb)
  rw [cW b c nb bc, cW a c na ac, cW a b na ab] at up
  refine le_antisymm (up.trans (le_of_eq (by unfold F; ring))) ?_
  set R := {p | p ∈ gap a b c ∧ 0 < (⟪a + b + c, a⟫_ℝ * ⟪a + b + c, b⟫_ℝ) * (⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ) ∧
        0 < (⟪a + b + c, a⟫_ℝ * ⟪a + b + c, c⟫_ℝ) * (⟪p, a⟫_ℝ * ⟪p, c⟫_ℝ) ∧ (∃ u ∈ W b c, Near p u) ∧
        (∃ u ∈ W a c, Near p u) ∧ ∃ u ∈ W a b, Near p u} with hR
  have mk : ∀ p : E, 0 < ⟪p, a⟫_ℝ → 0 < ⟪p, b⟫_ℝ → 0 < ⟪p, c⟫_ℝ → 2 * ⟪p, a⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 →
      2 * ⟪p, b⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 → 2 * ⟪p, c⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 → Hit k β b c p → Hit k β a c p → Hit k β a b p →
      p ∈ R := by
    intro p pa pb pc ga gb gc h1 h2 h3
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, hW _ _ _ h1, hW _ _ _ h2, hW _ _ _ h3⟩
    · rw [near_unit na]; linarith
    · rw [near_unit nb]; linarith
    · rw [near_unit nc]; linarith
    · rw [r1, r2]; positivity
    · rw [r1, r3]; positivity
  set S1 := Part k β a b c
  set S2 := Part k β b a c
  set S3 := Part k β c a b
  have i1 : S1 ⊆ R := by
    intro p hp
    obtain ⟨⟨pb, ba'⟩, ⟨pc, ca'⟩, ga, hit⟩ := part_spec h hp
    have pa := hp.1
    exact mk p pa pb pc ga (sq_step pb ba' ga) (sq_step pc ca' ga) hit (hit.mono hβ na nb nc ac bc pb.le ba'.le pc.le)
      (hit.swap.mono hβ na nc nb ab cb pc.le ca'.le pb.le)
  have i2 : S2 ⊆ R := by
    intro p hp
    obtain ⟨⟨pa, ab'⟩, ⟨pc, cb'⟩, gb, hit⟩ := part_spec f1 hp
    have pb := hp.1
    exact mk p pa pb pc (sq_step pa ab' gb) gb (sq_step pc cb' gb) (hit.mono hβ nb na nc bc ac pa.le ab'.le pc.le) hit
      (hit.swap.mono hβ nb nc na ba ca pc.le cb'.le pa.le).swap
  have i3 : S3 ⊆ R := by
    intro p hp
    obtain ⟨⟨pa, ac'⟩, ⟨pb, bc'⟩, gc, hit⟩ := part_spec f2 hp
    have pc := hp.1
    exact mk p pa pb pc (sq_step pa ac' gc) (sq_step pb bc' gc) gc (hit.mono hβ nc na nb cb ab pa.le ac'.le pb.le).swap
      (hit.swap.mono hβ nc nb na ca ba pb.le bc'.le pa.le).swap hit
  have tot := six_parts (a := a) (measurable_Part k β a b c) (measurable_Part k β b a c) (measurable_Part k β c a b)
    (disjoint_left.2 fun p h1 h2 => by linarith [(part_spec h h1).1.2, (part_spec f1 h2).1.2])
    (disjoint_left.2 fun p h1 h2 => by linarith [(part_spec h h1).2.1.2, (part_spec f2 h2).1.2])
    (disjoint_left.2 fun p h1 h2 => by linarith [(part_spec f1 h1).2.1.2, (part_spec f2 h2).2.1.2])
    (fun p hp => hp.1) (fun p hp => (part_spec f1 hp).1.1) (fun p hp => (part_spec f2 hp).1.1) i1 i2 i3
    (fun p hp => by
      have nn : ∀ v, Near (-p) v ↔ Near p v := fun v => by simp [Near]
      simpa only [hR, mem_ofPred_eq, StarBases.gap, nn, inner_neg_left, neg_mul_neg] using hp)
  have q1 := part h
  have q2 := part f1
  have q3 := part f2
  unfold F; linarith

end Islands
