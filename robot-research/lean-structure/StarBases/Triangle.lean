import StarBases.Lens

/-!
# Shares inside the gap of a base

`z, x, y` a base, `f ⟂ z`, `a ⟂ x`, `b ⟂ y`.
* `sh_two_caps`: `gap ∩ cap a ∩ cap b` has share at most `g/4` (it lies in one of the four
  triangles of the gap).
* `sh_one_cap`: `gap ∩ cap f` has share at most `kap ≈ 0.0516` (it lies in two triangles, which
  have share `g/2 ≈ 0.0607`, and misses at least `0.0091` of them).
-/

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace StarBases

open TenBases

/-- Upper bound for the share of a cap `cap f` in the gap of a base, `f` orthogonal to a ray of
the base. -/
noncomputable def kap : ℝ := (g - 0.09 * c45 + 4 * Kc) / 2

/-- **Sign rule.**  `a, b, c` an orthonormal frame, `u ⟂ a`.  If `p` is in the cap of `u` and in
none of `b`, `c`, then `p_b p_c` and `u_b u_c` have the same sign. -/
lemma sign_rule {a b c u p : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hu : ‖u‖ = 1)
    (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) (hua : ⟪u, a⟫_ℝ = 0)
    (h1 : ¬Near p b) (h2 : ¬Near p c) (h3 : Near p u) :
    0 < (⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) * (⟪u, b⟫_ℝ * ⟪u, c⟫_ℝ) := by
  rw [near_unit hb, not_lt] at h1
  rw [near_unit hc, not_lt] at h2
  rw [near_unit hu] at h3
  have e1 := norm_sq_frame ha hb hc hab hac hbc p u
  have e2 := norm_sq_frame ha hb hc hab hac hbc u u
  rw [real_inner_self_eq_norm_sq, hu, hua] at e2
  rw [hua] at e1
  rw [e1] at h3
  have m1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ⟪u, b⟫_ℝ)
  have m2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ⟪u, c⟫_ℝ)
  have e3 : 1 / 2 * ‖p‖ ^ 2 * ⟪u, b⟫_ℝ ^ 2 + 1 / 2 * ‖p‖ ^ 2 * ⟪u, c⟫_ℝ ^ 2 = 1 / 2 * ‖p‖ ^ 2 := by
    linear_combination (-(1 / 2) * ‖p‖ ^ 2) * e2
  linarith [show (⟪p, a⟫_ℝ * 0 + ⟪p, b⟫_ℝ * ⟪u, b⟫_ℝ + ⟪p, c⟫_ℝ * ⟪u, c⟫_ℝ) ^ 2
    = ⟪p, b⟫_ℝ ^ 2 * ⟪u, b⟫_ℝ ^ 2 + ⟪p, c⟫_ℝ ^ 2 * ⟪u, c⟫_ℝ ^ 2
      + 2 * ((⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) * (⟪u, b⟫_ℝ * ⟪u, c⟫_ℝ)) by ring]

section Frame

variable {z x y : E} (hz : ‖z‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
  (hzx : ⟪z, x⟫_ℝ = 0) (hzy : ⟪z, y⟫_ℝ = 0) (hxy : ⟪x, y⟫_ℝ = 0)

lemma inner_refl_self (e p : E) : ⟪refl e p, e⟫_ℝ = -⟪p, e⟫_ℝ := by
  rw [inner_refl, refl_self, inner_neg_right]

lemma inner_refl_orth {e v : E} (h : ⟪e, v⟫_ℝ = 0) (p : E) : ⟪refl e p, v⟫_ℝ = ⟪p, v⟫_ℝ := by
  rw [inner_refl, refl_orth h]

lemma near_refl_self (e p : E) : Near (refl e p) e ↔ Near p e := by
  rw [near_refl, refl_self, near_neg]

lemma near_refl_orth {e v : E} (h : ⟪e, v⟫_ℝ = 0) (p : E) : Near (refl e p) v ↔ Near p v := by
  rw [near_refl, refl_orth h]

include hz hx hy hzx hzy hxy in
lemma sh_two_caps_unit {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hax : ⟪a, x⟫_ℝ = 0)
    (hby : ⟪b, y⟫_ℝ = 0) : sh (gap z x y ∩ cap a ∩ cap b) ≤ g / 4 := by
  have hxz : ⟪x, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact hzx
  have hyz : ⟪y, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact hzy
  have hyx : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact hxy
  have n0 : ∀ v : E, ‖v‖ = 1 → v ≠ 0 := fun v h => by rintro rfl; simp at h
  set T := gap z x y ∩ cap a ∩ cap b with hT
  have mT : MeasurableSet T :=
    ((measurableSet_gap _ _ _).inter (measurableSet_cap _)).inter (measurableSet_cap _)
  have mR : ∀ e, MeasurableSet (refl e ⁻¹' T) := fun e => (refl e).continuous.measurable mT
  -- the signs in `T`
  have sT : ∀ p ∈ T, 0 < (⟪p, z⟫_ℝ * ⟪p, y⟫_ℝ) * (⟪a, z⟫_ℝ * ⟪a, y⟫_ℝ) ∧
      0 < (⟪p, z⟫_ℝ * ⟪p, x⟫_ℝ) * (⟪b, z⟫_ℝ * ⟪b, x⟫_ℝ) := by
    rintro p ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    exact ⟨sign_rule hx hz hy ha hxz hxy hzy hax h1 h3 h4,
      sign_rule hy hz hx hb hyz hyx hzx hby h1 h2 h5⟩
  have gT : ∀ p ∈ T, p ∈ gap z x y := fun p hp => hp.1.1
  set A := ⟪a, z⟫_ℝ * ⟪a, y⟫_ℝ
  set B := ⟪b, z⟫_ℝ * ⟪b, x⟫_ℝ
  have sz : ∀ p ∈ refl z ⁻¹' T, (⟪p, z⟫_ℝ * ⟪p, y⟫_ℝ) * A < 0 ∧ (⟪p, z⟫_ℝ * ⟪p, x⟫_ℝ) * B < 0 := by
    intro p hp
    have := sT _ hp
    rw [inner_refl_self, inner_refl_orth hzx, inner_refl_orth hzy] at this
    constructor <;> linarith [this.1, this.2]
  have sx : ∀ p ∈ refl x ⁻¹' T, 0 < (⟪p, z⟫_ℝ * ⟪p, y⟫_ℝ) * A ∧ (⟪p, z⟫_ℝ * ⟪p, x⟫_ℝ) * B < 0 := by
    intro p hp
    have := sT _ hp
    rw [inner_refl_self, inner_refl_orth hxz, inner_refl_orth hxy] at this
    constructor <;> linarith [this.1, this.2]
  have sy : ∀ p ∈ refl y ⁻¹' T, (⟪p, z⟫_ℝ * ⟪p, y⟫_ℝ) * A < 0 ∧ 0 < (⟪p, z⟫_ℝ * ⟪p, x⟫_ℝ) * B := by
    intro p hp
    have := sT _ hp
    rw [inner_refl_self, inner_refl_orth hyz, inner_refl_orth hyx] at this
    constructor <;> linarith [this.1, this.2]
  have d1 : Disjoint T (refl z ⁻¹' T) := Set.disjoint_left.mpr fun p h1 h2 => by
    linarith [(sT p h1).1, (sz p h2).1]
  have d2 : Disjoint (T ∪ refl z ⁻¹' T) (refl x ⁻¹' T) := Set.disjoint_left.mpr fun p h1 h2 => by
    rcases h1 with h1 | h1
    · linarith [(sT p h1).2, (sx p h2).2]
    · linarith [(sz p h1).1, (sx p h2).1]
  have d3 : Disjoint (T ∪ refl z ⁻¹' T ∪ refl x ⁻¹' T) (refl y ⁻¹' T) :=
    Set.disjoint_left.mpr fun p h1 h2 => by
      rcases h1 with (h1 | h1) | h1
      · linarith [(sT p h1).1, (sy p h2).1]
      · linarith [(sz p h1).2, (sy p h2).2]
      · linarith [(sx p h1).1, (sy p h2).1]
  have hsub : T ∪ refl z ⁻¹' T ∪ refl x ⁻¹' T ∪ refl y ⁻¹' T ⊆ gap z x y := by
    rintro p (((h | h) | h) | h)
    · exact gT p h
    · have := gT _ h
      simpa only [gap, mem_ofPred_eq, near_refl_self, near_refl_orth hzx, near_refl_orth hzy]
        using this
    · have := gT _ h
      simpa only [gap, mem_ofPred_eq, near_refl_self, near_refl_orth hxz, near_refl_orth hxy]
        using this
    · have := gT _ h
      simpa only [gap, mem_ofPred_eq, near_refl_self, near_refl_orth hyz, near_refl_orth hyx]
        using this
  have := sh_mono hsub
  rw [sh_union d3 (mR y), sh_union d2 (mR x), sh_union d1 (mR z), sh_refl, sh_refl, sh_refl,
    sh_gap (n0 z hz) (n0 x hx) (n0 y hy) hzx hzy hxy] at this
  linarith

include hz hx hy hzx hzy hxy in
lemma sh_one_cap_unit {f : E} (hf : ‖f‖ = 1) (hfz : ⟪f, z⟫_ℝ = 0) :
    sh (gap z x y ∩ cap f) ≤ kap := by
  have hxz : ⟪x, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact hzx
  have hyz : ⟪y, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact hzy
  have n0 : ∀ v : E, ‖v‖ = 1 → v ≠ 0 := fun v h => by rintro rfl; simp at h
  set G := gap z x y ∩ cap f with hG
  set f' := refl x f with hf'
  have nf' : ‖f'‖ = 1 := by rw [hf', LinearIsometryEquiv.norm_map, hf]
  have hfz' : ⟪f', z⟫_ℝ = 0 := by rw [hf', inner_refl_orth hxz, hfz]
  have mG : MeasurableSet G := (measurableSet_gap _ _ _).inter (measurableSet_cap _)
  have mG' : MeasurableSet (refl x ⁻¹' G) := (refl x).continuous.measurable mG
  have sG : ∀ p ∈ G, 0 < (⟪p, x⟫_ℝ * ⟪p, y⟫_ℝ) * (⟪f, x⟫_ℝ * ⟪f, y⟫_ℝ) := by
    rintro p ⟨⟨h1, h2, h3⟩, h4⟩
    exact sign_rule hz hx hy hf hzx hzy hxy hfz h2 h3 h4
  have gG' : ∀ p ∈ refl x ⁻¹' G, p ∈ gap z x y ∧ Near p f' := by
    intro p hp
    refine ⟨?_, (near_refl x p f).mp hp.2⟩
    have := hp.1
    simpa only [gap, mem_ofPred_eq, near_refl_self, near_refl_orth hxz, near_refl_orth hxy]
      using this
  have d1 : Disjoint G (refl x ⁻¹' G) := Set.disjoint_left.mpr fun p h1 h2 => by
    have := sG _ h2
    rw [inner_refl_self, inner_refl_orth hxy] at this
    linarith [sG p h1]
  -- the band and the missed part
  let L : E → Set E := fun e => {p | Near p e ∧ 0.8281 / 2 * ‖p‖ ^ 2 < ⟪p, z⟫_ℝ ^ 2}
  let C : Set E := {p | 0.8281 / 2 * ‖p‖ ^ 2 < ⟪p, z⟫_ℝ ^ 2}
  let M : Set E := (C \ (cap z ∪ L x ∪ L y ∪ L f ∪ L f'))
  have mC : MeasurableSet C := (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have mL : ∀ e, MeasurableSet (L e) := fun e => (measurableSet_cap e).inter mC
  have mM : MeasurableSet M := mC.diff ((((((measurableSet_cap z).union (mL x)).union (mL y)).union
    (mL f)).union (mL f')))
  have hM : ∀ p ∈ M, p ∈ gap z x y ∧ ¬Near p f ∧ ¬Near p f' := by
    rintro p ⟨h1, h2⟩
    simp only [mem_union, not_or] at h2
    obtain ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩ := h2
    exact ⟨⟨h3, fun h => h4 ⟨h, h1⟩, fun h => h5 ⟨h, h1⟩⟩, fun h => h6 ⟨h, h1⟩, fun h => h7 ⟨h, h1⟩⟩
  have d2 : Disjoint (G ∪ refl x ⁻¹' G) M := Set.disjoint_left.mpr fun p h1 h2 => by
    rcases h1 with h1 | h1
    · exact (hM p h2).2.1 h1.2
    · exact (hM p h2).2.2 (gG' p h1).2
  have hsub : G ∪ refl x ⁻¹' G ∪ M ⊆ gap z x y := by
    rintro p ((h | h) | h)
    · exact h.1
    · exact (gG' p h).1
    · exact (hM p h).1
  have s1 := sh_mono hsub
  rw [sh_union d2 mM, sh_union d1 mG', sh_refl, sh_gap (n0 z hz) (n0 x hx) (n0 y hy) hzx hzy hxy]
    at s1
  have s2 : sh C ≤ sh M + (sh (cap z) + sh (L x) + sh (L y) + sh (L f) + sh (L f')) := by
    have : C ⊆ M ∪ (cap z ∪ L x ∪ L y ∪ L f ∪ L f') := by
      intro p hp
      by_cases h : p ∈ cap z ∪ L x ∪ L y ∪ L f ∪ L f'
      · exact Or.inr h
      · exact Or.inl ⟨hp, h⟩
    linarith [sh_mono this, sh_union_le M (cap z ∪ L x ∪ L y ∪ L f ∪ L f'),
      sh_union_le (cap z ∪ L x ∪ L y ∪ L f) (L f'), sh_union_le (cap z ∪ L x ∪ L y) (L f),
      sh_union_le (cap z ∪ L x) (L y), sh_union_le (cap z) (L x)]
  have s3 : sh C = 1 - 0.91 * c45 := by
    have : Real.sqrt (0.8281 / 2) = 0.91 * c45 := by
      have h0 : (0 : ℝ) ≤ 0.91 * c45 := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      rw [show (0.8281 / 2 : ℝ) = (0.91 * c45) ^ 2 by rw [mul_pow, c45_sq]; norm_num,
        Real.sqrt_sq h0]
    rw [← this]
    exact sh_cone _ (by norm_num) (by norm_num) z hz
  rw [s3, sh_cap (n0 z hz)] at s2
  have l1 : sh (L x) ≤ Kc := sh_lens x z hx hz hxz
  have l2 : sh (L y) ≤ Kc := sh_lens y z hy hz hyz
  have l3 : sh (L f) ≤ Kc := sh_lens f z hf hz hfz
  have l4 : sh (L f') ≤ Kc := sh_lens f' z nf' hz hfz'
  unfold kap
  linarith

end Frame

/-- `z, x, y` a base, `a ⟂ x`, `b ⟂ y`: the part of its gap within 45 degrees of `a` and of `b`
has share at most `g/4`. -/
theorem sh_two_caps {z x y a b : E} (hz : z ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hzx : ⟪z, x⟫_ℝ = 0) (hzy : ⟪z, y⟫_ℝ = 0) (hxy : ⟪x, y⟫_ℝ = 0)
    (hax : ⟪a, x⟫_ℝ = 0) (hby : ⟪b, y⟫_ℝ = 0) : sh (gap z x y ∩ cap a ∩ cap b) ≤ g / 4 := by
  rw [← gap_un hz hx hy, ← cap_un ha, ← cap_un hb]
  exact sh_two_caps_unit (norm_un hz) (norm_un hx) (norm_un hy) (inner_un hzx) (inner_un hzy)
    (inner_un hxy) (norm_un ha) (norm_un hb) (inner_un hax) (inner_un hby)

/-- `z, x, y` a base, `f ⟂ z`: the part of its gap within 45 degrees of `f` has share at most
`kap`. -/
theorem sh_one_cap {z x y f : E} (hz : z ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hf : f ≠ 0)
    (hzx : ⟪z, x⟫_ℝ = 0) (hzy : ⟪z, y⟫_ℝ = 0) (hxy : ⟪x, y⟫_ℝ = 0) (hfz : ⟪f, z⟫_ℝ = 0) :
    sh (gap z x y ∩ cap f) ≤ kap := by
  rw [← gap_un hz hx hy, ← cap_un hf]
  exact sh_one_cap_unit (norm_un hz) (norm_un hx) (norm_un hy) (inner_un hzx) (inner_un hzy)
    (inner_un hxy) (norm_un hf) (inner_un hfz)

/-- The constants: `0.1213 < g < 0.12133`, `kap < 0.05153`. -/
lemma g_bounds : 0.1213 ≤ g ∧ g ≤ 0.12133 := by
  have := c45_gt; have := c45_lt; unfold g; constructor <;> linarith

lemma kap_eq : kap = (2.91 * c45 - 2 + 4 * 0.01134) / 2 := by unfold kap g Kc; ring

end StarBases
