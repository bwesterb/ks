import CriticalFields.Motion

/-! # The motion of the 36 rays: the theorem (049c, section 4) -/

open scoped InnerProductSpace Matrix
open TriangleRules CosineField

namespace CriticalFields

theorem scale36_ne (v : Fin 36) : (scale36 v : ℝ) ≠ 0 := by
  have : ∀ v, scale36 v ≠ 0 := by decide +kernel
  exact_mod_cast this v

/-- At `t = 4/5` the system is the one in whole numbers. -/
theorem motion_start (v : Fin 36) : ∃ r : ℝ, r ≠ 0 ∧ motion (4/5) v = r • start36 v :=
  ⟨scale36 v, scale36_ne v, by ext i; simp [motion, start36, Fields.toE, Fields.intRay, rays_start]⟩

theorem motion_cont (v : Fin 36) : Continuous fun t => motion t v :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => rays_cont v i)

/-- Near the start: a system with the same right angles, and (1) has two roots. -/
theorem motion_near : ∃ ε > 0, ∀ t, |t - 4/5| < ε →
    IsKS (motion t) ∧ orthGraph (motion t) = orthGraph start36 ∧ 0 < disc t := by
  have c1 : ∀ v w, v ≠ w → ∀ᶠ t in nhds (4/5 : ℝ),
      Fields.crossSq (rays36 t (sOf t) v) (rays36 t (sOf t) w) ≠ 0 := by
    intro v w hvw
    have hc : Continuous fun t => Fields.crossSq (rays36 t (sOf t) v) (rays36 t (sOf t) w) := by
      have hv := rays_cont v; have hw := rays_cont w
      unfold Fields.crossSq
      exact ((((hv 1).mul (hw 2)).sub ((hv 2).mul (hw 1))).pow 2).add
        ((((hv 2).mul (hw 0)).sub ((hv 0).mul (hw 2))).pow 2) |>.add
        ((((hv 0).mul (hw 1)).sub ((hv 1).mul (hw 0))).pow 2)
    refine hc.continuousAt.eventually_ne ?_
    have e : Fields.crossSq (rays36 (4/5) (sOf (4/5)) v) (rays36 (4/5) (sOf (4/5)) w)
        = ((scale36 v : ℝ) * scale36 w) ^ 2 *
          ((Fields.crossSq (Fields.moving36 v) (Fields.moving36 w) : ℤ) : ℝ) := by
      unfold Fields.crossSq; simp only [rays_start]; push_cast; ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (scale36_ne v) (scale36_ne w)))
      (by exact_mod_cast Fields.int_cross v w hvw)
  have c2 : ∀ v w, v ≠ w → Fields.joined v w = false → ∀ᶠ t in nhds (4/5 : ℝ),
      ⟪motion t v, motion t w⟫_ℝ ≠ 0 := by
    intro v w hvw hj
    simp only [motion, Fields.inner_toE]
    have hv := rays_cont v; have hw := rays_cont w
    have hc : Continuous fun t => rays36 t (sOf t) v 0 * rays36 t (sOf t) w 0
        + rays36 t (sOf t) v 1 * rays36 t (sOf t) w 1 + rays36 t (sOf t) v 2 * rays36 t (sOf t) w 2 :=
      (((hv 0).mul (hw 0)).add ((hv 1).mul (hw 1))).add ((hv 2).mul (hw 2))
    refine hc.continuousAt.eventually_ne ?_
    have e : rays36 (4/5) (sOf (4/5)) v 0 * rays36 (4/5) (sOf (4/5)) w 0
        + rays36 (4/5) (sOf (4/5)) v 1 * rays36 (4/5) (sOf (4/5)) w 1
        + rays36 (4/5) (sOf (4/5)) v 2 * rays36 (4/5) (sOf (4/5)) w 2
        = ((scale36 v : ℝ) * scale36 w) * ((Fields.moving36 v 0 * Fields.moving36 w 0
          + Fields.moving36 v 1 * Fields.moving36 w 1 + Fields.moving36 v 2 * Fields.moving36 w 2 : ℤ) : ℝ) := by
      simp only [rays_start]; push_cast; ring
    rw [e]
    refine mul_ne_zero (mul_ne_zero (scale36_ne v) (scale36_ne w)) ?_
    have : ¬Fields.joined v w = true := by simp [hj]
    rw [Fields.int_orth] at this
    exact_mod_cast fun h => this ⟨hvw, h⟩
  have c3 : ∀ᶠ t in nhds (4/5 : ℝ), 0 < disc t := by
    refine Filter.Tendsto.eventually_const_lt (u := (0 : ℝ)) ?_
      (Continuous.tendsto (by unfold disc; fun_prop) (4/5 : ℝ))
    unfold disc; norm_num
  have all : ∀ᶠ t in nhds (4/5 : ℝ), (∀ v w, v ≠ w →
      Fields.crossSq (rays36 t (sOf t) v) (rays36 t (sOf t) w) ≠ 0) ∧ (∀ v w, v ≠ w →
      Fields.joined v w = false → ⟪motion t v, motion t w⟫_ℝ ≠ 0) ∧ 0 < disc t := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ c3)
    · simp only [Filter.eventually_all]; exact c1
    · simp only [Filter.eventually_all]; exact c2
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 all
  simp only [Real.dist_eq] at hall
  refine ⟨ε, hε, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hall ht
  have ho : ∀ v w, Fields.joined v w = true → ⟪motion t v, motion t w⟫_ℝ = 0 := fun v w h => by
    rw [motion, motion, Fields.inner_toE]; exact rays_orth (eqOne_sOf h3.le) v w h
  refine ⟨Fields.ks_of_graph _ (fun v => ?_) (fun v w h => Fields.not_parallel_of_cross (h1 v w h)) ho,
    ?_, h3⟩
  · have : v ≠ v + 1 := by revert v; decide
    exact Fields.ne_zero_of_cross (h1 v _ this)
  · ext v w
    rw [start36_joined, orthGraph_adj]
    constructor
    · rintro ⟨hvw, h⟩
      by_contra hj
      exact h2 v w hvw (by simpa using hj) h
    · intro hj
      exact ⟨((Fields.int_orth v w).1 hj).1, ho v w hj⟩

/-- The six rays of section 1 stand still. -/
theorem motion_six (t : ℝ) : HasSix (motion t) := by
  constructor
  · have h : ∀ i : Fin 3, ∃ v : Fin 36, ¬(v = 27 ∨ v = 31 ∨ v = 34 ∨ v = 30 ∨ v = 35 ∨ v = 29) ∧
        Fields.moving36 v = Pi.single i 1 := by decide +kernel
    intro i
    obtain ⟨v, hv, e⟩ := h i
    refine ⟨v, 1, one_ne_zero, ?_⟩
    rw [motion, rays_still hv, e, one_smul]
    congr 1; ext j; simp only [Pi.single_apply]; split_ifs <;> simp
  · have h : ∀ i j : Fin 3, i ≠ j → ∃ v : Fin 36,
        ¬(v = 27 ∨ v = 31 ∨ v = 34 ∨ v = 30 ∨ v = 35 ∨ v = 29) ∧
        Fields.moving36 v = Pi.single i 1 + Pi.single j 1 := by decide +kernel
    intro i j hij
    obtain ⟨v, hv, e⟩ := h i j hij
    refine ⟨v, 1, one_ne_zero, ?_⟩
    rw [motion, rays_still hv, e, one_smul]
    congr 1; ext j; simp only [Pi.single_apply, Pi.add_apply]; split_ifs <;> norm_num

/-- **The field is exactly `ℚ(t,s)`**, wherever no vector vanishes. -/
theorem motion_field {t : ℝ} (h0 : ∀ v, motion t v ≠ 0) :
    cosField (motion t) = Subfield.closure {t, sOf t} := by
  apply le_antisymm
  · refine cosField_le_of fun v => ⟨1, one_ne_zero, rays36 t (sOf t) v, ?_, by rw [one_smul]; rfl⟩
    have ht : t ∈ Subfield.closure {t, sOf t} := Subfield.subset_closure (by simp)
    have hs : sOf t ∈ Subfield.closure {t, sOf t} := Subfield.subset_closure (by simp)
    generalize Subfield.closure {t, sOf t} = K at *
    generalize sOf t = s at *
    have hX : ∀ {r : ℝ}, r ∈ K → ∀ i, X r i ∈ K := by
      intro r hr i
      have h2 := ofNat_mem K 2
      fin_cases i
      · exact hr
      · exact K.sub_mem (K.mul_mem (K.neg_mem h2) hr) K.one_mem
      · exact K.one_mem
    have hc : ∀ {p q : Fin 3 → ℝ}, (∀ i, p i ∈ K) → (∀ i, q i ∈ K) → ∀ i, (p ⨯₃ q) i ∈ K := by
      intro p q hp hq i
      rw [cross_apply]
      fin_cases i <;> exact K.sub_mem (K.mul_mem (hp _) (hq _)) (K.mul_mem (hp _) (hq _))
    have hB : ∀ i, rayB i ∈ K := by
      intro i; fin_cases i
      · exact ofNat_mem K 2
      · exact K.neg_mem K.one_mem
      · exact K.zero_mem
    have hD : ∀ i, rayD i ∈ K := by
      intro i; fin_cases i
      · exact K.one_mem
      · exact K.neg_mem K.one_mem
      · exact K.one_mem
    intro i
    unfold rays36 rayZ rayW
    split_ifs
    · exact hX ht i
    · exact hc hB (hX ht) i
    · exact hc (hX ht) (hc hB (hX ht)) i
    · exact hX hs i
    · exact hc hD (hX hs) i
    · exact hc (hX hs) (hc hD (hX hs)) i
    · exact intCast_mem K _
  · refine Subfield.closure_le.2 ?_
    have a := ratio_mem (motion_six t) h0 27 0 2
    have b := ratio_mem (motion_six t) h0 30 0 2
    have e1 : motion t 27 0 / motion t 27 2 = t := by simp [motion, rays36, X, Fields.toE]
    have e2 : motion t 30 0 / motion t 30 2 = sOf t := by simp [motion, rays36, X, Fields.toE]
    rw [e1] at a; rw [e2] at b
    rintro r (rfl | rfl)
    · exact a
    · exact b

/-- The ratio `t` can be read off from the squared cosines with the six rays: `t = P₀₂/P₂₂`. -/
theorem motion_not_congruent {t t' : ℝ} (h : CosineField.Congruent (motion t) (motion t')) : t = t' := by
  have key : ∀ t, t = 2 * (cosSq (motion t 27) (motion t 10) - (cosSq (motion t 27) (motion t 17)
      + cosSq (motion t 27) (motion t 12)) / 2) / (2 * cosSq (motion t 27) (motion t 12)) := by
    intro t
    have n : t ^ 2 + (-(2 * t) - 1) ^ 2 + 1 ≠ 0 := by positivity
    simp only [cosSq_eq]
    simp [motion, rays36, X, Fields.toE, Fields.moving36]
    field_simp
    ring
  rw [key t, key t']
  simp only [h.cosSq]

/-- **Section 4: the 36-ray system moves.**  `motion t` is continuous in `t` and is the whole-number
system at `t = 4/5`.  For all `t` near `4/5`: it is a Kochen-Specker system in which every ray is
needed, it has the same 79 right angles and no other, `s = sOf t` solves (1), and `F = ℚ(t,s)`.
Different values of `t` give systems that are not congruent. -/
theorem motion36 :
    (∀ v, Continuous fun t => motion t v) ∧
    (∀ v, ∃ r : ℝ, r ≠ 0 ∧ motion (4/5) v = r • start36 v) ∧
    (∃ ε > 0, ∀ t, |t - 4/5| < ε → IsCriticalKS (motion t) ∧
      orthGraph (motion t) = orthGraph start36 ∧ eqOne t (sOf t) = 0 ∧
      cosField (motion t) = Subfield.closure {t, sOf t}) ∧
    ∀ t t', t ≠ t' → ¬CosineField.Congruent (motion t) (motion t') := by
  refine ⟨motion_cont, motion_start, ?_, fun t t' h c => h (motion_not_congruent c)⟩
  obtain ⟨ε, hε, h⟩ := motion_near
  refine ⟨ε, hε, fun t ht => ?_⟩
  obtain ⟨a, b, c⟩ := h t ht
  exact ⟨⟨a, b ▸ start36_critical⟩, b, eqOne_sOf c.le, motion_field a.ne_zero⟩

end CriticalFields
