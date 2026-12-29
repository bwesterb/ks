import CapRule.Main

/-!
# Numbers for one and two neighbours

`numbers_lean`: the numbers of `StarBases`, `kap < 0.05153` and `g/4 = 0.0303…`.
`numbers_half`: if `k` is right for one neighbour, then `k/2` is right for two neighbours at
different rays.  Proof: `a ⟂ x`, `b ⟂ y`.  Near `b` and in the gap the product `p_z p_x` has a fixed
sign.  The reflection in the plane orthogonal to `x` changes it, and it keeps the gap and the cap of
`a`.  So the gap within the cap of `a` holds two disjoint copies of the set.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace CapRule

open TriangleRules StarBases PatternRule

theorem numbers_lean : Numbers kap (g / 4) :=
  ⟨fun _ _ _ _ hz hx hy hf h1 h2 h3 h4 => sh_one_cap hz hx hy hf h1 h2 h3 h4,
    fun _ _ _ _ _ hz hx hy ha hb h1 h2 h3 h4 h5 => sh_two_caps hz hx hy ha hb h1 h2 h3 h4 h5⟩

lemma two_le_half {z x y a b : E} (hz : z ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hb : b ≠ 0) (hzx : ⟪z, x⟫_ℝ = 0) (hzy : ⟪z, y⟫_ℝ = 0) (hxy : ⟪x, y⟫_ℝ = 0)
    (hax : ⟪a, x⟫_ℝ = 0) (hby : ⟪b, y⟫_ℝ = 0) :
    2 * sh (gap z x y ∩ cap a ∩ cap b) ≤ sh (gap x z y ∩ cap a) := by
  have hxz : ⟪x, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact hzx
  have hyz : ⟪y, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact hzy
  have hyx : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact hxy
  have hxa : ⟪x, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hax
  set T := gap z x y ∩ cap a ∩ cap b
  have mT : MeasurableSet T :=
    ((measurableSet_gap _ _ _).inter (measurableSet_cap _)).inter (measurableSet_cap _)
  have mR : MeasurableSet (refl x ⁻¹' T) := (refl x).continuous.measurable mT
  have nu : ∀ {p v : E}, v ≠ 0 → (Near p (un v) ↔ Near p v) := fun {p v} hv =>
    show p ∈ cap (un v) ↔ p ∈ cap v by rw [cap_un hv]
  have sT : ∀ p ∈ T, 0 < (⟪p, un z⟫_ℝ * ⟪p, un x⟫_ℝ) * (⟪un b, un z⟫_ℝ * ⟪un b, un x⟫_ℝ) := by
    rintro p ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    exact sign_rule (norm_un hy) (norm_un hz) (norm_un hx) (norm_un hb) (inner_un hyz)
      (inner_un hyx) (inner_un hzx) (inner_un hby) ((nu hz).not.2 h1) ((nu hx).not.2 h2)
      ((nu hb).2 h5)
  have d : Disjoint T (refl x ⁻¹' T) := Set.disjoint_left.mpr fun p h1 h2 => by
    have s1 := sT p h1
    have s2 := sT _ h2
    have e1 : ⟪refl x p, un z⟫_ℝ = ⟪p, un z⟫_ℝ := by
      rw [inner_refl, refl_orth]; simp [un, inner_smul_right, hxz]
    have e2 : ⟪refl x p, un x⟫_ℝ = -⟪p, un x⟫_ℝ := by
      rw [inner_refl, un, map_smul, refl_self]; simp [inner_smul_right]
    rw [e1, e2] at s2
    linarith
  have hsub : T ∪ refl x ⁻¹' T ⊆ gap x z y ∩ cap a := by
    rintro p (⟨⟨⟨h1, h2, h3⟩, h4⟩, -⟩ | ⟨⟨⟨h1, h2, h3⟩, h4⟩, -⟩)
    · exact ⟨⟨h2, h1, h3⟩, h4⟩
    · exact ⟨⟨(near_refl_self x p).not.1 h2, (near_refl_orth hxz p).not.1 h1,
        (near_refl_orth hxy p).not.1 h3⟩, (near_refl_orth hxa p).1 h4⟩
  have := sh_mono hsub
  rw [sh_union d mR, sh_refl] at this
  linarith

/-- **Two neighbours cost at most half of one.** -/
theorem numbers_half {k h : ℝ} (hn : Numbers k h) : Numbers k (k / 2) :=
  ⟨hn.one, fun z x y a b hz hx hy ha hb h1 h2 h3 h4 h5 => by
    have e1 := two_le_half (a := a) hz hx hy hb h1 h2 h3 h4 h5
    have e2 := hn.one x z y a hx hz hy ha (by rw [real_inner_comm]; exact h1) h3 h2 h4
    linarith⟩

end CapRule
