import FlexibleEighteen.Even
import FlexibleEighteen.Odd
import FlexibleEighteen.Three
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-!
# A critical failure of three colours on 18 rays that moves (math-model 049zzl): the theorems

No theorem here has a hypothesis, except `smallest`, which takes the lower bound of the text (`RigidBelow`) as a named hypothesis.
-/

open scoped InnerProductSpace
open TriangleRules ThreeSquares IntermediateField
open SevenAndThree (RealRays)
open RigidFifteen (cosField)

namespace FlexibleEighteen

/-- **Section 1.**  The graph has 32 edges and no proper three-colouring; leaving out any one edge gives one; so does leaving out any vertex. -/
theorem graph_critical : graph18.edgeFinset.card = 32 ∧ EdgeCritical graph18 ∧ RigidFifteen.Critical graph18 := ⟨card_edges18, edgeCritical18, critical18⟩

/-- **Section 2.**  For every `t` in an open interval about `5/4` (that is, `x = 1/t` about `4/5`) the eighteen vectors `rays t` are different real rays whose right angles are
exactly the 32 edges; the squared cosine between 9 and 1 is `1/(1+t) = x/(1+x)`; and (section 3) the field of all squared cosines is `ℚ(t, √f(t))`. -/
theorem placements : ∃ ε > 0, ∀ t : ℝ, |t - 5 / 4| < ε →
    RealRays (rays t) ∧ orthGraph (rays t) = graph18 ∧ cosSq (rays t 9) (rays t 1) = 1 / (1 + t) ∧ cosField (rays t) = ℚ⟮t, √(f t)⟯ := by
  obtain ⟨ε, ε0, h⟩ := good_nhds
  exact ⟨ε, ε0, fun t ht => ⟨good_rays (h t ht), good_orth (h t ht), cos_nine_one (h t ht).1, field_rays (h t ht)⟩⟩

/-- **The shape varies**: on that interval different parameters never give the same shape, even with the names of the rays kept. -/
theorem shapes_differ : ∃ ε > 0, ∀ t s : ℝ, |t - 5 / 4| < ε → |s - 5 / 4| < ε → SameShape (rays t) (rays s) → t = s := by
  obtain ⟨ε, ε0, h⟩ := good_nhds
  exact ⟨ε, ε0, fun t s ht hs k => shape_ne (h t ht) (h s hs) k⟩

/-- **The graph moves**: a continuous family of placements with different shapes at its two ends. -/
theorem moves18 : Moves graph18 := by
  obtain ⟨ε, ε0, h⟩ := good_nhds
  have g : ∀ s ∈ Set.Icc (0 : ℝ) 1, Good (5 / 4 + s * (ε / 2)) := fun s hs => h _ (by
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hs.1 (by positivity))]; nlinarith [hs.2])
  refine ⟨fun s => rays (5 / 4 + s * (ε / 2)), fun i s hs => ?_, fun s hs => ⟨good_rays (g s hs), good_orth (g s hs)⟩, fun k => ?_⟩
  · exact (ContinuousAt.comp (g := fun t => rays t i) (f := fun s : ℝ => 5 / 4 + s * (ε / 2)) (cont_rays (g s hs).1 i) (by fun_prop)).continuousWithinAt
  · have := shape_ne (g 0 (by simp)) (g 1 (by simp)) k
    linarith

theorem f_mem (t : ℝ) : f t ∈ ℚ⟮t⟯ := by
  have m := mem_adjoin_simple_self ℚ t
  unfold f
  exact sub_mem (pow_mem m 2) (mul_mem (mul_mem (by simp) (add_mem (one_mem _) (pow_mem m 3))) (pow_mem (sub_mem (one_mem _) m) 2))

/-- **Section 4, every degree, as near to the centre as one likes.** -/
theorem every_degree_near (d : ℕ) (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, |t - 5 / 4| < δ ∧ RealRays (rays t) ∧ orthGraph (rays t) = graph18 ∧ Module.finrank ℚ (cosField (rays t)) = d := by
  obtain ⟨ε, ε0, h⟩ := good_nhds
  have m0 : 0 < min δ ε := lt_min hδ ε0
  have hg : ∀ t : ℝ, |t - 5 / 4| < min δ ε → Good t := fun t ht => h t (lt_of_lt_of_le ht (min_le_right _ _))
  have fin : ∀ t : ℝ, |t - 5 / 4| < min δ ε → Module.finrank ℚ (cosField (rays t)) = d →
      ∃ t : ℝ, |t - 5 / 4| < δ ∧ RealRays (rays t) ∧ orthGraph (rays t) = graph18 ∧ Module.finrank ℚ (cosField (rays t)) = d :=
    fun t ht e => ⟨t, lt_of_lt_of_le ht (min_le_left _ _), good_rays (hg t ht), good_orth (hg t ht), e⟩
  rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
  · rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm
    · exact fin (5 / 4) (by simpa using m0) degree_two
    · obtain ⟨t, ht, deg, ns⟩ := even_point hm m0
      exact fin t ht (by rw [field_rays (hg t ht), finrank_sqrt (f_mem t) (Real.sq_sqrt (hg t ht).2.1.le) ns, deg])
  · rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm
    · obtain ⟨t, ht, deg, mem⟩ := three_point m0 hg
      exact fin t ht (by rw [field_rays (hg t ht), adjoin_mem mem, deg])
    · obtain ⟨t, ht, deg, mem⟩ := odd_point (m - 2) m0 (fun t ht => ⟨(hg t ht).1, (hg t ht).2.1⟩)
      exact fin t ht (by rw [field_rays (hg t ht), adjoin_mem mem, deg]; omega)

/-- **Section 4: every degree `d ≥ 2`.**  There are eighteen different real rays whose right angles are exactly the 32 edges and whose field of squared cosines has degree `d` over `ℚ`. -/
theorem every_degree (d : ℕ) (hd : 2 ≤ d) : ∃ x : Fin 18 → E, RealRays x ∧ orthGraph x = graph18 ∧ Module.finrank ℚ (cosField x) = d := by
  obtain ⟨t, -, h⟩ := every_degree_near d hd one_pos
  exact ⟨rays t, h⟩

/-- **Transcendence degree one**: a placement whose field of squared cosines is `ℚ(t, v)` with `t` transcendental and `v² = f(t)`. -/
theorem transcendental_point : ∃ t v : ℝ, Transcendental ℚ t ∧ v ^ 2 = f t ∧ RealRays (rays t) ∧ orthGraph (rays t) = graph18 ∧ cosField (rays t) = ℚ⟮t, v⟯ := by
  obtain ⟨ε, ε0, h⟩ := good_nhds
  have tc : Transcendental ℚ (liouvilleNumber 2) := fun a => transcendental_liouvilleNumber (le_refl 2) ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 a)
  obtain ⟨n, hn⟩ := exists_nat_gt (|liouvilleNumber 2| / ε)
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have g : Good (5 / 4 + liouvilleNumber 2 / n) := h _ (by
    rw [add_sub_cancel_left, abs_div, abs_of_pos n0, div_lt_iff₀ n0]
    rw [div_lt_iff₀ ε0] at hn; linarith)
  refine ⟨5 / 4 + liouvilleNumber 2 / n, √(f (5 / 4 + liouvilleNumber 2 / n)), fun a => tc ?_, Real.sq_sqrt g.2.1.le, good_rays g, good_orth g, field_rays g⟩
  have e : liouvilleNumber 2 = algebraMap ℚ ℝ n * ((5 / 4 + liouvilleNumber 2 / n) - algebraMap ℚ ℝ (5 / 4)) := by
    simp; field_simp
  rw [e]
  exact isAlgebraic_iff_isIntegral.2 (isIntegral_algebraMap.mul ((isAlgebraic_iff_isIntegral.1 a).sub isIntegral_algebraMap))

/-- **The theorem of the text**, with its lower bound as the named hypothesis `RigidBelow`: 18 is the least number of vertices of an inclusion-minimal failure of proper
three-colouring that moves. -/
theorem smallest (H : RigidBelow) : IsLeast {n | ∃ G : SimpleGraph (Fin n), RigidFifteen.Critical G ∧ Moves G} 18 :=
  ⟨⟨graph18, critical18, moves18⟩, fun n ⟨G, c, m⟩ => by by_contra k; exact H n (by omega) G c m⟩

end FlexibleEighteen
