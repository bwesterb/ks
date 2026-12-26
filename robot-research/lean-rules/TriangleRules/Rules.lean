import TriangleRules.Frame

/-! Rules 1 and 2, from the frame lemma. -/

open scoped InnerProductSpace

namespace TriangleRules

/-- Two orthogonal nonzero vectors can be scaled and completed to a frame. -/
theorem exists_frame {p q : E} (hp : p ≠ 0) (hq : q ≠ 0) (h : ⟪p, q⟫_ℝ = 0) :
    ∃ a b c : E, IsFrame a b c ∧ (∃ r : ℝ, r ≠ 0 ∧ a = r • p) ∧ ∃ r : ℝ, r ≠ 0 ∧ b = r • q := by
  let n : E := !₂[p 1 * q 2 - p 2 * q 1, p 2 * q 0 - p 0 * q 2, p 0 * q 1 - p 1 * q 0]
  have n0 : n 0 = p 1 * q 2 - p 2 * q 1 := rfl
  have n1 : n 1 = p 2 * q 0 - p 0 * q 2 := rfl
  have n2 : n 2 = p 0 * q 1 - p 1 * q 0 := rfl
  have pn : ⟪p, n⟫_ℝ = 0 := by rw [inner_eq, n0, n1, n2]; ring
  have qn : ⟪q, n⟫_ℝ = 0 := by rw [inner_eq, n0, n1, n2]; ring
  have hn : n ≠ 0 := by
    intro h0
    have e : ⟪n, n⟫_ℝ = ⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪p, q⟫_ℝ ^ 2 := by
      simp only [inner_eq, n0, n1, n2]; ring
    have h1 : 0 < ⟪p, p⟫_ℝ := real_inner_self_pos.2 hp
    have h2 : 0 < ⟪q, q⟫_ℝ := real_inner_self_pos.2 hq
    have := mul_pos h1 h2
    rw [h, h0] at e
    simp only [inner_zero_left] at e
    linarith
  have np := norm_ne_zero_iff.2 hp
  have nq := norm_ne_zero_iff.2 hq
  have nn := norm_ne_zero_iff.2 hn
  refine ⟨‖p‖⁻¹ • p, ‖q‖⁻¹ • q, ‖n‖⁻¹ • n, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨_, inv_ne_zero np, rfl⟩, ⟨_, inv_ne_zero nq, rfl⟩⟩
  · simp [norm_smul, np]
  · simp [norm_smul, nq]
  · simp [norm_smul, nn]
  · simp [real_inner_smul_left, real_inner_smul_right, h]
  · simp [real_inner_smul_left, real_inner_smul_right, pn]
  · simp [real_inner_smul_left, real_inner_smul_right, qn]

theorem exists_orth (p : E) : ∃ q : E, q ≠ 0 ∧ ⟪p, q⟫_ℝ = 0 := by
  by_cases h : p 0 = 0 ∧ p 1 = 0
  · refine ⟨!₂[1, 0, 0], fun h0 => ?_, ?_⟩
    · have := congrArg (fun v : E => v 0) h0
      simp at this
    · rw [inner_eq]; simp [h.1]
  · refine ⟨!₂[-p 1, p 0, 0], fun h0 => h ?_, ?_⟩
    · have h1 := congrArg (fun v : E => v 0) h0
      have h2 := congrArg (fun v : E => v 1) h0
      simp at h1 h2
      exact ⟨h2, h1⟩
    · rw [inner_eq]; simp; ring

/-- The frame turned about `a`; `t` is the tangent of the angle. -/
theorem IsFrame.turn {a b c : E} (h : IsFrame a b c) (t : ℝ) :
    ∃ s : ℝ, s ≠ 0 ∧ IsFrame a (s • (b + t • c)) (s • (c - t • b)) := by
  obtain ⟨na, nb, nc, ab, ac, bc⟩ := h
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
  have bb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nb]; norm_num
  have cc : ⟪c, c⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, nc]; norm_num
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hs : (√(1 + t ^ 2))⁻¹ * (√(1 + t ^ 2))⁻¹ * (1 + t ^ 2) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  refine ⟨(√(1 + t ^ 2))⁻¹, inv_ne_zero (Real.sqrt_pos.2 hpos).ne', na, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      bb, cc, bc, cb]
    linear_combination hs
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      bb, cc, bc, cb]
    linear_combination hs
  · simp [inner_add_right, real_inner_smul_right, ab, ac]
  · simp [inner_sub_right, real_inner_smul_right, ab, ac]
  · simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      bb, cc, bc, cb]
    ring

section
variable {V : Type}

/-- Four different members of a finite set with property `P`. -/
theorem four_le {T : Finset (Finset V)} {P : Finset V → Prop} [DecidablePred P]
    {t : Fin 4 → Finset V} (hi : Function.Injective t) (h : ∀ k, t k ∈ T ∧ P (t k)) :
    4 ≤ (T.filter P).card := by
  classical
  have h1 : (Finset.univ.image t).card = 4 := by
    rw [Finset.card_image_of_injective _ hi]; simp
  rw [← h1]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs
  exact Finset.mem_filter.2 (h k)

end

theorem planeRule : PlaneRule := by
  classical
  intro V x T n hT hU hn
  obtain ⟨q, hq, hnq⟩ := exists_orth n
  obtain ⟨a, b, c, hf, ⟨r, hr, rfl⟩, -⟩ := exists_frame hn hq hnq
  -- the finitely many bad angles
  let bad : Finset ℝ := (T.biUnion id).biUnion fun v =>
    {-(⟪x v, b⟫_ℝ / ⟪x v, c⟫_ℝ), ⟪x v, c⟫_ℝ / ⟪x v, b⟫_ℝ}
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  have good : ∀ s ∈ T, ∀ v ∈ s, (⟪x v, b⟫_ℝ ≠ 0 ∨ ⟪x v, c⟫_ℝ ≠ 0) →
      ⟪x v, b⟫_ℝ + t * ⟪x v, c⟫_ℝ ≠ 0 ∧ ⟪x v, c⟫_ℝ - t * ⟪x v, b⟫_ℝ ≠ 0 := by
    intro s hs v hv h0
    have hv' : t ≠ -(⟪x v, b⟫_ℝ / ⟪x v, c⟫_ℝ) ∧ t ≠ ⟪x v, c⟫_ℝ / ⟪x v, b⟫_ℝ := by
      constructor <;> rintro rfl <;> apply ht <;>
        exact Finset.mem_biUnion.2 ⟨v, Finset.mem_biUnion.2 ⟨s, hs, hv⟩, by simp⟩
    constructor <;> intro h1
    · have hc : ⟪x v, c⟫_ℝ ≠ 0 := by
        intro hc; rw [hc] at h1 h0; simp at h1 h0; exact h0 h1
      apply hv'.1; field_simp; linarith
    · have hb : ⟪x v, b⟫_ℝ ≠ 0 := by
        intro hb; rw [hb] at h1 h0; simp at h1 h0; exact h0 h1
      apply hv'.2; field_simp; linarith
  obtain ⟨s, hs, hf'⟩ := hf.turn t
  obtain ⟨g, hi, hg⟩ := frameLemma x T _ _ _ hT hU hf' (by
    intro w hw
    obtain ⟨h3, h0, ho⟩ := hT w hw
    by_contra hc
    push Not at hc
    -- a member that is not on the line of `n` is on no axis
    have on : ∀ v ∈ w, ⟪x v, b⟫_ℝ = 0 ∧ ⟪x v, c⟫_ℝ = 0 := by
      intro v hv
      by_contra hne
      obtain ⟨g1, g2⟩ := good w hw v hv (by tauto)
      have := hc v hv
      simp only [OnAxis, inner_add_right, inner_sub_right, real_inner_smul_right, mul_eq_zero,
        hs, g1, g2, and_false, or_false] at this
    obtain ⟨u, v, z, huv, -, -, rfl⟩ := Finset.card_eq_three.1 h3
    have hu := on u (by simp)
    have hv := on v (by simp)
    have huv' := ho u (by simp) v (by simp) huv
    rw [hf.inner, hu.1, hu.2] at huv'
    have e1 := hf.ne (h0 u (by simp))
    have e2 := hf.ne (h0 v (by simp))
    simp only [zero_mul, add_zero, mul_eq_zero] at huv'
    tauto)
  refine four_le hi fun k => ⟨(hg k).1, fun v hv h => ((hg k).2.1 v hv).1 ?_⟩
  rw [real_inner_smul_right, h, mul_zero]

theorem twoPlaneRule : TwoPlaneRule := by
  classical
  intro V x T p q hT hU hp hq hpq hno
  obtain ⟨a, b, c, hf, ⟨r, hr, rfl⟩, ⟨s, hs, rfl⟩⟩ := exists_frame hp hq hpq
  obtain ⟨g, hi, hg⟩ := frameLemma x T _ _ _ hT hU hf (by
    intro w hw
    by_contra hc
    push Not at hc
    apply hno
    refine ⟨w, hw, ?_⟩
    obtain ⟨h3, h0, ho⟩ := hT w hw
    obtain ⟨u, v, z, huv, huz, hvz, rfl⟩ := Finset.card_eq_three.1 h3
    have o1 := ho u (by simp) v (by simp) huv
    have o2 := ho u (by simp) z (by simp) huz
    have o3 := ho v (by simp) z (by simp) hvz
    rw [hf.inner] at o1 o2 o3
    have := axes_all (hf.ne (h0 u (by simp))) (hf.ne (h0 v (by simp))) (hf.ne (h0 z (by simp)))
      o1 o2 o3 (hc u (by simp)) (hc v (by simp)) (hc z (by simp))
    have A : ∀ v : E, ⟪v, s • q⟫_ℝ = 0 ∧ ⟪v, c⟫_ℝ = 0 → ∃ r' : ℝ, v = r' • p := by
      rintro v ⟨h1, h2⟩
      exact ⟨⟪v, r • p⟫_ℝ * r, by
        conv_lhs => rw [hf.repr v, h1, h2]
        simp [smul_smul]⟩
    have B : ∀ v : E, ⟪v, r • p⟫_ℝ = 0 ∧ ⟪v, c⟫_ℝ = 0 → ∃ r' : ℝ, v = r' • q := by
      rintro v ⟨h1, h2⟩
      exact ⟨⟪v, s • q⟫_ℝ * s, by
        conv_lhs => rw [hf.repr v, h1, h2]
        simp [smul_smul]⟩
    obtain ⟨h1, h2⟩ := this
    constructor
    · rcases h1 with h | h | h
      · exact ⟨u, by simp, A _ h⟩
      · exact ⟨v, by simp, A _ h⟩
      · exact ⟨z, by simp, A _ h⟩
    · rcases h2 with h | h | h
      · exact ⟨u, by simp, B _ h⟩
      · exact ⟨v, by simp, B _ h⟩
      · exact ⟨z, by simp, B _ h⟩)
  refine four_le hi fun k => ⟨(hg k).1, fun v hv => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (hg k).2.1 v hv
  refine ⟨fun h => h1 ?_, fun h => h2 ?_, fun r' s' h => h3 ?_⟩
  · rw [real_inner_smul_right, h, mul_zero]
  · rw [real_inner_smul_right, h, mul_zero]
  · have e1 : ⟪p, c⟫_ℝ = 0 := by
      have := hf.2.2.2.2.1; rw [real_inner_smul_left] at this; simpa [hr] using this
    have e2 : ⟪q, c⟫_ℝ = 0 := by
      have := hf.2.2.2.2.2; rw [real_inner_smul_left] at this; simpa [hs] using this
    rw [h, inner_add_left, real_inner_smul_left, real_inner_smul_left, e1, e2]; simp

/-- Fewer forbidden pairs make it easier to colour: uncolourable with the pairs of `G` implies
uncolourable with all orthogonal pairs. -/
theorem GraphUncolourable.vector {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)}
    {x : V → E} (hx : IsEmbedding G x) (h : GraphUncolourable G T) : VectorUncolourable x T :=
  fun c hc => h c fun v hv w hw ha => hc v hv w hw ha.ne (hx.orth v w ha)

theorem rule1Listed : Rule1Listed := by
  classical
  intro V G K T x hx hK hT hU r
  refine (planeRule x T (x r) hT (hU.vector hx) (hx.ne_zero r)).trans (Finset.card_le_card ?_)
  intro t ht
  simp only [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, fun v hv ha => ht.2 v hv (by rw [real_inner_comm]; exact hK r v ha)⟩

theorem rule2Listed : Rule2Listed := by
  classical
  intro V G K T x hx hK hT hU r u hru ho hno
  refine (twoPlaneRule x T (x r) (x u) hT (hU.vector hx) (hx.ne_zero r) (hx.ne_zero u) ho
    ?_).trans (Finset.card_le_card ?_)
  · rintro ⟨t, ht, ⟨v, hv, a, ha⟩, ⟨w, hw, b, hb⟩⟩
    have e1 : r = v := by by_contra h; exact hx.not_parallel r v h a ha
    have e2 : u = w := by by_contra h; exact hx.not_parallel u w h b hb
    subst e1 e2
    exact hno ⟨t, ht, hv, hw⟩
  · intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, fun v hv => ⟨fun ha => (ht.2 v hv).1 (by rw [real_inner_comm]; exact hK r v ha),
      fun ha => (ht.2 v hv).2.1 (by rw [real_inner_comm]; exact hK u v ha)⟩⟩

theorem realizes_triangles {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → E} (hx : IsEmbedding G x) :
    Realizes x (G.cliqueFinset 3) := by
  intro t ht
  rw [SimpleGraph.mem_cliqueFinset_iff] at ht
  exact ⟨ht.card_eq, fun v _ => hx.ne_zero v,
    fun v hv w hw h => hx.orth v w (ht.isClique hv hw h)⟩

theorem rule1 : Rule1 := by
  intro V _ G x hx hU r
  classical
  convert rule1Listed G G _ x hx hx.orth (realizes_triangles hx) hU r

theorem rule2 : Rule2 := by
  intro V _ G x hx hU r u hru hno
  classical
  convert rule2Listed G G _ x hx hx.orth (realizes_triangles hx) hU r u hru.ne (hx.orth r u hru) ?_
  rintro ⟨t, ht, hr, hu⟩
  rw [SimpleGraph.mem_cliqueFinset_iff] at ht
  obtain ⟨w, hw, h⟩ : ∃ w ∈ t, w ≠ r ∧ w ≠ u := by
    by_contra hc
    push Not at hc
    have : t ⊆ {r, u} := fun w hw => by
      by_cases h : w = r
      · simp [h]
      · simp [hc w hw h]
    have := Finset.card_le_card this
    rw [ht.card_eq] at this
    have := Finset.card_le_two (a := r) (b := u)
    omega
  exact hno ⟨w, ht.isClique hr hw h.1.symm, ht.isClique hu hw h.2.symm⟩

end TriangleRules
