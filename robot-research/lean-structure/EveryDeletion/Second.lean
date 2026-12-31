import EveryDeletion.Field

/-! # Section 3: when the ambiguity is genuine -/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SevenPairs SignField AnyDeletion FourAngles RealEmbeddings Polynomial

namespace EveryDeletion

variable {V : Type} {x : V → E} {S : Set V} {v y z a b d : V} {L K F : Subfield ℝ} {β : Module.Basis (Fin 3) ℝ E} {A C D e e' : E}

/-! ### The nontrivial automorphism -/

open IntermediateField in
/-- **The second embedding of `F = L(√Δ)`**, for `Δ` not a square in `L`: it fixes `L` and changes the sign of `√Δ`. -/
theorem exists_conjugation {D : ℝ} (hD : D ∈ L) (D0 : 0 ≤ D) (n : √D ∉ L) (e : F = rootsField L {D}) :
    ∃ σ : F →+* ℝ, (∀ r : F, (r : ℝ) ∈ L → σ r = r) ∧ ∃ s : F, (s : ℝ) = √D ∧ σ s = -√D := by
  have sq : √D ^ 2 = D := Real.sq_sqrt D0
  let D' : L := ⟨D, hD⟩
  have irr : Irreducible (X ^ 2 - C D' : L[X]) := X_pow_sub_C_irreducible_of_prime Nat.prime_two fun r h => n (by
    have h' : (r : ℝ) ^ 2 = D := congrArg Subtype.val h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sq.trans h'.symm) with k | k <;> rw [k]
    exacts [r.2, L.neg_mem r.2])
  have mon : (X ^ 2 - C D' : L[X]).Monic := monic_X_pow_sub_C _ two_ne_zero
  have ev : ∀ r : ℝ, r ^ 2 = D → aeval r (X ^ 2 - C D' : L[X]) = 0 := fun r h => by
    rw [map_sub, map_pow, aeval_X, aeval_C, h]; exact sub_self D
  have mp := minpoly.eq_of_irreducible_of_monic irr (ev _ sq) mon
  have int : IsIntegral L (√D) := ⟨_, mon, ev _ sq⟩
  have root : -√D ∈ (minpoly L (√D)).aroots ℝ := by
    rw [← mp, mem_aroots]; exact ⟨mon.ne_zero, ev _ (by rw [neg_sq, sq])⟩
  let τ : L⟮√D⟯ →ₐ[L] ℝ := (algHomAdjoinIntegralEquiv L int).symm ⟨_, root⟩
  have τs : τ (AdjoinSimple.gen L (√D)) = -√D := algHomAdjoinIntegralEquiv_symm_apply_gen L int ⟨_, root⟩
  have le : F ≤ L⟮√D⟯.toSubfield := by
    rw [e]
    refine Subfield.closure_le.2 ?_
    rintro r (hr | ⟨w, hw, rfl⟩)
    · exact L⟮√D⟯.algebraMap_mem ⟨r, hr⟩
    · rw [Set.mem_singleton_iff.1 hw]; exact mem_adjoin_simple_self L _
  let ι : F →+* L⟮√D⟯ := Subfield.inclusion le
  refine ⟨(τ : L⟮√D⟯ →+* ℝ).comp ι, fun r hr => ?_, ⟨√D, by rw [e]; exact sqrt_mem_roots⟩, rfl, τs⟩
  exact τ.commutes ⟨r, hr⟩

/-! ### All rays transformed by an embedding that fixes `L` -/

/-- **An embedding of `F` that fixes the metric and the rays of `S` gives a completion.**  All rays have coordinates in `F` in the basis `β`; apply `σ` to the coordinates. -/
theorem completion_of_embedding (hx : IsKS x) (hL : L ≤ cosField x) (hG : GramIn L β) (hS : ∀ s ∈ S, IsKRay L β (x s)) (all : ∀ w, IsKRay (cosField x) β (x w))
    (σ : cosField x →+* ℝ) (hσ : ∀ r : cosField x, (r : ℝ) ∈ L → σ r = r) : ∃ y : V → E, Completion x S y ∧ IsImage x σ y := by
  classical
  have pick : ∀ w, ∃ q : E, KVec (cosField x) β q ∧ (w ∈ S → KVec L β q) ∧ q ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ x w = c • q := fun w => by
    by_cases hw : w ∈ S
    · obtain ⟨q, hq, q0, h⟩ := (hS w hw).vec
      exact ⟨q, fun i => hL (hq i), fun _ => hq, q0, h⟩
    · obtain ⟨q, hq, q0, h⟩ := (all w).vec
      exact ⟨q, hq, fun k => absurd k hw, q0, h⟩
  choose q hq hqS q0 c c0 ec using pick
  let y : V → E := fun w => ∑ i, σ ⟨β.repr (q w) i, hq w i⟩ • β i
  have ry : ∀ w i, β.repr (y w) i = σ ⟨β.repr (q w) i, hq w i⟩ := fun w i => by simp only [y]; rw [β.repr_sum_self]
  have hGF : GramIn (cosField x) β := fun i j => hL (hG i j)
  have inn : ∀ u w, ⟪y u, y w⟫_ℝ = σ ⟨⟪q u, q w⟫_ℝ, (hq u).inner hGF (hq w)⟩ := fun u w => by
    have : (⟨⟪q u, q w⟫_ℝ, (hq u).inner hGF (hq w)⟩ : cosField x) = ∑ i, ∑ j, ⟨β.repr (q u) i, hq u i⟩ * ⟨β.repr (q w) j, hq w j⟩ * ⟨⟪β i, β j⟫_ℝ, hGF i j⟩ := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
      exact inner_repr (b := β) _ _
    rw [this, inner_repr (b := β)]
    simp only [map_sum, map_mul, ry]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hσ ⟨⟪β i, β j⟫_ℝ, _⟩ (hG i j)]
  have cx : ∀ u w, cosSq (x u) (x w) = cosSq (q u) (q w) := fun u w => by rw [ec u, ec w, smul_cosSq (c0 u) (c0 w)]
  have im : IsImage x σ y := fun u w => by
    have : cosF x u w = ⟨⟪q u, q w⟫_ℝ, (hq u).inner hGF (hq w)⟩ ^ 2 / (⟨⟪q u, q u⟫_ℝ, (hq u).inner hGF (hq u)⟩ * ⟨⟪q w, q w⟫_ℝ, (hq w).inner hGF (hq w)⟩) := by
      apply Subtype.ext
      change cosSq (x u) (x w) = ⟪q u, q w⟫_ℝ ^ 2 / (⟪q u, q u⟫_ℝ * ⟪q w, q w⟫_ℝ)
      rw [cx, cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    rw [this, map_div₀, map_mul, map_pow, ← inn, ← inn, ← inn, cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have y0 : ∀ w, y w ≠ 0 := fun w k => by
    have := inn w w
    rw [k, inner_zero_left] at this
    exact inner_self_ne_zero.2 (q0 w) (congrArg Subtype.val ((map_eq_zero σ).1 this.symm))
  refine ⟨y, ⟨⟨y0, fun u w uw r k => ?_, fun u w => ?_⟩, fun s hs => ?_⟩, im⟩
  · have h1 := im u w
    rw [(cosSq_eq_one (y0 u) (y0 w)).2 ⟨r, k⟩] at h1
    have h2 : cosF x u w = 1 := σ.injective (by rw [← h1, map_one])
    obtain ⟨s, es⟩ := (cosSq_eq_one (hx.ne_zero u) (hx.ne_zero w)).1 (congrArg Subtype.val h2)
    exact hx.not_parallel u w uw s es
  · rw [inn, map_eq_zero, ec u, ec w, real_inner_smul_left, real_inner_smul_right, mul_eq_zero, mul_eq_zero, or_iff_right (c0 u), or_iff_right (c0 w)]
    exact ⟨fun k => congrArg Subtype.val k, fun k => Subtype.ext k⟩
  · refine ⟨(c s)⁻¹, inv_ne_zero (c0 s), ?_⟩
    rw [ec s, smul_smul, inv_mul_cancel₀ (c0 s), one_smul]
    refine (β.ext_elem fun i => ?_)
    rw [ry, hσ _ (hqS s hs i)]

theorem SameRays.congruent {x y : V → E} (h : SameRays x y) : CosineField.Congruent x y := ⟨LinearIsometryEquiv.refl ℝ E, fun v => by simpa using h v⟩

/-- An image under an embedding that moves some number is not the system itself, and has another squared cosine. -/
theorem image_differs {σ : cosField x →+* ℝ} {y : V → E} (h : IsImage x σ y) {s : cosField x} (hs : σ s ≠ s) : ¬CosineField.Congruent x y ∧ ∃ u w, cosSq (y u) (y w) ≠ cosSq (x u) (x w) := by
  have id : IsImage x (cosField x).subtype x := fun _ _ => rfl
  have i : ¬CosineField.Congruent x y := fun k => hs (by rw [← image_injective id h k]; rfl)
  refine ⟨i, ?_⟩
  by_contra n; push Not at n
  have h' : IsImage x (cosField x).subtype y := fun u w => n u w
  -- the two embeddings agree on the generators
  have : σ = (cosField x).subtype := by
    have hle : cosField x ≤ (RingHom.eqLocusField σ (cosField x).subtype).map (cosField x).subtype := Subfield.closure_le.2 (by
      rintro _ ⟨u, w, rfl⟩
      exact ⟨cosF x u w, (h u w).symm.trans (h' u w), rfl⟩)
    ext r
    obtain ⟨r', hr', e⟩ := hle r.2
    have : r' = r := Subtype.ext e
    exact this ▸ hr'
  exact hs (by rw [this]; rfl)

/-! ### Exactly two completions -/

section
variable (hx : IsKS x) (hd : DeletionColouring (orthGraph x) S v) (hr : reached x (insert v S) = Set.univ)
include hx hd hr

/-- **`S` does not generate and `F ≠ L`: exactly two completions**, `x` and `y`.  The ray `v` is not where it was, and some squared cosine is different. -/
theorem exactly_two (hn : reached x S ≠ Set.univ) (hF : cosField x ≠ partField x S) :
    ∃ y, Completion x S y ∧ ¬SameRays x y ∧ (∀ r : ℝ, y v ≠ r • x v) ∧ (∃ u w, cosSq (y u) (y w) ≠ cosSq (x u) (x w)) ∧
      ∀ y', Completion x S y' → SameRays x y' ∨ SameRays y y' := by
  obtain ⟨m, m', a, b, d, hB⟩ := exists_blocked hx hd hr hn
  have sel := selection_of_indep hx hd.indep
  have sp := spans hx hd hr
  have hL : partField x S ≤ cosField x := IslandField.partField_le_cosField
  have kn : IslandField.Known (partField x S) x S := by
    have := sel.known_sign (L := partField x S) le_rfl sp
    rwa [signs_of_single hx hd le_rfl hB.first] at this
  obtain ⟨β, A, C, D, e, e', c⟩ := exists_coordinates hx kn hB.mem.1.1 hB.mem.2.1.1 hB.mem.2.2.1
  have eF := c.field_eq hx hB hL hd.indep sp hr
  have ns : √(Delta C D e e') ∉ partField x S := fun k => hF (le_antisymm (eF.le.trans (Subfield.closure_le.2 (by
    rintro r (hr | ⟨w, hw, rfl⟩)
    · exact hr
    · rw [Set.mem_singleton_iff.1 hw]; exact k))) hL)
  obtain ⟨σ, fix, s, es, σs⟩ := exists_conjugation c.coeffs.2.2.2 (c.nonneg hx hB) ns eF
  obtain ⟨y, hy, im⟩ := completion_of_embedding hx hL c.gram c.rays (fun w => eF ▸ c.all_rays hx hB hd.indep hr w) σ fix
  obtain ⟨nc, dif⟩ := image_differs im (s := s) (by
    rw [σs, es]
    intro k
    exact ns ((show √(Delta C D e e') = 0 by linarith) ▸ (partField x S).zero_mem))
  have ny : ¬SameRays x y := fun k => nc k.congruent
  refine ⟨y, hy, ny, fun r k => ny (same_of_v hx hr (Completion.self hx) hy ⟨r, ?_, k⟩), dif, fun y' hy' => ?_⟩
  · rintro rfl; exact hy.graph.ne_zero v (by rw [k, zero_smul])
  · obtain ⟨k, l, kl, h⟩ := two_completions hx hd hr (y := ![x, y, y']) (fun k => by fin_cases k; exacts [Completion.self hx, hy, hy'])
    fin_cases k <;> fin_cases l
    exacts [absurd rfl kl, absurd h ny, Or.inl h, absurd h.symm ny, absurd rfl kl, Or.inr h, Or.inl h.symm, Or.inr h.symm, absurd rfl kl]

/-- **Several fully blocked missed bases, `F ≠ L`: their quadratics on `A⊥` are proportional.**  So two that are not proportional prove `F = L`. -/
theorem proportional (hF : cosField x ≠ partField x S) {y₁ z₁ b₁ d₁ y₂ z₂ b₂ d₂ : V} (h₁ : Blocked x S v y₁ z₁ a b₁ d₁) (h₂ : Blocked x S v y₂ z₂ a b₂ d₂)
    (hn : reached x S ≠ Set.univ) : ∃ r : ℝ, r ≠ 0 ∧ ∀ p : E, ⟪x a, p⟫_ℝ = 0 → con (x b₂) (x d₂) p = r * con (x b₁) (x d₁) p := by
  obtain ⟨y, hy, -, ny, -⟩ := exactly_two hx hd hr hn hF
  have self := Completion.self (S := S) hx
  obtain ⟨a1, r1⟩ := h₁.root hx self; obtain ⟨-, r2⟩ := h₂.root hx self
  obtain ⟨a2, s1⟩ := h₁.root hx hy; obtain ⟨-, s2⟩ := h₂.root hx hy
  have n1 : pol (x b₁) (x d₁) (x v) (y v) ≠ 0 := fun k => no_line (h₁.oblique hx hd.indep) (hx.ne_zero v) ny r1 s1 k
  have n2 : pol (x b₂) (x d₂) (x v) (y v) ≠ 0 := fun k => no_line (h₂.oblique hx hd.indep) (hx.ne_zero v) ny r2 s2 k
  refine ⟨_, div_ne_zero n2 n1, fun p hp => ?_⟩
  obtain ⟨s, t, rfl⟩ := span_plane (hx.ne_zero a) a1 a2 (different_indep (hx.ne_zero v) ny) hp
  rw [con_comb, con_comb, r1, r2, s1, s2]
  field_simp
  ring

omit hd hr in
/-- **`S` generates and `F ≠ L`: a second labelled placement**, in which the rays of `S` have the same squared cosines but `S` is not where it was, not even after an isometry. -/
theorem second_placement (hg : reached x S = Set.univ) (hF : cosField x ≠ partField x S) (h1 : OneRoot (partField x S) (cosField x)) :
    ∃ y, SameGraph x y ∧ (∀ s ∈ S, ∀ t ∈ S, cosSq (y s) (y t) = cosSq (x s) (x t)) ∧ (∃ u w, cosSq (y u) (y w) ≠ cosSq (x u) (x w)) ∧
      ¬∃ U : E ≃ₗᵢ[ℝ] E, ∀ s ∈ S, ∃ r : ℝ, r ≠ 0 ∧ y s = r • U (x s) := by
  obtain ⟨A, hA, A0, eF⟩ := h1.root
  have hL : partField x S ≤ cosField x := IslandField.partField_le_cosField
  have ns : √A ∉ partField x S := fun k => hF (le_antisymm (eF.le.trans (Subfield.closure_le.2 (by
    rintro r (hr | ⟨w, hw, rfl⟩)
    · exact hr
    · rw [Set.mem_singleton_iff.1 hw]; exact k))) hL)
  obtain ⟨σ, fix, s, es, σs⟩ := exists_conjugation hA A0 ns eF
  obtain ⟨y, hy, im, -⟩ := (every_embedding hx).1 σ
  obtain ⟨nc, dif⟩ := image_differs im (s := s) (by
    rw [σs, es]
    intro k
    exact ns ((show √A = 0 by linarith) ▸ (partField x S).zero_mem))
  refine ⟨y, hy, fun s hs t ht => ?_, dif, ?_⟩
  · rw [im s t, fix _ (Subfield.subset_closure ⟨s, hs, t, ht, rfl⟩)]; rfl
  · rintro ⟨U, hU⟩
    have g : SameGraph x (fun w => U (x w)) := ⟨fun w k => hx.ne_zero w (by simpa using k), fun u w uw r k => hx.not_parallel u w uw r (U.injective (by rw [map_smul]; exact k)),
      fun u w => by rw [U.inner_map_map]⟩
    have ru : reached (fun w => U (x w)) S = Set.univ :=
      Set.eq_univ_of_univ_subset (hg ▸ reached_least (fun w hw => .start w hw) fun w p hp q hq pq h1 h2 => .perp w p q hp hq pq (g.graph ▸ h1) (g.graph ▸ h2))
    have k := IslandField.agree (g.isKS hx) (hy.isKS hx) (hy.graph.trans g.graph.symm) hU
    exact nc ⟨U, fun w => k w (ru ▸ Set.mem_univ w)⟩

end

end EveryDeletion
