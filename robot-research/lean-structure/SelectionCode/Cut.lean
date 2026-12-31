import SelectionCode.Code

/-!
# The rank of a cut (082b, section 2)
-/

namespace SelectionCode

open Classical Module TriangleRules

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)}

omit [Fintype V] in
/-- **Gluing**: two words that agree on the common rays of `A` and `D`; each base is a site of `A` or of `D`. -/
lemma glue {A D : Finset (Finset V)} (hT : ∀ t ∈ T, t ∈ A ∨ t ∈ D) {b b' : V → F2} (hb : ∀ t ∈ T, t ∈ A → ∑ v ∈ t, b v = 0) (hb' : ∀ t ∈ T, t ∈ D → ∑ v ∈ t, b' v = 0)
    (e : ∀ v ∈ rays A ∩ rays D, b v = b' v) : ∃ g ∈ code T, (∀ v ∈ rays A, g v = b v) ∧ ∀ v ∈ rays D, g v = b' v := by
  have h1 : ∀ v ∈ rays A, (if v ∈ rays A then b v else b' v) = b v := fun v hv => if_pos hv
  have h2 : ∀ v ∈ rays D, (if v ∈ rays A then b v else b' v) = b' v := fun v hv => by
    by_cases h : v ∈ rays A
    · rw [if_pos h]; exact e v (Finset.mem_inter.2 ⟨h, hv⟩)
    · exact if_neg h
  refine ⟨fun v => if v ∈ rays A then b v else b' v, fun t ht => ?_, h1, h2⟩
  rcases hT t ht with h | h
  · rw [Finset.sum_congr rfl fun v hv => h1 v (mem_rays.2 ⟨t, h, hv⟩)]; exact hb t ht h
  · rw [Finset.sum_congr rfl fun v hv => h2 v (mem_rays.2 ⟨t, h, hv⟩)]; exact hb' t ht h

/-- `V_A ∩ V_D` is spanned by the labels of the common rays. -/
theorem labels_inter {A D : Finset (Finset V)} (hT : ∀ t ∈ T, t ∈ A ∨ t ∈ D) :
    labels T (rays A) ⊓ labels T (rays D) = labels T (rays A ∩ rays D) := by
  refine le_antisymm (fun f hf => ?_) (le_inf (labels_mono Finset.inter_subset_left) (labels_mono Finset.inter_subset_right))
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf
  rw [mem_labels] at h1 h2 ⊢
  intro b hb
  obtain ⟨g, hg, gA, gD⟩ := glue hT (b := 0) (b' := b.1) (fun t _ _ => by simp) (fun t ht _ => b.2 t ht) fun v hv => (hb v hv).symm
  have e1 := h1 ⟨g, hg⟩ fun v hv => gA v hv
  have e2 := h2 (b - ⟨g, hg⟩) fun v hv => by
    change b.1 v - g v = 0
    rw [gD v hv, sub_self]
  rwa [map_sub, e1, sub_zero] at e2

/-- **The second equality of (1)**: `h = dim V_A + dim V_D - d`, when every ray is at a site. -/
theorem rk_cut {A D : Finset (Finset V)} (hT : ∀ t ∈ T, t ∈ A ∨ t ∈ D) (hV : ∀ v, v ∈ rays A ∨ v ∈ rays D) :
    rk T (rays A ∩ rays D) + finrank F2 (code T) = rk T (rays A) + rk T (rays D) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (labels T (rays A)) (labels T (rays D))
  rw [labels_inter hT, ← labels_union, show rays A ∪ rays D = Finset.univ by ext v; simpa using hV v] at h
  have := rk_univ (T := T)
  unfold rk at *
  omega

/-! ### The boundary strings -/

/-- The attainable strings on `U`: the restrictions of the words. -/
noncomputable def strings (T : Finset (Finset V)) (U : Finset V) : Submodule F2 ({v // v ∈ U} → F2) := LinearMap.range ((LinearMap.funLeft F2 F2 (Subtype.val : {v // v ∈ U} → V)).comp (code T).subtype)

lemma mem_strings {U : Finset V} {s : {v // v ∈ U} → F2} : s ∈ strings T U ↔ ∃ b ∈ code T, ∀ v : {v // v ∈ U}, s v = b v.1 := by
  unfold strings
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨b.1, b.2, fun _ => rfl⟩
  · rintro ⟨b, hb, h⟩; exact ⟨⟨b, hb⟩, funext fun v => (h v).symm⟩

/-- The attainable strings on `U` form a space of dimension `rk U`. -/
theorem finrank_strings (U : Finset V) : finrank F2 (strings T U) = rk T U := by
  have h := LinearMap.finrank_range_add_finrank_ker ((LinearMap.funLeft F2 F2 (Subtype.val : {v // v ∈ U} → V)).comp (code T).subtype)
  have e : LinearMap.ker ((LinearMap.funLeft F2 F2 (Subtype.val : {v // v ∈ U} → V)).comp (code T).subtype) = van T U := by
    ext b
    rw [LinearMap.mem_ker, mem_van, funext_iff]
    exact ⟨fun h v hv => h ⟨v, hv⟩, fun h v => h v.1 v.2⟩
  rw [e, ← rk_add_van U] at h
  exact Nat.add_right_cancel h

theorem card_strings (U : Finset V) : Nat.card (strings T U) = 2 ^ rk T U := by
  rw [← finrank_strings, Module.natCard_eq_pow_finrank (K := F2)]; simp

/-! ### The matrix -/

/-- A 0-1 matrix whose ones are disjoint full rectangles, one for each value of `β`. -/
lemma rank_blocks {K : Type} [Field K] {R C B : Type} [Fintype R] [Fintype C] {W : Type} (S : Set W) (r : W → R) (c : W → C) (β : W → B) [Fintype (β '' S)]
    (hr : ∀ w ∈ S, ∀ w' ∈ S, r w = r w' → β w = β w') (hc : ∀ w ∈ S, ∀ w' ∈ S, c w = c w' → β w = β w')
    (hg : ∀ w ∈ S, ∀ w' ∈ S, β w = β w' → ∃ g ∈ S, r g = r w ∧ c g = c w') :
    (Matrix.of fun i j => if ∃ w ∈ S, r w = i ∧ c w = j then (1 : K) else 0).rank = Fintype.card (β '' S) := by
  set M : Matrix R C K := Matrix.of fun i j => if ∃ w ∈ S, r w = i ∧ c w = j then (1 : K) else 0 with hM
  refine le_antisymm ?_ ?_
  · let P : Matrix R (β '' S) K := fun i z => if ∃ w ∈ S, r w = i ∧ β w = z.1 then 1 else 0
    let Q : Matrix (β '' S) C K := fun z j => if ∃ w ∈ S, c w = j ∧ β w = z.1 then 1 else 0
    have : M = P * Q := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [P, Q, ite_mul, one_mul, zero_mul, ← ite_and]
      change (if _ then _ else _) = _
      by_cases h : ∃ w ∈ S, r w = i ∧ c w = j
      · obtain ⟨w, hw, h1, h2⟩ := h
        rw [if_pos ⟨w, hw, h1, h2⟩, Finset.sum_eq_single (⟨β w, w, hw, rfl⟩ : β '' S), if_pos ⟨⟨w, hw, h1, rfl⟩, w, hw, h2, rfl⟩]
        · intro z _ n
          rw [if_neg]
          rintro ⟨⟨u, hu, e1, e2⟩, -⟩
          exact n (Subtype.ext (e2.symm.trans (hr u hu w hw (e1.trans h1.symm))))
        · intro n; exact (n (Finset.mem_univ _)).elim
      · rw [if_neg h, Finset.sum_eq_zero]
        intro z _
        rw [if_neg]
        rintro ⟨⟨u, hu, e1, e2⟩, w, hw, e3, e4⟩
        obtain ⟨g, hg, g1, g2⟩ := hg u hu w hw (e2.trans e4.symm)
        exact h ⟨g, hg, g1.trans e1, g2.trans e3⟩
    rw [this]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  · choose w hw hz using fun z : β '' S => z.2
    have : M.submatrix (fun z => r (w z)) (fun z => c (w z)) = 1 := by
      ext z z'
      change (if _ then _ else _) = _
      rw [Matrix.one_apply]
      by_cases e : z = z'
      · subst e; rw [if_pos rfl, if_pos ⟨w z, hw z, rfl, rfl⟩]
      · rw [if_neg e, if_neg]
        rintro ⟨u, hu, h1, h2⟩
        exact e (Subtype.ext (by rw [← hz z, ← hz z', ← hr u hu _ (hw z) h1, ← hc u hu _ (hw z') h2]))
    have h := Matrix.rank_submatrix_le M (fun z => r (w z)) (fun z => c (w z))
    rwa [this, Matrix.rank_one] at h

/-- **The rank of the matrix of a cut is `2 ^ h`, over any field**; `h` is the number of independent labels at the common rays. -/
theorem rank_cut (K : Type) [Field K] {A D : Finset (Finset V)} (hT : ∀ t ∈ T, t ∈ A ∨ t ∈ D) : (cutMatrix T K A D).rank = 2 ^ rk T (rays A ∩ rays D) := by
  have same : ∀ {A : Finset (Finset V)} {b b' : V → F2}, read A b = read A b' ↔ ∀ v ∈ rays A, b v = b' v := by
    intro A b b'
    constructor
    · intro e v hv
      obtain ⟨F, hF, hv⟩ := mem_rays.1 hv
      exact congrFun (congrFun e ⟨F, hF⟩) ⟨v, hv⟩
    · intro h; funext F v; exact h _ (mem_rays.2 ⟨F.1, F.2, v.2⟩)
  let β : (V → F2) → {v // v ∈ rays A ∩ rays D} → F2 := fun b v => b v.1
  have hβ : ∀ {b b'}, β b = β b' ↔ ∀ v ∈ rays A ∩ rays D, b v = b' v := fun {b b'} => ⟨fun e v hv => congrFun e ⟨v, hv⟩, fun h => funext fun v => h _ v.2⟩
  have e : β '' (code T : Set (V → F2)) = (strings T (rays A ∩ rays D) : Set _) := by
    ext s
    rw [SetLike.mem_coe, mem_strings]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨b, hb, fun _ => rfl⟩
    · rintro ⟨b, hb, h⟩; exact ⟨b, hb, funext fun v => (h v).symm⟩
  have := rank_blocks (K := K) (code T : Set (V → F2)) (read A) (read D) β
    (fun w _ w' _ h => hβ.2 fun v hv => same.1 h v (Finset.mem_inter.1 hv).1) (fun w _ w' _ h => hβ.2 fun v hv => same.1 h v (Finset.mem_inter.1 hv).2)
    fun w hw w' hw' h => by
      obtain ⟨g, hg, h1, h2⟩ := glue hT (fun t ht _ => hw t ht) (fun t ht _ => hw' t ht) (hβ.1 h)
      exact ⟨g, hg, same.2 h1, same.2 h2⟩
  have e' : Nat.card (strings T (rays A ∩ rays D)) = Nat.card (β '' (code T : Set (V → F2))) := by rw [e]; rfl
  rw [← card_strings, e', Nat.card_eq_fintype_card, ← this]
  have m : cutMatrix T K A D = Matrix.of fun i j => if ∃ w ∈ (code T : Set (V → F2)), read A w = i ∧ read D w = j then 1 else 0 := by
    ext i j; unfold cutMatrix; rw [Matrix.of_apply]; congr 1
  rw [m]
  congr!

/-! ### Legal strings -/

/-- **No colouring: the legal strings of the two sides are disjoint.**  Each side uses its own constraints only. -/
theorem uncolourable_types (hG : Tri G T) {A D : Finset (Finset V)} (h : A ∪ D = sites G T) :
    GraphUncolourable G T ↔ Disjoint (typ T A (rays A ∩ rays D)) (typ T D (rays A ∩ rays D)) := by
  have hT : ∀ t ∈ T, t ∈ A ∨ t ∈ D := fun t ht => Finset.mem_union.1 (h ▸ mem_sites.2 (Or.inl ht))
  rw [uncolourable_iff hG, Set.disjoint_left]
  constructor
  · rintro hs s ⟨b, b1, b2, b3⟩ ⟨b', d1, d2, d3⟩
    obtain ⟨g, hg, h1, h2⟩ := glue hT b1 d1 fun v hv => (b3 ⟨v, hv⟩).symm.trans (d3 ⟨v, hv⟩)
    obtain ⟨F, hF, n⟩ := hs g hg
    rcases Finset.mem_union.1 (h.symm ▸ hF) with hF | hF
    · exact b2 F hF fun v hv => by rw [← h1 v (mem_rays.2 ⟨F, hF, hv⟩)]; exact n v hv
    · exact d2 F hF fun v hv => by rw [← h2 v (mem_rays.2 ⟨F, hF, hv⟩)]; exact n v hv
  · intro hd b hb
    by_contra n
    push Not at n
    exact hd (a := fun v => b v.1) ⟨b, fun t ht _ => hb t ht, fun F hF => n F (h ▸ Finset.mem_union_left _ hF), fun _ => rfl⟩
      ⟨b, fun t ht _ => hb t ht, fun F hF => n F (h ▸ Finset.mem_union_right _ hF), fun _ => rfl⟩

/-- A common legal string is attained by a word of the whole code, so restricting both sides to attainable strings does not change the intersection. -/
theorem common_attainable {A D : Finset (Finset V)} (hT : ∀ t ∈ T, t ∈ A ∨ t ∈ D) :
    typ T A (rays A ∩ rays D) ∩ typ T D (rays A ∩ rays D) ⊆ strings T (rays A ∩ rays D) := by
  rintro s ⟨⟨b, b1, -, b3⟩, b', d1, -, d3⟩
  obtain ⟨g, hg, h1, -⟩ := glue hT b1 d1 fun v hv => (b3 ⟨v, hv⟩).symm.trans (d3 ⟨v, hv⟩)
  exact mem_strings.2 ⟨g, hg, fun v => by rw [b3 v, h1 v.1 (Finset.mem_inter.1 v.2).1]⟩

end SelectionCode
