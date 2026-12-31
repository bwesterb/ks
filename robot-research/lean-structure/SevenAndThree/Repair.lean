import SevenAndThree.Statement

/-!
# Section 2 of 056bp24, first part: restoring choices between intersecting bases

READ THIS.  `repair`: at most four new bases, one ray chosen in each; if each choice is compatible with the old selection and choices at disjoint new bases are not at a right angle, then the old
selection extends to a colouring: some of the chosen rays, no two at a right angle, hit all new bases.  Only a graph without four-cycles is used, so it holds for all real rays.  Nothing is assumed.
-/

namespace SevenAndThree

variable {V : Type*}

/-- The third ray of a base. -/
theorem third {G : SimpleGraph V} (sq : NoSquare G) {T : Finset V} (h : G.IsNClique 3 T) {u v w : V} (hu : u ∈ T) (hv : v ∈ T) (uv : u ≠ v) (uw : G.Adj u w) (vw : G.Adj v w) : w ∈ T := by
  classical
  obtain ⟨z, hz, zu, zv⟩ : ∃ z ∈ T, z ≠ u ∧ z ≠ v := by
    by_contra k; push Not at k
    have : T ⊆ {u, v} := fun z hz => by
      rw [Finset.mem_insert, Finset.mem_singleton]; by_cases e : z = u
      · exact Or.inl e
      · exact Or.inr (k z hz e)
    have := (Finset.card_le_card this).trans Finset.card_le_two
    rw [h.card_eq] at this; omega
  rw [sq u v w z uv uw vw (h.isClique hu hz zu.symm) (h.isClique hv hz zv.symm)]; exact hz

/-- Two bases with two common rays are equal. -/
theorem same {G : SimpleGraph V} (sq : NoSquare G) {T T' : Finset V} (h : G.IsNClique 3 T) (h' : G.IsNClique 3 T') {u v : V} (uv : u ≠ v) (hu : u ∈ T) (hv : v ∈ T) (hu' : u ∈ T') (hv' : v ∈ T') : T = T' := by
  refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) (by rw [h.card_eq, h'.card_eq])
  by_cases e : w = u
  · rw [e]; exact hu'
  by_cases e' : w = v
  · rw [e']; exact hv'
  exact third sq h' hu' hv' uv (h.isClique hu hw (Ne.symm e)) (h.isClique hv hw (Ne.symm e'))

/-- Directed graphs on four points without directed cycles have a **kernel**: independent, and every other point has an arrow into it. -/
theorem kernel4 : ∀ a b c d e f g h i j k l : Bool,
    -- arrows: a 01, b 02, c 03, d 10, e 12, f 13, g 20, h 21, i 23, j 30, k 31, l 32
    (a && d || b && g || c && j || e && h || f && k || i && l || a && e && g || b && h && d || a && f && j || c && k && d || b && i && j || c && l && g || e && i && k || f && l && h || a && e && i && j || a && f && l && g || b && h && f && j || b && i && k && d || c && k && e && g || c && l && h && d) = false →
    ∃ p q r s : Bool, (p && q && (a || d)) = false ∧ (p && r && (b || g)) = false ∧ (p && s && (c || j)) = false ∧ (q && r && (e || h)) = false ∧ (q && s && (f || k)) = false ∧ (r && s && (i || l)) = false ∧
      (p || a && q || b && r || c && s) = true ∧ (q || d && p || e && r || f && s) = true ∧ (r || g && p || h && q || i && s) = true ∧ (s || j && p || k && q || l && r) = true := by
  decide +kernel

/-- The same for a relation on at most four points. -/
theorem kernel {ι : Type*} [Fintype ι] (h4 : Fintype.card ι ≤ 4) (R : ι → ι → Prop) (h1 : ∀ i, ¬R i i) (h2 : ∀ i j, R i j → ¬R j i) (h3 : ∀ i j k, R i j → R j k → ¬R k i)
    (h5 : ∀ i j k l, R i j → R j k → R k l → ¬R l i) : ∃ K : ι → Prop, (∀ i j, K i → K j → ¬R i j) ∧ ∀ i, ¬K i → ∃ j, K j ∧ R i j := by
  classical
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin 4) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact h4)
  let r : Fin 4 → Fin 4 → Bool := fun a b => decide (∃ i j, e i = a ∧ e j = b ∧ R i j)
  have R2 : ∀ a b, (r a b && r b a) = false := fun a b => by
    by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true, r, decide_eq_true_eq] at h
    obtain ⟨⟨i, j, rfl, rfl, hi⟩, i', j', e1, e2, hj⟩ := h
    rw [e.injective e1, e.injective e2] at hj; exact h2 _ _ hi hj
  have R3 : ∀ a b c, (r a b && r b c && r c a) = false := fun a b c => by
    by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true, r, decide_eq_true_eq] at h
    obtain ⟨⟨⟨i, j, rfl, rfl, hi⟩, i', k, e1, rfl, hj⟩, i'', k', e2, e3, hk⟩ := h
    rw [e.injective e1] at hj; rw [e.injective e2, e.injective e3] at hk; exact h3 _ _ _ hi hj hk
  have R4 : ∀ a b c d, (r a b && r b c && r c d && r d a) = false := fun a b c d => by
    by_contra h; simp only [Bool.not_eq_false, Bool.and_eq_true, r, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨i, j, rfl, rfl, hi⟩, i', k, e1, rfl, hj⟩, i'', l, e2, rfl, hk⟩, i3, l3, e3, e4, hl⟩ := h
    rw [e.injective e1] at hj; rw [e.injective e2] at hk; rw [e.injective e3, e.injective e4] at hl; exact h5 _ _ _ _ hi hj hk hl
  obtain ⟨p, q, s, t, a1, a2, a3, a4, a5, a6, b0, b1, b2, b3⟩ := kernel4 (r 0 1) (r 0 2) (r 0 3) (r 1 0) (r 1 2) (r 1 3) (r 2 0) (r 2 1) (r 2 3) (r 3 0) (r 3 1) (r 3 2) (by simp only [R2, R3, R4, Bool.or_false])
  let K : Fin 4 → Bool := ![p, q, s, t]
  have ind : ∀ a b, K a = true → K b = true → a ≠ b → r a b = false := by
    intro a b
    fin_cases a <;> fin_cases b <;> intro ha hb ne <;> first
      | exact absurd rfl ne
      | (simp only [K, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at ha hb ⊢; subst ha; subst hb; simp only [Bool.true_and, Bool.and_true, Bool.or_eq_false_iff] at a1 a2 a3 a4 a5 a6; tauto)
  have dom : ∀ a, K a = false → ∃ b, K b = true ∧ r a b = true := by
    intro a
    fin_cases a <;> intro ha <;> simp only [K, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at ha <;> subst ha <;>
      simp only [Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at b0 b1 b2 b3
    · rcases b0 with (b | b) | b
      exacts [⟨1, b.2, b.1⟩, ⟨2, b.2, b.1⟩, ⟨3, b.2, b.1⟩]
    · rcases b1 with (b | b) | b
      exacts [⟨0, b.2, b.1⟩, ⟨2, b.2, b.1⟩, ⟨3, b.2, b.1⟩]
    · rcases b2 with (b | b) | b
      exacts [⟨0, b.2, b.1⟩, ⟨1, b.2, b.1⟩, ⟨3, b.2, b.1⟩]
    · rcases b3 with (b | b) | b
      exacts [⟨0, b.2, b.1⟩, ⟨1, b.2, b.1⟩, ⟨2, b.2, b.1⟩]
  refine ⟨fun i => K (e i) = true, fun i j hi hj k => ?_, fun i hi => ?_⟩
  · have := ind _ _ hi hj fun h => by rw [e.injective h] at k; exact h1 _ k
    exact absurd (decide_eq_true (⟨i, j, rfl, rfl, k⟩ : ∃ i' j', e i' = e i ∧ e j' = e j ∧ R i' j')) (by simpa only [r, Bool.not_eq_true] using this)
  · obtain ⟨b, hb, k⟩ := dom _ (Bool.not_eq_true _ ▸ hi)
    obtain ⟨i', j, e1, rfl, k'⟩ := of_decide_eq_true k
    rw [e.injective e1] at k'; exact ⟨j, hb, k'⟩

/-- **Restoring choices between intersecting bases** (056bp24, section 2), for at most four new bases.  `c` is the old selection, `x` a choice as in `Choice`.  Then `c` and some of the chosen rays
form a selection without right angles that hits every new base. -/
theorem repair {ι : Type*} [Fintype ι] (h4 : Fintype.card ι ≤ 4) {G : SimpleGraph V} (sq : NoSquare G) {F : ι → Finset V} (hF : ∀ i, G.IsNClique 3 (F i)) (inj : Function.Injective F) {c : Set V}
    (hc : Independent G c) {x : ι → V} (h : Choice G F c x) : ∃ S : Set V, c ⊆ S ∧ S ⊆ c ∪ Set.range x ∧ Independent G S ∧ ∀ i, ∃ v ∈ F i, v ∈ S := by
  classical
  -- the direction of a conflict: the base that chose `x i` contains `x j`
  let R : ι → ι → Prop := fun i j => G.Adj (x i) (x j) ∧ x j ∈ F i
  have R2 : ∀ i j, R i j → ¬R j i := fun i j a b => by
    have := inj (same sq (hF i) (hF j) a.1.ne (h.mem i) a.2 b.2 (h.mem j))
    subst this; exact G.loopless.irrefl _ a.1
  have total : ∀ i j, G.Adj (x i) (x j) → R i j ∨ R j i := fun i j a => by
    have : ¬Disjoint (F i) (F j) := fun d => h.apart i j d a
    obtain ⟨z, zi, zj⟩ := Finset.not_disjoint_iff.1 this
    by_cases e : z = x i
    · exact Or.inr ⟨a.symm, e ▸ zj⟩
    by_cases e' : z = x j
    · exact Or.inl ⟨a, e' ▸ zi⟩
    exact Or.inl ⟨a, third sq (hF i) (h.mem i) zi (Ne.symm e) a ((hF j).isClique zj (h.mem j) e')⟩
  obtain ⟨K, ind, dom⟩ := kernel h4 R (fun i a => G.loopless.irrefl _ a.1) R2
    (fun i j k a b c => by
      have m : x k ∈ F i := third sq (hF i) (h.mem i) a.2 a.1.ne c.1.symm b.1
      exact R2 i k ⟨c.1.symm, m⟩ c)
    (fun i j k l a b c d => by
      by_cases e : x i = x k
      · exact R2 i j a ⟨a.1.symm, e ▸ b.2⟩
      · have : x j = x l := sq (x i) (x k) (x j) (x l) e a.1 b.1.symm d.1.symm c.1
        exact R2 j k b ⟨b.1.symm, this ▸ c.2⟩)
  refine ⟨c ∪ x '' {i | K i}, Set.subset_union_left, Set.union_subset_union_right _ (Set.image_subset_range _ _), ?_, fun i => ?_⟩
  · rintro v (hv | ⟨i, hi, rfl⟩) w (hw | ⟨j, hj, rfl⟩) a
    · exact hc v hv w hw a
    · exact h.free j v hv a.symm
    · exact h.free i w hw a
    · rcases total i j a with a | a
      · exact ind i j hi hj a
      · exact ind j i hj hi a
  · by_cases k : K i
    · exact ⟨x i, h.mem i, Or.inr ⟨i, k, rfl⟩⟩
    · obtain ⟨j, hj, a⟩ := dom i k
      exact ⟨x j, a.2, Or.inr ⟨j, hj, rfl⟩⟩

end SevenAndThree
