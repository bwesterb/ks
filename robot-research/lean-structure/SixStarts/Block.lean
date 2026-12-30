import SixStarts.Small

/-!
# One step, vertex by vertex (math-model 034b, "Bounds per block")

`S ⊆ S'` closed sets, `U = S' \ S` the *block*, `d = |U|`.  A new base is a triangle in `U` or a pair in `U`
with a common neighbour in `S` (`Pr`).  Every vertex has at most one partner, and between two different
classes (pairs and single vertices) there is at most one edge (`rule`).  So with the pairs contracted
(`rho`), the triangles are triples in a set of `d - b` elements that share at most one element two by two.
This replaces the computation over all graphs on 3 to 9 vertices.
-/

namespace SixStarts

open Classical NoFourfold SevenStarts

section
variable {V : Type} {G : SimpleGraph V}

/-- `a`, `b` in the block, joined, with a common neighbour in the known set. -/
def Pr (G : SimpleGraph V) (S U : Finset V) (a b : V) : Prop :=
  a ∈ U ∧ b ∈ U ∧ G.Adj a b ∧ ∃ z ∈ S, G.Adj a z ∧ G.Adj b z

variable {S U : Finset V}

lemma Pr.symm {a b : V} (h : Pr G S U a b) : Pr G S U b a :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by obtain ⟨z, hz, h1, h2⟩ := h.2.2.2; exact ⟨z, hz, h2, h1⟩⟩

/-- In one class: equal or partners. -/
def Cl (G : SimpleGraph V) (S U : Finset V) (a b : V) : Prop := a = b ∨ Pr G S U a b

section
variable (hN : NoSquare G) (hS : Closed G S) (hU : Disjoint S U)
include hN hU

lemma Pr.unique (hS : Closed G S) {a b c : V} (h : Pr G S U a b) (h' : Pr G S U a c) : b = c := by
  obtain ⟨aU, bU, ab, z, zS, az, bz⟩ := h
  obtain ⟨-, cU, ac, y, yS, ay, cy⟩ := h'
  have aS : a ∉ S := fun h => Finset.disjoint_left.1 hU h aU
  obtain rfl := hS.one_neighbour aS zS yS az ay
  rcases hN a b z c ab bz cy.symm ac.symm with e | e
  · exact absurd (e ▸ zS) aS
  · exact e

/-- A pair with a common neighbour in the block is no `Pr`. -/
lemma Pr.no_third {a b c : V} (h : Pr G S U a b) (cU : c ∈ U) (ac : G.Adj a c) (bc : G.Adj b c) : False := by
  obtain ⟨-, -, ab, z, zS, az, bz⟩ := h
  rcases hN a c b z ac bc.symm bz az.symm with e | e
  · exact ab.ne e
  · exact Finset.disjoint_left.1 hU zS (e ▸ cU)

/-- **At most one edge between two classes.** -/
lemma rule {a b a' b' : V} (aU : a ∈ U) (bU : b ∈ U) (ab : G.Adj a b) (ab' : G.Adj a' b')
    (h1 : Cl G S U a a') (h2 : Cl G S U b b') (hn : ¬Pr G S U a b) : a = a' ∧ b = b' := by
  have key : ∀ {a b b' : V}, a ∈ U → G.Adj a b → G.Adj a b' → Pr G S U b b' → False := by
    intro a b b' aU ab ab' h
    exact h.no_third hN hU aU ab.symm ab'.symm
  rcases h1 with rfl | h1
  · rcases h2 with rfl | h2
    · exact ⟨rfl, rfl⟩
    · exact (key aU ab ab' h2).elim
  · rcases h2 with rfl | h2
    · exact (key bU ab.symm ab'.symm h1).elim
    · rcases hN a b b' a' ab h2.2.2.1 ab'.symm h1.2.2.1.symm with e | e
      · exact absurd (e ▸ h2.symm) hn
      · exact absurd (e ▸ h1) hn

end

/-- Few triples in a small set. -/
lemma packing {R : Finset V} {F : Finset (Finset V)} (h3 : ∀ t ∈ F, t.card = 3 ∧ t ⊆ R)
    (h1 : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → (s ∩ t).card ≤ 1) :
    (R.card ≤ 2 → F.card = 0) ∧ (R.card ≤ 4 → F.card ≤ 1) ∧ (R.card ≤ 5 → F.card ≤ 2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun t ht => ?_)
    have := h3 t ht
    have := Finset.card_le_card this.2; omega
  · by_contra hc
    push Not at hc
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.1 hc
    have := h1 s hs t ht hst
    have e := Finset.card_union_add_card_inter s t
    have := Finset.card_le_card (Finset.union_subset (h3 s hs).2 (h3 t ht).2)
    have := (h3 s hs).1; have := (h3 t ht).1; omega
  · by_contra hc
    push Not at hc
    obtain ⟨s, hs, t, ht, u, hu, hst, hsu, htu⟩ := Finset.two_lt_card.1 hc
    have a1 := h1 s hs t ht hst
    have a2 := h1 s hs u hu hsu
    have a3 := h1 t ht u hu htu
    have e := Finset.card_union_add_card_inter s t
    have e2 := Finset.card_union_add_card_inter (s ∪ t) u
    have e3 : ((s ∪ t) ∩ u).card ≤ (s ∩ u).card + (t ∩ u).card := by
      rw [Finset.union_inter_distrib_right]; exact Finset.card_union_le _ _
    have := Finset.card_le_card (Finset.union_subset (Finset.union_subset (h3 s hs).2 (h3 t ht).2) (h3 u hu).2)
    have := (h3 s hs).1; have := (h3 t ht).1; have := (h3 u hu).1; omega

/-- The numbers: `a` triangles, `b` pairs, `d ≤ 9` vertices, `r ≤ d - b` classes. -/
lemma numbers {a b d r : ℕ} (h3 : 3 ≤ d) (h9 : d ≤ 9) (hb : 2 * b ≤ d) (he : 3 * a + b ≤ ff d) (hr : r + b ≤ d)
    (h4 : r ≤ 4 → a ≤ 1) (h5 : r ≤ 5 → a ≤ 2) :
    a + b + 2 ≤ d ∧ (a + b + 2 = d → (a = 0 ∧ r ≤ 2 ∧ 1 ≤ b) ∨ (a = 1 ∧ r ≤ 3 ∧ d = b + 3)) := by
  have b4 : b ≤ 4 := by omega
  interval_cases d <;> simp only [ff] at he <;> interval_cases b <;> omega

end

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S S' : Finset V}

/-- The representative of the class of `v`. -/
noncomputable def rho (G : SimpleGraph V) (S U : Finset V) (v : V) : V :=
  if h : ∃ w, Pr G S U v w ∧ Fintype.equivFin V w < Fintype.equivFin V v then h.choose else v

lemma rho_cl {U : Finset V} (v : V) : Cl G S U v (rho G S U v) := by
  unfold rho; split_ifs with h
  · exact Or.inr h.choose_spec.1
  · exact Or.inl rfl

lemma rho_mem {U : Finset V} {v : V} (hv : v ∈ U) : rho G S U v ∈ U := by
  rcases rho_cl (G := G) (S := S) (U := U) v with h | h
  · exact h ▸ hv
  · exact h.2.1

lemma cl_of_rho (hN : NoSquare G) (hS : Closed G S) {U : Finset V} (hU : Disjoint S U) {v w : V}
    (h : rho G S U v = rho G S U w) : Cl G S U v w := by
  rcases rho_cl (G := G) (S := S) (U := U) v with h1 | h1 <;>
    rcases rho_cl (G := G) (S := S) (U := U) w with h2 | h2
  · exact Or.inl (h1.trans (h.trans h2.symm))
  · rw [← h, ← h1] at h2; exact Or.inr h2.symm
  · rw [h, ← h2] at h1; exact Or.inr h1
  · rw [h] at h1; exact Or.inl (Pr.unique hN hU hS h1.symm h2.symm)

/-- New bases. -/
noncomputable def new (G : SimpleGraph V) (S S' : Finset V) : Finset (Finset V) := inside G S' \ inside G S
noncomputable def new2 (G : SimpleGraph V) (S S' : Finset V) : Finset (Finset V) :=
  (new G S S').filter fun t => (t ∩ (S' \ S)).card = 2
noncomputable def new3 (G : SimpleGraph V) (S S' : Finset V) : Finset (Finset V) :=
  (new G S S').filter fun t => ¬(t ∩ (S' \ S)).card = 2

lemma new_clique {t : Finset V} (ht : t ∈ new G S S') : G.IsNClique 3 t ∧ t ⊆ S' :=
  mem_inside.1 (Finset.mem_sdiff.1 ht).1

lemma new_split {t : Finset V} (ht : t ∈ new G S S') : (t ∩ (S' \ S)).card + (t ∩ S).card = 3 := by
  obtain ⟨h1, h2⟩ := new_clique ht
  rw [← h1.card_eq, ← Finset.card_union_of_disjoint]
  · congr 1; ext z
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      by_cases zS : z ∈ S
      · exact Or.inr ⟨hz, zS⟩
      · exact Or.inl ⟨hz, h2 hz, zS⟩
  · refine Finset.disjoint_left.2 fun z h1 h2 => ?_
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 h1).2).2 (Finset.mem_inter.1 h2).2

lemma new_two (hS : Closed G S) {t : Finset V} (ht : t ∈ new G S S') : 2 ≤ (t ∩ (S' \ S)).card := by
  by_contra hlt
  have h2 : 1 < (t ∩ S).card := by have := new_split ht; omega
  obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 h2
  obtain ⟨ha, aS⟩ := Finset.mem_inter.1 ha
  obtain ⟨hb, bS⟩ := Finset.mem_inter.1 hb
  have c := (new_clique ht).1
  refine (Finset.mem_sdiff.1 ht).2 (mem_inside.2 ⟨c, fun z hz => ?_⟩)
  by_cases za : z = a
  · exact za ▸ aS
  by_cases zb : z = b
  · exact zb ▸ bS
  exact hS a aS b bS z ab (c.isClique hz ha za) (c.isClique hz hb zb)

lemma new2_pr {t : Finset V} (ht : t ∈ new2 G S S') {a b : V} (ha : a ∈ t ∩ (S' \ S))
    (hb : b ∈ t ∩ (S' \ S)) (ab : a ≠ b) : Pr G S (S' \ S) a b := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  have h3 := new_split h1
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < (t ∩ S).card)
  obtain ⟨zt, zS⟩ := Finset.mem_inter.1 hz
  obtain ⟨at', aU⟩ := Finset.mem_inter.1 ha
  obtain ⟨bt, bU⟩ := Finset.mem_inter.1 hb
  have c := (new_clique h1).1.isClique
  exact ⟨aU, bU, c at' bt ab, z, zS, c at' zt (by rintro rfl; exact (Finset.mem_sdiff.1 aU).2 zS),
    c bt zt (by rintro rfl; exact (Finset.mem_sdiff.1 bU).2 zS)⟩

lemma new3_sub (hS : Closed G S) {t : Finset V} (ht : t ∈ new3 G S S') : t ⊆ S' \ S := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  have h3 := new_split h1
  have h4 := new_two hS h1
  have h5 : t ∩ (S' \ S) = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (by rw [(new_clique h1).1.card_eq]; omega)
  exact Finset.inter_eq_left.1 h5

omit [Fintype V] in
lemma disj (S S' : Finset V) : Disjoint S (S' \ S) := Finset.disjoint_sdiff

section Counts
variable (hN : NoSquare G) (hS : Closed G S)
include hN hS

lemma new_edges : 6 * (new3 G S S').card + 2 * (new2 G S S').card ≤ pairs G (S' \ S) (S' \ S) := by
  have h1 := sum_pairs_le hN (N := new G S S') (fun t ht => (new_clique ht).1) (S' \ S)
  rw [← Finset.sum_filter_add_sum_filter_not (new G S S') (fun t => (t ∩ (S' \ S)).card = 2)] at h1
  have e2 : ∑ t ∈ new2 G S S', ((t ∩ (S' \ S)).card * (t ∩ (S' \ S)).card - (t ∩ (S' \ S)).card) =
      ∑ t ∈ new2 G S S', 2 := Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]
  have e3 : ∑ t ∈ new3 G S S', ((t ∩ (S' \ S)).card * (t ∩ (S' \ S)).card - (t ∩ (S' \ S)).card) =
      ∑ t ∈ new3 G S S', 6 := Finset.sum_congr rfl fun t ht => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    have h3 := new_two hS h1
    have h4 := new_split h1
    rw [show (t ∩ (S' \ S)).card = 3 by omega]
  change ∑ t ∈ new2 G S S', _ + ∑ t ∈ new3 G S S', _ ≤ _ at h1
  rw [e2, e3] at h1
  simp only [Finset.sum_const, smul_eq_mul] at h1
  omega

lemma new2_disj {s t : Finset V} (hs : s ∈ new2 G S S') (ht : t ∈ new2 G S S') (hst : s ≠ t) :
    Disjoint (s ∩ (S' \ S)) (t ∩ (S' \ S)) := by
  refine Finset.disjoint_left.2 fun p hp hp' => hst ?_
  obtain ⟨q, hq, qp⟩ := Finset.exists_mem_ne (by rw [(Finset.mem_filter.1 hs).2]; norm_num : 1 < (s ∩ (S' \ S)).card) p
  obtain ⟨r, hr, rp⟩ := Finset.exists_mem_ne (by rw [(Finset.mem_filter.1 ht).2]; norm_num : 1 < (t ∩ (S' \ S)).card) p
  have e := Pr.unique hN (disj S S') hS (new2_pr hs hp hq qp.symm) (new2_pr ht hp' hr rp.symm)
  subst e
  exact two_common hN (T := new G S S') (fun t ht => (new_clique ht).1) (Finset.mem_filter.1 hs).1
    (Finset.mem_filter.1 ht).1 qp (Finset.mem_inter.1 hq).1 (Finset.mem_inter.1 hp).1
    (Finset.mem_inter.1 hr).1 (Finset.mem_inter.1 hp').1

/-- The matched vertices. -/
lemma matched : 2 * (new2 G S S').card = ((new2 G S S').biUnion fun t => t ∩ (S' \ S)).card := by
  have e : ∑ t ∈ new2 G S S', (t ∩ (S' \ S)).card = ∑ t ∈ new2 G S S', 2 :=
    Finset.sum_congr rfl fun t ht => (Finset.mem_filter.1 ht).2
  rw [Finset.card_biUnion fun s hs t ht h => new2_disj hN hS hs ht h, e, Finset.sum_const, smul_eq_mul,
    mul_comm]

omit hN hS in
lemma matched_mem {v : V} (hv : v ∈ (new2 G S S').biUnion fun t => t ∩ (S' \ S)) :
    v ∈ S' \ S ∧ ∃ w, Pr G S (S' \ S) v w := by
  obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.1 hv
  obtain ⟨w, hw, wv⟩ := Finset.exists_mem_ne (by rw [(Finset.mem_filter.1 ht).2]; norm_num : 1 < (t ∩ (S' \ S)).card) v
  exact ⟨(Finset.mem_inter.1 hv).2, w, new2_pr ht hv hw wv.symm⟩

/-- The classes. -/
noncomputable def cls (G : SimpleGraph V) (S S' : Finset V) : Finset V := (S' \ S).image (rho G S (S' \ S))

lemma cls_card : (cls G S S').card + (new2 G S S').card ≤ (S' \ S).card := by
  set U := S' \ S with hU
  have hd := disj S S'
  -- the larger vertex of every pair is no representative
  have ch : ∀ t ∈ new2 G S S', ∃ v ∈ t ∩ U, v ∉ cls G S S' := by
    intro t ht
    obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.1 (Finset.mem_filter.1 ht).2
    have key : ∀ a b, a ∈ t ∩ U → b ∈ t ∩ U → Fintype.equivFin V b < Fintype.equivFin V a →
        a ∉ cls G S S' := by
      intro a b ha hb hlt hc
      have ab : a ≠ b := by rintro rfl; exact lt_irrefl _ hlt
      have p := new2_pr ht ha hb ab
      obtain ⟨w, hw, e⟩ := Finset.mem_image.1 hc
      rw [← hU] at e p
      have self : ∀ v w, Pr G S U v w → Fintype.equivFin V w < Fintype.equivFin V v → rho G S U v = w := by
        intro v w p h
        have h' : ∃ w, Pr G S U v w ∧ Fintype.equivFin V w < Fintype.equivFin V v := ⟨w, p, h⟩
        unfold rho; rw [dite_eq_left h']
        exact Pr.unique hN hd hS h'.choose_spec.1 p
      by_cases hwa : w = a
      · subst hwa; rw [self w b p hlt] at e; exact ab e.symm
      · unfold rho at e
        split_ifs at e with h
        · have h2 := h.choose_spec
          rw [e] at h2
          have := Pr.unique hN hd hS h2.1.symm p
          subst this
          exact lt_asymm h2.2 hlt
        · exact hwa e
    have at' : a ∈ t ∩ U := by rw [e]; simp
    have bt : b ∈ t ∩ U := by rw [e]; simp
    rcases lt_trichotomy (Fintype.equivFin V a) (Fintype.equivFin V b) with h | h | h
    · exact ⟨b, bt, key b a bt at' h⟩
    · exact absurd ((Fintype.equivFin V).injective h) ab
    · exact ⟨a, at', key a b at' bt h⟩
  rcases Finset.eq_empty_or_nonempty (new2 G S S') with h0 | ⟨t0, ht0⟩
  · rw [h0, Finset.card_empty, add_zero]; exact Finset.card_image_le
  have : Nonempty V := ⟨(ch t0 ht0).choose⟩
  choose! g hg hg' using ch
  have inj : Set.InjOn g (new2 G S S' : Set (Finset V)) := by
    intro s hs t ht e
    by_contra hst
    exact Finset.disjoint_left.1 (new2_disj hN hS hs ht hst) (hg s hs) (e ▸ hg t ht)
  rw [← Finset.card_image_of_injOn inj, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
      exact rho_mem hw
    · intro v hv
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hv
      exact (Finset.mem_inter.1 (hg t ht)).2
  · refine Finset.disjoint_right.2 fun v hv => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hv
    exact hg' t ht

/-- Two vertices of a triangle in the block are in different classes. -/
lemma tri_class {t : Finset V} (ht : t ∈ new3 G S S') {a b : V} (ha : a ∈ t) (hb : b ∈ t) (ab : a ≠ b) :
    ¬Pr G S (S' \ S) a b := by
  intro h
  obtain ⟨c, ac, bc, e⟩ := TakeOver.third (new_clique (Finset.mem_filter.1 ht).1).1 ha hb ab
  exact h.no_third hN (disj S S') (new3_sub hS ht (e ▸ by simp)) ac bc

lemma tri_inj {t : Finset V} (ht : t ∈ new3 G S S') : Set.InjOn (rho G S (S' \ S)) t := by
  intro a ha b hb e
  rcases cl_of_rho hN hS (disj S S') e with h | h
  · exact h
  · by_contra ab; exact tri_class hN hS ht ha hb ab h

lemma pack : ((cls G S S').card ≤ 2 → (new3 G S S').card = 0) ∧ ((cls G S S').card ≤ 4 → (new3 G S S').card ≤ 1) ∧
    ((cls G S S').card ≤ 5 → (new3 G S S').card ≤ 2) := by
  have hd := disj S S'
  have cl3 : ∀ t ∈ new3 G S S', G.IsNClique 3 t := fun t ht => (new_clique (Finset.mem_filter.1 ht).1).1
  have c3 : ∀ t ∈ new3 G S S', (t.image (rho G S (S' \ S))).card = 3 := fun t ht => by
    rw [Finset.card_image_of_injOn (tri_inj hN hS ht), (cl3 t ht).card_eq]
  have one : ∀ s ∈ new3 G S S', ∀ t ∈ new3 G S S', s ≠ t →
      (s.image (rho G S (S' \ S)) ∩ t.image (rho G S (S' \ S))).card ≤ 1 := by
    intro s hs t ht hst
    by_contra hc
    push Not at hc
    obtain ⟨p, hp, q, hq, pq⟩ := Finset.one_lt_card.1 hc
    obtain ⟨p1, p2⟩ := Finset.mem_inter.1 hp
    obtain ⟨q1, q2⟩ := Finset.mem_inter.1 hq
    obtain ⟨a, as, ea⟩ := Finset.mem_image.1 p1
    obtain ⟨a', at', ea'⟩ := Finset.mem_image.1 p2
    obtain ⟨b, bs, eb⟩ := Finset.mem_image.1 q1
    obtain ⟨b', bt', eb'⟩ := Finset.mem_image.1 q2
    have ab : a ≠ b := by rintro rfl; exact pq (ea.symm.trans eb)
    have ab' : a' ≠ b' := by rintro rfl; exact pq (ea'.symm.trans eb')
    obtain ⟨rfl, rfl⟩ := rule hN hd (new3_sub hS hs as) (new3_sub hS hs bs) ((cl3 s hs).isClique as bs ab)
      ((cl3 t ht).isClique at' bt' ab') (cl_of_rho hN hS hd (ea.trans ea'.symm))
      (cl_of_rho hN hS hd (eb.trans eb'.symm)) (tri_class hN hS hs as bs ab)
    exact hst (two_common hN (T := new3 G S S') cl3 hs ht ab as bs at' bt')
  have inj : Set.InjOn (fun t : Finset V => t.image (rho G S (S' \ S))) (new3 G S S' : Set (Finset V)) := by
    intro s hs t ht e
    by_contra hst
    have := one s hs t ht hst
    change s.image _ = t.image _ at e
    rw [e, Finset.inter_self, c3 t ht] at this; omega
  have := packing (R := cls G S S') (F := (new3 G S S').image fun t => t.image (rho G S (S' \ S)))
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨c3 s hs, Finset.image_subset_image (new3_sub hS hs)⟩)
    (fun s hs t ht hst => by
      obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 ht
      exact one s' hs' t' ht' fun e => hst (e ▸ rfl))
  rwa [Finset.card_image_of_injOn inj] at this

omit hN hS in
lemma new_card : (new2 G S S').card + (new3 G S S').card = (new G S S').card :=
  Finset.card_filter_add_card_filter_not _

/-- **At most `d - 2` new bases, and what equality means.** -/
theorem new_le (h3 : 3 ≤ (S' \ S).card) (h9 : (S' \ S).card ≤ 9) :
    (new G S S').card + 2 ≤ (S' \ S).card ∧ ((new G S S').card + 2 = (S' \ S).card →
      ((new3 G S S').card = 0 ∧ (cls G S S').card ≤ 2 ∧ 1 ≤ (new2 G S S').card) ∨
      ((new3 G S S').card = 1 ∧ (cls G S S').card ≤ 3 ∧ (S' \ S).card = (new2 G S S').card + 3)) := by
  have e := new_edges hN hS (S' := S')
  have p := pack hN hS (S' := S')
  have f := le_ff hN (W := S' \ S) (by omega)
  have m := matched hN hS (S' := S')
  have m2 := Finset.card_le_card (fun v hv => (matched_mem hv).1 :
    ((new2 G S S').biUnion fun t => t ∩ (S' \ S)) ⊆ S' \ S)
  have c := cls_card hN hS (S' := S')
  have := numbers (a := (new3 G S S').card) (b := (new2 G S S').card) (r := (cls G S S').card) h3 h9
    (by omega) (by omega) c p.2.1 p.2.2
  rw [← new_card (S := S)]
  constructor
  · omega
  · intro h; exact this.2 (by omega)

/-- With one triangle `t` and three classes: a vertex of the block outside `t` has one neighbour in the block. -/
lemma pendant {t : Finset V} (ht : t ∈ new3 G S S') (h3 : (cls G S S').card ≤ 3) {v : V} (hv : v ∈ S' \ S)
    (hvt : v ∉ t) : dg G (S' \ S) v ≤ 1 := by
  have hd := disj S S'
  have c := (new_clique (Finset.mem_filter.1 ht).1).1
  have e : t.image (rho G S (S' \ S)) = cls G S S' :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_image (new3_sub hS ht))
      (by rw [Finset.card_image_of_injOn (tri_inj hN hS ht), c.card_eq]; exact h3)
  have rep : ∀ w ∈ S' \ S, ∃ a ∈ t, Cl G S (S' \ S) a w := fun w hw => by
    have : rho G S (S' \ S) w ∈ t.image (rho G S (S' \ S)) := e ▸ Finset.mem_image_of_mem _ hw
    obtain ⟨a, ha, h⟩ := Finset.mem_image.1 this
    exact ⟨a, ha, cl_of_rho hN hS hd h⟩
  obtain ⟨a, ha, hav⟩ := rep v hv
  have av : Pr G S (S' \ S) a v := hav.resolve_left (by rintro rfl; exact hvt ha)
  have : Nonempty V := ⟨v⟩
  refine Finset.card_le_one_iff_subset_singleton.2 ⟨a, fun w hw => Finset.mem_singleton.2 ?_⟩
  obtain ⟨hw, vw⟩ := Finset.mem_filter.1 hw
  obtain ⟨b, hb, hbw⟩ := rep w hw
  by_cases ab : a = b
  · subst ab
    rcases hbw with h | h
    · exact h.symm
    · exact absurd (Pr.unique hN hd hS av h) vw.ne
  · have := rule hN hd (new3_sub hS ht ha) (new3_sub hS ht hb) (c.isClique ha hb ab) vw hav hbw
      (tri_class hN hS ht ha hb ab)
    exact absurd (this.1 ▸ ha) hvt

end Counts

/-! ### Edges -/

omit [Fintype V] in
lemma pairs_split {P Q : Finset V} (h : P ⊆ Q) (R : Finset V) : pairs G Q R = pairs G P R + pairs G (Q \ P) R := by
  unfold pairs; rw [add_comm, Finset.sum_sdiff h]

omit [Fintype V] in
lemma pairs_grow {P Q : Finset V} (h : P ⊆ Q) :
    pairs G Q Q = pairs G P P + 2 * pairs G (Q \ P) P + pairs G (Q \ P) (Q \ P) := by
  rw [pairs_split h Q, pairs_comm P Q, pairs_comm (Q \ P) Q, pairs_split h, pairs_split h,
    pairs_comm P (Q \ P)]; ring

omit [Fintype V] in
lemma dg_known (hS : Closed G S) {v : V} (hv : v ∉ S) : dg G S v ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  obtain ⟨ha, va⟩ := Finset.mem_filter.1 ha
  obtain ⟨hb, vb⟩ := Finset.mem_filter.1 hb
  exact hS.one_neighbour hv ha hb va vb

omit [Fintype V] in
lemma dg_pos {W : Finset V} {v w : V} (hw : w ∈ W) (h : G.Adj v w) : 1 ≤ dg G W v :=
  Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨hw, h⟩⟩

/-- With one triangle and three classes there are at most `d` edges in the block. -/
lemma few_edges (hN : NoSquare G) (hS : Closed G S) (h1 : (new3 G S S').card = 1) (h3 : (cls G S S').card ≤ 3) :
    pairs G (S' \ S) (S' \ S) ≤ 2 * (S' \ S).card := by
  obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (new3 G S S').card)
  have c := (new_clique (Finset.mem_filter.1 ht).1).1
  have sub := new3_sub hS ht
  set U := S' \ S with hU
  have a1 : pairs G (U \ t) U ≤ (U \ t).card := by
    rw [pairs_dg, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun v hv => pendant hN hS ht h3 (Finset.mem_sdiff.1 hv).1 (Finset.mem_sdiff.1 hv).2
  have a2 := pairs_grow (G := G) sub
  have a3 : pairs G (U \ t) U = pairs G (U \ t) t + pairs G (U \ t) (U \ t) := by
    rw [pairs_comm, pairs_split sub, pairs_comm t]
  have a4 := le_ff hN (W := t) (by rw [c.card_eq]; norm_num)
  rw [c.card_eq] at a4
  have a5 := Finset.card_sdiff_of_subset sub
  rw [c.card_eq] at a5
  have a6 := Finset.card_le_card sub
  rw [c.card_eq] at a6
  simp only [ff] at a4
  omega

/-! ### The two kinds of steps -/

/-- Every unknown vertex has a known neighbour. -/
def OnB (G : SimpleGraph V) (S : Finset V) : Prop := ∀ v, v ∉ S → ∃ s ∈ S, G.Adj v s

omit [Fintype V] in
/-- In the last phase every vertex of a block has two neighbours in it. -/
lemma last_degree (hG : Rich G) (hS : Closed G S) (hS' : Closed G S') (hSS : S ⊆ S') (hb : OnB G S) {v : V}
    (hv : v ∈ S' \ S) : 2 ≤ dg G (S' \ S) v := by
  obtain ⟨vS', vS⟩ := Finset.mem_sdiff.1 hv
  by_contra hlt
  have h1 : dg G (S' \ S) v ≤ 1 := by omega
  have : Nonempty V := ⟨v⟩
  obtain ⟨p, hp⟩ := Finset.card_le_one_iff_subset_singleton.1 h1
  obtain ⟨q, hq⟩ := Finset.card_le_one_iff_subset_singleton.1 (dg_known hS vS)
  obtain ⟨w, vw, wp, wq⟩ := hG.three v p q
  by_cases wS : w ∈ S
  · exact wq (Finset.mem_singleton.1 (hq (Finset.mem_filter.2 ⟨wS, vw⟩)))
  · obtain ⟨s, hs, ws⟩ := hb w wS
    have wS' := hS' s (hSS hs) v vS' w (by rintro rfl; exact vS hs) ws vw.symm
    exact wp (Finset.mem_singleton.1 (hp (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨wS', wS⟩, vw⟩)))

/-- **A full block of the last phase is a triangle.** -/
theorem last_full (hG : Rich G) (hN : NoSquare G) (hS : Closed G S) (hS' : Closed G S') (hSS : S ⊆ S')
    (hb : OnB G S) (h3 : 3 ≤ (S' \ S).card) (h9 : (S' \ S).card ≤ 9)
    (he : (new G S S').card + 2 = (S' \ S).card) : G.IsNClique 3 (S' \ S) := by
  have hd := disj S S'
  have two := fun v hv => last_degree hG hS hS' hSS hb (v := v) hv
  rcases (new_le hN hS h3 h9).2 he with ⟨-, h2, h1⟩ | ⟨h1, h2, -⟩
  · exfalso
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (new2 G S S').card)
    obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.1 (Finset.mem_filter.1 ht).2
    have p := new2_pr ht (e ▸ by simp : a ∈ _) (e ▸ by simp : b ∈ _) ab
    have other : ∀ a b, Pr G S (S' \ S) a b → ∃ w ∈ S' \ S, G.Adj a w ∧ w ≠ b := by
      intro a b p
      obtain ⟨w, hw, wb⟩ := Finset.exists_mem_ne (Nat.lt_of_succ_le (two a p.1)) b
      obtain ⟨hw, aw⟩ := Finset.mem_filter.1 hw
      exact ⟨w, hw, aw, wb⟩
    obtain ⟨w, wU, aw, wb⟩ := other a b p
    obtain ⟨w', wU', bw, wa⟩ := other b a p.symm
    have ncl : ∀ {a b w}, Pr G S (S' \ S) a b → G.Adj a w → w ≠ b → ¬Cl G S (S' \ S) a w := by
      rintro a b w p aw wb (h | h)
      · exact aw.ne h
      · exact wb (Pr.unique hN hd hS h p)
    have r1 : rho G S (S' \ S) a ≠ rho G S (S' \ S) w := fun h => ncl p aw wb (cl_of_rho hN hS hd h)
    have r2 : rho G S (S' \ S) a ≠ rho G S (S' \ S) w' := by
      intro h
      rcases cl_of_rho hN hS hd h with h | h
      · exact wa h.symm
      · exact bw.ne (Pr.unique hN hd hS p h)
    have r3 : rho G S (S' \ S) w = rho G S (S' \ S) w' := by
      by_contra r3
      have : ({rho G S (S' \ S) a, rho G S (S' \ S) w, rho G S (S' \ S) w'} : Finset V) ⊆ cls G S S' := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_image_of_mem _ p.1
        · exact Finset.mem_image_of_mem _ wU
        · exact Finset.mem_image_of_mem _ wU'
      have := Finset.card_le_card this
      rw [Finset.card_eq_three.2 ⟨_, _, _, r1, r2, r3, rfl⟩] at this
      omega
    exact ab (rule hN hd p.1 wU aw bw (Or.inr p) (cl_of_rho hN hS hd r3) fun h => ncl p aw wb (Or.inr h)).1
  · obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (new3 G S S').card)
    have e : t = S' \ S := by
      refine Finset.Subset.antisymm (new3_sub hS ht) fun v hv => ?_
      by_contra hvt
      have := pendant hN hS ht h2 hv hvt
      have := two v hv; omega
    exact e ▸ (new_clique (Finset.mem_filter.1 ht).1).1

omit [Fintype V] in
/-- A block that contains a vertex without known neighbour, `g ≤ d - 1` contacts. -/
lemma contacts (hS : Closed G S) : pairs G (S' \ S) S ≤ (S' \ S).card ∧
    ((∃ v ∈ S' \ S, ∀ s ∈ S, ¬G.Adj v s) → pairs G (S' \ S) S + 1 ≤ (S' \ S).card) := by
  have h : ∀ v ∈ S' \ S, dg G S v ≤ 1 := fun v hv => dg_known hS (Finset.mem_sdiff.1 hv).2
  rw [pairs_dg]
  refine ⟨by rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum h, ?_⟩
  rintro ⟨v, hv, h0⟩
  rw [← Finset.sum_erase_add _ _ hv, show dg G S v = 0 from
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun s hs => h0 s hs), ← Finset.card_erase_add_one hv]
  have := Finset.sum_le_sum fun u (hu : u ∈ (S' \ S).erase v) => h u (Finset.mem_of_mem_erase hu)
  rw [← Finset.card_eq_sum_ones] at this
  omega

/-- **A full block with a vertex without known neighbour**: at most five vertices and at most `d` edges. -/
theorem first_full (hN : NoSquare G) (hS : Closed G S) (h3 : 3 ≤ (S' \ S).card) (h9 : (S' \ S).card ≤ 9)
    (hv : ∃ v ∈ S' \ S, ∀ s ∈ S, ¬G.Adj v s) (he : (new G S S').card + 2 = (S' \ S).card) :
    (S' \ S).card ≤ 5 ∧ pairs G (S' \ S) (S' \ S) ≤ 2 * (S' \ S).card := by
  have m := matched hN hS (S' := S')
  have m2 : 2 * (new2 G S S').card + 1 ≤ (S' \ S).card := by
    obtain ⟨v, hv, h0⟩ := hv
    rw [m, ← Finset.card_erase_add_one hv]
    refine Nat.add_le_add_right (Finset.card_le_card fun u hu => ?_) 1
    obtain ⟨uU, w, hw⟩ := matched_mem hu
    refine Finset.mem_erase.2 ⟨?_, uU⟩
    rintro rfl
    obtain ⟨z, zS, uz, -⟩ := hw.2.2.2
    exact h0 z zS uz
  have c := new_card (G := G) (S := S) (S' := S')
  rcases (new_le hN hS h3 h9).2 he with ⟨h1, h2, h4⟩ | ⟨h1, h2, h4⟩
  · have d3 : (S' \ S).card = 3 := by omega
    refine ⟨by omega, ?_⟩
    have := le_ff hN (W := S' \ S) (by omega)
    rw [d3] at this ⊢; exact this
  · exact ⟨by omega, few_edges hN hS h1 h2⟩

/-! ### The first block -/

omit [Fintype V] in
/-- Joined vertices that both have a neighbour in the base `B` have the same one. -/
lemma same_axis (hN : NoSquare G) {B : Finset V} (hB : G.IsNClique 3 B) {u v e f : V} (uB : u ∉ B) (he : e ∈ B)
    (hf : f ∈ B) (uv : G.Adj u v) (ue : G.Adj u e) (vf : G.Adj v f) (vB : v ∉ B) : e = f := by
  by_contra h
  rcases hN u e f v ue (hB.isClique he hf h) vf.symm uv.symm with h1 | h1
  · exact uB (h1 ▸ hf)
  · exact vB (h1 ▸ he)

/-- **The first block**: with a full block at most four vertices; in every case at most `2d - 2` right angles
more than the table allows beyond `d`. -/
theorem start_block (hN : NoSquare G) (hB : G.IsNClique 3 S) (h3 : 3 ≤ (S' \ S).card)
    (h9 : (S' \ S).card ≤ 9) (hv : ∃ v ∈ S' \ S, ∀ s ∈ S, ¬G.Adj v s) :
    (pairs G (S' \ S) S + 2 ≤ (S' \ S).card ∨ pairs G (S' \ S) (S' \ S) + 2 ≤ 2 * (S' \ S).card) ∧
      ((new G S S').card + 2 = (S' \ S).card → (S' \ S).card ≤ 4) := by
  have hS := closed_base hN hB
  have ct := contacts (S' := S') hS
  constructor
  · by_contra hc
    push Not at hc
    obtain ⟨c1, c2⟩ := hc
    obtain ⟨v, hv, h0⟩ := hv
    have g := ct.2 ⟨v, hv, h0⟩
    set U := S' \ S with hU
    set P := U.erase v with hP
    have cP : P.card + 1 = U.card := Finset.card_erase_add_one hv
    -- all other vertices have a neighbour in `B`
    have ax : ∀ u ∈ P, ∃ s ∈ S, G.Adj u s := by
      intro u hu
      by_contra hn
      push Not at hn
      have h : ∀ v ∈ U, dg G S v ≤ 1 := fun v hv => dg_known hS (Finset.mem_sdiff.1 hv).2
      have z : ∀ v, (∀ s ∈ S, ¬G.Adj v s) → dg G S v = 0 := fun v h0 =>
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun s hs => h0 s hs)
      rw [pairs_dg, ← Finset.sum_erase_add _ _ hv, z v h0, ← hP, ← Finset.sum_erase_add _ _ hu, z u hn] at c1
      have := Finset.sum_le_sum fun w (hw : w ∈ P.erase u) =>
        h w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
      rw [← Finset.card_eq_sum_ones] at this
      have := Finset.card_erase_add_one hu
      omega
    have nS : ∀ u ∈ P, u ∉ S := fun u hu => (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hu)).2
    have common : ∀ u ∈ P, ∀ w ∈ P, G.Adj u w → ∃ s ∈ S, G.Adj u s ∧ G.Adj w s := by
      intro u hu w hw uw
      obtain ⟨s, hs, us⟩ := ax u hu
      obtain ⟨r, hr, wr⟩ := ax w hw
      obtain rfl := same_axis hN hB (nS u hu) hs hr uw us wr (nS w hw)
      exact ⟨s, hs, us, wr⟩
    -- one partner
    have one : ∀ u ∈ P, dg G P u ≤ 1 := by
      intro u hu
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨ha, ua⟩ := Finset.mem_filter.1 ha
      obtain ⟨hb, ub⟩ := Finset.mem_filter.1 hb
      obtain ⟨s, hs, us, as⟩ := common u hu a ha ua
      obtain ⟨r, hr, ur, br⟩ := common u hu b hb ub
      obtain rfl := hS.one_neighbour (nS u hu) hs hr us ur
      rcases hN u a s b ua as br.symm ub.symm with h | h
      · exact absurd (h ▸ hs) (nS u hu)
      · exact h
    -- `v` is joined to at most one of two partners
    have half : ∀ u ∈ P, ∀ w ∈ P, G.Adj u w →
        (if G.Adj v u then 1 else 0) + (if G.Adj v w then 1 else 0) ≤ 1 := by
      intro u hu w hw uw
      split_ifs with h1 h2 <;> try omega
      exfalso
      obtain ⟨s, hs, us, ws⟩ := common u hu w hw uw
      rcases hN v u s w h1 us ws.symm h2.symm with h | h
      · exact (Finset.mem_sdiff.1 hv).2 (h ▸ hs)
      · exact uw.ne h
    let α : V → ℕ := fun u => if G.Adj v u then 1 else 0
    have α1 : ∀ u, α u ≤ 1 := fun u => by simp only [α]; split_ifs <;> omega
    have k1 : ∑ u ∈ P, ∑ w ∈ P, (if G.Adj u w then α u + α w else 0) ≤ pairs G P P := by
      refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun w hw => ?_
      split_ifs with h
      · exact half u hu w hw h
      · exact le_rfl
    have k2 : ∑ u ∈ P, ∑ w ∈ P, (if G.Adj u w then α u + α w else 0) = 2 * ∑ u ∈ P, α u * dg G P u := by
      have e : ∀ u w, (if G.Adj u w then α u + α w else 0) =
          (if G.Adj u w then α u else 0) + (if G.Adj w u then α w else 0) := fun u w => by
        rw [G.adj_comm w u]; split_ifs <;> simp
      simp only [e, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun u w => if G.Adj w u then α w else 0), ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold dg; rw [Finset.card_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    have k3 : ∑ u ∈ P, 2 * α u + ∑ u ∈ P, 2 * dg G P u ≤ ∑ u ∈ P, 2 + ∑ u ∈ P, 2 * (α u * dg G P u) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u hu => ?_
      have a := one u hu
      have b := α1 u
      interval_cases dg G P u <;> interval_cases α u <;> norm_num
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← pairs_dg, Finset.sum_const, smul_eq_mul] at k3
    have k4 := (pairs_erase (G := G) hv).1
    have k5 : dg G P v = ∑ u ∈ P, α u := by unfold dg; rw [Finset.card_filter]
    rw [← hP, k5] at k4
    omega
  · intro he
    have f := first_full hN hS h3 h9 hv he
    by_contra h5
    have d5 : (S' \ S).card = 5 := by omega
    have c := new_card (G := G) (S := S) (S' := S')
    have m := matched hN hS (S' := S')
    have m2 := Finset.card_le_card (fun v hv => (matched_mem hv).1 :
      ((new2 G S S').biUnion fun t => t ∩ (S' \ S)) ⊆ S' \ S)
    rcases (new_le hN hS h3 h9).2 he with ⟨h1, h2, h4⟩ | ⟨h1, h2, h4⟩
    · omega
    · obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (new3 G S S').card)
      have ct := (new_clique (Finset.mem_filter.1 ht).1).1
      have sub := new3_sub hS ht
      set M := (new2 G S S').biUnion fun t => t ∩ (S' \ S)
      have u1 := Finset.card_union_add_card_inter M t
      have u2 := Finset.card_le_card (Finset.union_subset (fun v hv => (matched_mem hv).1 : M ⊆ S' \ S) sub)
      rw [ct.card_eq] at u1
      obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 (by omega : 1 < (M ∩ t).card)
      obtain ⟨aM, at'⟩ := Finset.mem_inter.1 ha
      obtain ⟨bM, bt⟩ := Finset.mem_inter.1 hb
      obtain ⟨aU, w, -, -, -, s, hs, as, -⟩ := matched_mem aM
      obtain ⟨bU, w', -, -, -, r, hr, br, -⟩ := matched_mem bM
      have adj := ct.isClique at' bt ab
      obtain rfl := same_axis hN hB (Finset.mem_sdiff.1 aU).2 hs hr adj as br (Finset.mem_sdiff.1 bU).2
      exact tri_class hN hS ht at' bt ab ⟨aU, bU, adj, s, hs, as, br⟩

end

end SixStarts
