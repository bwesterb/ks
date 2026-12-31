import Pentagons.Statement

/-! # Neighbours and vertices at distance two -/

open Classical Finset OddHoles

namespace Pentagons
variable {V : Type} {G : SimpleGraph V}

lemma adj_ne {a b : V} (h : G.Adj a b) : a ≠ b := h.ne

section
variable [Fintype V]

lemma mem_tri {t : Finset V} : t ∈ triangles G ↔ G.IsNClique 3 t := by simp [triangles]

lemma tri_of {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj a c) (h3 : G.Adj b c) : {a, b, c} ∈ triangles G := by
  rw [mem_tri, SimpleGraph.is3Clique_triple_iff]; exact ⟨h1, h2, h3⟩

/-- A triangle with a named member. -/
lemma tri_at {t : Finset V} (ht : t ∈ triangles G) {x : V} (hx : x ∈ t) :
    ∃ y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ t = {x, y, z} := by
  rw [mem_tri, SimpleGraph.is3Clique_iff] at ht
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := ht
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨b, c, h1, h2, h3, rfl⟩
  · exact ⟨a, c, h1.symm, h3, h2, by ext; simp; tauto⟩
  · exact ⟨a, b, h2.symm, h3.symm, h1, by ext; simp; tauto⟩

lemma tri_adj {t : Finset V} (ht : t ∈ triangles G) {x y : V} (hx : x ∈ t) (hy : y ∈ t) (h : x ≠ y) : G.Adj x y :=
  (mem_tri.1 ht).1 hx hy h

lemma tri_card {t : Finset V} (ht : t ∈ triangles G) : t.card = 3 := (mem_tri.1 ht).2

/-- An edge lies in at most one triangle. -/
lemma tri_unique (h4 : NoFourCycle G) {s t : Finset V} (hs : s ∈ triangles G) (ht : t ∈ triangles G) {x y : V} (hxy : x ≠ y)
    (h1 : x ∈ s) (h2 : y ∈ s) (h3 : x ∈ t) (h5 : y ∈ t) : s = t := by
  obtain ⟨a, b, k1, k2, k3, rfl⟩ := tri_at hs h1
  obtain ⟨c, d, l1, l2, l3, rfl⟩ := tri_at ht h3
  have key : ∀ {y u v : V}, G.Adj x y → G.Adj x u → G.Adj x v → G.Adj y u → G.Adj y v → u = v :=
    fun a b c d e => h4 _ _ a.ne _ _ b d c e
  simp only [mem_insert, mem_singleton] at h2 h5
  rcases h2 with h2 | rfl | rfl
  · exact absurd h2.symm hxy
  · rcases h5 with h5 | rfl | rfl
    · exact absurd h5.symm hxy
    · rw [key k1 k2 l2 k3 l3]
    · rw [key k1 k2 l1 k3 l3.symm]; ext; simp; tauto
  · rcases h5 with h5 | rfl | rfl
    · exact absurd h5.symm hxy
    · rw [key k2 k1 l2 k3.symm l3]; ext; simp; tauto
    · rw [key k2 k1 l1 k3.symm l3.symm]

/-- The mates of `x`. -/
noncomputable def mates (G : SimpleGraph V) (x : V) : Finset V := {u | Mate G x u}

lemma mem_mates {x u : V} : u ∈ mates G x ↔ Mate G x u := by simp [mates]

lemma mate_iff {x u : V} : Mate G x u ↔ x ≠ u ∧ ∃ t ∈ triangles G, x ∈ t ∧ u ∈ t := by
  constructor
  · rintro ⟨h, w, h1, h2⟩
    exact ⟨h.ne, _, tri_of h h1 h2, by simp, by simp⟩
  · rintro ⟨h, t, ht, hx, hu⟩
    obtain ⟨y, z, h1, h2, h3, rfl⟩ := tri_at ht hx
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact absurd rfl h
    · exact ⟨h1, z, h2, h3⟩
    · exact ⟨h2, y, h1, h3.symm⟩

omit [Fintype V] in
lemma Mate.symm {x u : V} (h : Mate G x u) : Mate G u x := ⟨h.1.symm, let ⟨w, a, b⟩ := h.2; ⟨w, b, a⟩⟩

lemma card_mates (h4 : NoFourCycle G) (x : V) : (mates G x).card = 2 * rr G x := by
  have h : mates G x = {t ∈ triangles G | x ∈ t}.biUnion fun t => t.erase x := by
    ext u
    simp only [mem_mates, mate_iff, mem_biUnion, mem_filter, mem_erase]
    constructor
    · rintro ⟨h, t, ht, hx, hu⟩; exact ⟨t, ⟨ht, hx⟩, h.symm, hu⟩
    · rintro ⟨t, ⟨ht, hx⟩, h, hu⟩; exact ⟨h.symm, t, ht, hx, hu⟩
  rw [h, card_biUnion]
  · rw [sum_const_nat (m := 2), rr, mul_comm]
    intro t ht
    rw [mem_filter] at ht
    rw [card_erase_of_mem ht.2, tri_card ht.1]
  · intro s hs t ht hst
    simp only [coe_filter, Set.mem_ofPred_eq] at hs ht
    rw [Function.onFun, disjoint_left]
    intro u hu hu'
    rw [mem_erase] at hu hu'
    exact hst (tri_unique h4 hs.1 ht.1 hu.1.symm hs.2 hu.2 ht.2 hu'.2)

lemma mates_sub (x : V) : mates G x ⊆ G.neighborFinset x := fun u hu => by
  rw [mem_mates] at hu; simpa using hu.1

/-- `d = e + 2r`. -/
lemma degree_eq (h4 : NoFourCycle G) (x : V) : G.degree x = ee G x + 2 * rr G x := by
  have := card_le_card (mates_sub (G := G) x)
  rw [card_mates h4, SimpleGraph.card_neighborFinset_eq_degree] at this
  unfold ee; omega

/-- The extra neighbours. -/
lemma card_extra (h4 : NoFourCycle G) (x : V) : (G.neighborFinset x \ mates G x).card = ee G x := by
  rw [card_sdiff_of_subset (mates_sub x), card_mates h4, SimpleGraph.card_neighborFinset_eq_degree, ee]

/-- **`s = ∑ (d(y) - 1) - 2r`**. -/
theorem ss_eq (h4 : NoFourCycle G) (x : V) : ss G x + 2 * rr G x = ∑ y ∈ G.neighborFinset x, (G.degree y - 1) := by
  have h : (G.neighborFinset x).biUnion (fun y => (G.neighborFinset y).erase x) = second G x ∪ mates G x := by
    ext z
    simp only [mem_biUnion, mem_erase, SimpleGraph.mem_neighborFinset, mem_union, second, mem_filter, mem_univ, true_and, mem_mates, Mate]
    constructor
    · rintro ⟨y, h1, h2, h3⟩
      by_cases h : G.Adj x z
      · exact .inr ⟨h, y, h1, h3.symm⟩
      · exact .inl ⟨h2, h, y, h1, h3⟩
    · rintro (⟨h1, -, y, h2, h3⟩ | ⟨h1, y, h2, h3⟩)
      · exact ⟨y, h2, h1, h3⟩
      · exact ⟨y, h2, h1.ne', h3.symm⟩
  have hd : Disjoint (second G x) (mates G x) := by
    rw [disjoint_left]; intro z h1 h2
    simp only [second, mem_filter, mem_univ, true_and] at h1
    exact h1.2.1 (mem_mates.1 h2).1
  rw [ss, ← card_mates h4, ← card_union_of_disjoint hd, ← h, card_biUnion]
  · refine sum_congr rfl fun y hy => ?_
    rw [SimpleGraph.mem_neighborFinset] at hy
    rw [card_erase_of_mem (by simpa using hy.symm), SimpleGraph.card_neighborFinset_eq_degree]
  · intro y hy y' hy' hne
    simp only [SimpleGraph.coe_neighborFinset, SimpleGraph.mem_neighborSet] at hy hy'
    rw [Function.onFun, disjoint_left]; intro z h1 h2
    simp only [mem_erase, SimpleGraph.mem_neighborFinset] at h1 h2
    exact hne (h4 x z h1.1.symm _ _ hy h1.2.symm hy' h2.2.symm)

end
end Pentagons
