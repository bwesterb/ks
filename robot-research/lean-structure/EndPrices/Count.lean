import EndPrices.Statement
import SharedWinner.Main

/-!
# Counting: touched bases, extra pairs, paths of length two

Pure counting in a graph without a ring of four.  Nothing here needs `Flat` unless it says so.
-/

namespace EndPrices

open Classical TriangleRules
open SharedWinner (basesAt Shared)
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem mem_bases {t : Finset V} : t ∈ bases G ↔ G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff

theorem mem_basesAt {t : Finset V} {v : V} : t ∈ basesAt (bases G) v ↔ t ∈ bases G ∧ v ∈ t := by
  simp [basesAt]

theorem adj_of {t : Finset V} (ht : t ∈ bases G) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (h : a ≠ b) :
    G.Adj a b := (mem_bases.1 ht).isClique ha hb h

theorem base_of {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj a c) (h3 : G.Adj b c) :
    ({a, b, c} : Finset V) ∈ bases G := tri_of_adj h1 h2 h3

/-- A base with two neighbours of `v` contains `v`. -/
theorem mem_of_two (hN : NoSquare G) {t : Finset V} (ht : t ∈ bases G) {v a b : V} (ha : a ∈ t)
    (hb : b ∈ t) (hab : a ≠ b) (va : G.Adj v a) (vb : G.Adj v b) : v ∈ t := by
  by_contra hv
  obtain ⟨c, h1, h2, h3⟩ : ∃ c, G.Adj a c ∧ G.Adj b c ∧ c ∈ t := by
    obtain ⟨p, q, h1, h2, h3, rfl⟩ := tri_mem (mem_bases.1 ht) ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with e | e | e
    · exact absurd e.symm hab
    · subst e; exact ⟨q, h2, h3, by simp⟩
    · subst e; exact ⟨p, h1, h3.symm, by simp⟩
  exact hN v c a b (fun e => hv (e ▸ h3)) hab va vb h1.symm h2.symm

/-- Two bases with two common rays are equal. -/
theorem base_unique (hN : NoSquare G) {s t : Finset V} (hs : s ∈ bases G) (ht : t ∈ bases G)
    {a b : V} (hab : a ≠ b) (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t) (bt : b ∈ t) : s = t := by
  refine Finset.eq_of_subset_of_card_le (fun c hc => ?_)
    (by rw [(mem_bases.1 hs).card_eq, (mem_bases.1 ht).card_eq])
  by_cases ha : c = a
  · exact ha ▸ at'
  by_cases hb : c = b
  · exact hb ▸ bt
  exact mem_of_two hN ht at' bt hab (adj_of hs hc as ha) (adj_of hs hc bs hb)

/-- Partners: joined and in no common base. -/
theorem partner_iff {v u : V} : Partner G v u ↔ G.Adj v u ∧ ¬∃ t ∈ bases G, v ∈ t ∧ u ∈ t := by
  refine and_congr_right fun hvu => not_congr ⟨?_, ?_⟩
  · rintro ⟨r, h1, h2⟩
    exact ⟨{v, u, r}, base_of hvu h1 h2, by simp, by simp⟩
  · rintro ⟨t, ht, hv, hu⟩
    obtain ⟨p, q, h1, h2, h3, rfl⟩ := tri_mem (mem_bases.1 ht) hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with e | e | e
    · exact absurd e.symm hvu.ne
    · subst e; exact ⟨q, h2, h3⟩
    · subst e; exact ⟨p, h1, h3.symm⟩

theorem partner_symm {v u : V} (h : Partner G v u) : Partner G u v :=
  ⟨h.1.symm, fun ⟨z, h1, h2⟩ => h.2 ⟨z, h2, h1⟩⟩

/-! ### Touched bases -/

theorem card_nbrs (hN : NoSquare G) {t : Finset V} (ht : t ∈ bases G) (v : V) :
    {u ∈ t | G.Adj v u}.card = (if t ∈ touched G v then 1 else 0) + if v ∈ t then 1 else 0 := by
  by_cases hv : v ∈ t
  · have e : {u ∈ t | G.Adj v u} = t.erase v := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.2.ne', h.1⟩, fun h => ⟨h.2, adj_of ht hv h.2 h.1.symm⟩⟩
    have c2 : (t.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv, (mem_bases.1 ht).card_eq]
    have : t ∈ touched G v := by
      obtain ⟨u, hu⟩ := Finset.card_pos.1 (by rw [c2]; norm_num : 0 < (t.erase v).card)
      rw [← e] at hu
      exact Finset.mem_filter.2 ⟨ht, u, (Finset.mem_filter.1 hu).1, (Finset.mem_filter.1 hu).2⟩
    rw [e, c2, if_pos this, if_pos hv]
  · rw [if_neg hv, add_zero]
    split_ifs with h
    · obtain ⟨-, u, hu, hvu⟩ := Finset.mem_filter.1 h
      refine le_antisymm (Finset.card_le_one.2 fun a ha b hb => ?_)
        (Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨hu, hvu⟩⟩)
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      by_contra hab
      exact hv (mem_of_two hN ht a1 b1 hab a2 b2)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun u hu hvu => h (Finset.mem_filter.2 ⟨ht, u, hu, hvu⟩)

/-- Double count of rays of a set in bases. -/
theorem sum_numBases (S : Finset V) : ∑ u ∈ S, numBases G u = ∑ t ∈ bases G, {u ∈ t | u ∈ S}.card := by
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S) (t := bases G) (fun (u : V) (t : Finset V) => u ∈ t)
  refine (Finset.sum_congr rfl fun u _ => rfl).trans (this.trans (Finset.sum_congr rfl fun t _ => ?_))
  congr 1
  ext u
  simp [Finset.bipartiteBelow, and_comm]

/-- **Touched bases, any numbers of bases per ray**: the sum over the neighbours `u` of `v` of the
number of bases through `u` is the number of touched bases plus the number of bases through `v`. -/
theorem touched_general (hN : NoSquare G) (v : V) :
    ∑ u ∈ G.neighborFinset v, numBases G u = (touched G v).card + numBases G v := by
  rw [sum_numBases]
  have h1 : ∀ t ∈ bases G, {u ∈ t | u ∈ G.neighborFinset v}.card =
      (if t ∈ touched G v then 1 else 0) + if v ∈ t then 1 else 0 := by
    intro t ht
    rw [← card_nbrs hN ht v]
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
  congr 2
  ext t
  simp [touched]

/-! ### Extra pairs -/

/-- The bases touched by both ends of an extra pair are the bases through one of them. -/
theorem touched_inter (hN : NoSquare G) {v u : V} (h : Partner G v u) :
    touched G v ∩ touched G u = basesAt (bases G) v ∪ basesAt (bases G) u := by
  ext t
  simp only [touched, Finset.mem_inter, Finset.mem_filter, Finset.mem_union, mem_basesAt]
  constructor
  · rintro ⟨⟨ht, a, ha, va⟩, -, b, hb, ub⟩
    by_contra hn
    have hv : v ∉ t := fun e => hn (Or.inl ⟨ht, e⟩)
    have hu : u ∉ t := fun e => hn (Or.inr ⟨ht, e⟩)
    by_cases hab : a = b
    · subst hab; exact h.2 ⟨a, va, ub⟩
    · exact hN v b a u (fun e => hv (e ▸ hb)) (fun e => hu (e ▸ ha)) va h.1
        (adj_of ht hb ha (Ne.symm hab)) ub.symm
  · have other : ∀ w, ∀ t ∈ bases G, w ∈ t → ∃ a ∈ t, G.Adj w a := by
      intro w t ht hw
      obtain ⟨p, q, h1, -, -, rfl⟩ := tri_mem (mem_bases.1 ht) hw
      exact ⟨p, by simp, h1⟩
    rintro (⟨ht, hv⟩ | ⟨ht, hu⟩)
    · exact ⟨⟨ht, other v t ht hv⟩, ht, v, hv, h.1.symm⟩
    · exact ⟨⟨ht, u, hu, h.1⟩, ht, other u t ht hu⟩

/-- **The number of bases touched by an extra pair**, any numbers of bases per ray. -/
theorem touched_union (hN : NoSquare G) {v u : V} (h : Partner G v u) :
    (touched G v ∪ touched G u).card + numBases G v + numBases G u =
      (touched G v).card + (touched G u).card := by
  have h1 := Finset.card_union_add_card_inter (touched G v) (touched G u)
  rw [touched_inter hN h, Finset.card_union_of_disjoint
    (s := basesAt (bases G) v) (t := basesAt (bases G) u)] at h1
  · unfold numBases; omega
  · rw [Finset.disjoint_left]
    intro t h1 h2
    rw [mem_basesAt] at h1 h2
    exact (partner_iff.1 h).2 ⟨t, h1.1, h1.2, h2.2⟩

/-- **(1) for any numbers of bases per ray**, when at least `c` bases are left. -/
theorem pair_general (hN : NoSquare G) {v u : V} (h : Partner G v u) {c : ℕ}
    (hc : c ≤ {t ∈ bases G | ∀ w ∈ t, ¬G.Adj v w ∧ ¬G.Adj u w}.card) :
    ∑ w ∈ G.neighborFinset v, numBases G w + ∑ w ∈ G.neighborFinset u, numBases G w + c ≤
      (bases G).card + 2 * numBases G v + 2 * numBases G u := by
  rw [touched_general hN, touched_general hN]
  have h1 := touched_union hN h
  have h2 : (touched G v ∪ touched G u).card +
      {t ∈ bases G | ∀ w ∈ t, ¬G.Adj v w ∧ ¬G.Adj u w}.card ≤ (bases G).card := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) <;>
        exact Finset.filter_subset _ _
    · rw [Finset.disjoint_left]
      intro t h1 h2
      have h2 := (Finset.mem_filter.1 h2).2
      rcases Finset.mem_union.1 h1 with h1 | h1 <;>
        obtain ⟨-, w, hw, hvw⟩ := Finset.mem_filter.1 h1
      · exact (h2 w hw).1 hvw
      · exact (h2 w hw).2 hvw
  omega

/-! ### Neighbours -/

/-- `v` has two mates in each base through it, all different. -/
theorem card_mates (hN : NoSquare G) (v : V) : (mates G v).card = 2 * numBases G v := by
  have e : mates G v = (basesAt (bases G) v).biUnion fun t => t.erase v := by
    ext u
    simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase, mem_basesAt]
    constructor
    · rintro ⟨hvu, h⟩
      rw [partner_iff] at h
      push Not at h
      obtain ⟨t, ht, hv, hu⟩ := h hvu
      exact ⟨t, ⟨ht, hv⟩, hvu.ne', hu⟩
    · rintro ⟨t, ⟨ht, hv⟩, hne, hu⟩
      exact ⟨adj_of ht hv hu hne.symm, fun h => (partner_iff.1 h).2 ⟨t, ht, hv, hu⟩⟩
  rw [e, Finset.card_biUnion, Finset.sum_congr rfl fun t ht => ?_, Finset.sum_const, smul_eq_mul,
    mul_comm]
  · rfl
  · rw [Finset.card_erase_of_mem (mem_basesAt.1 ht).2,
      (mem_bases.1 (mem_basesAt.1 ht).1).card_eq]
  · intro s hs t ht hst
    refine Finset.disjoint_left.2 fun u h1 h2 => ?_
    rw [Finset.mem_coe, mem_basesAt] at hs ht
    rw [Finset.mem_erase] at h1 h2
    exact hst (base_unique hN hs.1 ht.1 h1.1 h1.2 hs.2 h2.2 ht.2)

/-- Neighbours with a property: mates and partners. -/
theorem card_nbrs_split (P : V → Prop) (v : V) :
    ({u | G.Adj v u ∧ P u} : Finset V).card = {u ∈ mates G v | P u}.card + {u ∈ partners G v | P u}.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext u
    simp only [mates, partners, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have : Partner G v u → G.Adj v u := fun h => h.1
    tauto
  · rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [mates, partners, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.1.2 h2.1

theorem sharedNbrs_eq (v : V) : sharedNbrs G v = zz G v + qq G v := card_nbrs_split _ v

theorem card_not (S : Finset V) (P : V → Prop) :
    {u ∈ S | P u}.card + {u ∈ S | ¬P u}.card = S.card :=
  Finset.card_filter_add_card_filter_not (s := S) P

theorem nbrs_eq (hN : NoSquare G) (v : V) :
    sharedNbrs G v + privateNbrs G v = 2 * numBases G v + mm G v := by
  rw [sharedNbrs_eq]
  have h0 : privateNbrs G v = {u ∈ mates G v | ¬IsShared G u}.card +
      {u ∈ partners G v | ¬IsShared G u}.card := by
    unfold privateNbrs
    convert card_nbrs_split (G := G) (fun u => ¬IsShared G u) v
  rw [h0]
  have h1 := card_not (mates G v) (IsShared G)
  have h2 := card_not (partners G v) (IsShared G)
  rw [card_mates hN] at h1
  unfold zz qq mm
  omega

theorem degree_eq (hN : NoSquare G) (v : V) : G.degree v = 2 * numBases G v + mm G v := by
  have h := card_nbrs_split (G := G) (fun _ => True) v
  simp only [and_true, Finset.filter_true] at h
  rw [card_mates hN] at h
  change _ = _ + (partners G v).card
  rw [← h, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext u; simp

/-! ### Paths of length two -/

/-- **Paths of length two inside a set `C`**, no condition on the bases. -/
theorem paths_general (hN : NoSquare G) (C : Finset V) :
    ∑ v, ((({u | G.Adj v u ∧ u ∈ C} : Finset V).card : ℤ) *
        (({u | G.Adj v u ∧ u ∈ C} : Finset V).card - 1)
        + if v ∈ C then (({u ∈ partners G v | u ∈ C} : Finset V).card : ℤ) else 0)
      ≤ C.card * (C.card - 1) := by
  have offd : ∀ S : Finset V, (S.card : ℤ) * (S.card - 1) = ∑ p ∈ S ×ˢ S, if p.1 ≠ p.2 then 1 else 0 := by
    intro S
    have h := Finset.offDiag_card S
    have h' : S.card ≤ S.card * S.card := Nat.le_mul_self _
    have e : S.offDiag = {p ∈ S ×ˢ S | p.1 ≠ p.2} := by ext p; simp [and_assoc]
    rw [Finset.sum_boole, ← e, h]
    push_cast [Nat.cast_sub h']
    ring
  have l1 : ∀ v, (({u | G.Adj v u ∧ u ∈ C} : Finset V).card : ℤ) *
      (({u | G.Adj v u ∧ u ∈ C} : Finset V).card - 1) =
      ∑ p ∈ C ×ˢ C, if p.1 ≠ p.2 ∧ G.Adj v p.1 ∧ G.Adj v p.2 then 1 else 0 := by
    intro v
    rw [offd, Finset.sum_boole, Finset.sum_boole]
    congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    tauto
  have l2 : ∑ v, (if v ∈ C then (({u ∈ partners G v | u ∈ C} : Finset V).card : ℤ) else 0) =
      ∑ p ∈ C ×ˢ C, if Partner G p.1 p.2 then 1 else 0 := by
    rw [Finset.sum_product, ← Finset.sum_filter, Finset.filter_univ_mem]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_boole]
    congr 2
    ext u
    simp [partners, and_comm]
  rw [Finset.sum_add_distrib, l2, Finset.sum_congr rfl fun v _ => l1 v, Finset.sum_comm,
    ← Finset.sum_add_distrib, offd C]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_boole]
  by_cases hp : p.1 = p.2
  · have h1 : ¬Partner G p.1 p.2 := fun h => h.1.ne hp
    rw [if_neg h1]
    simp [hp]
  · have c1 : ({v | p.1 ≠ p.2 ∧ G.Adj v p.1 ∧ G.Adj v p.2} : Finset V).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hab
      exact hN a b p.1 p.2 hab hp ha.2.1 ha.2.2 hb.2.1 hb.2.2
    rw [if_pos hp]
    split_ifs with h
    · have : ({v | p.1 ≠ p.2 ∧ G.Adj v p.1 ∧ G.Adj v p.2} : Finset V) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun v _ hv => h.2 ⟨v, hv.2.1.symm, hv.2.2.symm⟩
      rw [this]; simp
    · have : (({v | p.1 ≠ p.2 ∧ G.Adj v p.1 ∧ G.Adj v p.2} : Finset V).card : ℤ) ≤ 1 := by
        exact_mod_cast c1
      simpa using this

/-! ### The number of extra pairs -/

theorem sum_mm : ∑ v, mm G v = 2 * numExtra G := by
  unfold numExtra
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold mm partners
  congr 1
  ext u
  rw [SimpleGraph.mem_neighborFinset]
  simp [ThreeLoose.extraGraph]

/-- **Prices**: a function on ordered extra pairs whose two values at each pair add up to at most 0 has
total at most 0. -/
theorem price_total (F : V → V → ℤ) (hF : ∀ v u, Partner G v u → F v u + F u v ≤ 0) :
    ∑ v, ∑ u ∈ partners G v, F v u ≤ 0 := by
  have e : ∀ F : V → V → ℤ, ∑ v, ∑ u ∈ partners G v, F v u =
      ∑ v, ∑ u, if Partner G v u then F v u else 0 := fun F => by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter]; rfl
  have h1 : ∑ v, ∑ u ∈ partners G v, F v u = ∑ v, ∑ u ∈ partners G v, F u v := by
    rw [e, e fun v u => F u v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    have : Partner G u v ↔ Partner G v u := ⟨partner_symm, partner_symm⟩
    simp only [this]
  have h2 : ∑ v, ∑ u ∈ partners G v, F v u + ∑ v, ∑ u ∈ partners G v, F u v ≤ 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun v _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonpos fun u hu => hF v u (Finset.mem_filter.1 hu).2
  omega

/-! ### Flat graphs -/

section Flat
variable (hN : NoSquare G) (hf : Flat G)
include hf

theorem numBases_eq (v : V) : numBases G v = if IsShared G v then 2 else 1 := by
  unfold IsShared Shared
  have := hf v
  unfold numBases at *
  split_ifs <;> omega

theorem sum_nbrs (hN : NoSquare G) (v : V) :
    ∑ u ∈ G.neighborFinset v, numBases G u = 2 * numBases G v + kk G v := by
  have : ∀ u ∈ G.neighborFinset v, numBases G u = 1 + if IsShared G u then 1 else 0 := fun u _ => by
    rw [numBases_eq hf]; split_ifs <;> rfl
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, ← Finset.card_filter,
    SimpleGraph.card_neighborFinset_eq_degree, degree_eq hN]
  have e : {u ∈ G.neighborFinset v | IsShared G u}.card = sharedNbrs G v := by
    unfold sharedNbrs; congr 1; ext u; simp
  rw [e, sharedNbrs_eq]
  unfold kk
  simp only [smul_eq_mul]
  omega

theorem touched_flat (hN : NoSquare G) (v : V) : (touched G v).card = numBases G v + kk G v := by
  have h1 := touched_general hN v
  rw [sum_nbrs hf hN] at h1
  omega

theorem pair_flat (hN : NoSquare G) {v u : V} (h : Partner G v u) {c : ℕ}
    (hc : c ≤ {t ∈ bases G | ∀ w ∈ t, ¬G.Adj v w ∧ ¬G.Adj u w}.card) :
    kk G v + kk G u + c ≤ (bases G).card := by
  have := pair_general hN h hc
  rw [sum_nbrs hf hN, sum_nbrs hf hN] at this
  omega

/-- `p + s = n`, `p + 2 s = 3 T`. -/
theorem counts : numPrivate G + numShared G = Fintype.card V ∧
    numPrivate G + 2 * numShared G = 3 * (bases G).card := by
  have h1 : numShared G + numPrivate G = Fintype.card V := by
    have := card_not (Finset.univ : Finset V) (IsShared G)
    simpa [numShared, numPrivate] using this
  have h2 := sum_numBases (G := G) Finset.univ
  have h3 : ∑ t ∈ bases G, {u ∈ t | u ∈ (Finset.univ : Finset V)}.card = 3 * (bases G).card := by
    rw [Finset.sum_congr rfl fun t ht => by
      rw [Finset.filter_true_of_mem fun _ _ => Finset.mem_univ _, (mem_bases.1 ht).card_eq],
      Finset.sum_const, smul_eq_mul, mul_comm]
  have h4 : ∑ u, numBases G u = Fintype.card V + numShared G := by
    have : ∀ u ∈ (Finset.univ : Finset V), numBases G u = 1 + if IsShared G u then 1 else 0 :=
      fun u _ => by rw [numBases_eq hf]; split_ifs <;> rfl
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.card_filter]
    simp [numShared]
  omega

end Flat

/-! ### Embedded graphs -/

theorem noSquare_of {x : V → E} (hx : IsEmbedding G x) : NoSquare G := by
  intro a b c d hab hcd ac ad bc bd
  rcases no_square (hx.ne_zero a) (hx.ne_zero c) (hx.orth _ _ ac) (hx.orth _ _ bc.symm)
    (hx.orth _ _ bd) (hx.orth _ _ ad.symm) with ⟨r, h⟩ | ⟨r, h⟩
  · exact hx.not_parallel a b hab r h
  · exact hx.not_parallel c d hcd r h

theorem four_left {x : V → E} (hx : IsEmbedding G x) (hU : GraphUncolourable G (bases G)) {v u : V}
    (h : Partner G v u) : 4 ≤ {t ∈ bases G | ∀ w ∈ t, ¬G.Adj v w ∧ ¬G.Adj u w}.card :=
  rule2 G x hx hU v u h.1 h.2

end EndPrices
