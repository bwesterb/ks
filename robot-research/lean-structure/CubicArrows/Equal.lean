import CubicArrows.Mutual
import NineRequired.Main

/-! # Section 4: equality `d = T - 9`, and trees of three bases -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets Classical

namespace CubicArrows

variable {V : Type} {x : V → E} {F D : Finset (Finset V)} {S c : Set V} {A B C R : Finset V} {a b u v w y z : V}

section equality
variable (h : Listed x F) (hD : MutualTree x F D) (he : D.card + 9 = F.card)
include h hD he

/-- **Every ray of `U` disappears from the residual bases.** -/
theorem free_gone (hu : u ∈ free x F D) : ∀ t ∈ F \ D, u ∉ t := fun t ht k => by
  have h1 := free_mult h hD hu
  have := (mult_pos (F := F \ D) (v := u)).2 ⟨t, ht, k⟩
  omega

/-- **No base of the tree shares a ray with a base outside it.** -/
theorem tree_apart (hA : A ∈ D) (hB : B ∈ F) (hBD : B ∉ D) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  by_cases k : Endpoint x F D w
  · obtain ⟨_, _, _, s, _⟩ := endpoint_source (hD.sub hA) h1 k
    exact hBD (s.only B hB h2 ▸ hA)
  · exact free_gone h hD he ⟨⟨A, hA, h1⟩, k⟩ B (Finset.mem_sdiff.2 ⟨hB, hBD⟩) h2

omit he in
/-- **The neighbours of a ray of `U` in the residual bases are never all 0.**  (True for every tree, any `T`.) -/
theorem free_blocked (hu : u ∈ free x F D) (hc : Colours (orthGraph x) (F \ D) c) : ∃ w ∈ c, w ∈ cover (F \ D) ∧ (orthGraph x).Adj u w := by
  by_contra hno
  push Not at hno
  refine free_never h hD hu (c := insert u (c ∩ cover (F \ D))) ⟨?_, fun t ht => ?_⟩ (Or.inl rfl)
  · rintro p (rfl | hp) q (rfl | hq) k
    exacts [(orthGraph x).loopless.irrefl _ k, hno q hq.1 hq.2 k, hno p hp.1 hp.2 k.symm, hc.indep p hp.1 q hq.1 k]
  · obtain ⟨w, h1, h2⟩ := hc.meets t ht
    exact ⟨w, h1, Or.inr ⟨h2, t, ht, h1⟩⟩

/-- **A ray of `U` has at least two neighbours in the residual bases.** -/
theorem free_two (hu : u ∈ free x F D) (g : V) : ∃ w ∈ cover (F \ D), (orthGraph x).Adj u w ∧ w ≠ g := by
  obtain ⟨c, hc, hg⟩ := zero_possible h.rays (base_rest (P := D) h) (by have := card_rest hD.sub; omega) g
  obtain ⟨w, h1, h2, h3⟩ := free_blocked h hD hu hc
  exact ⟨w, h2, h3, fun e => hg (e ▸ h1)⟩

/-- **No ray of `U` is a source.** -/
theorem free_no_source (hu : u ∈ free x F D) : ¬Source x F A u z := by
  intro s
  obtain ⟨w, ⟨t, ht, hw⟩, h2, h3⟩ := free_two h hD he hu z
  obtain ⟨B, hB, huB⟩ := hu.1
  obtain rfl := s.only B (hD.sub hB) huB
  rw [Finset.mem_sdiff] at ht
  exact h3 ((s.near w h2).resolve_left fun k => Finset.disjoint_left.1 (tree_apart h hD he hB ht.1 ht.2) k hw)

/-- So every arrow that starts in the tree is one of its links. -/
theorem tree_source (hA : A ∈ D) (s : Source x F A a z) : Endpoint x F D a := by
  by_contra k
  exact free_no_source h hD he ⟨⟨A, hA, s.mem⟩, k⟩ s

/-- **Prescribing a ray of `U`.**  A ray `a` of a residual base `B`, not at a right angle to `u`, has a residual neighbour outside `B` that is not at a
right angle to `u`.  (027c for the eight other bases, with `u = 1`; then `B` is coloured again with `a`.) -/
theorem extra_avoiding (hu : u ∈ free x F D) (hB : B ∈ F \ D) (ha : a ∈ B) (hau : ¬(orthGraph x).Adj a u) :
    ∃ z ∈ cover (F \ D), z ∉ B ∧ (orthGraph x).Adj a z ∧ ¬(orthGraph x).Adj z u := by
  by_contra hno
  push Not at hno
  have gone := free_gone h hD he hu
  obtain ⟨c, h1, huc, h2⟩ := NineRequired.exists_choice h.rays (F := (F \ D).erase B) (v := u)
    (fun t ht => ⟨base_rest h t (Finset.mem_of_mem_erase ht), gone t (Finset.mem_of_mem_erase ht)⟩)
    (by rw [Finset.card_erase_of_mem hB]; have := card_rest hD.sub; omega)
  have hi := indep_iff.2 h1
  by_cases hit : ∃ w ∈ B, w ∈ c
  · exact free_never h hD hu (c := c) ⟨hi, fun t ht => by
      by_cases e : t = B
      · exact e ▸ hit
      · exact h2 t (Finset.mem_erase.2 ⟨e, ht⟩)⟩ huc
  · push Not at hit
    have key : ∀ w, w ∈ c → w ∈ cover (F \ D) ∨ w = u → ¬(orthGraph x).Adj a w := by
      rintro w hw (k | rfl) o
      · exact hi w hw u huc (hno w k (fun m => hit w m hw) o)
      · exact hau o
    refine free_never h hD hu (c := insert a {w | w ∈ c ∧ (w ∈ cover (F \ D) ∨ w = u)}) ⟨?_, fun t ht => ?_⟩ (Or.inr ⟨huc, Or.inr rfl⟩)
    · rintro p (rfl | hp) q (rfl | hq) k
      exacts [(orthGraph x).loopless.irrefl _ k, key q hq.1 hq.2 k, key p hp.1 hp.2 k.symm, hi p hp.1 q hq.1 k]
    · by_cases e : t = B
      · exact ⟨a, e ▸ ha, Or.inl rfl⟩
      · obtain ⟨w, k1, k2⟩ := h2 t (Finset.mem_erase.2 ⟨e, ht⟩)
        exact ⟨w, k1, Or.inr ⟨k2, Or.inl ⟨t, ht, k1⟩⟩⟩

/-- **Every ray of a residual base has a residual neighbour outside this base.**  (The text says it for private rays; for others it is obvious.) -/
theorem residual_extra (hs : SourceCritical x F) (hB : B ∈ F \ D) (ha : a ∈ B) : ∃ z ∈ cover (F \ D), z ∉ B ∧ (orthGraph x).Adj a z := by
  obtain ⟨A, hA, e, u, v, h3, -, hu, hv⟩ := exists_leaf h hs hD
  have hB' := Finset.mem_sdiff.1 hB
  have : ¬(orthGraph x).Adj a u ∨ ¬(orthGraph x).Adj a v := by
    by_contra k
    push Not at k
    exact Finset.disjoint_left.1 (tree_apart h hD he hA hB'.1 hB'.2)
      (in_base h (hD.sub hA) ((h3.2.2.2 u).2 (by simp)) ((h3.2.2.2 v).2 (by simp)) h3.2.2.1 k.1.symm k.2.symm) ha
  rcases this with k | k
  · obtain ⟨z, h1, h2, h3, -⟩ := extra_avoiding h hD he hu hB ha k; exact ⟨z, h1, h2, h3⟩
  · obtain ⟨z, h1, h2, h3, -⟩ := extra_avoiding h hD he hv hB ha k; exact ⟨z, h1, h2, h3⟩

/-- **No arrow enters the tree from outside**, not even at a shared ray. -/
theorem no_arrow_in (hs : SourceCritical x F) (hB : B ∉ D) (s : Source x F B a w) : w ∉ cover D := by
  rintro ⟨A, hA, hw⟩
  obtain ⟨z, ⟨t, ht, hz⟩, h2, h3⟩ := residual_extra h hD he hs (Finset.mem_sdiff.2 ⟨s.base, hB⟩) s.mem
  obtain rfl := (s.near z h3).resolve_left h2
  rw [Finset.mem_sdiff] at ht
  exact Finset.disjoint_left.1 (tree_apart h hD he hA ht.1 ht.2) hw hz

/-- **If `z` is the only residual neighbour of `a` outside its base, `z` is at a right angle to no ray of `U`.**  Here the list must contain
every base formed by `a`, `z` and a ray of the tree; the list of all bases does. -/
theorem single_avoids (hall : ∀ t, IsBase x t → t ∈ F) (hB : B ∈ F \ D) (ha : a ∈ B) (haz : (orthGraph x).Adj a z)
    (hz : ∀ w ∈ cover (F \ D), w ∉ B → (orthGraph x).Adj a w → w = z) (hu : u ∈ free x F D) : ¬(orthGraph x).Adj z u := by
  intro k
  have hau : ¬(orthGraph x).Adj a u := fun o => by
    have ht := hall {a, z, u} (SimpleGraph.is3Clique_triple_iff.2 ⟨haz, o, k⟩)
    obtain ⟨A, hA, huA⟩ := hu.1
    by_cases m : ({a, z, u} : Finset V) ∈ D
    · obtain ⟨hB1, hB2⟩ := Finset.mem_sdiff.1 hB
      exact Finset.disjoint_left.1 (tree_apart h hD he m hB1 hB2) (by simp) ha
    · exact Finset.disjoint_left.1 (tree_apart h hD he hA ht m) huA (by simp)
  obtain ⟨w, h1, h2, h3, h4⟩ := extra_avoiding h hD he hu hB ha hau
  exact h4 (hz w h1 h2 h3 ▸ k)

end equality

/-! ### Trees of three bases, any `T` -/

/-- **`|U| = (number of rays of the tree) - 2(d - 1)`.** -/
theorem card_free (h : Listed x F) (hs : SourceCritical x F) (hD : MutualTree x F D) :
    (free x F D).ncard + 2 * D.card = (D.biUnion id).card + 2 := by
  have h1 := card_endpoints h hs hD
  have e : cover D = ↑(D.biUnion id) := by ext v; simp [cover]
  have hsub : {u | Endpoint x F D u} ⊆ cover D := by rintro u ⟨A, hA, _, _, _, s, _⟩; exact ⟨A, hA, s.mem⟩
  have hf : free x F D = cover D \ {u | Endpoint x F D u} := rfl
  have h2 := Set.ncard_sdiff_add_ncard_of_subset hsub (by rw [e]; exact Finset.finite_toSet _)
  rw [← hf] at h2
  rw [e, Set.ncard_coe_finset] at h2
  omega

/-- **A tree of three bases is a path `A - B - C`.**  `A`, `B` and `B`, `C` have no common ray, `A` and `C` at most one.  Each of `A`, `C` has two
rays in `U`, at a right angle, and `B` one.  If `A` and `C` have a common ray the tree has eight rays and `U` four, otherwise nine and five. -/
theorem three_bases (h : Listed x F) (hs : SourceCritical x F) (hD : MutualTree x F D) (h3 : D.card = 3) :
    ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ D = {A, B, C} ∧ (mutualGraph x F).Adj A B ∧ (mutualGraph x F).Adj B C ∧ ¬(mutualGraph x F).Adj A C ∧
      Disjoint A B ∧ Disjoint B C ∧
      ((Disjoint A C ∧ (D.biUnion id).card = 9 ∧ (free x F D).ncard = 5) ∨
        ((A ∩ C).card = 1 ∧ (D.biUnion id).card = 8 ∧ (free x F D).ncard = 4)) ∧
      (∃ u ∈ A, ∃ v ∈ A, u ∈ free x F D ∧ v ∈ free x F D ∧ (orthGraph x).Adj u v) ∧
      ∃ u ∈ C, ∃ v ∈ C, u ∈ free x F D ∧ v ∈ free x F D ∧ (orthGraph x).Adj u v := by
  obtain ⟨X, hX⟩ := Finset.card_pos.1 (by omega : 0 < D.card)
  obtain ⟨X', hX', Y, hY, hYX, k1⟩ := hD.boundary (Q := {X}) (by simpa using hX) (by simp) (by rintro rfl; simp at h3)
  obtain rfl := Finset.mem_singleton.1 hX'
  have hXY : X' ≠ Y := k1.ne
  obtain ⟨W, hW, Z, hZ, hZQ, k2⟩ := hD.boundary (Q := {X', Y}) (by simp [Finset.insert_subset_iff, hX, hY]) (by simp)
    (by rintro rfl; rw [Finset.card_pair hXY] at h3; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hZQ hW
  obtain ⟨A, B, C, hAB, hAC, hBC, hDe, l1, l2⟩ : ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ D = {A, B, C} ∧ (mutualGraph x F).Adj A B ∧
      (mutualGraph x F).Adj B C := by
    have e : ({X', Y, Z} : Finset (Finset V)) = D := Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hX, hY, hZ])
      (by rw [h3, Finset.card_eq_three.2 ⟨X', Y, Z, hXY, Ne.symm hZQ.1, Ne.symm hZQ.2, rfl⟩])
    rcases hW with rfl | rfl
    · exact ⟨Y, W, Z, hXY.symm, Ne.symm hZQ.2, Ne.symm hZQ.1, by rw [← e, Finset.insert_comm], k1.symm, k2⟩
    · exact ⟨X', W, Z, hXY, Ne.symm hZQ.1, Ne.symm hZQ.2, e.symm, k1, k2⟩
  have hn : ¬(mutualGraph x F).Adj A C := by
    rintro ⟨c1, a1, s5, s6⟩
    obtain ⟨p1, p2, s1, s2⟩ := l1
    obtain ⟨p3, p4, s3, s4⟩ := l2
    refine no_directed_cycle h hs (m := 0) ![A, B, C] ?_ ![p1, p3, a1] ![p2, p4, c1] ?_ ?_
    · intro i j e
      fin_cases i <;> fin_cases j <;> first | rfl | (simp at e; first | exact absurd e hAB | exact absurd e hAC | exact absurd e hBC | exact absurd e.symm hAB | exact absurd e.symm hAC | exact absurd e.symm hBC)
    · intro i; fin_cases i
      exacts [s1, s3, s6]
    · intro i; fin_cases i
      exacts [s2.slot, s4.slot, s5.slot]
  obtain ⟨p1, p2, s1, s2⟩ := id l1
  obtain ⟨p3, p4, s3, s4⟩ := id l2
  have d1 := linked_disjoint h s1 s2
  have d2 := linked_disjoint h s3 s4
  have hA : A ∈ D := by rw [hDe]; simp
  have hC : C ∈ D := by rw [hDe]; simp
  have cA := (h.base A s1.base).card_eq
  have cB := (h.base B s2.base).card_eq
  have cC := (h.base C s4.base).card_eq
  have hU : (D.biUnion id).card + (A ∩ C).card = 9 := by
    have e : D.biUnion id = B ∪ (A ∪ C) := by rw [hDe]; ext; simp; tauto
    rw [e, Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨d1.symm, d2⟩)]
    have := Finset.card_union_add_card_inter A C
    omega
  have h1 : (A ∩ C).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    rw [Finset.mem_inter] at hp hq
    by_contra hpq
    refine hAC (Finset.eq_of_subset_of_card_le (fun w hw => ?_) (by omega))
    by_cases e1 : w = p
    · exact e1 ▸ hp.2
    by_cases e2 : w = q
    · exact e2 ▸ hq.2
    exact in_base h s4.base hp.2 hq.2 hpq (mates_adj h s1.base hp.1 hw (Ne.symm e1)) (mates_adj h s1.base hq.1 hw (Ne.symm e2))
  have hf := card_free h hs hD
  have leaf : ∀ L ∈ D, (∀ M ∈ D, (mutualGraph x F).Adj L M → M = B) → ∃ u ∈ L, ∃ v ∈ L, u ∈ free x F D ∧ v ∈ free x F D ∧ (orthGraph x).Adj u v := by
    intro L hL hu
    obtain ⟨e, u, v, hI, -, k1, k2⟩ := leaf_of h hD hL fun M hM N hN m1 m2 => (hu M hM m1).trans (hu N hN m2).symm
    have m1 := (hI.2.2.2 u).2 (by simp)
    have m2 := (hI.2.2.2 v).2 (by simp)
    exact ⟨u, m1, v, m2, k1, k2, mates_adj h (hD.sub hL) m1 m2 hI.2.2.1⟩
  refine ⟨A, B, C, hAB, hAC, hBC, hDe, l1, l2, hn, d1, d2, ?_, leaf A hA ?_, leaf C hC ?_⟩
  · by_cases k : (A ∩ C).card = 0
    · exact Or.inl ⟨Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 k), by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · intro M hM m
    rw [hDe] at hM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl
    exacts [((mutualGraph x F).loopless.irrefl _ m).elim, rfl, (hn m).elim]
  · intro M hM m
    rw [hDe] at hM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl | rfl
    exacts [(hn m.symm).elim, rfl, ((mutualGraph x F).loopless.irrefl _ m).elim]

end CubicArrows
