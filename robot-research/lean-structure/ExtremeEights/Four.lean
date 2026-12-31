import ExtremeEights.Restore
import StrongLinks.Count

/-!
# 056bp34: four further bases after eight bases with 26 contacts

READ THIS.  `some_selection`: if each of four bases has more than `5m/2` available places in `m` selections, then some selection loses at most one of the twelve places, so there is a formal choice (section 4).
`fourAfterEight`: with the finite search `LowEight` and the results of 056bp29.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace ExtremeEights

/-- **The first reduction of section 4**, for any palette. -/
theorem some_selection {V : Type} {G : SimpleGraph V} (sq : NoSquare G) {F : Fin 4 → Finset V} (hF : ∀ i, G.IsNClique 3 (F i)) {κ : Type*} (P : Finset κ) (c : κ → Set V)
    (h : ∀ i, 5 * P.card < 2 * ∑ k ∈ P, (places G (c k) (F i)).card) : ∃ k ∈ P, ∃ y, Choice G F (c k) y := by
  by_contra no; push Not at no
  have le : ∀ k ∈ P, ∑ i, (places G (c k) (F i)).card ≤ 10 := fun k hk => by
    by_contra m
    obtain ⟨y, hy⟩ := four_choice sq hF (c := c k) (by change 11 ≤ ∑ i, (places G (c k) (F i)).card; omega)
    exact no k hk y hy
  have s1 : ∑ k ∈ P, ∑ i, (places G (c k) (F i)).card ≤ P.card * 10 := sum_le_card_nsmul _ _ _ le
  rw [sum_comm, Fin.sum_univ_four] at s1
  have := h 0; have := h 1; have := h 2; have := h 3
  omega

variable {V : Type} {x : V → E} {n : ℕ} {e : Fin n → Fin 3 → V}

theorem mem_old {v : V} : v ∈ old e ↔ ∃ i a, e i a = v := by
  classical
  unfold old; simp

/-- The order of the bases, and of the rays in each, does not matter. -/
theorem old_perm (σ : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (Fin 3)) : old (fun i a => e (σ i) (τ i a)) = old e := by
  ext v; rw [mem_old, mem_old]
  constructor
  · rintro ⟨i, a, h⟩; exact ⟨_, _, h⟩
  · rintro ⟨i, a, h⟩; exact ⟨σ.symm i, (τ (σ.symm i)).symm a, by simpa using h⟩

theorem setOf_sub (i : Fin n) : StrongLinks.setOf e i ⊆ old e := fun v hv => by
  obtain ⟨a, h⟩ := mem_setOf.1 hv; exact mem_old.2 ⟨i, a, h⟩

/-- A colouring of the rays of the bases and a set of further bases. -/
theorem four_more8 (H : LowEight) (hx : RealRays x) {e : Fin 8 → Fin 3 → V} {m : Fin 2} (ex : Exactly x e (pattern m)) {N : Finset (Finset V)} (hN : N.card ≤ 4) (bN : ∀ B ∈ N, (orthGraph x).IsNClique 3 B) :
    ∃ S, Colours (orthGraph x) (old e) S ∧ ∀ B ∈ N, ∃ v ∈ B, v ∈ S := by
  have sq := SevenAndThree.noSquare hx.1 hx.2
  obtain ⟨F, hF, sub⟩ := pad_list (base_clique hx ex.inj ex.base 0) N hN bN
  have : ∃ s ∈ palette x e, ∃ y, Choice (orthGraph x) F (pick e s) y := by
    by_cases low : ∃ i, 2 * ∑ s ∈ palette x e, (places (orthGraph x) (pick e s) (F i)).card ≤ 5 * (palette x e).card
    · exact H V x e m hx ex F hF low
    · push Not at low; exact some_selection sq hF _ _ low
  obtain ⟨s, hs, y, hy⟩ := this
  have hs : Colours (orthGraph x) (old e) (pick e s) := by classical exact (mem_filter.1 hs).2
  obtain ⟨S, h1, h2, h3⟩ := repair_list sq hF hN sub hs.1 hy
  exact ⟨S, ⟨h2, fun T hT cl => by obtain ⟨v, hv, k⟩ := hs.2 T hT cl; exact ⟨v, hv, h1 k⟩⟩, h3⟩

/-- **056bp34.** -/
theorem fourAfterEight (H1 : EighthFour) (H2 : EightSearch) (H : LowEight) : FourAfterEight := fun V x e h h26 N hN bN => by
  obtain ⟨-, m, σ, τ, ex⟩ := (eightBases H1 H2 V x e h).2.2 h26
  have := four_more8 H h.rays ex hN bN
  rwa [old_perm] at this

/-! ### The eleven orthogonal triples of the 24 rays -/

/-- Eight bases and three transverse triples, by the numbers of the rays. -/
def triples11 : Fin 2 → Finset (Finset (Fin 24)) :=
  ![{{0, 1, 2}, {0, 3, 6}, {3, 4, 5}, {6, 7, 8}, {7, 11, 12}, {8, 17, 23}, {9, 10, 11}, {12, 13, 14}, {15, 16, 17}, {18, 19, 20}, {21, 22, 23}},
    {{0, 1, 2}, {0, 3, 12}, {3, 4, 5}, {4, 7, 16}, {5, 9, 19}, {6, 7, 8}, {9, 10, 11}, {12, 13, 14}, {15, 16, 17}, {18, 19, 20}, {21, 22, 23}}]

theorem triples11_card : ∀ m, (triples11 m).card = 11 := by decide +kernel

theorem triples11_ok (m : Fin 2) : ∀ T ∈ triples11 m, T.card = 3 ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → edge8 (pattern m) i j = true := by
  fin_cases m
  · change ∀ T ∈ ({{0, 1, 2}, {0, 3, 6}, {3, 4, 5}, {6, 7, 8}, {7, 11, 12}, {8, 17, 23}, {9, 10, 11}, {12, 13, 14}, {15, 16, 17}, {18, 19, 20}, {21, 22, 23}} : Finset (Finset (Fin 24))), T.card = 3 ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → edge8 (pattern 0) i j = true
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · change ∀ T ∈ ({{0, 1, 2}, {0, 3, 12}, {3, 4, 5}, {4, 7, 16}, {5, 9, 19}, {6, 7, 8}, {9, 10, 11}, {12, 13, 14}, {15, 16, 17}, {18, 19, 20}, {21, 22, 23}} : Finset (Finset (Fin 24))), T.card = 3 ∧ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → edge8 (pattern 1) i j = true
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem lab_inj {e : Fin 8 → Fin 3 → V} {m : Fin 2} (ex : Exactly x e (pattern m)) : Function.Injective (lab e) := fun n k h => by
  obtain ⟨h1, h2⟩ := ex.disjoint _ _ _ _ h
  have h1 := congrArg Fin.val h1; have h2 := congrArg Fin.val h2
  exact Fin.ext (by dsimp only at h1 h2; omega)

/-- At least eleven orthogonal triples inside the 24 rays. -/
theorem inside11 [Fintype V] (hx : RealRays x) {e : Fin 8 → Fin 3 → V} {m : Fin 2} (ex : Exactly x e (pattern m)) [DecidablePred fun T : Finset V => T ⊆ old e] :
    11 ≤ ((EndPrices.bases (orthGraph x)).filter fun T => T ⊆ old e).card := by
  classical
  have mem : ∀ T, T ∈ EndPrices.bases (orthGraph x) ↔ (orthGraph x).IsNClique 3 T := fun T => by unfold EndPrices.bases; exact SimpleGraph.mem_cliqueFinset_iff
  have inj := lab_inj ex
  rw [← triples11_card m, ← card_image_of_injective (triples11 m) (image_injective inj)]
  refine card_le_card fun T hT => ?_
  obtain ⟨T, h', rfl⟩ := mem_image.1 hT
  obtain ⟨c, k⟩ := triples11_ok m T h'
  refine mem_filter.2 ⟨(mem _).2 ⟨fun v hv w hw vw => ?_, by rw [card_image_of_injective _ inj, c]⟩, fun v hv => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hv; obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
    exact adj_of hx ((ray_edge hx ex i j).2 (k i hi j hj fun e => vw (by rw [e])))
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hv; exact mem_old.2 ⟨_, _, rfl⟩

theorem old_card {e : Fin 8 → Fin 3 → V} {m : Fin 2} (ex : Exactly x e (pattern m)) : (old e).card = 24 := by
  classical
  unfold old
  rw [card_image_of_injective _ fun p q h => Prod.ext (ex.disjoint _ _ _ _ h).1 (ex.disjoint _ _ _ _ h).2, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-! ### KS sets -/

theorem ks_rays (ks : IsKS x) : RealRays x := ⟨ks.ne_zero, ks.not_parallel⟩

/-- A KS set has no colouring. -/
theorem ks_none [Fintype V] (ks : IsKS x) : ¬∃ S, Colours (orthGraph x) univ S := fun ⟨S, h⟩ => by
  classical
  obtain ⟨u, v, w, uv, uw, vw, a1, a2, a3, nu, nv, nw⟩ := ks.uncolourable S fun v hv w hw ne z => h.1 v hv w hw ⟨ne, z⟩
  obtain ⟨z, hz, zS⟩ := h.2 {u, v, w} (subset_univ _) (SimpleGraph.is3Clique_iff.2 ⟨u, v, w, ⟨uv, a1⟩, ⟨uw, a2⟩, ⟨vw, a3⟩, rfl⟩)
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  exacts [nu zS, nv zS, nw zS]

/-- **056bp34, consequences**: at most 12 listed bases, or at most 15 orthogonal triples in all. -/
theorem ranges34 (H1 : EighthFour) (H2 : EightSearch) (H : LowEight) : NoEightListed 12 ∧ NoEightGeometric 15 := by
  classical
  constructor
  · intro V x T hx hT c un e h mem
    have b := eightBases H1 H2 V x e h
    by_contra lt
    have sub : univ.image (StrongLinks.setOf e) ⊆ T := fun B hB => by obtain ⟨i, -, rfl⟩ := mem_image.1 hB; exact mem i
    obtain ⟨S, h1, h2⟩ := fourAfterEight H1 H2 H V x e h (by have := b.1; have := b.2.1; omega) (T \ univ.image (StrongLinks.setOf e))
      (by rw [card_sdiff_of_subset sub, card_image_of_injective _ h.different, card_univ, Fintype.card_fin]; omega) fun B hB => hT B (mem_sdiff.1 hB).1
    obtain ⟨B, hB, no⟩ := un S h1.1
    by_cases o : B ∈ univ.image (StrongLinks.setOf e)
    · obtain ⟨i, -, rfl⟩ := mem_image.1 o
      obtain ⟨v, hv, vS⟩ := h1.2 _ (setOf_sub i) (h.clique i); exact no v hv vS
    · obtain ⟨v, hv, vS⟩ := h2 B (mem_sdiff.2 ⟨hB, o⟩); exact no v hv vS
  · intro V _ x ks c e h
    have b := eightBases H1 H2 V x e h
    by_contra lt
    have h26 : (contacts x e).card = 26 := by have := b.1; have := b.2.1; omega
    have mem : ∀ T, T ∈ EndPrices.bases (orthGraph x) ↔ (orthGraph x).IsNClique 3 T := fun T => by unfold EndPrices.bases; exact SimpleGraph.mem_cliqueFinset_iff
    obtain ⟨-, m, σ, τ, ex⟩ := b.2.2 h26
    have i11 := inside11 h.rays ex
    rw [old_perm] at i11
    have s := card_filter_add_card_filter_not (s := EndPrices.bases (orthGraph x)) fun T => T ⊆ old e
    obtain ⟨S, h1, h2⟩ := fourAfterEight H1 H2 H V x e h h26 ((EndPrices.bases (orthGraph x)).filter fun T => ¬T ⊆ old e) (by omega) fun B hB => (mem B).1 (mem_filter.1 hB).1
    refine ks_none ks ⟨S, h1.1, fun T _ cl => ?_⟩
    by_cases o : T ⊆ old e
    · exact h1.2 T o cl
    · exact h2 T (mem_filter.2 ⟨(mem T).2 cl, o⟩)

end ExtremeEights
