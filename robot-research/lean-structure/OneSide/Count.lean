import OneSide.Basic

/-! # Every component contains a triangle; one side forces `v` to 0; counting

No computation.  The numbers enter only through `ZeroNeeds Z` ("a forced 0 needs `Z` rays"). -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut FifteenActive SeventeenActive

namespace OneSide

variable {V : Type} {x : V → E} {v : V}

theorem restrict {S T c : Set V} (h : IsColouring x S c) (hT : T ⊆ S) : IsColouring x T (c ∩ T) :=
  ⟨fun _ h => h.2, fun a ha b hb => h.not_orth a ha.1 b hb.1, fun B hB hB' =>
    (h.meets B hB fun i => hT (hB' i)).imp fun i hi => ⟨hi, hB' i⟩⟩

/-- **The component lemma, for any division of the active rays.**  In a ray-critical system each non-empty part contains
a triangle. -/
theorem Split.triangle [Fintype V] {ι : Type*} {B : ι → Set V} (hB : Split x v B) (hx : RayCritical x) {i : ι}
    (hi : (B i).Nonempty) : HasTriangle x (B i) := by
  by_contra ht
  obtain ⟨q, hq⟩ := hi
  have hr := hx.ks.isRays
  obtain ⟨c, hc⟩ := colouring_of_needed (A := {q}ᶜ) hr (hx.needed q) (by simp)
  have qa := hB.sub i hq
  have sub : ∀ j, j ≠ i → side x v (B j) ⊆ ({q}ᶜ : Set V) := by
    rintro j hj w hw rfl
    rcases hw with rfl | hw | hw
    · exact qa.1 rfl
    · exact qa.2 hw
    · exact hj (hB.disj hw hq)
  have vq : v ∈ ({q}ᶜ : Set V) := fun e => qa.1 (Set.mem_singleton_iff.1 e).symm
  have hv' : ∀ j, v ∈ side x v (B j) := fun j => Or.inl rfl
  apply (isKS_iff.1 hx.ks).2
  by_cases hv : v ∈ c
  · refine hB.glue_one hr fun j => ?_
    by_cases hj : j = i
    · subst hj; exact extends_of_no_triangle hr (hB.sub _) ht (Set.empty_subset _)
    · exact of_colouring_one hr (restrict hc (sub j hj)) ⟨hv, hv' j⟩
  · have hH : horizontal x v ⊆ ({q}ᶜ : Set V) := by rintro w hw rfl; exact qa.2 hw
    have h0 := of_colouring (A := ∅) hr (restrict hc (T := side x v ∅) (by
      rintro w (rfl | hw | hw)
      exacts [vq, hH hw, hw.elim])) fun h => hv h.1
    have same : ∀ A : Set V, c ∩ side x v A ∩ horizontal x v = c ∩ horizontal x v := by
      intro A; ext w
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inr (Or.inl h.2)⟩, h.2⟩⟩
    rw [same] at h0
    refine hB.glue hr h0.1 fun j => ?_
    by_cases hj : j = i
    · subst hj; exact extends_of_no_triangle hr (hB.sub _) ht h0.1.sub
    · have := (of_colouring hr (restrict hc (sub j hj)) fun h => hv h.1).2
      rwa [same] at this

/-- **Every component of `G - N[v]` contains a triangle** (math-model 051b, section 1).  Any number of rays. -/
theorem component_triangle [Fintype V] (hx : RayCritical x) (K : (outside x v).ConnectedComponent) :
    HasTriangle x (part K) := by
  refine (split_parts hx.ks.isRays).triangle hx (i := K) ?_
  obtain ⟨a, rfl⟩ := K.exists_rep
  exact ⟨a.1, mem_part.2 ⟨a.2, rfl⟩⟩

theorem three_le_part [Fintype V] (hx : RayCritical x) (K : (outside x v).ConnectedComponent) :
    3 ≤ (part K).ncard := by
  classical
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac⟩ := component_triangle hx K
  have hr := hx.ks.isRays
  have : ({a, b, c} : Set V) ⊆ part K := by rintro w (rfl | rfl | rfl) <;> assumption
  refine le_trans (le_of_eq ?_) (Set.ncard_le_ncard this (Set.toFinite _))
  exact (Set.ncard_eq_three.2 ⟨a, b, c, hr.ne_of_orth ab, hr.ne_of_orth ac, hr.ne_of_orth bc, rfl⟩).symm

/-- `v` is 0 on a side as soon as the horizontal zeros do not extend over it. -/
theorem allZero_of_bad (hr : IsRays x) {A : Set V} (h : ¬Extends x v A ∅) : AllZero x (side x v A) v :=
  fun _ hc hv => h (of_colouring_one hr hc hv)

/-- **Some component forces `v` to 0**, together with `v` and its neighbours. -/
theorem exists_forcing [Fintype V] (hx : RayCritical x) (v : V) :
    ∃ K : (outside x v).ConnectedComponent, AllZero x (side x v (part K)) v := by
  by_contra hn
  push Not at hn
  refine (isKS_iff.1 hx.ks).2 ((split_parts (v := v) hx.ks.isRays).glue_one hx.ks.isRays fun K => ?_)
  by_contra h
  exact hn K (allZero_of_bad hx.ks.isRays h)

/-! ### Counting -/

theorem ncard_side [Fintype V] (hr : IsRays x) {A : Set V} (hA : A ⊆ active x v) :
    (side x v A).ncard = 1 + (horizontal x v).ncard + A.ncard := by
  have hd : Disjoint (horizontal x v) A := Set.disjoint_left.2 fun w h1 h2 => (hA h2).2 h1
  rw [side, Set.ncard_insert_of_notMem _ (Set.toFinite _), Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
  · ring
  · rintro (h | h)
    exacts [orth_irr hr v h, (hA h).1 rfl]

/-- `n = 1 + |N(v)| +` the number of active rays. -/
theorem card_active [Fintype V] (hr : IsRays x) (v : V) :
    Fintype.card V = 1 + (horizontal x v).ncard + (active x v).ncard := by
  rw [← ncard_side hr subset_rfl, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  congr 1
  refine (Set.eq_univ_of_forall fun w => ?_).symm
  by_cases h1 : w = v
  · exact Or.inl h1
  · by_cases h2 : Orth x v w
    exacts [Or.inr (Or.inl h2), Or.inr (Or.inr ⟨h1, h2⟩)]

/-- The active rays outside the component `K`. -/
def rest (K : (outside x v).ConnectedComponent) : Set V := active x v \ part K

theorem card_rest [Fintype V] (hr : IsRays x) (K : (outside x v).ConnectedComponent) :
    (side x v (part K)).ncard + (rest K).ncard = Fintype.card V := by
  have h1 : part K ⊆ active x v := (split_parts hr).sub K
  rw [ncard_side hr h1, card_active hr v, rest, Set.ncard_sdiff h1 (Set.toFinite _)]
  have := Set.ncard_le_ncard h1 (Set.toFinite _)
  omega

/-- Three rays for each further component. -/
theorem components_le [Fintype V] (hx : RayCritical x) (K : (outside x v).ConnectedComponent) :
    3 * Nat.card (outside x v).ConnectedComponent ≤ (rest K).ncard + 3 := by
  classical
  have hr := hx.ks.isRays
  have := Fintype.ofFinite (outside x v).ConnectedComponent
  let R := Finset.univ.erase K
  have h1 : (R.biUnion fun L => (part L).toFinite.toFinset).card = ∑ L ∈ R, (part L).toFinite.toFinset.card := by
    refine Finset.card_biUnion fun L _ M _ hLM => Finset.disjoint_left.2 fun a ha hb => hLM ?_
    exact (split_parts hr).disj ((Set.Finite.mem_toFinset _).1 ha) ((Set.Finite.mem_toFinset _).1 hb)
  have h2 : R.card * 3 ≤ ∑ L ∈ R, (part L).toFinite.toFinset.card := by
    refine Finset.card_nsmul_le_sum R _ 3 fun L _ => ?_
    rw [← Set.ncard_eq_toFinset_card]; exact three_le_part hx L
  have h3 : (R.biUnion fun L => (part L).toFinite.toFinset).card ≤ (rest K).ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun a ha => ?_) (Set.toFinite _)
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Set.Finite.coe_toFinset] at ha
    obtain ⟨L, hL, ha⟩ := ha
    refine ⟨(split_parts hr).sub L ha, fun h => ?_⟩
    exact Finset.ne_of_mem_erase hL ((split_parts hr).disj ha h)
  have h4 : R.card = Fintype.card (outside x v).ConnectedComponent - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [Nat.card_eq_fintype_card]
  omega

/-- **A side with at least `Z` rays**, and at most `(n - Z)/3` further components: no computation. -/
theorem side_of_zeroNeeds [Fintype V] (hx : RayCritical x) {Z : ℕ} (hZ : ThreeLoose.ZeroNeeds Z) (v : V) :
    ∃ K : (outside x v).ConnectedComponent, AllZero x (side x v (part K)) v ∧ Z ≤ (side x v (part K)).ncard ∧
      3 * Nat.card (outside x v).ConnectedComponent + Z ≤ Fintype.card V + 3 := by
  obtain ⟨K, hK⟩ := exists_forcing hx v
  have h1 := hK.card hx.ks.isRays hZ (Or.inl rfl)
  have h2 := components_le hx K
  have h3 := card_rest hx.ks.isRays K
  exact ⟨K, hK, h1, by omega⟩

/-- With "a forced 0 needs 20 rays" alone: at most three components through 28 rays, four through 31. -/
theorem components_of_twenty [Fintype V] (hx : RayCritical x) (h20 : ThreeLoose.ZeroNeeds 20) (v : V) :
    (Fintype.card V ≤ 28 → Nat.card (outside x v).ConnectedComponent ≤ 3) ∧
      (Fintype.card V ≤ 31 → Nat.card (outside x v).ConnectedComponent ≤ 4) := by
  obtain ⟨K, -, -, h⟩ := side_of_zeroNeeds hx h20 v
  exact ⟨fun _ => by omega, fun _ => by omega⟩

end OneSide
