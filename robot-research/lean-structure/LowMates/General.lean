import LowMates.Main

/-! # Less to search (not in the text): the pairs with at most 21 rays are settled by `ForcedOne.avoid` -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide ClosedNeighbourhood FifteenActive SeventeenActive EighteenActive

namespace LowMates

/-- **The part of the search for pairs that is left**, only ever a hypothesis: as `PairsSearch 23`, but only for three pairs on 16 or 17
rays, four pairs on 14 or 15 rays, five pairs on 12 or 13 rays. -/
def PairsSearchTop : Prop :=
  ∀ (R J : Type) [Fintype R] [Fintype J] (z : R → E) (p : E) (s : J → Bool → R) (m : J → Bool → E),
    (Fintype.card J, Fintype.card R) ∈ ({(3, 16), (3, 17), (4, 14), (4, 15), (5, 12), (5, 13)} : Set (ℕ × ℕ)) →
    IsRays (Sum.elim z (Sum.elim (fun q : J × Bool => m q.1 q.2) fun _ : Unit => p)) →
    (∀ w, ∃ T : Fin 3 → R, IsBase z T ∧ ∃ i, T i = w) →
    (∀ k b k' b', s k b = s k' b' → k = k' ∧ b = b') →
    (∀ k b, ⟪m k b, p⟫_ℝ = 0) → (∀ k, ⟪m k false, m k true⟫_ℝ = 0) → (∀ k b, ⟪m k b, z (s k b)⟫_ℝ = 0) →
    ∃ c, IsColouring z Set.univ c ∧ ∀ k, ¬(s k false ∈ c ∧ s k true ∈ c)

/-- With at most 21 rays besides `p` only the enumeration at 15 active rays is needed. -/
theorem pairsSearch_21 (h : Enumeration) : PairsSearch 21 := by
  classical
  intro R J _ _ z p s m h3 hc hr _ si mp mm mz
  have hz : IsRays z := ⟨fun w => hr.ne_zero (Sum.inl w), fun a b hab => hr.not_parallel (Sum.inl a) (Sum.inl b) fun e => hab (Sum.inl.inj e)⟩
  obtain ⟨c, ⟨c1, c2⟩, c3⟩ := ForcedOne.avoid h ForcedOne.fivePairs hz (u := p) (hr.ne_zero (Sum.inr (Sum.inr ())))
    (fun w => hr.not_parallel (Sum.inr (Sum.inr ())) (Sum.inl w) (by simp)) (z := s)
    (fun a b e => Prod.ext (si _ _ _ _ e).1 (si _ _ _ _ e).2) (m := m) (fun k b => hr.ne_zero (Sum.inr (Sum.inl (k, b)))) mp mm mz hc (by
      intro w
      by_contra hn
      push Not at hn
      have := ForcedOne.oneNeeds_21 h R z w hz fun c hc => hn c ⟨hc.not_orth, fun t ht => FifteenActive.IsColouring.hits hc ht⟩
      omega)
  exact ⟨c, ForcedOne.isColouring_part hz (Set.subset_univ _) c1 fun t ht _ => c2 t ht, c3⟩

theorem pairsSearch_of_top (h : Enumeration) (hP : PairsSearchTop) : PairsSearch 23 := by
  intro R J _ _ z p s m h3 hc hr hb si mp mm mz
  by_cases h21 : Fintype.card R + 2 * Fintype.card J ≤ 21
  · exact pairsSearch_21 h R J z p s m h3 h21 hr hb si mp mm mz
  have h2 : Fintype.card J * 2 ≤ Fintype.card R := by
    have := Fintype.card_le_of_injective (fun q : J × Bool => s q.1 q.2) fun a b e => Prod.ext (si _ _ _ _ e).1 (si _ _ _ _ e).2
    rwa [Fintype.card_prod, Fintype.card_bool] at this
  refine hP R J z p s m ?_ hr hb si mp mm mz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  omega

/-- **051g with the smaller search.** -/
theorem lowMates_25_top (h : Enumeration) (h16 : OnlyOne16) (h17 : TwoZeros.Search17With graphs17) (hP : PairsSearchTop) :
    LowMatesNeed 25 := lowMates_25 h h16 h17 (pairsSearch_of_top h hP)

/-- **At most 22 rays, without the search for pairs**: a forced one with a colouring has a mate of degree at least four. -/
theorem lowMates_23 (h : Enumeration) (h16 : OnlyOne16) : LowMatesNeed 23 :=
  lowMatesNeed_of (N := 21) (oneNeeds_mono (by norm_num) (ForcedOne.oneNeeds_21 h))
    (zeroZeroNeeds_mono (by norm_num) (zeroZeroNeeds_of (N := 19) (zeroNeeds_twenty h h16))) (pairsSearch_21 h) (by norm_num)

end LowMates
