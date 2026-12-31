import RigidFifteen.Disjoint

/-! # The theorem of 049zzg and its consequence -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace RigidFifteen

variable {W : Type} [Fintype W] {t : ℝ} {y : W → E} {S T : Finset W}

/-- **No covered family of at most 31 rays contains disjoint copies of Yu–Oh and the rigid fifteen**, with or without a KS colouring. -/
theorem yu_oh_fifteen_apart (ht : IsRoot t) (hy : RealRays y) (cov : ∀ v, InBase (orthGraph y) v) (hn : Fintype.card W ≤ 31) (hS : IsCopy (part y S) thirteen) (hT : IsCopy (part y T) (fifteen t)) : ¬Disjoint S T := fun d => by
  obtain ⟨U, f, A⟩ := at_of_copy (by norm_num) hy PB_fifteen hT
  obtain ⟨U', g, A'⟩ := at_of_copy (by norm_num) hy PY_thirteen hS
  exact no_yu_oh_fifteen ht hy hn A A' d.symm (fun _ _ => cov _) fun _ _ => cov _

/-- **Nor two disjoint copies of the rigid fifteen.** -/
theorem fifteens_apart (ht : IsRoot t) (hy : RealRays y) (cov : ∀ v, InBase (orthGraph y) v) (hn : Fintype.card W ≤ 31) (hS : IsCopy (part y S) (fifteen t)) (hT : IsCopy (part y T) (fifteen t)) : ¬Disjoint S T := fun d => by
  obtain ⟨U, f, A⟩ := at_of_copy (by norm_num) hy PB_fifteen hS
  obtain ⟨U', g, A'⟩ := at_of_copy (by norm_num) hy PB_fifteen hT
  exact no_two_fifteens ht hy hn A A' d fun _ _ => cov _

theorem small_copy (h : Enumeration) (ht : IsRoot t) (hy : RealRays y) (hc : Critical (orthGraph (part y S))) (hn : S.card ≤ 15) : S.card = 13 ∧ IsCopy (part y S) thirteen ∨ S.card = 15 ∧ IsCopy (part y S) (fifteen t) := by
  rcases classify h ht (part_rays hy S) hc (by rwa [Fintype.card_coe]) with k | k
  · exact Or.inl ⟨by simpa using k.card, k⟩
  · exact Or.inr ⟨by simpa using k.card, k⟩

/-- **Two disjoint minimal failures in a covered uncolourable family of at most 31 rays**: only four pairs of sizes are left. -/
theorem minimal_left (h : Enumeration) (u : UniqueYuOh) (hy : RealRays y) (cov : ∀ v, InBase (orthGraph y) v) (un : ¬∃ C, IsColouring (orthGraph y) C) (hn : Fintype.card W ≤ 31) (d : Disjoint S T)
    (hS : Critical (orthGraph (part y S))) (hT : Critical (orthGraph (part y T))) (le : S.card ≤ T.card) : (S.card, T.card) ∈ left31 := by
  obtain ⟨t, ht⟩ := exists_root
  have p := (two_minimal h ht hy hn d hS hT le).1
  by_cases c : T.card ≤ 15
  · exfalso
    rcases small_copy h ht hy hS (le.trans c) with ⟨s, kS⟩ | ⟨s, kS⟩ <;> rcases small_copy h ht hy hT c with ⟨s', kT⟩ | ⟨s', kT⟩
    · have e := u W y hy cov un hn S T kS kT
      rw [e, disjoint_self, Finset.bot_eq_empty] at d
      rw [d] at s'; simp at s'
    · exact yu_oh_fifteen_apart ht hy cov hn kS kT d
    · exact yu_oh_fifteen_apart ht hy cov hn kT kS d.symm
    · exact fifteens_apart ht hy cov hn kS kT d
  · simp only [pairs31, left31, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at p ⊢
    omega

/-- **049zzg for two arbitrary disjoint failures**: minimal failures inside them have one of the four pairs of sizes, however they are chosen; so one of the two parts has at least sixteen rays. -/
theorem failures_left (h : Enumeration) (u : UniqueYuOh) (hy : RealRays y) (cov : ∀ v, InBase (orthGraph y) v) (un : ¬∃ C, IsColouring (orthGraph y) C) (hn : Fintype.card W ≤ 31) (d : Disjoint S T)
    (hS : ¬(orthGraph (part y S)).Colorable 3) (hT : ¬(orthGraph (part y T)).Colorable 3) :
    (∀ S' ⊆ S, ∀ T' ⊆ T, Critical (orthGraph (part y S')) → Critical (orthGraph (part y T')) → (S'.card, T'.card) ∈ left31 ∨ (T'.card, S'.card) ∈ left31) ∧ (16 ≤ S.card ∨ 16 ≤ T.card) := by
  have main : ∀ S' ⊆ S, ∀ T' ⊆ T, Critical (orthGraph (part y S')) → Critical (orthGraph (part y T')) → (S'.card, T'.card) ∈ left31 ∨ (T'.card, S'.card) ∈ left31 := fun S' s T' s' c c' => by
    have d' : Disjoint S' T' := Finset.disjoint_of_subset_left s (Finset.disjoint_of_subset_right s' d)
    rcases le_total S'.card T'.card with l | l
    · exact Or.inl (minimal_left h u hy cov un hn d' c c' l)
    · exact Or.inr (minimal_left h u hy cov un hn d'.symm c' c l)
  refine ⟨main, ?_⟩
  obtain ⟨t, ht⟩ := exists_root
  obtain ⟨S', s, T', s', c, c', -⟩ := two_failures h ht hy hn d hS hT
  have a := Finset.card_le_card s
  have b := Finset.card_le_card s'
  have := main S' s T' s' c c'
  simp only [left31, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  omega

end RigidFifteen
