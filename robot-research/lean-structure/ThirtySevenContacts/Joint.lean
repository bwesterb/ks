import ThirtySevenContacts.Statement

/-! # The average with several contacts counted jointly -/

open MeasureTheory Set
open Classical TriangleRules

namespace ThirtySevenContacts
open TwoWinners (Winner Separate)
open ThirtyFiveContacts (pairs Clash)

theorem joint_average : JointAverage := by
  intro V Ω ι _ _ μ _ G T f hT hS ht hG s C hC
  have cov : ∀ᵐ ω ∂μ, ω ∈ ⋃ i ∈ s, {ω | SomeClash G (f ω) (C i)} := by
    filter_upwards [ht] with ω hω
    obtain ⟨A, hA, B, hB, a, b, d, wa, wb, ab⟩ := TwoWinners.selection G T (f ω) hT hS hω hG
    obtain ⟨i, hi, hP⟩ := hC _ (ThirtyFiveContacts.clash_mem hA hB d wa.1 wb.1 ab)
    exact mem_iUnion₂.2 ⟨i, hi, _, hP, A, by simp, B, by simp, a, b, d, wa, wb, ab⟩
  calc (1:ℝ) = μ.real univ := by simp
    _ ≤ μ.real (⋃ i ∈ s, {ω | SomeClash G (f ω) (C i)}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (by filter_upwards [cov] with ω h _ using h))
    _ ≤ _ := measureReal_biUnion_finset_le _ _

theorem edge_average : EdgeAverage := by
  intro V Ω _ _ μ _ G T f hT hS ht hG
  refine joint_average μ G T f hT hS ht hG Finset.univ (supplied G T) fun P hP => ?_
  obtain ⟨-, A, hA, B, hB, d, a, ha, b, hb, ab⟩ := Finset.mem_filter.1 hP
  exact ⟨s(a, b), Finset.mem_univ _, Finset.mem_filter.2 ⟨hP, A, hA, B, hB, d, a, ha, b, hb, ab, rfl⟩⟩

theorem joint_count : JointCount := by
  intro V Ω ι _ _ μ _ G T f c hT hS ht hG hc s C hs hd
  set R := pairs G T \ s.biUnion C with hR
  have sub : s.biUnion C ⊆ pairs G T := Finset.biUnion_subset.2 hs
  have h := joint_average μ G T f hT hS ht hG (ι := ι ⊕ Finset (Finset V)) (s.disjSum R) (Sum.elim C fun P => {P}) (by
    intro P hP
    by_cases q : P ∈ s.biUnion C
    · obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.1 q
      exact ⟨.inl i, by simp [hi], h⟩
    · exact ⟨.inr P, Finset.inr_mem_disjSum.2 (Finset.mem_sdiff.2 ⟨hP, q⟩), by simp⟩)
  rw [Finset.sum_disjSum] at h
  have e : ((R.card : ℕ) : ℝ) = (pairs G T).card - ∑ i ∈ s, ((C i).card : ℝ) := by
    rw [hR, Finset.card_sdiff_of_subset sub, Finset.card_biUnion hd,
      Nat.cast_sub (by rw [← Finset.card_biUnion hd]; exact Finset.card_le_card sub)]
    push_cast; rfl
  rw [← e]
  refine h.trans (add_le_add le_rfl ?_)
  have : ∀ P ∈ R, μ.real {ω | SomeClash G (f ω) (Sum.elim C (fun P => {P}) (.inr P))} ≤ c := fun P hP => by
    have : {ω | SomeClash G (f ω) (Sum.elim C (fun P => {P}) (.inr P))} = {ω | Clash G (f ω) P} := by
      ext ω; simp [SomeClash]
    rw [this]; exact hc P (Finset.mem_sdiff.1 hP).1
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end ThirtySevenContacts
