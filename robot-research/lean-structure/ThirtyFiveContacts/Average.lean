import ThirtyFiveContacts.Statement

/-! # The average over a random ranking -/

open MeasureTheory Set
open Classical TriangleRules

namespace ThirtyFiveContacts
open TwoWinners (Winner Separate)

lemma clash_mem {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) {a b : V}
    (d : Disjoint A B) (ha : a ∈ A) (hb : b ∈ B) (h : G.Adj a b) : ({A, B} : Finset (Finset V)) ∈ pairs G T := by
  have ne : A ≠ B := fun e => Finset.disjoint_left.1 d ha (e ▸ ha)
  refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair ne⟩, A, by simp, B, by simp, d, a, ha, b, hb, h⟩
  intro C hC
  rcases Finset.mem_insert.1 hC with rfl | hC
  · exact hA
  · rw [Finset.mem_singleton.1 hC]; exact hB

theorem average : AverageTheorem := by
  intro V Ω _ _ μ _ G T f hT hS ht hG
  have cov : ∀ᵐ ω ∂μ, ω ∈ ⋃ P ∈ pairs G T, {ω | Clash G (f ω) P} := by
    filter_upwards [ht] with ω hω
    obtain ⟨A, hA, B, hB, a, b, d, wa, wb, ab⟩ := TwoWinners.selection G T (f ω) hT hS hω hG
    exact mem_iUnion₂.2 ⟨{A, B}, clash_mem hA hB d wa.1 wb.1 ab, A, by simp, B, by simp, a, b, d, wa, wb, ab⟩
  calc (1:ℝ) = μ.real univ := by simp
    _ ≤ μ.real (⋃ P ∈ pairs G T, {ω | Clash G (f ω) P}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (by filter_upwards [cov] with ω h _ using h))
    _ ≤ _ := measureReal_biUnion_finset_le _ _

theorem average_count : AverageCount := by
  intro V Ω _ _ μ _ G T f c hT hS ht hG hc
  have := (average μ G T f hT hS ht hG).trans (Finset.sum_le_sum hc)
  rwa [Finset.sum_const, nsmul_eq_mul, mul_comm] at this

end ThirtyFiveContacts
