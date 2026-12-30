import Mathlib

/-!
# The transport lemma

Math-model 025b, "Comparing two circles".  Two covers `G i` and `G' i` of a space `T` of finite measure
(for us a circle) by the same finite index set.  Piece `i` of the first cover lies in `H i`, piece `i` of the second in `K i`.
`N i ⊆ H i` is a part of the old piece that receives nothing: every set `A` of new points in `K i` has measure at most
`P i` (discarded) plus `lam` times the measure of the part of `H i \ N i` within distance `δ` of `A`.
-/

open MeasureTheory Metric

namespace SevenCaps

variable {T : Type*} [PseudoMetricSpace T] [MeasurableSpace T]

/-- What one piece of a base has to satisfy; `S` is an upper bound for its score. -/
structure IsPiece (μ : Measure T) (δ lam : ℝ) (H K N E : Set T) (S : ℝ) : Prop where
  measH : MeasurableSet H
  measN : MeasurableSet N
  measE : MeasurableSet E
  subN : N ⊆ H
  subE : E ⊆ N
  move : ∃ P : ℝ, μ.real H + (P - μ.real E) / lam ≤ S ∧ ∀ A B : Set T, MeasurableSet A → MeasurableSet B →
    (∀ x ∈ A, closedBall x δ ⊆ B) → μ.real (A ∩ K) ≤ P + lam * μ.real (B ∩ (H \ N))

/-- **Transport lemma.**  If the pieces cover twice, and every point within `δ` of some `E i` lies in some `N i`, the scores
add up to at least the measure of the whole space. -/
theorem transport {μ : Measure T} [IsFiniteMeasure μ] {δ lam : ℝ} (hlam : 1 ≤ lam) {ι : Type*}
    (s : Finset ι) {H K N E : ι → Set T} {S : ι → ℝ} (h : ∀ i ∈ s, IsPiece μ δ lam (H i) (K i) (N i) (E i) (S i))
    (hH : ∀ x, ∃ i ∈ s, x ∈ H i) (hK : ∀ x, ∃ i ∈ s, x ∈ K i)
    (hball : ∀ i ∈ s, ∀ x ∈ E i, ∀ y ∈ closedBall x δ, ∃ j ∈ s, y ∈ N j) :
    μ.real Set.univ ≤ ∑ i ∈ s, S i := by
  classical
  choose! P hP hmove using fun i hi => (h i hi).move
  set L : Set T := ⋃ i ∈ s, E i with hL
  set U : Set T := ⋃ i ∈ s, N i with hU
  have mL : MeasurableSet L := Finset.measurableSet_biUnion s fun i hi => (h i hi).measE
  have mU : MeasurableSet U := Finset.measurableSet_biUnion s fun i hi => (h i hi).measN
  have hLU : L ⊆ U := by
    intro x hx
    simp only [hL, Set.mem_iUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    simp only [hU, Set.mem_iUnion]
    exact ⟨i, hi, (h i hi).subE hx⟩
  have hb : ∀ x ∈ L, closedBall x δ ⊆ U := by
    intro x hx y hy
    simp only [hL, Set.mem_iUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    obtain ⟨j, hj, hyj⟩ := hball i hi x hx y hy
    simp only [hU, Set.mem_iUnion]
    exact ⟨j, hj, hyj⟩
  -- the new cover on `L`
  have h1 : μ.real L ≤ ∑ i ∈ s, P i + lam * ∑ i ∈ s, μ.real (U ∩ (H i \ N i)) := by
    have : L ⊆ ⋃ i ∈ s, L ∩ K i := fun x hx => by
      obtain ⟨i, hi, hx'⟩ := hK x
      simp only [Set.mem_iUnion]
      exact ⟨i, hi, hx, hx'⟩
    refine (measureReal_mono this (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le s _).trans ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => hmove i hi L U mL mU hb
  -- the old cover outside `U`
  have h2 : μ.real Uᶜ ≤ ∑ i ∈ s, μ.real (H i \ U) := by
    have : Uᶜ ⊆ ⋃ i ∈ s, H i \ U := fun x hx => by
      obtain ⟨i, hi, hx'⟩ := hH x
      simp only [Set.mem_iUnion]
      exact ⟨i, hi, hx', hx⟩
    exact (measureReal_mono this (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le s _)
  -- the unused parts on `U \ L`
  have h3 : μ.real (U \ L) ≤ ∑ i ∈ s, μ.real (N i \ E i) := by
    have : U \ L ⊆ ⋃ i ∈ s, N i \ E i := fun x hx => by
      have h1 := hx.1
      simp only [hU, Set.mem_iUnion] at h1
      obtain ⟨i, hi, hx'⟩ := h1
      simp only [Set.mem_iUnion]
      refine ⟨i, hi, hx', fun hE => hx.2 ?_⟩
      simp only [hL, Set.mem_iUnion]
      exact ⟨i, hi, hE⟩
    exact (measureReal_mono this (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le s _)
  have h4 : ∀ i ∈ s, μ.real (H i \ U) + μ.real (U ∩ (H i \ N i)) + μ.real (N i \ E i) + μ.real (E i) = μ.real (H i) := by
    intro i hi
    have a1 := measureReal_inter_add_sdiff (μ := μ) (s := H i) (h i hi).measN
    have a2 := measureReal_inter_add_sdiff (μ := μ) (s := N i) (h i hi).measE
    have a3 := measureReal_inter_add_sdiff (μ := μ) (s := H i \ N i) mU
    rw [Set.inter_eq_right.2 (h i hi).subN] at a1
    rw [Set.inter_eq_right.2 (h i hi).subE] at a2
    have hNU : N i ⊆ U := fun x hx => by
      simp only [hU, Set.mem_iUnion]; exact ⟨i, hi, hx⟩
    have a4 : (H i \ N i) \ U = H i \ U := by
      ext x; simp only [Set.mem_sdiff]
      exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, fun hn => hx.2 (hNU hn)⟩, hx.2⟩⟩
    rw [a4, Set.inter_comm] at a3
    linarith
  have h5 := Finset.sum_congr rfl h4
  simp only [Finset.sum_add_distrib] at h5
  have h6 : μ.real U + μ.real Uᶜ = μ.real Set.univ := measureReal_add_measureReal_compl mU
  have h7 : μ.real (U \ L) = μ.real U - μ.real L := by
    have := measureReal_inter_add_sdiff (μ := μ) (s := U) mL (measure_ne_top _ _)
    rw [Set.inter_eq_right.2 hLU] at this
    linarith
  have h8 : μ.real L ≤ ∑ i ∈ s, μ.real (E i) := measureReal_biUnion_finset_le s _
  have h9 := Finset.sum_le_sum hP
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib] at h9
  refine le_trans ?_ h9
  have hl : 0 < lam := by linarith
  rw [← sub_le_iff_le_add', le_div_iff₀ hl]
  nlinarith [mul_nonneg (sub_nonneg.2 hlam) (sub_nonneg.2 h8)]

/-- A set of new points that is discarded. -/
theorem isPiece_discard {μ : Measure T} [IsFiniteMeasure μ] {δ lam : ℝ} (K : Set T) :
    IsPiece μ δ lam ∅ K ∅ ∅ (μ.real K / lam) where
  measH := .empty
  measN := .empty
  measE := .empty
  subN := subset_rfl
  subE := subset_rfl
  move := ⟨μ.real K, by simp, fun A B _ _ _ => by
    simpa using measureReal_mono Set.inter_subset_right⟩

/-- The empty piece. -/
theorem isPiece_empty {μ : Measure T} [IsFiniteMeasure μ] {δ lam : ℝ} : IsPiece μ δ lam ∅ ∅ ∅ ∅ 0 where
  measH := .empty
  measN := .empty
  measE := .empty
  subN := subset_rfl
  subE := subset_rfl
  move := ⟨0, by simp, fun A B _ _ _ => by simp⟩

end SevenCaps
