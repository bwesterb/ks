import WeightedWinners.General

/-!
# Controls

No system `Sys G x` is known (whether there is one is the question), so the hypotheses of 026 and 026d cannot be
shown to be satisfiable here.
-/

open MeasureTheory
open Classical TriangleRules
open scoped InnerProductSpace

namespace WeightedWinners.Examples

open EndPrices
open TakeOver (Position)
open SharedWinner (Shared Extra)

/-- With all weights 1 the event is the one of math-model 011 (library `SharedWinner`). -/
theorem weights_one {V : Type} (G : SimpleGraph V) (T : Finset (Finset V)) (x : V → E) (v : V) :
    BeatenW G T x (fun _ _ => 1) v = SharedWinner.Beaten G T x v := by
  unfold BeatenW SharedWinner.Beaten; simp

lemma one_base {V : Type} (t : Finset V) (v : V) : ¬Shared {t} v := fun h => by
  have h : 2 ≤ (SharedWinner.basesAt {t} v).card := h
  have : (SharedWinner.basesAt {t} v).card ≤ 1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  omega

/-- **Selection needs "no colouring".**  Three orthogonal rays, one base: everything else in `SelectionTheorem`
holds, and the shares add up to 0. -/
theorem selection_needs_uncolourable :
    ∃ (x : Fin 3 → E), Position (⊤ : SimpleGraph (Fin 3)) x ∧
      (∀ t ∈ ({Finset.univ} : Finset (Finset (Fin 3))), (⊤ : SimpleGraph (Fin 3)).IsNClique 3 t) ∧
      (∀ t ∈ ({Finset.univ} : Finset (Finset (Fin 3))), ∀ v ∈ t, ∀ w ∈ t, Shared {Finset.univ} v →
        Shared {Finset.univ} w → v = w) ∧
      ∑ v, PatternRule.dir.real (BeatenW (⊤ : SimpleGraph (Fin 3)) {Finset.univ} x (fun _ _ => 1) v) = 0 := by
  refine ⟨fun i => EuclideanSpace.single i 1, ⟨fun v h => ?_, fun v w h => ?_⟩, fun t ht => ?_, fun t _ v _ w _ h => ?_, ?_⟩
  · have := congrArg norm h
    simp at this
  · have h : v ≠ w := h
    show ⟪EuclideanSpace.single v (1:ℝ), EuclideanSpace.single w (1:ℝ)⟫_ℝ = 0
    rw [EuclideanSpace.inner_single_left]; simp [h]
  · rw [Finset.mem_singleton.1 ht]
    exact ⟨fun _ _ _ _ h => h, rfl⟩
  · exfalso
    exact absurd h (one_base _ v)
  · refine Finset.sum_eq_zero fun v _ => ?_
    have : BeatenW (⊤ : SimpleGraph (Fin 3)) {Finset.univ} (fun i => EuclideanSpace.single i (1:ℝ)) (fun _ _ => 1) v = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨-, u, hu, -⟩ := hp
      exact hu.2 ⟨Finset.univ, by simp, by simp, by simp⟩
    rw [this, measureReal_empty]

/-- **The count stops at 34**: with four protected centres the sum of the bounds of 026 is below `10⁷` at
`E = 32`, above it at 33 by 42126 (removed in 026d), and above it at 34 by 95140. -/
theorem margins : (25 * 311050 + 26507 * (2 * 32 - 12 - 50) + 34075 * 12 + 437737 * 4 : ℤ) = 10 ^ 7 - 10888 ∧
    (25 * 311050 + 26507 * (2 * 33 - 12 - 50) + 34075 * 12 + 437737 * 4 : ℤ) = 10 ^ 7 + 42126 ∧
    (25 * 311050 + 26507 * (2 * 34 - 12 - 50) + 34075 * 12 + 437737 * 4 : ℤ) = 10 ^ 7 + 95140 := by norm_num

/-- `0.157` in `phi_three` cannot be replaced by `0.158`. -/
theorem phi_three_sharp : phi 0.41 + phi 0.41 + phi ((1 - 0.41) * (1 - 0.41)) < 158 / 1000 := by
  unfold phi; norm_num

/-- `1/3` in `phi_base` is attained. -/
theorem phi_base_sharp : phi (1 / 3) + phi (1 / 3) + phi (1 / 3) = 1 / 3 := by unfold phi; norm_num

/-- The relation `edge_rel` gives a restriction: with `c = 1/2` and `a = 3/4` there is no second value in `[0, 1]`. -/
theorem edge_rel_restricts : ¬∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ (1 - 3 / 4) * (1 - b) = 1 / 2 := by
  rintro ⟨b, h0, h1, h⟩; linarith

end WeightedWinners.Examples
