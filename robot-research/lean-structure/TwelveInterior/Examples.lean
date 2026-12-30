import TwelveInterior.Main
import Exchange.Examples

/-!
# Controls

* `sharp`: the 31 rays of Conway and Kochen meet the hypotheses of `main_twelve`, with exactly twelve
  rays off the coordinate planes, and equality in `main_degree_base`.  So 12 and `n - 9` are best possible.
* `needs_uncolourable`: with a colouring there may be no interior ray at all.
-/

open scoped InnerProductSpace
open TriangleRules FrameForest Exchange.Examples

namespace TwelveInterior.Examples

/-- The standard frame, as rays of the system: numbers 15, 3, 0. -/
def ax : Fin 3 → Fin 31 := ![15, 3, 0]

lemma ck_frame : Orthonormal ℝ (fun i => ck (ax i)) := by
  constructor
  · intro i
    have h : ‖ck (ax i)‖ ^ 2 = 1 := by
      unfold ck; rw [norm_vec]
      exact_mod_cast (by revert i; decide +kernel : Exchange.Examples.dot (z (ax i)) (z (ax i)) = 1)
    nlinarith [norm_nonneg (ck (ax i)), sq_nonneg (‖ck (ax i)‖ - 1)]
  · intro i j hij
    exact ck_orth.2 ((by decide +kernel : ∀ i j, i ≠ j → Exchange.Examples.dot (z (ax i)) (z (ax j)) = 0) i j hij)

open Classical in
lemma ck_degree (v : Fin 31) : (orthGraph ck).degree v =
    (Finset.univ.filter fun w => v ≠ w ∧ Exchange.Examples.dot (z v) (z w) = 0).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ _, h.1, ck_orth.1 h.2⟩, fun h => ⟨h.2.1, ck_orth.2 h.2.2⟩⟩

open Classical in
/-- **Twelve is best possible**, and so is `n - 9`. -/
theorem sharp : IsKS ck ∧ Orthonormal ℝ (fun i => ck (ax i)) ∧
    ({v | ∀ i, ⟪ck (ax i), ck v⟫_ℝ ≠ 0} : Finset (Fin 31)).card = 12 ∧ IsFrame (orthGraph ck) ax ∧
    (orthGraph ck).degree (ax 0) + (orthGraph ck).degree (ax 1) + (orthGraph ck).degree (ax 2) + 9 =
      Fintype.card (Fin 31) := by
  refine ⟨ck_isKS, ck_frame, ?_, ?_, ?_⟩
  · have : ({v | ∀ i, ⟪ck (ax i), ck v⟫_ℝ ≠ 0} : Finset (Fin 31)) =
        Finset.univ.filter fun v => ∀ i, Exchange.Examples.dot (z (ax i)) (z v) ≠ 0 := by
      ext v
      simp only [Finset.mem_filter, ne_eq, ck_orth]
    rw [this]; decide +kernel
  · intro i j hij
    refine ⟨?_, ck_frame.2 hij⟩
    revert i j; decide +kernel
  · rw [ck_degree, ck_degree, ck_degree]; decide +kernel

/-- **Without "no colouring" false**: the three rays of a base, listed as a base. -/
theorem needs_uncolourable : ∃ (x : Fin 3 → E) (T : Finset (Finset (Fin 3))) (e : Fin 3 → E),
    Realizes x T ∧ T.Nonempty ∧ Orthonormal ℝ e ∧ ∀ v, ¬Interior ℝ e (x v) := by
  refine ⟨fun i => ck (ax i), {Finset.univ}, fun i => ck (ax i), ?_, by simp, ck_frame, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton] at ht; subst ht
    exact ⟨rfl, fun v _ => ck_isKS.ne_zero _, fun v _ w _ h => ck_frame.2 h⟩
  · intro v h
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ v := (by decide : ∀ v : Fin 3, ∃ j : Fin 3, j ≠ v) v
    exact h j (ck_frame.2 hj)

end TwelveInterior.Examples
