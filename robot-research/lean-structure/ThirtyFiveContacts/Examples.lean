import ThirtyFiveContacts.Main
import TwoWinners.Examples

/-!
# Controls

* `hypotheses_met`: the 31 rays of Conway and Kochen satisfy all that is asked of the rays.
* `clash_one`, `not_clash_zero`: the open hypothesis `ClashBound c` is true for `c = 1` and false for `c = 0`; so it is neither empty nor
  contradictory as a kind of statement (its truth at `c = cMax` is what `frame.cpp` calculates).
* `numContacts_eq`: the number of contacts is the number of pairs in the general averaging theorem.
* `no_colouring_needed`: without "no colouring" the count is false (one base has no contact).
* `cMax_lt`: `cMax < 1/34`, and `cMax > 1/35`: the constant gives 35 and not more.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThirtyFiveContacts.Examples
open Polygon (Frame)
open TwoWinners (numContacts)

theorem hypotheses_met : ∃ (V : Type) (_ : Fintype V) (x : V → E), Fintype.card V = 31 ∧ IsKS x ∧
    (ClashBound cMax → 35 ≤ numContacts x ((orthGraph x).cliqueFinset 3)) :=
  ⟨Fin 31, inferInstance, Exchange.Examples.ck, by simp, Exchange.Examples.ck_isKS, fun h => thirty_five_ks h _ Exchange.Examples.ck_isKS⟩

/-- `ClashBound 0` is false: otherwise the system of Conway and Kochen would have a colouring. -/
theorem not_clash_zero : ¬ClashBound 0 := fun h => by
  have hx := Exchange.Examples.ck_isKS
  have := count_theorem h Exchange.Examples.ck ((orthGraph Exchange.Examples.ck).cliqueFinset 3) ⟨hx.ne_zero, hx.not_parallel⟩
    (fun B hB => SimpleGraph.mem_cliqueFinset_iff.1 hB) (by convert hx.uncol)
  rw [zero_mul] at this; norm_num at this

/-- There is a frame. -/
theorem exists_frame : ∃ x y z : E, Frame x y z := by
  have n : ∀ i : Fin 3, ‖(EuclideanSpace.single i (1:ℝ) : E)‖ = 1 := fun i => by simp
  have o : ∀ i j : Fin 3, i ≠ j → ⟪(EuclideanSpace.single i (1:ℝ) : E), EuclideanSpace.single j 1⟫_ℝ = 0 := fun i j h => by
    simp [EuclideanSpace.inner_single_left, h]
  exact ⟨_, _, _, n 0, n 1, n 2, o _ _ (by decide), o _ _ (by decide), o _ _ (by decide)⟩

/-- `ClashBound 1` is true: the scalar form is a probability. -/
theorem clash_one : ClashBound 1 := by
  obtain ⟨x, y, z, h⟩ := exists_frame
  intro i j _ _ α β _ _
  have k : ∀ a b, prob a b ≤ 1 := fun a b => by rw [← frames_bw h]; exact measureReal_le_one
  linarith [k α β, k β α]

theorem numContacts_eq {V : Type} (x : V → E) (T : Finset (Finset V)) : numContacts x T = (pairs (orthGraph x) T).card := rfl

/-- **"No colouring" is needed.** -/
theorem no_colouring_needed : ∃ (x : Fin 3 → E) (T : Finset (Finset (Fin 3))), BowTies.IsRays x ∧ Turns.Bases x T ∧ T.Nonempty ∧
    numContacts x T = 0 := by
  have o : ∀ i j : Fin 3, i ≠ j → ⟪(EuclideanSpace.single i (1:ℝ) : E), EuclideanSpace.single j 1⟫_ℝ = 0 := fun i j h => by
    simp [EuclideanSpace.inner_single_left, h]
  have n : ∀ i : Fin 3, (EuclideanSpace.single i (1:ℝ) : E) ≠ 0 := fun i => by simp
  refine ⟨fun i => EuclideanSpace.single i 1, {Finset.univ}, ⟨n, fun i j h r e => ?_⟩, fun B hB => ?_, ⟨_, Finset.mem_singleton_self _⟩, ?_⟩
  · have := o i j h
    rw [e, inner_smul_right, real_inner_self_eq_norm_sq] at this
    have r0 : r = 0 := (mul_eq_zero.1 this).resolve_right (by simp)
    rw [r0, zero_smul] at e; exact n j e
  · rw [Finset.mem_singleton.1 hB]
    exact ⟨fun i _ j _ h => ⟨h, o i j h⟩, by simp⟩
  · unfold numContacts
    rw [Finset.powersetCard_eq_empty.2 (by rw [Finset.card_singleton]; norm_num), Finset.filter_empty, Finset.card_empty]

theorem cMax_lt : cMax < 1 / 34 ∧ 1 / 35 < cMax := by unfold cMax; constructor <;> norm_num

end ThirtyFiveContacts.Examples
