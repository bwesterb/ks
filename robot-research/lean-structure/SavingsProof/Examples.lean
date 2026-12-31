import SavingsProof.Main

/-!
# Controls

* `at_45`: at 45 degrees `J` vanishes, so the entry `71451` leaves `L(45°) ≤ 155525` and nothing more: the first tight entry.
* `entry_false`: the same entry with `226977` in place of `71451` is false, so the inequalities of the table are not true for every number.
* `check_can_fail`: the kernel check refuses the entry `71451 + 2` in the first cell, and accepts `71451`.
-/

open Real Set

namespace SavingsProof.Examples

open BlockedCandidates

lemma j_45 : JJ (π / 4) = 0 := by
  have hπ := pi_pos
  refine le_antisymm ?_ (by unfold JJ; positivity)
  have := jj_near (θ := π / 4) (by linarith) le_rfl
  rwa [ph_quarter, mul_zero] at this

theorem at_45 : own false (π / 4) + save false (.two 0) (JJ (π / 4)) + save false (.two 0) (JJ (π / 2 - π / 4)) = 226976 - LL (π / 4) ∧ LL (π / 4) ≤ 155525 := by
  have hπ := pi_pos
  have e : own false (π / 4) + save false (.two 0) (JJ (π / 4)) + save false (.two 0) (JJ (π / 2 - π / 4)) = 226976 - LL (π / 4) := by
    rw [show π / 2 - π / 4 = π / 4 by ring, j_45]
    simp only [own, save, Bool.false_eq_true, if_false]
    norm_num; ring
  refine ⟨e, ?_⟩
  have := (savings_table false).1 (.two 0, .two 0, 71451, 71959) (by simp [singles]) (π / 4) ⟨by linarith, by linarith⟩
  simp only [Bool.false_eq_true, if_false] at this
  rw [e] at this; push_cast at this; linarith

theorem entry_false : ¬∀ θ ∈ Icc 0 (π / 2), (226977 : ℝ) ≤ own false θ + save false (.two 0) (JJ θ) + save false (.two 0) (JJ (π / 2 - θ)) := fun h => by
  have hπ := pi_pos
  have a := h (π / 4) ⟨by linarith, by linarith⟩
  rw [at_45.1] at a
  have : 0 ≤ LL (π / 4) := by unfold LL; positivity
  linarith

theorem check_can_fail : oneOK (68000 * 71451) (base false) (cw false) (prm false (.two 0)) (prm false (.two 0)) (cells0.headD (0, 0, 0, 0)) = true ∧
    oneOK (68000 * (71451 + 2)) (base false) (cw false) (prm false (.two 0)) (prm false (.two 0)) (cells0.headD (0, 0, 0, 0)) = false := by decide +kernel

end SavingsProof.Examples
