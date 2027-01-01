import EightyAngles.Main

/-!
# Controls for 077c

READ THIS.  The definitions on the three axes: unit vectors, different rays, three right angles, all degrees 2 (`axes_ok`).  `at_most_79`: the theorem read backwards.
It is not shown here that thirty rays with 80 right angles exist.
-/

open Matrix
open Classical

namespace EightyAngles

def axes : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

theorem axes_dot : ∀ i j, axes i ⬝ᵥ axes j = if i = j then 1 else 0 := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [axes, dotProduct, Fin.sum_univ_three]

theorem axes_adj (i j : Fin 3) : (perp axes).Adj i j ↔ i ≠ j := by
  show i ≠ j ∧ axes i ⬝ᵥ axes j = 0 ↔ i ≠ j
  rw [axes_dot]; exact ⟨fun h => h.1, fun h => ⟨h, if_neg h⟩⟩

/-- The definitions count what they should on a frame. -/
theorem axes_ok : UnitRays axes ∧ Distinct axes ∧ numPerp axes = 3 ∧ ∀ i, deg axes i = 2 := by
  refine ⟨fun v => by rw [axes_dot, if_pos rfl], fun v w h k => ?_, ?_, fun i => ?_⟩
  · have := cross_dot_cross (axes v) (axes w) (axes v) (axes w)
    rw [k, axes_dot, axes_dot, axes_dot, axes_dot, if_pos rfl, if_pos rfl, if_neg h, if_neg h.symm] at this; norm_num at this
  · have : perp axes = ⊤ := by ext i j; rw [axes_adj, SimpleGraph.top_adj]
    unfold numPerp
    have e := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin 3)
    rw [Fintype.card_fin] at e
    rw [show Nat.choose 3 2 = 3 from rfl] at e
    convert e
  · unfold deg nb; simp only [axes_adj]
    rw [Finset.filter_ne, Finset.card_erase_of_mem (Finset.mem_univ i)]; simp

/-- Backwards: if no open 45-degree cap contains ten of the thirty rays, there are at most 79 right angles. -/
theorem at_most_79 {V : Type} [Fintype V] (x : V → Fin 3 → ℝ) (hu : UnitRays x) (hd : Distinct x) (hn : Fintype.card V = 30)
    (h : ∀ p : Fin 3 → ℝ, p ⬝ᵥ p = 1 → (Finset.univ.filter fun v => 1 / √2 < |p ⬝ᵥ x v|).card ≤ 9) : numPerp x ≤ 79 := by
  by_contra k
  obtain ⟨p, p1, A, a, b, -⟩ := eighty_theorem x hu hd hn (by omega)
  have := (Finset.card_le_card fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ v, b v hv⟩ : A.card ≤ _).trans (h p p1)
  omega

end EightyAngles
