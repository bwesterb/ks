import TwoThreefold.General
import SixResidual.Peres

/-!
# Controls

The 33 rays of Peres with the coordinate axes: the geometric part of `Form` holds there, so it is not contradictory; and the bounds
that rest on "at most thirty rays" fail there.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open SixResidual.Peres

namespace TwoThreefold.Examples

/-- **The geometric conditions can be met**: all of `Placed` (places, right angles, the linear conditions on the log ratios) together
with "no colouring", by a system in which the frame is a base. -/
theorem geometry_met : ∃ (G : SimpleGraph (Fin 33)) (place : Fin 33 → Place) (p : Fin 3 → Fin 33) (l : Fin 3 → Fin 33 → ℝ),
    Placed G place p l ∧ GraphUncolourable G (bases G) ∧ ∀ i, (sides G place p i).card + (free G (p i)).card = 6 := by
  have h := Peres.isKS
  have hp : ∀ i, OnLine ray (Peres.frame i) (Peres.axis i) := fun i => ⟨1, (one_smul _ _).symm⟩
  exact ⟨orthGraph ray, _, Peres.axis, _, placed_of (ks_rays h) frame_orthonormal hp, unc h, fun i => by
    rw [sides_add_free (ks_rays h) frame_orthonormal hp (ks_system h).1 i]; exact sharp.2.2.2.2.2⟩

set_option maxRecDepth 100000 in
lemma four_count : (T16.filter fun t => ∀ v ∈ t, od (Peres.axis 0) v = false).card = 4 := by decide +kernel

lemma four_free : (free (orthGraph ray) (Peres.axis 0)).card = 4 := by
  have : free (orthGraph ray) (Peres.axis 0) = T16.filter fun t => ∀ v ∈ t, od (Peres.axis 0) v = false := by
    ext t
    rw [mem_free, Finset.mem_filter, bases_eq, allBases_eq]
    refine and_congr_right' (forall₂_congr fun v _ => ?_)
    rw [← Bool.not_eq_true]
    refine not_congr ⟨fun h => orth.1 h.2, fun h => ⟨Peres.od_ne h, orth.2 h⟩⟩
  rw [this]; convert four_count

/-- **At most thirty rays is needed** for `k(v) + r(v) ≤ T - 5` (024d): on the 33 rays of Peres `k(v) + r(v) = T - 4` for an axis `v`. -/
theorem order_needed : ∃ (x : Fin 33 → E) (v : Fin 33), IsKS x ∧
    load (orthGraph x) v + mul (orthGraph x) v + 4 = (bases (orthGraph x)).card := by
  refine ⟨ray, Peres.axis 0, Peres.isKS, ?_⟩
  have a := touched_card (noSquare Peres.isKS) (Peres.axis 0)
  have b := free_add_touched (G := orthGraph ray) (Peres.axis 0)
  have c := four_free
  omega

end TwoThreefold.Examples
