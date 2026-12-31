import SevenApart30.General
import SixResidual.Examples

/-!
# Controls
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual
open TwelveInterior hiding pos

namespace SevenApart30.Examples

/-- **The bound on the number of rays is needed in 056e**: Peres' 33 rays, thirteen listed bases, a frame with six remaining bases. -/
theorem order_needed : ∃ (x : Fin 33 → E) (T : Finset (Finset (Fin 33))) (e : Fin 3 → E), Cutting.IsRays x ∧ Realizes x T ∧
    VectorUncolourable x T ∧ Orthonormal ℝ e ∧ (residual x T e).card = 6 :=
  ⟨Peres.ray, Peres.T13, Peres.frame, ks_rays Peres.sharp.1, Peres.sharp_thirteen.2.1, Peres.sharp_thirteen.2.2.1, Peres.sharp.2.1,
    Peres.sharp_thirteen.2.2.2.2⟩

/-- **The geometric conditions can be met**: the six bases of Peres have no choice, with the plane rays of the system, and satisfy the
bounds for the projection groups.  So `Planes`, `Blocked` and `Weights` together are not contradictory; the searches need the
numbers of rays and the contact conditions. -/
theorem conditions_met : ∃ (c : Fin 6 → Fin 3 → Vec) (N : Fin 3 → Finset Vec), Planes c N ∧ Blocked c N ∧ (∀ i, Weights c (N i) i) ∧
    ∀ n, ∃ w, HasKind (c n) w := by
  have hx := ks_rays Peres.sharp.1
  have hT := Peres.sharp_thirteen.2.1
  have hK := Peres.sharp_thirteen.2.2.1
  have he := Peres.sharp.2.1
  obtain ⟨b, B⟩ := exists_listing hT Peres.sharp_thirteen.2.2.2.2
  exact ⟨_, _, planes_of hx he b, blocked_of hx hT hK he B, weights_of hx hT hK he B, B.has_kind hT he⟩

/-- **Every one of the seven forms satisfies the conditions of the table**, and the seven are different up to renaming the axes. -/
theorem forms_needed : (∀ n : Fin 7, (∀ (m : Fin 4) (i : Fin 3), (∃ k, kind (forms n k) = .inl m) ∨ ∃ k, kind (forms n k) = .inr (i, !pos m i)) ∧
      ∀ i, 1 ≤ formCount n (.inr (i, true)) + formCount n (.inr (i, false)) ∧ formCount n (.inr (i, true)) + formCount n (.inr (i, false)) ≤ 2) ∧
    ∀ n n' : Fin 7, n ≠ n' → ∀ (π : Equiv.Perm (Fin 3)) (r : Fin 4), ∃ k, formCount n k ≠ formCount n' (act π r k) := by
  constructor <;> decide +kernel

/-- **The bound `sᵢ ≤ 2` (024d) is needed in the table**: seven side bases, one word twice, satisfy the blocking condition. -/
theorem five_needed : ∃ w : Fin 7 → List (Fin 4), (∀ k, ∃ s, kind (w k) = .inr s) ∧
    ∀ (m : Fin 4) (i : Fin 3), (∃ k, kind (w k) = .inl m) ∨ ∃ k, kind (w k) = .inr (i, !pos m i) :=
  ⟨![[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3], [2, 3]], by decide +kernel, by decide +kernel⟩

/-- **The bound `1 ≤ sᵢ` (056d) is needed in the table**: four triples and three sides, none of them with label 1. -/
theorem contact_needed : ∃ w : Fin 7 → List (Fin 4), (∀ k, kind (w k) ≠ .inr (1, true) ∧ kind (w k) ≠ .inr (1, false)) ∧
    ∀ (m : Fin 4) (i : Fin 3), (∃ k, kind (w k) = .inl m) ∨ ∃ k, kind (w k) = .inr (i, !pos m i) :=
  ⟨![[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3], [0, 1], [2, 3], [0, 3]], by decide +kernel, by decide +kernel⟩

end SevenApart30.Examples
