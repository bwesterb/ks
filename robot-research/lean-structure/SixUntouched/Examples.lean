import SixUntouched.Consequences
import CommonMate.Examples
import FiveUntouched.Examples

/-!
# Controls: the 31 rays of Conway and Kochen

One ray is in three bases and leaves only four of the seventeen bases untouched.  So "thirty" cannot be replaced by 31: `everyPlane` and
`loadBound` fail there.  The hypotheses of the external part can be met: `ck_absent` applies `five_absent` to this system.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches
open Exchange.Examples (ck)
open Classical

namespace SixUntouched.Examples

open TwoThreefold (bases mul load free)

theorem ck_ks : IsKS ck := FiveUntouched.Examples.not_31.1

/-- **A direction of the 31 rays with only four untouched bases.** -/
theorem ck_four : ∃ p : E, p ≠ 0 ∧ (untouched ck (allBases ck) p).card = 4 := by
  obtain ⟨v, h, -⟩ := CommonMate.Examples.ck_four
  exact ⟨ck v, ck_ks.ne_zero v, by rw [← free_eq ⟨ck_ks.ne_zero, ck_ks.not_parallel⟩]; exact h⟩

/-- **057zh is false at 31 rays.** -/
theorem everyPlane_not_31 : ¬∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 31 → ∀ p : E, p ≠ 0 → 6 ≤ (untouched x (allBases x) p).card := by
  intro h
  obtain ⟨p, hp, h4⟩ := ck_four
  have := h ck ck_ks (by simp) p hp
  omega

/-- **The bound `r(v) + k(v) ≤ T - 6` is false at 31 rays**: one ray has `r + k = T - 4`. -/
theorem loadBound_not_31 : (∃ v, load (orthGraph ck) v + mul (orthGraph ck) v + 4 = (bases (orthGraph ck)).card) ∧
    ¬∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 31 → ∀ v,
      mul (orthGraph x) v + load (orthGraph x) v + 6 ≤ (bases (orthGraph x)).card := by
  obtain ⟨v, h, -⟩ := CommonMate.Examples.ck_four
  have k := free_card_eq (x := ck) ⟨ck_ks.ne_zero, ck_ks.not_parallel⟩ v
  refine ⟨⟨v, by omega⟩, fun H => ?_⟩
  have := H ck ck_ks (by simp) v
  omega

/-- **The bound for the labels is false at 31 rays**: some frame has a label with more than `L - 6` sides. -/
theorem sides_not_31 : ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ (SixResidual.residual ck (allBases ck) e).card < (sidesAt ck e 0).card + 6 := by
  obtain ⟨v, h, -⟩ := CommonMate.Examples.ck_four
  have hx : IsRays ck := ⟨ck_ks.ne_zero, ck_ks.not_parallel⟩
  obtain ⟨a, b, A⟩ := exists_axes (ck_ks.ne_zero v)
  have he := frame_of (ck_ks.ne_zero v) A
  refine ⟨_, he, ?_⟩
  have k := untouched_axis_card ck_ks he 0
  have n0 : ‖ck v‖ ≠ 0 := norm_ne_zero_iff.2 (ck_ks.ne_zero v)
  rw [untouched_line hx (X := v) (r := ‖ck v‖) (by
    change ck v = ‖ck v‖ • ‖ck v‖⁻¹ • ck v
    rw [smul_smul, mul_inv_cancel₀ n0, one_smul]), h] at k
  omega

/-- A direction on no ray of the 31 leaves at least five bases untouched: four needs a ray. -/
theorem ck_absent {p : E} (hp : p ≠ 0) (no : Absent ck p) : 5 ≤ (untouched ck (allBases ck) p).card := five_absent ck_ks hp no

end SixUntouched.Examples
