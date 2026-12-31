import Specialize.Rational
import Exchange.Examples

/-!
# Controls for 070b

* `ck_two`: the 31 rays of Conway and Kochen: the 2-adic place is a binary place and `D = 2`, `e = 1`; so the hypotheses can be met, and the
  bound `D ≥ 2` is sharp (the table of 070 says `D = 2`).
* `axes_none`: one base has no pole at any place, so "no colouring" is needed.
-/

open scoped InnerProductSpace WithZero
open TriangleRules CosineField RealEmbeddings WithZero

namespace Specialize.Examples

theorem ck_two : IsKS Exchange.Examples.ck ∧
    ∃ v : Valuation (cosField Exchange.Examples.ck) ℤᵐ⁰, BinaryPlace v ∧ v 2 = exp (-1 : ℤ) ∧ MaxPole Exchange.Examples.ck v 2 := by
  refine ⟨Exchange.Examples.ck_isKS, (rational_full Exchange.Examples.ck_isKS
    (fun a => ![((Exchange.Examples.z a).1 : ℚ), ((Exchange.Examples.z a).2.1 : ℚ), ((Exchange.Examples.z a).2.2 : ℚ)]) fun a => ⟨1, ?_⟩).1⟩
  rw [one_smul]
  ext i
  fin_cases i <;> simp [Exchange.Examples.ck, Exchange.Examples.vec]

/-- The three axes. -/
noncomputable def axes (i : Fin 3) : E := EuclideanSpace.single i 1

theorem axes_none (v : Valuation (cosField axes) ℤᵐ⁰) : (∀ i, axes i ≠ 0) ∧ MaxPole axes v 0 := by
  have ip : ∀ i j, ⟪axes i, axes j⟫_ℝ = if i = j then 1 else 0 := fun i j => by
    simp [axes, EuclideanSpace.inner_single_left, Pi.single_apply]
  have c : ∀ i j, cosF axes i j = if i = j then 1 else 0 := fun i j => Subtype.ext (by
    change cosSq (axes i) (axes j) = _
    rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ip, ip, ip]
    split_ifs <;> simp_all)
  refine ⟨fun i h => ?_, fun i j => ?_, 0, 0, by rw [c]; simp⟩
  · have := ip i i; rw [h] at this; simp at this
  · rw [c]; split_ifs <;> simp

end Specialize.Examples
