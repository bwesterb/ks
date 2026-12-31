import CubicSelections.Main
import FrameCubics.Examples

/-!
# Controls

* `star_example`: a nonzero harmonic cubic that is a star, so that case is not empty.
* `harmonic_needed`: for a nonzero cubic that is not harmonic the colouring statement can fail.
  (`FrameCubics.Examples.zero_cubic`: it fails for the cubic 0; `one_basis`: full rank fails for a colourable family.)
* `ck_forced`: the theorem applied to the 31 rays of Conway and Kochen.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open FrameCubics
open Exchange.Examples (ck ck_isKS)

namespace CubicSelections.Examples

/-- The polarised form of `3 y² z - (3/5) z (x² + y² + z²)`. -/
noncomputable def starCubic (x y z : E) : ℝ :=
  x 1 * y 1 * z 2 + x 1 * y 2 * z 1 + x 2 * y 1 * z 1 - (x 2 * ⟪y, z⟫_ℝ + y 2 * ⟪x, z⟫_ℝ + z 2 * ⟪x, y⟫_ℝ) / 5

theorem star_example : IsCubic starCubic ∧ IsHarmonic starCubic ∧ (∃ a b c, starCubic a b c ≠ 0) ∧ ∃ p e τ A, Star starCubic p e τ A := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x x' y z; simp only [starCubic, ip, PiLp.add_apply]; ring
  · intro r x y z; simp only [starCubic, ip, PiLp.smul_apply, smul_eq_mul]; ring
  · intro x y z; simp only [starCubic, ip]; ring
  · intro x y z; simp only [starCubic, ip]; ring
  · intro z; rw [Fin.sum_univ_three]; simp [starCubic, ip]; ring
  · exact ⟨EuclideanSpace.single 1 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1, by simp [starCubic, ip]; norm_num⟩
  · refine star_of (u := EuclideanSpace.basisFun (Fin 3) ℝ) (α := 0) (β := 0) (c := 1) (d := 0) (fun x y z f => ?_) (by norm_num) (by norm_num)
    rw [starCubic, f.ab, f.ac, f.bc]
    simp [EuclideanSpace.inner_single_left]

/-- `C` harmonic cannot be left out: this cubic is not 0 but vanishes on every frame. -/
theorem harmonic_needed : ∃ C, IsCubic C ∧ (∃ a b c, C a b c ≠ 0) ∧ ¬∃ S, IsSelection C S := by
  refine ⟨fun x y z => x 2 * ⟪y, z⟫_ℝ + y 2 * ⟪x, z⟫_ℝ + z 2 * ⟪x, y⟫_ℝ, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x x' y z; simp only [ip, PiLp.add_apply]; ring
  · intro r x y z; simp only [ip, PiLp.smul_apply, smul_eq_mul]; ring
  · intro x y z; simp only [ip]; ring
  · intro x y z; simp only [ip]; ring
  · exact ⟨EuclideanSpace.single 2 1, EuclideanSpace.single 2 1, EuclideanSpace.single 2 1, by simp; norm_num⟩
  · rintro ⟨S, hS⟩
    have k := ks_family ck_isKS
    refine k.2 _ (hS.colouring k.1 fun t ht a ha b hb c hc ab ac bc => ?_)
    beta_reduce
    rw [(k.1 t ht).2.2 a ha b hb ab, (k.1 t ht).2.2 a ha c hc ac, (k.1 t ht).2.2 b hb c hc bc]; ring

theorem ck_forced : FullRank ck (allBases ck) := ks_seven_listed ck_isKS

end CubicSelections.Examples
