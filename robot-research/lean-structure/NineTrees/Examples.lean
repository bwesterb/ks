import NineTrees.Main

/-! # Controls

READ THIS.  `exists_19`, `exists_47`: real rays with these graphs and with the whole table of common normals exist, so `IsGraph` and `Normals`, the assumptions of `extends_all`, are not contradictory.
`table_refused`: an empty table is refused by the kernel check `Listed.cover`: the hypothesis may not simply leave lines out. -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree ThirtyContacts CaseTrees

namespace NineTrees

/-- Three axes of the same length. -/
theorem axes_exist : ∃ X Y Z : E, Axes X Y Z 1 (1 / 2) 1 := by
  have s : ∀ i j : Fin 3, ⟪EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ = if i = j then 1 else 0 := fun i j => orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal i j
  refine ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, EuclideanSpace.basisFun (Fin 3) ℝ 1, EuclideanSpace.basisFun (Fin 3) ℝ 2, ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> rw [s] <;> norm_num

/-- Checked coordinates give real rays with the graph and the table. -/
theorem realised {m : Fin 78} {R L : List (ℤ × ℤ × ℤ)} {T : List (ℕ × ℕ)} (K : Checked m R L T) : ∃ (x : Fin 27 → E) (N : ℕ → E), RealRays x ∧ ExtremeEights.IsGraph x m id ∧ Normals x id T N := by
  obtain ⟨X, Y, Z, A⟩ := axes_exist
  let c : Fin 27 → ℤ × ℤ × ℤ := fun i => R.getD i (0, 0, 0)
  let x : Fin 27 → E := fun i => pt X Y Z (c i).1 (c i).2.1 (c i).2.2
  have ip : ∀ p q : ℤ × ℤ × ℤ, ⟪pt X Y Z p.1 p.2.1 p.2.2, pt X Y Z q.1 q.2.1 q.2.2⟫_ℝ = (dotI p q : ℤ) := fun p q => by rw [A.dot]; unfold dotI; push_cast; ring
  have nz : ∀ i, c i ≠ (0, 0, 0) := fun i h => by
    obtain ⟨j, ij⟩ : ∃ j : Fin 27, i ≠ j := ⟨if i = 0 then 1 else 0, by split_ifs with h; exacts [by rw [h]; decide, h]⟩
    refine K.different i j ij ?_
    rw [show R.getD i (0, 0, 0) = (0, 0, 0) from h]; simp [dotI]
  have rr : RealRays x := ⟨fun i => A.ne (ne_coord (nz i)), fun i j ij r h => by
    have e1 : ((dotI (c i) (c j) : ℤ) : ℝ) = r * dotI (c i) (c i) := by rw [← ip, ← ip]; show ⟪x i, x j⟫_ℝ = r * ⟪x i, x i⟫_ℝ; rw [h, real_inner_smul_right]
    have e2 : ((dotI (c j) (c j) : ℤ) : ℝ) = r * (r * dotI (c i) (c i)) := by rw [← ip, ← ip]; show ⟪x j, x j⟫_ℝ = r * (r * ⟪x i, x i⟫_ℝ); rw [h, real_inner_smul_right, real_inner_smul_left]
    refine K.different i j ij ?_
    have : ((dotI (c i) (c j) : ℤ) : ℝ) ^ 2 = dotI (c i) (c i) * dotI (c j) (c j) := by rw [e1, e2]; ring
    exact_mod_cast this⟩
  have g : ExtremeEights.IsGraph x m id := ⟨Function.injective_id, fun i j => by
    rw [← K.graph i j]; show ⟪x i, x j⟫_ℝ = 0 ↔ _; rw [show ⟪x i, x j⟫_ℝ = (dotI (c i) (c j) : ℤ) from ip _ _]; exact Int.cast_eq_zero⟩
  obtain ⟨N, n⟩ := Rigid.normals (x := x) (q := id) ⟨X, Y, Z, 1, A, fun i => ⟨1, one_ne_zero, (one_smul _ _).symm⟩⟩ K
  exact ⟨x, N, rr, g, n⟩

/-- **The assumptions are met by the graph 19**, with a rational realisation. -/
theorem exists_19 : ∃ (x : Fin 27 → E) (N : ℕ → E), RealRays x ∧ ExtremeEights.IsGraph x 19 id ∧ Normals x id (normals.getD ((19 : Fin 78) : ℕ) []) N := realised checked19

/-- The same for the graph 47. -/
theorem exists_47 : ∃ (x : Fin 27 → E) (N : ℕ → E), RealRays x ∧ ExtremeEights.IsGraph x 47 id ∧ Normals x id (normals.getD ((47 : Fin 78) : ℕ) []) N := realised checked47

/-- A table without lines is refused. -/
theorem table_refused : (allN 27 fun a => allN 27 fun b => coverOK G0.pat G0.nb 0 a b) = false := by decide +kernel

end NineTrees
