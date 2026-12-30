import FrameForest.Main

/-!
# Controls

* `side_edge_exists`: side edges exist: `(1,1,1)` and `(-2,1,1)`, third ray `(0,1,-1)`.
* `different_lines_needed`: if two vertices may lie on one line, the side graph can have a ring of four.
* `needed_needed`: without "every ray is needed" the reconstruction is false.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace FrameForest

/-- The standard axes. -/
noncomputable def std : Fin 3 → E := fun i => EuclideanSpace.single i (1:ℝ)

lemma std_on : Orthonormal ℝ std := EuclideanSpace.orthonormal_single

/-- The four vectors `(1,1,1), (-2,1,1), (1,1,1), (-2,1,1)`. -/
noncomputable def ring4 : Fin 4 → E := ![!₂[1,1,1], !₂[-2,1,1], !₂[1,1,1], !₂[-2,1,1]]

lemma side_edge_exists : Side ℝ std 0 (!₂[1,1,1] : E) (!₂[-2,1,1] : E) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_, !₂[0,1,-1], ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [std, EuclideanSpace.inner_single_left]
  · fin_cases i <;> simp [std, EuclideanSpace.inner_single_left]
  · simp [PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · intro h; have := congrArg (fun v : E => v 1) h; simp at this
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp [std, EuclideanSpace.inner_single_right]

/-- **"Different vertices on different lines" cannot be left out.** -/
theorem different_lines_needed : ¬(sideGraph ℝ std ring4).IsAcyclic := by
  have h := (side_iff_flip (by simp) std_on).1 side_edge_exists
  have a : ∀ i j : Fin 4, i ≠ j → (i.val + j.val) % 2 = 1 → (sideGraph ℝ std ring4).Adj i j := by
    intro i j hij hp
    refine ⟨hij, ?_⟩
    fin_cases i <;> fin_cases j <;> simp at hij hp <;>
      first
        | exact Or.inl ⟨0, h⟩
        | exact Or.inr ⟨0, h⟩
  intro hac
  have h01 := a 0 1 (by decide) (by decide)
  have h12 := a 1 2 (by decide) (by decide)
  have h23 := a 2 3 (by decide) (by decide)
  have h30 := a 3 0 (by decide) (by decide)
  refine hac (.cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))) ?_
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨?_, by simp, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def]; simp
  · simp

/-- The base and one more ray `(0,1,1)`. -/
noncomputable def four : Fin 4 → E := ![!₂[1,0,0], !₂[0,1,0], !₂[0,0,1], !₂[0,1,1]]

/-- **"Every ray is needed" cannot be left out** in the reconstruction: here `(0,1,1)` lies in a
coordinate plane, is no axis, and there is no interior ray at all. -/
theorem needed_needed : (∀ i j : Fin 3, i ≠ j → ⟪four (Fin.castSucc i), four (Fin.castSucc j)⟫_ℝ = 0) ∧
    ⟪four 0, four 3⟫_ℝ = 0 ∧ ¬∃ v, ∀ i : Fin 3, ⟪four (Fin.castSucc i), four v⟫_ℝ ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [four, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [four, PiLp.inner_apply, Fin.sum_univ_three]
  · rintro ⟨v, h⟩
    have h0 := h 0; have h1 := h 1
    fin_cases v <;> simp [four, PiLp.inner_apply, Fin.sum_univ_three] at h0 h1

end FrameForest
