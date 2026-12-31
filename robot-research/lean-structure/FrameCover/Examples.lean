import FrameCover.RowsCK
import FrameCover.RowsPeres
import FrameCover.Exists

/-! # Controls: sharpness of `√2 - 1`; "uncolourable" is needed.  (The four rows of the table: `RowsCK`, `RowsPeres`.) -/

open scoped InnerProductSpace
open TriangleRules

namespace FrameCover

/-! ### `√2 - 1` cannot be improved -/

/-- The three rows of the text, moved: `s` slightly above `√2-1`, `u = √((1-s²)/2)`, `d = (1+s)/2`. -/
noncomputable def sharpRow (s : ℝ) : Fin 3 → E :=
  let u := √((1 - s ^ 2) / 2)
  let d := (1 + s) / 2
  ![WithLp.toLp 2 ![s, u, u], WithLp.toLp 2 ![u, -d, 1 - d], WithLp.toLp 2 ![u, 1 - d, -d]]

lemma ax_inner (p : E) (i : Fin 3) : ⟪p, ax i⟫_ℝ = p i := by unfold ax; simp [EuclideanSpace.inner_single_right]

/-- **The local constant is sharp**: for every `s` in `(√2-1, 1/2)` there is a base in which the first ray is a gap with first coordinate
`s`, and the two others have the labels 2 and 3 (here 1 and 2). -/
theorem sharp {s : ℝ} (h : √2 - 1 < s) (h' : s < 1 / 2) : Orthonormal ℝ (sharpRow s) ∧ Gp (ab ax (sharpRow s 0)) ∧
    ab ax (sharpRow s 0) 0 = s ∧ Label ax (sharpRow s 1) 1 ∧ Label ax (sharpRow s 2) 2 := by
  have g := s2_gt; have q := sq2
  have s0 : 0 < s := by linarith
  set u := √((1 - s ^ 2) / 2) with hu
  have u2 : u ^ 2 = (1 - s ^ 2) / 2 := Real.sq_sqrt (by nlinarith)
  have on : Orthonormal ℝ (sharpRow s) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Rows.inner_E]
    fin_cases i <;> fin_cases j <;> simp [sharpRow, ← hu] <;> nlinarith
  have c : ∀ i j, ab ax (sharpRow s i) j ^ 2 = sharpRow s i j ^ 2 := fun i j => by rw [ab_sq, ax_inner, on.1 i]; norm_num
  have d2 : 1 / 2 < ((1 + s) / 2) ^ 2 := by nlinarith
  refine ⟨on, fun j => ?_, ?_, ?_, ?_⟩
  · rw [c]
    fin_cases j
    · show s ^ 2 < 1 / 2; nlinarith
    · show u ^ 2 < 1 / 2; rw [u2]; nlinarith
    · show u ^ 2 < 1 / 2; rw [u2]; nlinarith
  · unfold ab; rw [ax_inner, on.1 0, div_one]; exact abs_of_pos s0
  · unfold Label; rw [c]; show 1 / 2 < (-((1 + s) / 2)) ^ 2; rw [neg_sq]; exact d2
  · unfold Label; rw [c]; show 1 / 2 < (-((1 + s) / 2)) ^ 2; rw [neg_sq]; exact d2

/-! ### "Uncolourable" is needed -/

/-- One base, taken as the frame itself: every frame condition holds, no ray is a gap. -/
theorem uncolourable_needed : Orthonormal ℝ ax ∧ Generic ax {Finset.univ} ax ∧ ¬∃ v ∈ rays {(Finset.univ : Finset (Fin 3))}, Gp (ab ax (ax v)) := by
  have c : ∀ i j, ab ax (ax i) j ^ 2 = if i = j then 1 else 0 := fun i j => by
    rw [ab_sq, ax_on.1 i, orthonormal_iff_ite.1 ax_on]; split_ifs <;> norm_num
  refine ⟨ax_on, fun v _ i => by rw [c]; split_ifs <;> norm_num, ?_⟩
  rintro ⟨v, -, g⟩
  have := g v
  rw [c, if_pos rfl] at this; norm_num at this

end FrameCover
