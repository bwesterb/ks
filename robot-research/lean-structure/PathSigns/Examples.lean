import PathSigns.Sound
import PathSigns.Rank
import PathSigns.Autos

/-!
# Controls
-/

open scoped InnerProductSpace

namespace PathSigns

open TriangleRules ThreeSquares

/-- The smallest certificate of order 25: 22 walks. -/
theorem accepted : parity 25 300 0x8403001070004240080420a0018000104000030801602028124000906080221a0b008fc0000
    0x1f6abc36abdf6aa436aa5379bc379bd3799c3799cf752437524f751037510382a038290e82e0e8293052610526106060e606106004e600416 = true := by decide +kernel

/-- Without the edge 0 1 of its first walk it is refused. -/
theorem refused_edge : parity 25 300 0x403001070004240080420a0018000104000030801602028124000906080221a0b008fc0000
    0x1f6abc36abdf6aa436aa5379bc379bd3799c3799cf752437524f751037510382a038290e82e0e8293052610526106060e606106004e600416 = false := by decide +kernel

/-- Without its last walk it is refused. -/
theorem refused_row : parity 25 300 0x8403001070004240080420a0018000104000030801602028124000906080221a0b008fc0000
    0x36abdf6aa436aa5379bc379bd3799c3799cf752437524f751037510382a038290e82e0e8293052610526106060e606106004e600415 = false := by decide +kernel

/-- The empty certificate is refused. -/
theorem refused_empty : parity 25 300 0x8403001070004240080420a0018000104000030801602028124000906080221a0b008fc0000 0 = false := by decide +kernel

/-- A walk with a step straight back (`0 1 0 1`) is refused, though its edge is there. -/
theorem refused_back : walk 1 2 0 1 0 1 = false ∧ ed 1 2 0 1 = true := by decide +kernel

/-- **(1) is not empty**: `x, y` two axes, `a = (0, 3/5, 4/5)`, `b = (4/5, 0, -3/5)`. -/
theorem identity_example : ⟪(!₂[0, 3/5, 4/5] : E), !₂[4/5, 0, -3/5]⟫_ℝ = -12/25 ∧
    W !₂[0, 3/5, 4/5] !₂[1, 0, 0] !₂[0, 1, 0] = 4/5 ∧ W !₂[1, 0, 0] !₂[0, 1, 0] !₂[4/5, 0, -3/5] = -3/5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inner3]; simp; norm_num
  · unfold W; simp
  · unfold W; simp

/-- **The systems have solutions**: the signs of any embedding, here three axes. -/
theorem axes : UnitRays (⊤ : SimpleGraph (Fin 3)) (fun v => EuclideanSpace.single v (1 : ℝ)) where
  unit v := by simp
  lines v w vw r e := by
    have := congrFun (congrArg (fun u : E => (u : Fin 3 → ℝ)) e) w
    simp [Pi.single_apply, Ne.symm vw] at this
  orth v w a := by simp [EuclideanSpace.inner_single_left, Pi.single_apply, a.ne]

theorem system_has_solution : ∃ d w, SignSystem (⊤ : SimpleGraph (Fin 3)) d w := ⟨_, _, axes.signSystem⟩

/-- Different lines are needed: with two equal rays a wedge can be 0. -/
theorem lines_needed (a x : E) : W a x a = 0 := W_self a x

/-- In `lifted_kernel` the condition modulo `p` at `i₀` matters: over ZMod 5 the matrix `(5, 0)` has rank 0, over ℝ rank 1. -/
theorem rank_can_drop : mod 5 !![(5 : ℤ), 0] = 0 := by decide

end PathSigns
