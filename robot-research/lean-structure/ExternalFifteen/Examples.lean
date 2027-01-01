import ExternalFifteen.Main

/-!
# Controls: signs in explicit cases
-/

namespace ExternalFifteen

/-- Four integer vectors with `a ⊥ y ⊥ z ⊥ b`: both sides of the determinant rule are 3, not 0. -/
theorem path_example : ((1 : ℝ) * 0 + 1 * 1 + -1 * -2) * (1 * 1) = (1 * 2 - 1 * -1) * (1 * 1 - 0 * 0) ∧
    ((1 : ℝ) * 0 + 1 * 1 + -1 * -2) * (1 * 1) = 3 := by
  refine ⟨path_rule (a1 := 1) (a2 := 1) (a3 := -1) (y1 := 1) (y2 := 0) (y3 := 1) (z1 := -1) (z2 := 2) (z3 := 1) (b1 := 0) (b2 := 1)
    (b3 := -2) ?_ ?_ ?_ ?_ ?_, ?_⟩ <;> norm_num

/-- Two groups in neighbouring quadrants: the order of crossing decides the sign of the dot product, not that
of the area. -/
theorem order_matters : let q : Fin 2 → ZMod 4 := ![0, 1]
    dot q ![0, 1] 0 1 = -1 ∧ dot q ![1, 0] 0 1 = 1 ∧ area q ![0, 1] 0 1 = 1 ∧ area q ![1, 0] 0 1 = 1 := by
  decide

end ExternalFifteen
