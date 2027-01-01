import SeventyFive.Main
import HoleLimits.Statement
import HoleLimits.Prob

/-!
# Three independent holes through 31 rays: statements (062f, 062g)

From other libraries: `E` is Euclidean 3-space; `orthGraph x` joins different members with orthogonal vectors; `SeventyTwo.Rays x`: nonzero
vectors, no two on one line; `SeventyTwo.angles x`: the number of right angles; `HoleLimits.Holes x H`: without `H` there is a proper labelling
with three labels; `FrameCover.ab e u i`: the absolute `i`-th coordinate, in the frame `e`, of the unit vector on the ray of `u`;
`FrameCover.Gp c`: all `c i ^ 2 < 1 / 2`; `FrameCover.Uniform μ`: `μ` is a rotation-invariant probability measure on orthonormal frames.
-/

open TriangleRules SeventyTwo FrameCover MeasureTheory
open scoped InnerProductSpace

namespace IndependentHoles

/-- The largest absolute coordinate of `u` in the frame `e` is the `i`-th, and only that one. -/
def Top (e : Fin 3 → E) (u : E) (i : Fin 3) : Prop := ∀ k, k ≠ i → ab e u k < ab e u i

/-- `u` and `v` have their largest coordinate at the same index (when they are orthogonal: a conflict). -/
def Same (e : Fin 3 → E) (u v : E) : Prop := ∃ i, Top e u i ∧ Top e v i

/-- **Constant 1 (hypothesis)**, 062c section 3, `gap_angles.cpp`: the chance of a conflict at one right angle. -/
def EdgeChance : Prop := ∀ μ : Measure (Fin 3 → E), Uniform μ → ∀ u v : E, u ≠ 0 → v ≠ 0 → ⟪u, v⟫_ℝ = 0 →
  μ.real {e | Same e u v} ≤ 0.05018771

/-- **Constant 2 (hypothesis)**, 062f section 3, `gap_third.cpp`: `u v w` a base; the chance that `u v` is a conflict and all coordinates of
`w` are below `1/√2`. -/
def FlagChance : Prop := ∀ μ : Measure (Fin 3 → E), Uniform μ → ∀ u v w : E, u ≠ 0 → v ≠ 0 → w ≠ 0 →
  ⟪u, v⟫_ℝ = 0 → ⟪w, u⟫_ℝ = 0 → ⟪w, v⟫_ℝ = 0 → μ.real {e | Same e u v ∧ Gp (ab e w)} ≤ 0.001753

/-- **Constant 3 (hypothesis)**, 062g sections 4 and 5, `gap_bridge.cpp`: `x f g` and `y h j` two bases, `x` and `y` at a right angle; the chance
of the three conflicts `xy`, `fg`, `hj` together. -/
def BridgeChance : Prop := ∀ μ : Measure (Fin 3 → E), Uniform μ → ∀ x y f g h j : E,
  x ≠ 0 → y ≠ 0 → f ≠ 0 → g ≠ 0 → h ≠ 0 → j ≠ 0 → ⟪x, y⟫_ℝ = 0 → ⟪f, g⟫_ℝ = 0 → ⟪h, j⟫_ℝ = 0 →
  ⟪x, f⟫_ℝ = 0 → ⟪x, g⟫_ℝ = 0 → ⟪y, h⟫_ℝ = 0 → ⟪y, j⟫_ℝ = 0 →
  μ.real {e | Same e x y ∧ Same e f g ∧ Same e h j} ≤ 0.000289

/-- **At most three holes, pairwise not at a right angle.** -/
def ThreeHoles {V : Type} (x : V → E) : Prop :=
  ∃ H : Finset V, H.card ≤ 3 ∧ (∀ v ∈ H, ∀ w ∈ H, ¬(orthGraph x).Adj v w) ∧ HoleLimits.Holes x H

/-- The same as a proper labelling with four labels, one of them used at most three times. -/
def FourLabels {V : Type} (x : V → E) : Prop :=
  ∃ c : V → Fin 4, (∀ v w, (orthGraph x).Adj v w → c v ≠ c w) ∧ {v | c v = 3}.ncard ≤ 3

/-- **062f**, with the limit stated in 062g: at most 77 right angles, any number of rays. -/
def Through77 : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Rays x → angles x ≤ 77 → ThreeHoles x
/-- **062f**: at most thirty rays. -/
def Through30 : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Rays x → Fintype.card V ≤ 30 → ThreeHoles x
/-- **062g**: at most 31 rays. -/
def Through31 : Prop := ∀ (V : Type) [Fintype V] (x : V → E), Rays x → Fintype.card V ≤ 31 → ThreeHoles x

end IndependentHoles
