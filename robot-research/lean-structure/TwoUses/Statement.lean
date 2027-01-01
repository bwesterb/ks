import ThreeBases.Sharp

/-!
# Two uses of the same selected ray: definitions (math-model 088d)

Only definitions.  `E` is Euclidean 3-space.
-/

open scoped InnerProductSpace
open TriangleRules

namespace TwoUses

/-! ### The constant of section 2, as functions of the parameter `l` -/

noncomputable def z (l : ℝ) : ℝ := (l - 1) / (2 * l - 1)
noncomputable def u (l : ℝ) : ℝ := (2 - z l ^ 2 + √((2 - z l ^ 2) ^ 2 - 4 * z l ^ 2 * l ^ 2)) / 2
noncomputable def p (l : ℝ) : ℝ := (u l + l ^ 2) / (u l + l)
noncomputable def D (l : ℝ) : ℝ := (u l + l ^ 2) / (u l + l ^ 2 + 2 * (u l + l) ^ 2)

/-- `l` is in the interval of the text and solves equation (3).  (`exists_l`, `D_unique`: there is such an `l`, and all give the same `D l`.) -/
def IsL (l : ℝ) : Prop := 1.34932 ≤ l ∧ l ≤ 1.34933 ∧ 2 / p l - 1 + D l - z l * (u l + l) / u l = √((1 - D l) * (1 - 2 * D l) / 2)

/-- **The three bases** `(n₁, v₁, y₁) = f`, `(n₂, v₂, y₂) = g`, `(u₁, u₂, w) = e` and the ray `x` with the four contacts
`x ⟂ n₁, n₂`, `y₁ ⟂ u₁`, `y₂ ⟂ u₂`; `h` is the pole. -/
structure Config (h x : E) (f g e : Fin 3 → E) : Prop where
  nh : ‖h‖ = 1
  nx : ‖x‖ = 1
  hf : Orthonormal ℝ f
  hg : Orthonormal ℝ g
  he : Orthonormal ℝ e
  xn : ⟪x, f 0⟫_ℝ = 0
  xn' : ⟪x, g 0⟫_ℝ = 0
  yu : ⟪f 2, e 0⟫_ℝ = 0
  yu' : ⟪g 2, e 1⟫_ℝ = 0

end TwoUses
