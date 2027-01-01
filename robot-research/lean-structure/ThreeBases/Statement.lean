import MissedAngles.Systems

/-!
# The exact cap threshold for three real bases: definitions (math-model 088b)

Only definitions.  `E` is Euclidean 3-space.  For unit vectors `h`, `v` the height of the ray `v` at the pole `h` is `⟪h, v⟫²`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace ThreeBases

/-- `K(t) = √(1-t) + √(t(1-2t))`. -/
noncomputable def K (t : ℝ) : ℝ := √(1 - t) + √(t * (1 - 2 * t))

/-- `t₀`: the root of `1 - 10t + 26t² - 16t³` between 0 and 1/4 (`exists_t0`: there is exactly one). -/
def IsT0 (t : ℝ) : Prop := 0 < t ∧ t < 1 / 4 ∧ 1 - 10 * t + 26 * t ^ 2 - 16 * t ^ 3 = 0

/-- `1/(2 + 2K(t)²)`; at `t₀` the constant `D = 0.19581...`. -/
noncomputable def D (t : ℝ) : ℝ := 1 / (2 + 2 * K t ^ 2)

/-- The open cap `sin² ρ < d` about the pole `h`: the unit vectors of height above `1 - d`. -/
def cap (h : E) (d : ℝ) : Set E := {p | ‖p‖ = 1 ∧ 1 - d < ⟪h, p⟫_ℝ ^ 2}

/-- **A compatible choice of rays of height at least `d`**, one in each of the bases `F k`: no two at a right angle (the same ray may serve two bases). -/
def Choice (h : E) (d : ℝ) {ι : Type} (F : ι → Fin 3 → E) : Prop :=
  ∃ c : ι → Fin 3, (∀ k, d ≤ ⟪h, F k (c k)⟫_ℝ ^ 2) ∧ ∀ k l, ⟪F k (c k), F l (c l)⟫_ℝ ≠ 0

/-- The same with heights above `d`. -/
def StrictChoice (h : E) (d : ℝ) {ι : Type} (F : ι → Fin 3 → E) : Prop :=
  ∃ c : ι → Fin 3, (∀ k, d < ⟪h, F k (c k)⟫_ℝ ^ 2) ∧ ∀ k l, ⟪F k (c k), F l (c l)⟫_ℝ ≠ 0

end ThreeBases
