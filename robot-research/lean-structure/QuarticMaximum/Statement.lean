import CubicSelections.SpecialRay

/-!
# The maximum step in degree four: definitions

Texts: robot-research/for-math-model/010 (section 1, "The same step works in every degree") and
problem 33 of robot-research/math-model 076.

`Q` is a symmetric four-linear form on ℝ³, the polarisation of a quartic `q(s) = Q(s,s,s,s)`.  For an
orthonormal triple `(x, a, b)` put `m = a + i b`.  Extending `Q` complex-linearly,

    Q(m,m,m,m) = re4 + i im4,      Q(x,m,m,m) = re3 + i im3,

with the four real expressions below.  No complex numbers are used in Lean.  Nothing is assumed about
the Laplacian of `q`.
-/

open scoped InnerProductSpace
open TriangleRules (E)

namespace QuarticMaximum

/-- `Q` is a symmetric four-linear form on ℝ³ (a quartic, polarised). -/
structure IsQuartic (Q : E → E → E → E → ℝ) : Prop where
  add : ∀ x x' y z w, Q (x + x') y z w = Q x y z w + Q x' y z w
  smul : ∀ (r : ℝ) x y z w, Q (r • x) y z w = r * Q x y z w
  swap12 : ∀ x y z w, Q x y z w = Q y x z w
  swap23 : ∀ x y z w, Q x y z w = Q x z y w
  swap34 : ∀ x y z w, Q x y z w = Q x y w z

/-- Three unit vectors at right angles. -/
def IsTriple (x a b : E) : Prop :=
  ⟪x, x⟫_ℝ = 1 ∧ ⟪a, a⟫_ℝ = 1 ∧ ⟪b, b⟫_ℝ = 1 ∧ ⟪x, a⟫_ℝ = 0 ∧ ⟪x, b⟫_ℝ = 0 ∧ ⟪a, b⟫_ℝ = 0

/-- The real part of `Q(m,m,m,m)`, `m = a + i b`. -/
def re4 (Q : E → E → E → E → ℝ) (a b : E) : ℝ := Q a a a a - 6 * Q a a b b + Q b b b b

/-- The imaginary part of `Q(m,m,m,m)`, `m = a + i b`. -/
def im4 (Q : E → E → E → E → ℝ) (a b : E) : ℝ := 4 * (Q a a a b - Q a b b b)

/-- The real part of `Q(x,m,m,m)`, `m = a + i b`. -/
def re3 (Q : E → E → E → E → ℝ) (x a b : E) : ℝ := Q x a a a - 3 * Q x a b b

/-- The imaginary part of `Q(x,m,m,m)`, `m = a + i b`. -/
def im3 (Q : E → E → E → E → ℝ) (x a b : E) : ℝ := 3 * Q x a a b - Q x b b b

/-- `Q(m,m,m̄,m̄)`, `m = a + i b`: it does not change when `a, b` turn in their plane. -/
def mid (Q : E → E → E → E → ℝ) (a b : E) : ℝ := Q a a a a + 2 * Q a a b b + Q b b b b

/-- The triple `(x, a, b)` is a maximiser of `Re Q(m,m,m,m)` over all triples of unit vectors at
right angles. -/
def IsMaximiser (Q : E → E → E → E → ℝ) (x a b : E) : Prop :=
  IsTriple x a b ∧ ∀ x' a' b', IsTriple x' a' b' → re4 Q a' b' ≤ re4 Q a b

/-- The weaker hypothesis that the proof uses: `Re Q(m,m,m,m)` at `(x, a, b)` is not exceeded on the
two circles of triples obtained by turning in the plane of `x, a` and in the plane of `x, b`. -/
def IsMaximiserOnTurns (Q : E → E → E → E → ℝ) (x a b : E) : Prop :=
  (∀ θ : ℝ, re4 Q (Real.cos θ • a + (-Real.sin θ) • x) b ≤ re4 Q a b) ∧
    ∀ θ : ℝ, re4 Q a (Real.cos θ • b + (-Real.sin θ) • x) ≤ re4 Q a b

/-- The polarisation of `|s|² H(s,s)` (six times it), for a symmetric bilinear `H`. -/
noncomputable def traceForm (H : E → E → ℝ) : E → E → E → E → ℝ := fun x y z w =>
  ⟪x, y⟫_ℝ * H z w + ⟪x, z⟫_ℝ * H y w + ⟪x, w⟫_ℝ * H y z + ⟪y, z⟫_ℝ * H x w + ⟪y, w⟫_ℝ * H x z + ⟪z, w⟫_ℝ * H x y

end QuarticMaximum
