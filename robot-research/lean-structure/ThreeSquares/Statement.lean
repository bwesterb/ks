import TriangleRules.Statement
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Three squares round a base: definitions and statements

Definitions and statements (as `Prop`s) only, no proofs.  Proofs: `Main.lean`.
`E` is Euclidean 3-space, and `IsEmbedding G x` says: nonzero vectors `x v`, on different lines,
joined vertices orthogonal (both from `TriangleRules/Statement.lean`).
A ray is given by any nonzero vector on it.
-/

open scoped InnerProductSpace

namespace ThreeSquares

open TriangleRules

/-! ### 1. Squared cosines -/

/-- The squared cosine of the angle between `u` and `v`: `(u·v)² / (|u|² |v|²)`.
It does not depend on signs or lengths (`cosSq_eq_cos_angle` in `Space.lean`: it is
`cos (angle u v) ^ 2` for nonzero vectors). -/
noncomputable def cosSq (u v : E) : ℝ := ⟪u, v⟫_ℝ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2)

/-- `a, b, c` is an orthogonal base: nonzero and pairwise orthogonal. -/
def IsBase (a b c : E) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ ⟪a, b⟫_ℝ = 0 ∧ ⟪a, c⟫_ℝ = 0 ∧ ⟪b, c⟫_ℝ = 0

/-- **Three squares** (`threeSquares`).  `a, b, c` a base, `u ⟂ a`, `v ⟂ b`, `w ⟂ c`: the squared
cosines between `u`, `v`, `w` add up to at most 1. -/
def ThreeSquaresRule : Prop :=
  ∀ a b c u v w : E, IsBase a b c → u ≠ 0 → v ≠ 0 → w ≠ 0 →
    ⟪u, a⟫_ℝ = 0 → ⟪v, b⟫_ℝ = 0 → ⟪w, c⟫_ℝ = 0 →
    cosSq u v + cosSq u w + cosSq v w ≤ 1

/-- **Sum over a base** (`baseSum`).  The squared cosines of a ray with a base add up to 1. -/
def BaseSum : Prop :=
  ∀ a b c v : E, IsBase a b c → v ≠ 0 → cosSq v a + cosSq v b + cosSq v c = 1

/-- **Path rule** (`pathRule`).  For right angles `p-a`, `a-b`, `b-q`. -/
def PathRule : Prop :=
  ∀ p a b q : E, p ≠ 0 → a ≠ 0 → b ≠ 0 → q ≠ 0 →
    ⟪p, a⟫_ℝ = 0 → ⟪a, b⟫_ℝ = 0 → ⟪b, q⟫_ℝ = 0 →
    1 ≤ cosSq p q + cosSq p b + cosSq a q

/-! ### 2. When a base fits -/

/-- A base fits on `w₁, w₂, w₃`: there is a base `a, b, c` with `a ⟂ w₁`, `b ⟂ w₂`, `c ⟂ w₃`. -/
def Fits (w₁ w₂ w₃ : E) : Prop :=
  ∃ a b c : E, IsBase a b c ∧ ⟪a, w₁⟫_ℝ = 0 ∧ ⟪b, w₂⟫_ℝ = 0 ∧ ⟪c, w₃⟫_ℝ = 0

/-- **A base fits** (`baseFits`).  For unit vectors with inner products `x, y, z`: exactly if
`x² + y² + z² + 2xyz ≤ 1`.  (Changing the sign of a vector changes the sign of two of the three
inner products, so `xyz` depends only on the rays.  With `- 2xyz` the inequality holds for all unit
vectors: Gram determinant.)  No hypothesis that no two of the vectors are orthogonal. -/
def BaseFits : Prop :=
  ∀ w₁ w₂ w₃ : E, ‖w₁‖ = 1 → ‖w₂‖ = 1 → ‖w₃‖ = 1 →
    (Fits w₁ w₂ w₃ ↔ ⟪w₁, w₂⟫_ℝ ^ 2 + ⟪w₁, w₃⟫_ℝ ^ 2 + ⟪w₂, w₃⟫_ℝ ^ 2
      + 2 * (⟪w₁, w₂⟫_ℝ * ⟪w₁, w₃⟫_ℝ * ⟪w₂, w₃⟫_ℝ) ≤ 1)

/-- **The same with angles** (`baseFitsAngles`).  Signs chosen such that the three angles are acute:
a base fits exactly if the angles add up to at least 180 degrees. -/
def BaseFitsAngles : Prop :=
  ∀ w₁ w₂ w₃ : E, ‖w₁‖ = 1 → ‖w₂‖ = 1 → ‖w₃‖ = 1 →
    0 < ⟪w₁, w₂⟫_ℝ → 0 < ⟪w₁, w₃⟫_ℝ → 0 < ⟪w₂, w₃⟫_ℝ →
    (Fits w₁ w₂ w₃ ↔ Real.pi ≤ InnerProductGeometry.angle w₁ w₂ +
      InnerProductGeometry.angle w₁ w₃ + InnerProductGeometry.angle w₂ w₃)

/-- **Always, if the signs cannot be chosen so** (`baseFitsAlways`): the product of the inner
products is negative (or 0). -/
def BaseFitsAlways : Prop :=
  ∀ w₁ w₂ w₃ : E, ‖w₁‖ = 1 → ‖w₂‖ = 1 → ‖w₃‖ = 1 →
    ⟪w₁, w₂⟫_ℝ * ⟪w₁, w₃⟫_ℝ * ⟪w₂, w₃⟫_ℝ ≤ 0 → Fits w₁ w₂ w₃

/-! ### 3. Graphs in graph6 format, at most 62 vertices

First character: number of vertices + 63.  Every other character gives six binary digits (its code
- 63, highest digit first).  The digits stand for the pairs 01, 02, 12, 03, 13, 23, 04, ...:
the pair `i < j` has place `j (j - 1) / 2 + i`, counted from 0. -/

/-- The number of vertices. -/
def g6Order (s : String) : ℕ := (s.toList.headD '?').toNat - 63

/-- All digits after the first character, read as one binary number. -/
def g6Bits (s : String) : ℕ := s.toList.tail.foldl (fun k ch => 64 * k + (ch.toNat - 63)) 0

/-- The number of those digits. -/
def g6Len (s : String) : ℕ := 6 * s.toList.tail.length

/-- The digit at place `p`, counted from the front, of a binary number `bits` of `len` digits. -/
def bitAt (len bits p : ℕ) : Bool := decide (p < len) && bits.testBit (len - 1 - p)

/-- The place of the pair `i < j`. -/
def place (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

/-- The graph of a graph6 string. -/
def g6Graph (s : String) : SimpleGraph (Fin (g6Order s)) where
  Adj v w := v ≠ w ∧
    bitAt (g6Len s) (g6Bits s) (place (min v.val w.val) (max v.val w.val)) = true
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [min_comm, max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph of the string has no embedding: there are no nonzero vectors of ℝ³ on different
lines, one for every vertex, with joined vertices orthogonal. -/
def NotEmbeddable (s : String) : Prop :=
  ¬∃ x : Fin (g6Order s) → E, IsEmbedding (g6Graph s) x

/-- Stronger: not even if different vertices may get the same line. -/
def NoRays (s : String) : Prop :=
  ¬∃ x : Fin (g6Order s) → E, (∀ v, x v ≠ 0) ∧ ∀ v w, (g6Graph s).Adj v w → ⟪x v, x w⟫_ℝ = 0

end ThreeSquares
