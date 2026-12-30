import Linear.Statement
import Mathlib.Analysis.Convex.Topology

/-!
# Rings of five right angles: definitions and statements

Source: math-model 001 (algebra of the pentagon), 005 (convex hull), 010 and 010b (two rings with a common
diagonal).  Only definitions and statements here.

Five rays `r 0, …, r 4` of real 3-space, each orthogonal to the next, cyclically.  Indices are in `Fin 5`,
so they are counted modulo 5: `i + 4` is `i - 1` and `i + 3` is `i - 2`.
`csq v w` (from `Interval/Statement.lean`) is `cos²` of the angle of the lines of `v` and `w`.
-/

open scoped InnerProductSpace

namespace Pentagon

open TriangleRules Interval

/-- Five nonzero vectors, each orthogonal to the next, cyclically.  Rays may coincide. -/
structure IsRing (r : Fin 5 → E) : Prop where
  ne_zero : ∀ i, r i ≠ 0
  orth : ∀ i, ⟪r i, r (i + 1)⟫_ℝ = 0

/-- No two of the five vectors lie on one line. -/
def Distinct (r : Fin 5 → E) : Prop := ∀ i j, i ≠ j → ∀ t : ℝ, r j ≠ t • r i

/-- The five squared diagonals: `diag r i` is `cos²` of the angle between the two neighbours of `r i`. -/
noncomputable def diag (r : Fin 5 → E) (i : Fin 5) : ℝ := csq (r (i + 4)) (r (i + 1))

/-- `D = 2 - S`, where `S` is the sum of the five numbers. -/
def defect (x : Fin 5 → ℝ) : ℝ := 2 - ∑ i, x i

/-- `w i = 1 - x (i-1) - x (i+1) - D`. -/
def wt (x : Fin 5 → ℝ) (i : Fin 5) : ℝ := 1 - x (i + 4) - x (i + 1) - defect x

/-- `H(x) = x (1 - √x) / (1 + √x)`. -/
noncomputable def H (x : ℝ) : ℝ := x * (1 - √x) / (1 + √x)

/-! ### 001: the algebra of one ring -/

/-- 001: `x i = (1 - x (i-2)) (1 - x (i+2))`. -/
def FourInARow : Prop := ∀ r, IsRing r → ∀ i,
  diag r i = (1 - diag r (i + 3)) * (1 - diag r (i + 2))

/-- 001: `2 - S = x i (1 - x (i-1) - x (i+1)) = ∏ (1 - x j)`. -/
def Product : Prop := ∀ r, IsRing r → ∀ i,
  defect (diag r) = diag r i * (1 - diag r (i + 4) - diag r (i + 1)) ∧
  defect (diag r) = ∏ j, (1 - diag r j)

/-- 001: `2 - S ≤ H(x i)` for each diagonal. -/
def DefectLe : Prop := ∀ r, IsRing r → ∀ i, defect (diag r) ≤ H (diag r i)

/-- 001, when equality holds: for `0 < x i < 1` exactly when `x (i-2) = x (i+2)`. -/
def DefectEq : Prop := ∀ r, IsRing r → ∀ i, 0 < diag r i → diag r i < 1 →
  (defect (diag r) = H (diag r i) ↔ diag r (i + 3) = diag r (i + 2))

/-- 001: the tangent of `H` at `t²`, `0 ≤ t ≤ 1`; rational for rational `t`. -/
def TangentH : Prop := ∀ r, IsRing r → ∀ i, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
  2 - t ^ 2 * (1 - t) / (1 + t) - (1 - t - t ^ 2) / (1 + t) ^ 2 * (diag r i - t ^ 2) ≤ ∑ j, diag r j

/-- 001: `4 S ≥ 7 + x` and `S ≥ 2 - x` for each diagonal. -/
def TwoTangents : Prop := ∀ r, IsRing r → ∀ i,
  7 + diag r i ≤ 4 * ∑ j, diag r j ∧ 2 - diag r i ≤ ∑ j, diag r j

/-- 001: `S ≥ 5 (3 - √5) / 2`, and this is the least value, taken by a ring of five different rays. -/
def LeastSum : Prop :=
  IsLeast {S | ∃ r, IsRing r ∧ Distinct r ∧ S = ∑ j, diag r j} (5 * ((3 - √5) / 2)) ∧
  ∀ r, IsRing r → 5 * ((3 - √5) / 2) ≤ ∑ j, diag r j

/-! ### 005: all linear inequalities of one ring -/

/-- The diagonals of all rings of five different rays. -/
def genuine : Set (Fin 5 → ℝ) := {x | ∃ r, IsRing r ∧ Distinct r ∧ diag r = x}

/-- The diagonals of all rings, coinciding rays allowed. -/
def folded : Set (Fin 5 → ℝ) := {x | ∃ r, IsRing r ∧ diag r = x}

/-- 005: the surface.  `z i = (1 - x i) / x i` runs through
`(p, q, (1+q)/p, (1+p+q)/(pq), (1+p)/q)`, `p, q > 0`. -/
noncomputable def surf (p q : ℝ) : Fin 5 → ℝ :=
  ![p, q, (1 + q) / p, (1 + p + q) / (p * q), (1 + p) / q]

/-- 005: the genuine rings are exactly the points `x i = 1 / (1 + z i)`, `z` on the surface. -/
def Param : Prop :=
  genuine = {x | ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ ∀ i, x i = 1 / (1 + surf p q i)}

/-- 005: `F(p, q) = 1/p + 1/q + 1/(pq)`. -/
noncomputable def F (p q : ℝ) : ℝ := 1 / p + 1 / q + 1 / (p * q)

/-- 005, the hull in the words of the text: `D ≥ 0`, all `w i ≥ 0`, and if `D > 0`, then with
`z i = w i / D`: all `z i > 0` and `z i ≥ F(z (i+2), z (i+3))`. -/
def hull : Set (Fin 5 → ℝ) :=
  {x | 0 ≤ defect x ∧ (∀ i, 0 ≤ wt x i) ∧ (0 < defect x → ∀ i, 0 < wt x i / defect x ∧
    F (wt x (i + 2) / defect x) (wt x (i + 3) / defect x) ≤ wt x i / defect x)}

/-- 005, necessity: the tangent at any `p, q > 0`, for every ring. -/
def Tangent : Prop := ∀ r, IsRing r → ∀ i, ∀ p q : ℝ, 0 < p → 0 < q →
  (2 / p + 2 / q + 3 / (p * q)) * defect (diag r) ≤
    wt (diag r) i + (1 + 1 / q) * wt (diag r) (i + 2) / p ^ 2 + (1 + 1 / p) * wt (diag r) (i + 3) / q ^ 2

/-- 005, the second family (`z i · z (i+2) ≥ 1`), for every ring and every `t > 0`. -/
def Tangent2 : Prop := ∀ r, IsRing r → ∀ i, ∀ t : ℝ, 0 < t →
  2 * t * defect (diag r) ≤ wt (diag r) i + t ^ 2 * wt (diag r) (i + 2)

/-- **005, the hull theorem.** -/
def HullTheorem : Prop := closure (convexHull ℝ genuine) = hull

/-- 005 with coinciding rays allowed: no closure is needed. -/
def HullFolded : Prop := convexHull ℝ folded = hull

/-- The same set without division: ten linear conditions are replaced by six, and five of degree 3. -/
def HullPoly : Prop := hull = {x | 0 ≤ defect x ∧ (∀ i, 0 ≤ wt x i) ∧ ∀ i,
  defect x ^ 2 * (defect x + wt x (i + 2) + wt x (i + 3)) ≤ wt x i * wt x (i + 2) * wt x (i + 3)}

/-- 005, "when all rays must stay distinct": the convex hull of the genuine rings, not closed, is the
strict interior together with the genuine rings themselves. -/
def HullOpen : Prop := convexHull ℝ genuine = genuine ∪ {x | 0 < defect x ∧ (∀ i, 0 < wt x i) ∧
  ∀ i, F (wt x (i + 2) / defect x) (wt x (i + 3) / defect x) < wt x i / defect x}

/-- 005, separation: a point with rational coordinates outside the hull breaks one of these inequalities with
rational `p, q, t > 0`; all of them hold for every ring (`Tangent`, `Tangent2`, and `0 ≤ D`, `0 ≤ w` in
`HullFolded`). -/
def Separation : Prop := ∀ x : Fin 5 → ℚ, (fun i => (x i : ℝ)) ∉ hull →
  let y : Fin 5 → ℝ := fun i => x i
  defect y < 0 ∨ (∃ i, wt y i < 0) ∨
  (∃ i, ∃ t : ℚ, 0 < t ∧ wt y i + t ^ 2 * wt y (i + 2) < 2 * t * defect y) ∨
  ∃ i, ∃ p q : ℚ, 0 < p ∧ 0 < q ∧
    wt y i + (1 + 1 / q) * wt y (i + 2) / p ^ 2 + (1 + 1 / p) * wt y (i + 3) / q ^ 2 <
      (2 / p + 2 / q + 3 / (p * q)) * defect y

/-! ### 010 and 010b: two rings with a common diagonal -/

/-- **010**: `a`, `b` two rings with `x 0` equal: `D(a) + w 0 (b) + w 2 (b) ≤ 1`. -/
def Overlap : Prop := ∀ a b, IsRing a → IsRing b → diag a 0 = diag b 0 →
  defect (diag a) + wt (diag b) 0 + wt (diag b) 2 ≤ 1

/-- **010b**: `4 D(a) + (29/8) D(b) + w 0 (b) + w 2 (b) ≤ 1`. -/
def StrongOverlap : Prop := ∀ a b, IsRing a → IsRing b → diag a 0 = diag b 0 →
  4 * defect (diag a) + 29 / 8 * defect (diag b) + wt (diag b) 0 + wt (diag b) 2 ≤ 1

/-- 010b, all numberings: the diagonals `i` of `a` and `j` of `b` are equal, `w (j+2)` or `w (j+3)`. -/
def StrongOverlapAll : Prop := ∀ a b, IsRing a → IsRing b → ∀ i j, diag a i = diag b j →
  4 * defect (diag a) + 29 / 8 * defect (diag b) + wt (diag b) j + wt (diag b) (j + 2) ≤ 1 ∧
  4 * defect (diag a) + 29 / 8 * defect (diag b) + wt (diag b) j + wt (diag b) (j + 3) ≤ 1

/-- 010b, sharpness: with 4 in front, 3.629 is too large for the second coefficient; and no first
coefficient above 4 is possible, even without the second term. -/
def StrongOverlapSharp : Prop :=
  (∃ a b, IsRing a ∧ Distinct a ∧ IsRing b ∧ Distinct b ∧ diag a 0 = diag b 0 ∧
    1 < 4 * defect (diag a) + 3629 / 1000 * defect (diag b) + wt (diag b) 0 + wt (diag b) 2) ∧
  ∀ c : ℝ, 4 < c → ∃ a b, IsRing a ∧ Distinct a ∧ IsRing b ∧ Distinct b ∧ diag a 0 = diag b 0 ∧
    1 < c * defect (diag a) + wt (diag b) 0 + wt (diag b) 2

end Pentagon
