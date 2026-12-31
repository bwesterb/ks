import TwoBaseMatrix.Statement
import NoMatchingPartition.Statement
import LinearRelations.Statement
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Repeated supports at two bases: definitions (math-model 049zl and 049zk)

Definitions only.  Theorems: `Test.lean` (049zl, sections 1 and 2), `Field.lean` (049zl, section 3), `YuOh.lean` (049zl, section 4), `Conics.lean`, `Seven.lean` (049zk, sections
2 to 4); controls: `Examples.lean`; list of the axioms used: `Ax.lean`.

The contact problem of 049zl is `Blocks p q p t` of `ForcedProjections`: bases `(x,u,v)`, `(y,w,z)` of nonzero vectors with `x ⟂ y`, `p ⟂ u`,
`q ⟂ v`, `p ⟂ w`, `t ⟂ z`; coincidences of rays are allowed.  From `TwoBaseMatrix`: `vol` (determinant) and
`r p q t = det(p,q,t) / (2 √((p·q)(p·t)(q·t)))`, the number `R` of the text.  From `NoMatchingPartition`: `ContactPartition` (a set `S` and two
bases with one contact each for `u, v, w, z`, the contacts possibly repeated: the exception of 049zk) and `RayCritical`.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations FourAngles ForcedProjections TwoBaseMatrix

namespace RepeatedSupports

/-- `η = √(C / (A B))` with `A = p·q`, `B = p·t`, `C = q·t`, for a unit vector `p`; for other lengths of `p` with the factor `p·p`, which makes it
independent of all lengths. -/
noncomputable def eta (p q t : E) : ℝ := √(⟪p, p⟫_ℝ * ⟪q, t⟫_ℝ / (⟪p, q⟫_ℝ * ⟪p, t⟫_ℝ))

/-- The left side of (1): `η² + 6 √3 |R|`. -/
noncomputable def lhs (p q t : E) : ℝ := eta p q t ^ 2 + 6 * √3 * |r p q t|

/-- `f 0, g 0` lie on the rays of `X`, `Y`. -/
def OnPair (X Y : E) (f g : Fin 3 → E) : Prop := (∃ c : ℝ, f 0 = c • X) ∧ ∃ c : ℝ, g 0 = c • Y

/-- The thirteen rays of Yu and Oh: three axes, six face diagonals, four body diagonals. -/
def yuOh : Fin 13 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1, -1], ![1, 0, 1], ![1, 0, -1], ![1, 1, 0], ![1, -1, 0],
    ![1, 1, 1], ![-1, 1, 1], ![1, -1, 1], ![1, 1, -1]]

/-- The vector with these integer coordinates. -/
noncomputable def real3 (a : Fin 3 → ℤ) : E := !₂[(a 0 : ℝ), (a 1 : ℝ), (a 2 : ℝ)]

/-- `k` finds in `x` the thirteen rays of Yu and Oh, turned by the orthogonal map `U`. -/
def Copy {V : Type} (x : V → E) (k : Fin 13 → V) (U : E ≃ₗᵢ[ℝ] E) : Prop := ∀ i, ∃ r : ℝ, x (k i) = r • U (real3 (yuOh i))

/-! ### Placements over a field (049zl, section 3); `Placement`, `Isolated`, `Near` are those of `FourAngles` -/

namespace Field

/-- `p, q` neither parallel nor orthogonal, and so for `s, t`.  Coincidences between the pairs are allowed. -/
structure Loose (p q s t : E) : Prop where
  pq : ⟪p, q⟫_ℝ ≠ 0
  st : ⟪s, t⟫_ℝ ≠ 0
  pq' : Different p q
  st' : Different s t

/-- The bridge directions of this placement are not on the lines of their supports. -/
def Away (p q s t : E) (F G : Fin 3 → E) : Prop := Different p (F 0) ∧ Different q (F 0) ∧ Different s (G 0) ∧ Different t (G 0)

end Field

/-! ### Seven outsiders (049zk, sections 2 and 3) -/

/-- **Degree at most `n` over `K`**: all rays `y i` are rays over one field between `K` and the real numbers, of degree at most `n` over `K`
(coordinates in the basis `b`). -/
def DegreeAtMost {ι : Type} (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (n : ℕ) (y : ι → E) : Prop :=
  ∃ L : IntermediateField K ℝ, FiniteDimensional K L ∧ Module.finrank K L ≤ n ∧ ∀ i, IsKRay L.toSubfield b (y i)

/-- The same rays, label by label. -/
def SameLabelled {ι : Type} (y y' : ι → E) : Prop := ∀ i, ∃ c : ℝ, y' i = c • y i

/-- **Case A, a triangle at a pentagon.**  Triangle 236; further edges 05, 06, 14, 16, 45; supports `p` on 0, 5, `q` on 1, 4, `r` on 2, `t` on
3.  The seven are nonzero and lie on no line of a support. -/
structure CaseA (p q r t : E) (y : Fin 7 → E) : Prop where
  ne : ∀ i, y i ≠ 0
  away : ∀ i, Different p (y i) ∧ Different q (y i) ∧ Different r (y i) ∧ Different t (y i)
  e23 : ⟪y 2, y 3⟫_ℝ = 0
  e26 : ⟪y 2, y 6⟫_ℝ = 0
  e36 : ⟪y 3, y 6⟫_ℝ = 0
  e05 : ⟪y 0, y 5⟫_ℝ = 0
  e06 : ⟪y 0, y 6⟫_ℝ = 0
  e14 : ⟪y 1, y 4⟫_ℝ = 0
  e16 : ⟪y 1, y 6⟫_ℝ = 0
  e45 : ⟪y 4, y 5⟫_ℝ = 0
  p0 : ⟪y 0, p⟫_ℝ = 0
  p5 : ⟪y 5, p⟫_ℝ = 0
  q1 : ⟪y 1, q⟫_ℝ = 0
  q4 : ⟪y 4, q⟫_ℝ = 0
  r2 : ⟪y 2, r⟫_ℝ = 0
  t3 : ⟪y 3, t⟫_ℝ = 0

/-- **Case B, two triangles and a matched pair.**  Triangles 056 and 146; further edges 23, 25, 34; supports `p` on 0, `q` on 1, `r` on 2, 3,
`s` on 6.  The seven are nonzero and lie on no line of a support. -/
structure CaseB (p q r s : E) (y : Fin 7 → E) : Prop where
  ne : ∀ i, y i ≠ 0
  away : ∀ i, Different p (y i) ∧ Different q (y i) ∧ Different r (y i) ∧ Different s (y i)
  e05 : ⟪y 0, y 5⟫_ℝ = 0
  e06 : ⟪y 0, y 6⟫_ℝ = 0
  e56 : ⟪y 5, y 6⟫_ℝ = 0
  e14 : ⟪y 1, y 4⟫_ℝ = 0
  e16 : ⟪y 1, y 6⟫_ℝ = 0
  e46 : ⟪y 4, y 6⟫_ℝ = 0
  e23 : ⟪y 2, y 3⟫_ℝ = 0
  e25 : ⟪y 2, y 5⟫_ℝ = 0
  e34 : ⟪y 3, y 4⟫_ℝ = 0
  p0 : ⟪y 0, p⟫_ℝ = 0
  q1 : ⟪y 1, q⟫_ℝ = 0
  r2 : ⟪y 2, r⟫_ℝ = 0
  r3 : ⟪y 3, r⟫_ℝ = 0
  s6 : ⟪y 6, s⟫_ℝ = 0

end RepeatedSupports
