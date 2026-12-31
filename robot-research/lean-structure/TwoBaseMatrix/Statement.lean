import ForcedProjections.Statement
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# A four by four matrix test for two bases at four directions: definitions (math-model 057zzz)

Definitions only.  Theorems: `Forms.lean` (two quadratic forms), `Minors.lean`, `Param.lean`, `Main.lean`; controls: `Examples.lean`;
list of the axioms used: `Ax.lean`.

From `ForcedProjections`: `Blocks p q s t` (two bases `(x,u,v)`, `(y,w,z)` of nonzero vectors with `x ⟂ y`, `p ⟂ u`, `q ⟂ v`, `s ⟂ w`, `t ⟂ z`
exist; coincidences of rays are allowed) and `root a b c d = √((a·b)(c·d))`: so `X = root p q s t`, `Y = root p s q t`, `Z = root p t q s`.
From `FourAngles`: `Different p q` (not on one line).  From `ThreeSquares`: the cross product `cr`.
-/

open scoped InnerProductSpace Matrix
open TriangleRules ThreeSquares FourAngles ForcedProjections

namespace TwoBaseMatrix

/-- Four rays with all six inner products positive; `p, q` are different rays and `s, t` are.  (Any lengths; not assumed coplanar;
`p` and `s`, for example, may agree.) -/
structure Oriented (p q s t : E) : Prop where
  pos : 0 < ⟪p, q⟫_ℝ ∧ 0 < ⟪s, t⟫_ℝ ∧ 0 < ⟪p, s⟫_ℝ ∧ 0 < ⟪p, t⟫_ℝ ∧ 0 < ⟪q, s⟫_ℝ ∧ 0 < ⟪q, t⟫_ℝ
  pq : Different p q
  st : Different s t

/-- The determinant of three vectors. -/
noncomputable def vol (a b c : E) : ℝ := Matrix.det !![a 0, a 1, a 2; b 0, b 1, b 2; c 0, c 1, c 2]

/-- `r(i,j,k) = det(i,j,k) / (2 √(ij · ik · jk))`. -/
noncomputable def r (a b c : E) : ℝ := vol a b c / (2 * √(⟪a, b⟫_ℝ * ⟪a, c⟫_ℝ * ⟪b, c⟫_ℝ))

/-- **The matrix of the text.** -/
noncomputable def H (p q s t : E) (L M : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, r p s t, r p q s, L;
     r p s t, 1, M, r p q t;
     r p q s, M, 1, r q s t;
     L, r p q t, r q s t, 1]

/-- Condition (1) on `L, M`. -/
def Balanced (p q s t : E) (L M : ℝ) : Prop :=
  root p s q t * L + root p t q s * M = (root p s q t ^ 2 - root p t q s ^ 2) / (2 * root p q s t)

/-- The value `vᵀ A v`. -/
def form {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := v ⬝ᵥ A *ᵥ v

/-- The unit sphere. -/
def sphere (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {v | v ⬝ᵥ v = 1}

/-- The least value of `vᵀ A v` on the unit sphere, that is the smallest eigenvalue of a symmetric `A`. -/
noncomputable def least {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ := sInf (form A '' sphere ι)

/-- `(p·p)(q·q) - (p·q)²`. -/
noncomputable def gram (p q : E) : ℝ := ⟪p, p⟫_ℝ * ⟪q, q⟫_ℝ - ⟪p, q⟫_ℝ ^ 2

/-- The vector `x` of section 4: `(p·q)(n·n) a² p + W b² q + W ab n`, for a normal `n` of `p, q`. -/
noncomputable def ray (p q n : E) (a b : ℝ) : E :=
  (⟪p, q⟫_ℝ * ⟪n, n⟫_ℝ * a ^ 2) • p + (gram p q * b ^ 2) • q + (gram p q * (a * b)) • n

/-- A symmetric matrix of the form `x · y`, with `x = α a² p + β b² q + γ ab n`, `y = α' c² s + β' d² t + γ' cd m`, in the coordinates
`(ac, ad, bc, bd)`; the number `k` divides the `abcd` term. -/
noncomputable def gen (α β γ α' β' γ' : ℝ) (p q n s t m : E) (k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![α * α' * ⟪p, s⟫_ℝ, α * γ' * ⟪p, m⟫_ℝ / 2, γ * α' * ⟪n, s⟫_ℝ / 2, k;
     α * γ' * ⟪p, m⟫_ℝ / 2, α * β' * ⟪p, t⟫_ℝ, γ * γ' * ⟪n, m⟫_ℝ / 2 - k, γ * β' * ⟪n, t⟫_ℝ / 2;
     γ * α' * ⟪n, s⟫_ℝ / 2, γ * γ' * ⟪n, m⟫_ℝ / 2 - k, β * α' * ⟪q, s⟫_ℝ, β * γ' * ⟪q, m⟫_ℝ / 2;
     k, γ * β' * ⟪n, t⟫_ℝ / 2, β * γ' * ⟪q, m⟫_ℝ / 2, β * β' * ⟪q, t⟫_ℝ]

/-- **The matrix of section 4**: `ray p q n a b · ray s t m c d`. -/
noncomputable def fieldMatrix (p q n s t m : E) (k : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  gen (⟪p, q⟫_ℝ * ⟪n, n⟫_ℝ) (gram p q) (gram p q) (⟪s, t⟫_ℝ * ⟪m, m⟫_ℝ) (gram s t) (gram s t) p q n s t m k

/-- All four leading principal minors are positive. -/
def MinorsPos (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  0 < A 0 0 ∧ 0 < (A.submatrix ![0, 1] ![0, 1]).det ∧ 0 < (A.submatrix ![0, 1, 2] ![0, 1, 2]).det ∧ 0 < A.det

end TwoBaseMatrix
