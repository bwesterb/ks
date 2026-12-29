import Smallest.Reduction
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Balanced colourings, bases that hang on them, flexible by counting: definitions

Definitions only, no proofs.  `E` is `EuclideanSpace ℝ (Fin 3)`; `IsKS`, `HasKS` are those of
`lean-rules` (Smallest/Reduction.lean).  A finite set of rays is given by a family `x : V → E` of
nonzero vectors, no two on one line (`IsRays`); lengths do not matter.
-/

open scoped InnerProductSpace

namespace Balance

open TriangleRules

/-- Nonzero vectors, different indices on different lines (the first two fields of `IsKS`). -/
structure IsRays {V : Type} (x : V → E) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  not_parallel : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v

/-- `c` (the set of 1s) is a colouring: no two orthogonal rays in `c`, and every base of the set
(three pairwise orthogonal rays) has a ray in `c`. -/
structure Colouring {V : Type} (x : V → E) (c : Set V) : Prop where
  indep : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0
  meets : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 →
    ⟪x v, x w⟫_ℝ = 0 → u ∈ c ∨ v ∈ c ∨ w ∈ c

/-- `c` is balanced: there are weights `≥ 0` on its rays with `∑ w v vᵀ = I`.  The vectors need not
be unit vectors: rescaling a vector rescales its weight (`balanced_smul`). -/
def Balanced {V : Type} [Fintype V] (x : V → E) (c : Set V) : Prop :=
  ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v, v ∉ c → w v = 0) ∧
    ∑ v, w v • Matrix.vecMulVec (x v).ofLp (x v).ofLp = 1

/-- A base of `ℝ³`: three nonzero, pairwise orthogonal vectors. -/
structure IsBase (b : Fin 3 → E) : Prop where
  ne_zero : ∀ k, b k ≠ 0
  orth : ∀ k l, k ≠ l → ⟪b k, b l⟫_ℝ = 0

/-- The base `b` hangs on `c`: its three vectors are orthogonal to three rays `p`, `q`, `r` of `c`,
in this order. -/
def HangsOn {V : Type} (x : V → E) (c : Set V) (b : Fin 3 → E) : Prop :=
  ∃ p ∈ c, ∃ q ∈ c, ∃ r ∈ c, ⟪b 0, x p⟫_ℝ = 0 ∧ ⟪b 1, x q⟫_ℝ = 0 ∧ ⟪b 2, x r⟫_ℝ = 0

/-- `y` is the set `x` together with the bases `B i`, as a set of rays: every old ray is there with
its own vector, every vector of a base is there up to a factor, and there is nothing else.  A ray
of a base that lies on an old ray, or on a ray of another base, is not added again. -/
structure ExtendsBy {V W ι : Type} (x : V → E) (B : ι → Fin 3 → E) (y : W → E) : Prop where
  old : ∃ j : V ↪ W, ∀ v, y (j v) = x v
  bases : ∀ i k, ∃ w, ∃ r : ℝ, r ≠ 0 ∧ y w = r • B i k
  only : ∀ w, (∃ v, y w = x v) ∨ ∃ i k, y w = B i k

/-- A first-order motion of `x` that keeps the lengths and, for the joined pairs of `G`, the inner
products: velocities `d v` with `d v ⬝ x v = 0` and `d v ⬝ x w + x v ⬝ d w = 0`. -/
def IsMotion {V : Type} (G : SimpleGraph V) (x d : V → E) : Prop :=
  (∀ v, ⟪d v, x v⟫_ℝ = 0) ∧ ∀ v w, G.Adj v w → ⟪d v, x w⟫_ℝ + ⟪x v, d w⟫_ℝ = 0

/-- The velocities of a rotation about the origin: `d v = ω × x v` for one `ω`. -/
def IsRotation {V : Type} (x d : V → E) : Prop :=
  ∃ ω : Fin 3 → ℝ, ∀ v, (d v).ofLp = crossProduct ω (x v).ofLp

end Balance
