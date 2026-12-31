import LinearRelations.Statement

/-!
# One ray off the prescribed planes costs at most degree four: definitions (math-model 072d)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.

From `lean-rules`: `E` (Euclidean 3-space), `IsSmallestKS x` (a Kochen-Specker system with the least number of rays), `orthGraph x`
(all right angles of `x`).  From `RealEmbeddings`: `Assignment x y` (nonzero vectors `y` with all right angles of `x`; `y` may have more right
angles).  From `LinearRelations` (049h), for a subfield `K` of the real numbers and a basis `b` of `E`:

* `GramIn K b`: the inner products of the basis vectors, the metric, have values in `K`;
* `IsKRay K b p`: some nonzero multiple of `p ≠ 0` has all coordinates in `K`;
* `OnKPlane K b p`: the coordinates of `p` satisfy a linear equation with coefficients in `K`, not all 0;
* `kRays K b y`: the labels `v` for which `y v` is a `K`-ray;
* `component x S v`: the component of `v` in the graph of the right angles of `x` between the rays *outside* `S`;
* `rootsField K D = K(√d : d ∈ D)`; `allField K b x`: generated over `K` by the coordinate ratios of all rays.
-/

open scoped InnerProductSpace
open TriangleRules

namespace OneOffPlanes

variable {V : Type}

/-! ### Fields -/

/-- The field of the rays in `C`: generated over `K` by all ratios of two coordinates of one ray `y w`, `w` in `C`. -/
noncomputable def partField (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (y : V → E) (C : Set V) : Subfield ℝ :=
  Subfield.closure ((K : Set ℝ) ∪ {r | ∃ w ∈ C, ∃ i j, r = b.repr (y w) i / b.repr (y w) j})

/-- `u` is a root of a polynomial over `K`, not 0, of degree at most `n`. -/
def RootOfDegree (K : Subfield ℝ) (n : ℕ) (u : ℝ) : Prop :=
  ∃ p : Polynomial K, p ≠ 0 ∧ p.natDegree ≤ n ∧ Polynomial.aeval u p = 0

/-- `C` without `v` is connected by right angles between its own rays (none of them in `S`). -/
def ConnectedWithout (x : V → E) (S C : Set V) (v : V) : Prop :=
  ∀ w ∈ C, ∀ w' ∈ C, w ≠ v → w' ≠ v → w' ∈ LinearRelations.component x (S ∪ {v}) w

/-! ### Motions -/

/-- A continuous motion of the labelled right angles of `x` during the times `J`: `y t v` is the vector of the ray `v` at time `t`. -/
structure Motion (x : V → E) (J : Set ℝ) (y : ℝ → V → E) : Prop where
  cont : ∀ v, ContinuousOn (fun t => y t v) J
  placed : ∀ t ∈ J, RealEmbeddings.Assignment x (y t)

/-- The labels whose direction is the same at all times of `J`. -/
def stationary (y : ℝ → V → E) (J : Set ℝ) : Set V := {v | ∀ s ∈ J, ∀ t ∈ J, ∃ r : ℝ, y t v = r • y s v}

/-- The trajectory of `v` during `J` lies in no fixed plane.  (`escapes_iff_span`: it spans the space.) -/
def Escapes (y : ℝ → V → E) (J : Set ℝ) (v : V) : Prop := ∀ n : E, n ≠ 0 → ∃ t ∈ J, ⟪n, y t v⟫_ℝ ≠ 0

end OneOffPlanes
