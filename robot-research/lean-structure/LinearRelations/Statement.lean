import RealEmbeddings.Statement
import RealEmbeddings.Minimum
import OneCut.Statement
import BowTies.Statement

/-!
# A linear relation on every ray leaves only square roots: definitions (math-model 049h)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From `lean-rules`: `E` (Euclidean 3-space), `IsKS x` (the vectors `x v` are a Kochen-Specker system), `IsSmallestKS x`
(one with the least number of rays), `orthGraph x` (all right angles).  From `RealEmbeddings`: `Assignment x y` (nonzero
vectors `y` with all right angles of `x`; labels may fall together).  From `OneCut`: `RayCritical x` (no colouring,
but one as soon as any one ray is deleted).  From `BowTies`: `IsRays`, `Orth`, `IsColouring`.  From `CosineField`:
`cosSq`, `cosField`.

`K` is a subfield of the real numbers and `b` is any basis of `E`.  The *coordinates* of a vector are those in the basis
`b`.  The matrix `D` of the text is the matrix of the inner products `⟪b i, b j⟫`; `GramIn K b` says that it has entries in `K`.
Every positive definite symmetric `D` is of this form.  For an orthonormal `b` it is the unit matrix.
-/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace LinearRelations

variable {V : Type}

/-! ### Rays and planes over `K` -/

/-- The matrix `D` of the inner products of the basis has its entries in `K`. -/
def GramIn (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) : Prop := ∀ i j, ⟪b i, b j⟫_ℝ ∈ K

/-- A **`K`-ray**: a nonzero vector with a nonzero multiple that has all coordinates in `K`. -/
def IsKRay (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (p : E) : Prop :=
  p ≠ 0 ∧ ∃ r : ℝ, r ≠ 0 ∧ ∀ i, r * b.repr p i ∈ K

/-- `p` lies on some **`K`-plane**: its coordinates satisfy a linear relation with coefficients in `K`, not all 0.
(`onKPlane_iff`: the same as a right angle with some `K`-ray, which need not belong to the system.) -/
def OnKPlane (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (p : E) : Prop :=
  ∃ a : Fin 3 → ℝ, (∀ i, a i ∈ K) ∧ a ≠ 0 ∧ ∑ i, a i * b.repr p i = 0

/-- `K(p)`: the field generated over `K` by the ratios of the coordinates of `p` (its projective coordinates). -/
noncomputable def rayField (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (p : E) : Subfield ℝ :=
  Subfield.closure ((K : Set ℝ) ∪ {r | ∃ i j, r = b.repr p i / b.repr p j})

/-- The field generated over `K` by the projective coordinates of all rays of `x`. -/
noncomputable def allField (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (x : V → E) : Subfield ℝ :=
  Subfield.closure ((K : Set ℝ) ∪ {r | ∃ v i j, r = b.repr (x v) i / b.repr (x v) j})

/-- `K(√d : d ∈ D)`.  With `D` a set of nonnegative numbers of `K`: a real multiquadratic extension. -/
noncomputable def rootsField (K : Subfield ℝ) (D : Set ℝ) : Subfield ℝ :=
  Subfield.closure ((K : Set ℝ) ∪ Real.sqrt '' D)

/-- `F` is multiquadratic over `K`, with real square roots of finitely many positive elements of `K`.  (Over `ℚ` such a
field is totally real.) -/
def Multiquadratic (K F : Subfield ℝ) : Prop :=
  ∃ D : Set ℝ, D.Finite ∧ (∀ d ∈ D, 0 < d ∧ d ∈ K) ∧ F = rootsField K D

/-! ### Components -/

/-- The labels of the `K`-rays of `x`. -/
def kRays (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (x : V → E) : Set V := {v | IsKRay K b (x v)}

/-- The connected component of `v` in the graph of the right angles between the rays *outside* `S` (empty for `v` in
`S`). -/
def component (x : V → E) (S : Set V) (v : V) : Set V :=
  {w | ∃ (hv : v ∈ Sᶜ) (hw : w ∈ Sᶜ), ((orthGraph x).induce Sᶜ).Reachable ⟨v, hv⟩ ⟨w, hw⟩}

/-- No two labels ever fall together: every assignment of nonzero vectors that keeps the right angles of `x` has
its vectors on different lines.  True for a smallest Kochen-Specker system (`RealEmbeddings.Assignment.injective`). -/
def NoCollision (x : V → E) : Prop :=
  ∀ y : V → E, RealEmbeddings.Assignment x y → ∀ v w, v ≠ w → ∀ r : ℝ, y w ≠ r • y v

/-! ### Known rays that meet every base -/

/-- `S` meets every base of `x`. -/
def MeetsBases (x : V → E) (S : Set V) : Prop :=
  ∀ a b c, (orthGraph x).Adj a b → (orthGraph x).Adj a c → (orthGraph x).Adj b c → a ∈ S ∨ b ∈ S ∨ c ∈ S

/-- Every ray outside `S` is at a right angle to at most one ray of `S`. -/
def OneInside (x : V → E) (S : Set V) : Prop :=
  ∀ v ∉ S, ∀ a ∈ S, ∀ b ∈ S, (orthGraph x).Adj v a → (orthGraph x).Adj v b → a = b

/-- **What is used of 051e**, and the only place where a computer search enters: a ray that is 0 in every colouring of a
finite set of rays needs a set of at least twenty rays, and with exactly twenty it lies in no base.  Here it is
only ever a hypothesis; it follows from the three searches of `ThreeOnAPlane` (`forcedZeroRule_of_searches`). -/
def ForcedZeroRule : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (v : Y), IsRays y → (∀ c, IsColouring y Set.univ c → v ∉ c) →
    20 ≤ Fintype.card Y ∧ (Fintype.card Y = 20 → ∀ a b, Orth y v a → Orth y v b → ¬Orth y a b)

/-! ### Squared cosines (section 4) -/

/-- `K = ℚ(c(y,z) : y, z in Y)`: the field generated by the squared cosines between the rays of `Y`. -/
noncomputable def partField (x : V → E) (Y : Set V) : Subfield ℝ :=
  Subfield.closure {r | ∃ v ∈ Y, ∃ w ∈ Y, r = CosineField.cosSq (x v) (x w)}

/-- What section 4 asks of `Y`: it contains a base `a`, in each coordinate plane of this base a ray `h i` that is not an
axis, and a ray `u` with three nonzero coordinates. -/
structure Frame (x : V → E) (Y : Set V) where
  sk : CosineField.Skeleton x
  a_mem : ∀ i, sk.a i ∈ Y
  h_mem : ∀ i, sk.h i ∈ Y
  u_mem : sk.u ∈ Y

end LinearRelations
