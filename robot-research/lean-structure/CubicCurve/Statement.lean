import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import TriangleRules.Statement

/-!
# A colouring of every zero frame of a four-point cubic: definitions

Text: 067f-colouring-the-cubic.md; for the cubics in space 067e-four-weights.md.  `ι` is the finite set of points (`Fin 4` in the text) with
weights `p`.  A function `f : ι → ℝ` with mean zero stands for a vector of the Euclidean space `H`,
with inner product `mean p (f * g)`.  A ray is a nonzero function up to a factor.

For a function `f` with value 1 at the base point `o` and a number `d`, put `F = f / d`.  The
quantities of the text are

* `d` lies above all other values of `f` and below 1: `Isolates o F`;
* `Φ(f) = ∑ pᵢ log |(d - fᵢ) / d|`: `potential p F`;
* `T(f)`, up to a factor: `partner F`;
* equation (1), the choice of `d`: `mean p (partner F) = 0`.
-/

open scoped InnerProductSpace
open TriangleRules (E)

namespace CubicCurve

variable {ι : Type*} [Fintype ι]

/-- The weighted mean `E f`. -/
def mean (p f : ι → ℝ) : ℝ := ∑ i, p i * f i

/-- Positive weights with sum one. -/
structure IsWeight (p : ι → ℝ) : Prop where
  pos : ∀ i, 0 < p i
  sum_one : ∑ i, p i = 1

/-- `F` is above 1 at the base point `o` and below 1 at all other points. -/
def Isolates (o : ι) (F : ι → ℝ) : Prop := 1 < F o ∧ ∀ i, i ≠ o → F i < 1

/-- The logarithmic potential `∑ pᵢ log |Fᵢ - 1|`. -/
noncomputable def potential (p F : ι → ℝ) : ℝ := ∑ i, p i * Real.log |F i - 1|

/-- The partner `F / (F - 1)`. -/
noncomputable def partner (F : ι → ℝ) : ι → ℝ := fun i => F i / (F i - 1)

/-- The ray of `f` lies strictly inside the curve: some multiple isolates `o` and has positive
potential. -/
def Inside (p : ι → ℝ) (o : ι) (f : ι → ℝ) : Prop :=
  ∃ t : ℝ, Isolates o (t • f) ∧ 0 < potential p (t • f)

/-- `F` is the representative of a ray on the curve: it isolates `o`, has potential zero, and its
partner has mean zero. -/
structure Boundary (p : ι → ℝ) (o : ι) (F : ι → ℝ) : Prop where
  isolates : Isolates o F
  potential_zero : potential p F = 0
  partner_mean : mean p (partner F) = 0

/-- The ray of `f` lies on the curve `Γ`. -/
def OnCurve (p : ι → ℝ) (o : ι) (f : ι → ℝ) : Prop := ∃ t : ℝ, Boundary p o (t • f)

/-- The choice between `F` and its partner: at the first point where `|F - 1|` is not 1, it is
larger than 1.  (For the partner `|F - 1|` is replaced by its inverse.) -/
def First [LinearOrder ι] (F : ι → ℝ) : Prop :=
  ∃ j, (∀ i, i < j → |F i - 1| = 1) ∧ 1 < |F j - 1|

/-- **The selection**: the rays strictly inside the curve, and on the curve the first of each two
partners. -/
def Selected [LinearOrder ι] (p : ι → ℝ) (o : ι) (f : ι → ℝ) : Prop :=
  Inside p o f ∨ ∃ t : ℝ, Boundary p o (t • f) ∧ First (t • f)

/-- `f, g, h` is an orthogonal basis of `H`: nonzero functions of mean zero, pairwise
orthogonal. -/
structure IsBase (p : ι → ℝ) (f g h : ι → ℝ) : Prop where
  ne_zero : f ≠ 0 ∧ g ≠ 0 ∧ h ≠ 0
  mean_zero : mean p f = 0 ∧ mean p g = 0 ∧ mean p h = 0
  orth : mean p (f * g) = 0 ∧ mean p (f * h) = 0 ∧ mean p (g * h) = 0

/-! ### Cubics in space -/

/-- `C` is a symmetric trilinear form on ℝ³ (a cubic, polarised). -/
structure IsCubic (C : E → E → E → ℝ) : Prop where
  add : ∀ x x' y z, C (x + x') y z = C x y z + C x' y z
  smul : ∀ (t : ℝ) x y z, C (t • x) y z = t * C x y z
  swap : ∀ x y z, C x y z = C y x z
  swap' : ∀ x y z, C x y z = C x z y

/-- The cubic is harmonic: the trace of `C(·, ·, z)` is 0. -/
def IsHarmonic (C : E → E → E → ℝ) : Prop :=
  ∀ z, ∑ i : Fin 3, C (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) z = 0

/-- `x` is special: `C` vanishes on every orthogonal frame through `x`. -/
def Special (C : E → E → E → ℝ) (x : E) : Prop :=
  ∀ y z, ⟪x, y⟫_ℝ = 0 → ⟪x, z⟫_ℝ = 0 → ⟪y, z⟫_ℝ = 0 → C x y z = 0

/-- The vectors `v S`, for the ten two-element subsets `S` of five symbols, form a Petersen graph:
perpendicular exactly when the subsets are disjoint.  (Then no `v S` is 0 and no two are
parallel.) -/
def IsPetersen (v : Finset (Fin 5) → E) : Prop :=
  ∀ S T : Finset (Fin 5), S.card = 2 → T.card = 2 → (⟪v S, v T⟫_ℝ = 0 ↔ Disjoint S T)

/-- `Φ` is an isometry of ℝ³ onto the space `H` of the weights `p`. -/
structure IsModel (p : Fin 4 → ℝ) (Φ : E →ₗ[ℝ] (Fin 4 → ℝ)) : Prop where
  weight : IsWeight p
  mean_zero : ∀ x, mean p (Φ x) = 0
  isometry : ∀ x y, mean p (Φ x * Φ y) = ⟪x, y⟫_ℝ
  onto : ∀ f, mean p f = 0 → ∃ x, Φ x = f

/-- The special direction `Aᵢ = 1ᵢ / pᵢ - 1`. -/
noncomputable def rayA (p : Fin 4 → ℝ) (i : Fin 4) : Fin 4 → ℝ := Pi.single i (1 / p i) - 1

/-- The special direction `Bᵢⱼ = 1ᵢ / pᵢ - 1ⱼ / pⱼ`. -/
noncomputable def rayB (p : Fin 4 → ℝ) (i j : Fin 4) : Fin 4 → ℝ :=
  Pi.single i (1 / p i) - Pi.single j (1 / p j)

end CubicCurve
