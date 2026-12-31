import Mathlib
import ThreeSquares.Space
import OneFailure.Statement
import OneCut.Statement
import CosineField.General

/-!
# A Ramsey test for the angle field: definitions (math-model 078)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x`, `IsSmallestKS x` (`lean-rules`); `OneCut.RayCritical x` (a Kochen-Specker system without superfluous ray);
`OneFailure.Base G a b c` (three pairwise joined points); `CosineField.cosField x = F` (all squared cosines); `ThreeSquares.cr` (the cross product).
A *derivation* `D : Derivation ℚ ℝ ℝ` is an additive map `ℝ → ℝ` with `D (ab) = a D b + b D a`; nothing about continuity.
-/

open scoped InnerProductSpace TensorProduct
open TriangleRules ThreeSquares

namespace RamseyTest

/-! ### Euclidean Ramsey sets -/

/-- The placement `b` in dimension `m` has the distances of `a` (a congruent copy). -/
def Congruent {ι : Type*} {d m : ℕ} (a : ι → EuclideanSpace ℝ (Fin d)) (b : ι → EuclideanSpace ℝ (Fin m)) : Prop := ∀ i j, dist (b i) (b j) = dist (a i) (a j)

/-- The points `a i` are **Euclidean Ramsey**: for every number `r ≥ 2` of colours there is a dimension `m ≥ 1` in which every colouring has a congruent copy in one colour. -/
def Ramsey {ι : Type*} {d : ℕ} (a : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ m : ℕ, 1 ≤ m ∧ ∀ c : EuclideanSpace ℝ (Fin m) → Fin r, ∃ b : ι → EuclideanSpace ℝ (Fin m), Congruent a b ∧ ∃ k, ∀ i, c (b i) = k

/-- The same for a set of points. -/
def RamseySet {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) : Prop := Ramsey (Subtype.val : P → EuclideanSpace ℝ (Fin d))

/-! ### The colouring (section 3) -/

/-- `|Dz|²`: the derivation applied to every coordinate. -/
noncomputable def speed {κ : Type*} [Fintype κ] (D : Derivation ℚ ℝ ℝ) (z : EuclideanSpace ℝ κ) : ℝ := ∑ k, D (z k) ^ 2

/-- **Conditions (5) and (6)** for points `x i` with weights `w i`, in any dimension: `Σw = 0`, `Σw x = 0`, `Σw Dx = 0`, `Σw x xᵀ = 0`, the antisymmetric part of `Σw x (Dx)ᵀ` is 0,
and `Σw |Dx|² = 1`. -/
structure Weights {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Derivation ℚ ℝ ℝ) (x : ι → EuclideanSpace ℝ κ) (w : ι → ℝ) : Prop where
  total : ∑ i, w i = 0
  first : ∀ k, ∑ i, w i * x i k = 0
  velocity : ∀ k, ∑ i, w i * D (x i k) = 0
  second : ∀ k l, ∑ i, w i * (x i k * x i l) = 0
  cross : ∀ k l, ∑ i, w i * (x i k * D (x i l) - x i l * D (x i k)) = 0
  one : ∑ i, w i * speed D (x i) = 1

/-- **The colour of a point `z`**, in every dimension the same rule: for each `i` the number `w i |Dz|²` modulo 2, as one of `2s` equal half-open intervals; `s` is the number of points. -/
noncomputable def colour {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Derivation ℚ ℝ ℝ) (w : ι → ℝ) (z : EuclideanSpace ℝ κ) (i : ι) : ℤ :=
  ⌊Fintype.card ι * (w i * speed D z)⌋ % (2 * Fintype.card ι)

/-! ### The common fit (sections 1 and 2) -/

/-- `Dx`, coordinate by coordinate. -/
noncomputable def dv (D : Derivation ℚ ℝ ℝ) (p : E) : E := !₂[D (p 0), D (p 1), D (p 2)]

/-- **Equation (1)** at `p`: `|Dp|² = pᵀHp + 2 b·(p × Dp)`. -/
def Fit (D : Derivation ℚ ℝ ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) (b p : E) : Prop :=
  ⟪dv D p, dv D p⟫_ℝ = ∑ i, ∑ j, H i j * p i * p j + 2 * ⟪b, cr p (dv D p)⟫_ℝ

variable {V : Type}

/-- `v` is in only one base. -/
def Private (x : V → E) (v : V) : Prop := ∀ a b c d, OneFailure.Base (orthGraph x) v a b → OneFailure.Base (orthGraph x) v c d → c = a ∨ c = b

/-- **The choice for section 1**: every ray in only one base has a neighbour `f v` that is not in a base with it. -/
def Choice (x : V → E) (f : V → V) : Prop := ∀ v, Private x v → (orthGraph x).Adj v (f v) ∧ ∀ a, ¬OneFailure.Base (orthGraph x) v (f v) a

/-- **The point set `Y`**: both unit vectors on every ray, and both on the common perpendicular of `v` and `f v` for each ray in only one base. -/
def pointsY (x : V → E) (f : V → V) : Set E := {p | (∃ v, p = x v ∨ p = -x v) ∨ ∃ v, Private x v ∧ (p = cr (x v) (x (f v)) ∨ p = -cr (x v) (x (f v)))}

/-- **The point set of section 5**: both unit vectors on every ray, and for each right angle both on one of its bisectors `(x + s y)/√2`, `s = ±1` chosen by `f`. -/
def pointsZ (x : V → E) (f : V → V → ℝ) : Set E :=
  {p | (∃ v, p = x v ∨ p = -x v) ∨ ∃ v w, (orthGraph x).Adj v w ∧ (p = (√2)⁻¹ • (x v + f v w • x w) ∨ p = -((√2)⁻¹ • (x v + f v w • x w)))}

/-- **The rank theorem of 072b, a hypothesis here** (partly by computer in the text), for derivations of `ℝ`: a ray-critical system of at most 31 rays, with a unit vector on each ray; if `D`
changes some entry of the signed Gram matrix, then the matrix of the `D (x v · x w)` has rank six. -/
def RankSix : Prop :=
  ∀ (V : Type) [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 31 → (∀ v, ‖x v‖ = 1) → ∀ D : Derivation ℚ ℝ ℝ, (∃ v w, D ⟪x v, x w⟫_ℝ ≠ 0) →
    (Matrix.of fun v w => D ⟪x v, x w⟫_ℝ).rank = 6

/-! ### The outside theorem (section 4) -/

section Outside
variable {s d : ℕ} (a : Fin s → EuclideanSpace ℝ (Fin d))

/-- The field `K` of the coordinates. -/
noncomputable def coordField : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range fun q : Fin s × Fin d => a q.1 q.2)

/-- The coordinates of `(1, a i)` in `K`; `none` is the first place. -/
noncomputable def extended (i : Fin s) : Option (Fin d) → coordField a
  | none => 1
  | some k => ⟨a i k, IntermediateField.subset_adjoin ℚ _ ⟨(i, k), rfl⟩⟩

/-- **The tensor criterion**: a matrix `P` over `K ⊗ K` with `(p_i ⊗ 1)ᵀ P (1 ⊗ p_i) = 0` for all points, `p_i = (1, a i)`, whose image under multiplication has the spatial block `I`. -/
def TensorCriterion : Prop :=
  ∃ P : Matrix (Option (Fin d)) (Option (Fin d)) (coordField a ⊗[ℚ] coordField a),
    (∀ i, ∑ α, ∑ β, (extended a i α ⊗ₜ[ℚ] (1 : coordField a)) * P α β * ((1 : coordField a) ⊗ₜ[ℚ] extended a i β) = 0) ∧
    ∀ k l : Fin d, Algebra.TensorProduct.lmul' ℚ (S := coordField a) (P (some k) (some l)) = if k = l then 1 else 0

end Outside

/-- **The outside theorem (OpenAI math, family 172), only a hypothesis here**: at least two different points that affinely span a space of dimension at least one are Euclidean Ramsey if and
only if the tensor criterion holds. -/
def RamseyClassification : Prop :=
  ∀ (s d : ℕ) (a : Fin s → EuclideanSpace ℝ (Fin d)), 2 ≤ s → 1 ≤ d → Function.Injective a → affineSpan ℝ (Set.range a) = ⊤ → (Ramsey a ↔ TensorCriterion a)

end RamseyTest
