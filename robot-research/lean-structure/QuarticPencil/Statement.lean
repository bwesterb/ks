import QuarticMaximum.Main
import FrameCubics.Systems

/-!
# Quartics that sum to zero on listed bases: definitions

Texts: ks-results/agents/mathmodel/FORTY/P34/PROOF.md (sections 2 to 4) and P31/PROOF.md (Theorem A);
problems 31 and 34 of robot-research/math-model 076.

`Q` is a symmetric four-linear form on ℝ³ (`QuarticMaximum.IsQuartic`), `q(s) = Q(s,s,s,s)`.  For an
orthogonal base `{a, b, c}` the number

    q(a)/|a|⁴ + q(b)/|b|⁴ + q(c)/|c|⁴

is the pairing of `Q` with the tensor `A(B) = ∑ b⊗b⊗b⊗b` of the unit vectors of the base.  Nothing is
assumed about the Laplacian of `q`: instead of "a harmonic quartic plus a constant, not zero" we say
"a quartic that does not sum to zero on every base".  (A quartic sums to zero on every base exactly
when it is `|s|²` times a quadric of trace zero; the tensors `A(B)` of all bases span a space of dimension
ten.  These two facts are by hand and are not used.)
-/

open scoped InnerProductSpace
open TriangleRules (E)

namespace QuarticPencil

variable {V : Type*}

/-- The sum of the quartic over the three rays of an orthogonal frame (vectors of any length). -/
noncomputable def frameSum (Q : E → E → E → E → ℝ) (a b c : E) : ℝ :=
  Q a a a a / ⟪a, a⟫_ℝ ^ 2 + Q b b b b / ⟪b, b⟫_ℝ ^ 2 + Q c c c c / ⟪c, c⟫_ℝ ^ 2

/-- The sum of the quartic over the rays of a listed base. -/
noncomputable def baseSum (Q : E → E → E → E → ℝ) (x : V → E) (t : Finset V) : ℝ :=
  ∑ v ∈ t, Q (x v) (x v) (x v) (x v) / ⟪x v, x v⟫_ℝ ^ 2

/-- The quartic sums to zero on every listed base. -/
def Vanishes (Q : E → E → E → E → ℝ) (x : V → E) (T : Set (Finset V)) : Prop := ∀ t ∈ T, baseSum Q x t = 0

/-- The quartic sums to zero on every orthogonal base of ℝ³: it pairs to zero with every `A(B)`. -/
def SumsToZero (Q : E → E → E → E → ℝ) : Prop := ∀ a b c, FrameCubics.IsFrame a b c → frameSum Q a b c = 0

/-- `x` is special for `Q`: the quartic sums to zero on every base through `x`. -/
def Special (Q : E → E → E → E → ℝ) (x : E) : Prop := ∀ b c, FrameCubics.IsFrame x b c → frameSum Q x b c = 0

/-- **Full rank in degree four** ("rank ten"): a quartic that sums to zero on every listed base sums to
zero on every base.  In words: the tensors `A(B)` of the listed bases span the same space as those of all
bases.  That this space has dimension ten is not proved here. -/
def FullRank (x : V → E) (T : Set (Finset V)) : Prop :=
  ∀ Q, QuarticMaximum.IsQuartic Q → Vanishes Q x T → SumsToZero Q

/-- `v` lies in three different listed bases: three listed bases `{v, aᵢ, bᵢ}` with no right angle between
`aⱼ` and `aᵢ` or `bᵢ` for `i < j` (two bases through `v` with such a right angle are the same base). -/
def InThree [DecidableEq V] (x : V → E) (T : Set (Finset V)) (v : V) : Prop :=
  ∃ a₁ b₁ a₂ b₂ a₃ b₃, {v, a₁, b₁} ∈ T ∧ {v, a₂, b₂} ∈ T ∧ {v, a₃, b₃} ∈ T ∧
    (⟪x a₁, x a₂⟫_ℝ ≠ 0 ∧ ⟪x b₁, x a₂⟫_ℝ ≠ 0) ∧ (⟪x a₁, x a₃⟫_ℝ ≠ 0 ∧ ⟪x b₁, x a₃⟫_ℝ ≠ 0) ∧
      (⟪x a₂, x a₃⟫_ℝ ≠ 0 ∧ ⟪x b₂, x a₃⟫_ℝ ≠ 0)

/-- `Re (c + i s)⁴`. -/
def turnRe (c s : ℝ) : ℝ := c ^ 4 - 6 * c ^ 2 * s ^ 2 + s ^ 4

/-- `Im (c + i s)⁴`. -/
def turnIm (c s : ℝ) : ℝ := 4 * c ^ 3 * s - 4 * c * s ^ 3

/-- The symmetric bilinear form with the given six coefficients in the orthonormal basis `u`. -/
noncomputable def quadric (u : OrthonormalBasis (Fin 3) ℝ E) (h00 h11 h22 h01 h02 h12 : ℝ) : E → E → ℝ := fun y z =>
  h00 * (⟪u 0, y⟫_ℝ * ⟪u 0, z⟫_ℝ) + h11 * (⟪u 1, y⟫_ℝ * ⟪u 1, z⟫_ℝ) + h22 * (⟪u 2, y⟫_ℝ * ⟪u 2, z⟫_ℝ)
    + h01 * (⟪u 0, y⟫_ℝ * ⟪u 1, z⟫_ℝ + ⟪u 1, y⟫_ℝ * ⟪u 0, z⟫_ℝ) + h02 * (⟪u 0, y⟫_ℝ * ⟪u 2, z⟫_ℝ + ⟪u 2, y⟫_ℝ * ⟪u 0, z⟫_ℝ)
    + h12 * (⟪u 1, y⟫_ℝ * ⟪u 2, z⟫_ℝ + ⟪u 2, y⟫_ℝ * ⟪u 1, z⟫_ℝ)

end QuarticPencil
