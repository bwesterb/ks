import Mathlib

/-!
# Real zeros of small degree: definitions and statements

Source: math-model 074b (`field-overview/074b-an-absolute-degree-bound.md`), section 4.  Nothing here
is about Kochen-Specker systems.

Polynomials are `MvPolynomial (Fin N) K`: `N` variables, coefficients in `K`.  `aeval a p` is the
value of `p` at the real point `a`.  `IntermediateField.adjoin K (Set.range b)` is the field
`K(b₁, …, b_N)` inside the real numbers.
-/

namespace SmallDegreeZeros

/-- `a` is a common real zero of the polynomials `p j`. -/
def CommonZero {K ι : Type*} [Field K] [Algebra K ℝ] {N : ℕ} (p : ι → MvPolynomial (Fin N) K)
    (a : Fin N → ℝ) : Prop :=
  ∀ j, MvPolynomial.aeval a (p j) = 0

/-- **Joint degree at most `M`**: the field generated over `K` by all the coordinates of `b` together
has finite degree over `K`, and this degree is at most `M`. -/
def JointDegreeLE (K : Type*) [Field K] [Algebra K ℝ] {N : ℕ} (b : Fin N → ℝ) (M : ℕ) : Prop :=
  FiniteDimensional K (IntermediateField.adjoin K (Set.range b)) ∧
    Module.finrank K (IntermediateField.adjoin K (Set.range b)) ≤ M

/-- `a` is an isolated real zero: no other common zero has all coordinates within some `ε`. -/
def IsolatedZero {K ι : Type*} [Field K] [Algebra K ℝ] {N : ℕ} (p : ι → MvPolynomial (Fin N) K)
    (a : Fin N → ℝ) : Prop :=
  CommonZero p a ∧ ∃ ε > 0, ∀ b, CommonZero p b → (∀ i, |b i - a i| < ε) → b = a

/-- **074b, section 4.**  `K` is a subfield of the real numbers; the polynomials have degree at most
two in `N` variables.  Arbitrarily close to every real common zero there is a real common zero whose
coordinates together have degree at most `3 ^ N` over `K`. -/
def QuadraticTheorem : Prop :=
  ∀ (K : Subfield ℝ) (N l : ℕ) (p : Fin l → MvPolynomial (Fin N) K),
    (∀ j, (p j).totalDegree ≤ 2) → ∀ a : Fin N → ℝ, CommonZero p a →
    ∀ ε > 0, ∃ b : Fin N → ℝ, CommonZero p b ∧ (∀ i, |b i - a i| < ε) ∧ JointDegreeLE K b (3 ^ N)

/-- An isolated real zero satisfies the bound itself. -/
def QuadraticIsolatedTheorem : Prop :=
  ∀ (K : Subfield ℝ) (N l : ℕ) (p : Fin l → MvPolynomial (Fin N) K),
    (∀ j, (p j).totalDegree ≤ 2) → ∀ a : Fin N → ℝ, IsolatedZero p a → JointDegreeLE K a (3 ^ N)

/-- **More general than the text**: degree at most `d ≥ 1` instead of two, bound `(2 d - 1) ^ N`; any
field `K` with an embedding in the real numbers; any family of polynomials, also an infinite one. -/
def GeneralTheorem : Prop :=
  ∀ {K ι : Type} [Field K] [Algebra K ℝ] {N : ℕ} (d : ℕ), 1 ≤ d →
    ∀ p : ι → MvPolynomial (Fin N) K, (∀ j, (p j).totalDegree ≤ d) →
    ∀ a : Fin N → ℝ, CommonZero p a → ∀ ε > 0, ∃ b : Fin N → ℝ,
      CommonZero p b ∧ (∀ i, |b i - a i| < ε) ∧ JointDegreeLE K b ((2 * d - 1) ^ N)

end SmallDegreeZeros
