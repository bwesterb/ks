import Specialize.Statement
import RealEmbeddings.Statement
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# The smallest pole orders at a binary place: definitions

Definitions only.  Text: `math-model/gram-modules/070b-the-first-three-pole-orders.md`.

`cosF x a b` (from `RealEmbeddings`) is the squared cosine `c(a, b)` as an element of the field `F = cosField x`.
Valuations are multiplicative, with values in `ℤᵐ⁰`: `v t = exp n` says that `t` has a pole of order `n`, so `ν(t) = -n`.
-/

open scoped InnerProductSpace WithZero
open TriangleRules CosineField RealEmbeddings WithZero

namespace Specialize

variable {V : Type}

/-- A discrete place over 2 with residue field `𝔽₂`, normalised: some element has order exactly 1, 2 has positive order, and every unit
is 1 modulo the maximal ideal. -/
structure BinaryPlace {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) : Prop where
  uniformizer : ∃ t, v t = exp (-1 : ℤ)
  two : v 2 < 1
  residue : ∀ t, v t = 1 → v (t - 1) < 1

/-- `D` is the largest order of a pole in the table of squared cosines. -/
def MaxPole (x : V → E) (v : Valuation (cosField x) ℤᵐ⁰) (D : ℤ) : Prop :=
  (∀ a b, v (cosF x a b) ≤ exp D) ∧ ∃ a b, v (cosF x a b) = exp D

/-- The pattern of the last section in the base `b`: `w i` is a ray of type `i` and height `h i ≥ 1`: the squared coordinates at the two
other axes have poles of order exactly `h i`, the one at `b i` a smaller one. -/
def HasPattern (x : V → E) (v : Valuation (cosField x) ℤᵐ⁰) (h : Fin 3 → ℤ) : Prop :=
  ∃ b w : Fin 3 → V, IsAxes (x ∘ b) ∧ (∀ i, 1 ≤ h i) ∧ (∀ i, v (cosF x (w i) (b i)) < exp (h i)) ∧
    ∀ i j, j ≠ i → v (cosF x (w i) (b j)) = exp (h i)

end Specialize
