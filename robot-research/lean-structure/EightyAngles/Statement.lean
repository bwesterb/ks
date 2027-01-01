import Mathlib

/-!
# Eighty right angles among thirty rays: definitions and statements

Source: math-model 077c (`independence/077c-eighty-right-angles.md`).  Definitions and statements (as `Prop`s)
only; proofs in `Identity.lean`, `Degrees.lean`, `Average.lean`, `Signs.lean`, `Local.lean`, `Count.lean`, main theorems in `Main.lean`, controls in `Examples.lean`, axioms in `Ax.lean`.

`EightyTheorem`: the theorem.  `IdentityTwo`: identity (2) of section 1 for any number of rays.  `DegreesTheorem`: what section 1 deduces from it once the bound (1) on `δ` is given.

Vectors are `Fin 3 → ℝ` with Mathlib's dot product `⬝ᵥ` and cross product `⨯₃`; matrices are 3 × 3 real.
-/

open Matrix
open Classical

namespace EightyAngles

variable {V : Type} [Fintype V]

/-- Unit vectors. -/
def UnitRays (x : V → Fin 3 → ℝ) : Prop := ∀ v, x v ⬝ᵥ x v = 1

/-- Different rays: no two of the vectors are parallel. -/
def Distinct (x : V → Fin 3 → ℝ) : Prop := ∀ v w, v ≠ w → x v ⨯₃ x w ≠ 0

/-- The graph of right angles. -/
def perp (x : V → Fin 3 → ℝ) : SimpleGraph V where
  Adj v w := v ≠ w ∧ x v ⬝ᵥ x w = 0
  symm := ⟨fun v w h => ⟨h.1.symm, by rw [dotProduct_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The neighbours of `v`. -/
noncomputable def nb (x : V → Fin 3 → ℝ) (v : V) : Finset V := Finset.univ.filter fun y => (perp x).Adj v y

/-- The degree `d_v`. -/
noncomputable def deg (x : V → Fin 3 → ℝ) (v : V) : ℕ := (nb x v).card

/-- The number `m` of right angles (unordered pairs). -/
noncomputable def numPerp (x : V → Fin 3 → ℝ) : ℕ := (perp x).edgeFinset.card

/-- `P_a = a aᵀ`. -/
def P (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := vecMulVec a a

/-- The Frobenius inner product `tr (A Bᵀ)`. -/
def frob (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (A * Bᵀ).trace

/-- `S = Σ P_x`. -/
def S (x : V → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := ∑ v, P (x v)

/-- `S_v = Σ_{y ⟂ v} P_y`. -/
noncomputable def Sat (x : V → Fin 3 → ℝ) (v : V) : Matrix (Fin 3) (Fin 3) ℝ := ∑ y ∈ nb x v, P (x y)

/-- `V_v = S_v - (d_v / 2) (I - P_v)`. -/
noncomputable def Vat (x : V → Fin 3 → ℝ) (v : V) : Matrix (Fin 3) (Fin 3) ℝ :=
  Sat x v - ((deg x v : ℝ) / 2) • (1 - P (x v))

/-- `y`, `z` are **remote**: different, with no common perpendicular among the rays. -/
def Remote (x : V → Fin 3 → ℝ) (y z : V) : Prop := y ≠ z ∧ ¬∃ w, (perp x).Adj w y ∧ (perp x).Adj w z

/-- The sum of `(y·z)²` over the ordered remote pairs. -/
noncomputable def remoteSum (x : V → Fin 3 → ℝ) : ℝ :=
  ∑ y, ∑ z, if Remote x y z then (x y ⬝ᵥ x z) ^ 2 else 0

/-- `D = S - (n/3) I` for `n = 30`: `S = 10 I + D`. -/
def Dm (x : V → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := S x - (10 : ℝ) • 1

/-- `δ = ‖D‖²`. -/
def delta (x : V → Fin 3 → ℝ) : ℝ := frob (Dm x) (Dm x)

/-- **Identity (2) of 077c, for any number of rays**: unit vectors on different rays,

`Σ ‖V_x‖² + Σ_{y,z remote} (y·z)² = 2m + tr(S²) - n - (1/2) Σ d_x²`. -/
def IdentityTwo : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → Fin 3 → ℝ), UnitRays x → Distinct x →
    ∑ v, frob (Vat x v) (Vat x v) + remoteSum x =
      2 * (numPerp x : ℝ) + frob (S x) (S x) - Fintype.card V - (1 / 2) * ∑ v, (deg x v : ℝ) ^ 2

/-- **Section 1 after (1)**: thirty different rays with `δ < 1`.  Then there are at most 80 right angles; and
with exactly 80 every degree is 5 or 6, ten rays have degree 6, and `Σ ‖V_x‖² ≤ δ` (inequality (3)). -/
def DegreesTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → Fin 3 → ℝ), UnitRays x → Distinct x → Fintype.card V = 30 → delta x < 1 →
    numPerp x ≤ 80 ∧ (numPerp x = 80 →
      (∀ v, deg x v = 5 ∨ deg x v = 6) ∧ (Finset.univ.filter fun v => deg x v = 6).card = 10 ∧
      ∑ v, frob (Vat x v) (Vat x v) ≤ delta x)

/-- **The theorem of 077c**: thirty different rays (unit vectors) with at least 80 right angles: some unit vector `p` has `|p·x| > 1/√2` for at least ten of them, and these are pairwise not at a right angle. -/
def EightyTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → Fin 3 → ℝ), UnitRays x → Distinct x → Fintype.card V = 30 → 80 ≤ numPerp x →
    ∃ p : Fin 3 → ℝ, p ⬝ᵥ p = 1 ∧ ∃ A : Finset V, 10 ≤ A.card ∧ (∀ v ∈ A, 1 / √2 < |p ⬝ᵥ x v|) ∧ ∀ v ∈ A, ∀ w ∈ A, x v ⬝ᵥ x w ≠ 0

end EightyAngles
