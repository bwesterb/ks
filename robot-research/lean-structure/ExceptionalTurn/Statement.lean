import Turns.Statement

/-!
# The ratio test for turns supplied by a pair of bases: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 057u (`turn-count/057u-exceptional-permutation.md`), by another model.

From the library `Turns` (040): `Orth R`: a real orthogonal 3 by 3 matrix; `cosSq x u v`: the squared cosine of the
angle between two rays; `Turn`, `IsTurn x T p`: a path `y - m - z` of rays with `m ⟂ y`, `m ⟂ z`, `y`, `z` different and
not orthogonal, and with a base `B ∋ y`, a base `C ∋ z` of the list `T`, both without `m`, and with a named mate `u` of `y`
in `B` and `w` of `z` in `C`; `Bases x T`: `T` is a list of bases; `untouched x T`: the number `U` of missing pairs, i.e. of
pairs of bases of `T` without a common ray and without a right angle between them; `BowTies.IsRays x`: nonzero vectors on
different lines.
-/

open scoped InnerProductSpace ENNReal
open TriangleRules

namespace ExceptionalTurn

open Turns (Orth)

/-- A 3 by 3 matrix of real numbers. -/
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-! ### 1. The ratios at an entry -/

/-- The smaller over the larger of two moduli (0 if both are 0). -/
noncomputable def ratio (a b : ℝ) : ℝ := min |a| |b| / max |a| |b|

/-- `t`: the ratio of the two other entries in the row of the entry `i j`. -/
noncomputable def rowR (R : Mat) (i j : Fin 3) : ℝ := ratio (R i (j + 1)) (R i (j + 2))

/-- `u`: the ratio of the two other entries in the column of the entry `i j`. -/
noncomputable def colR (R : Mat) (i j : Fin 3) : ℝ := ratio (R (i + 1) j) (R (i + 2) j)

/-- **`Y = s/(tu)`** at the entry `i j`, `s` its modulus.  In `[0, ∞]`: `∞` if the entry is not 0 and another entry in its
row or column is 0.  (Used at nonzero entries only.) -/
noncomputable def Y (R : Mat) (i j : Fin 3) : ℝ≥0∞ :=
  ENNReal.ofReal |R i j| / ENNReal.ofReal (rowR R i j * colR R i j)

/-- An active entry: not 0, and `Y < 1`. -/
def Active (R : Mat) (i j : Fin 3) : Prop := R i j ≠ 0 ∧ Y R i j < 1

/-- `F(y) = (1-y)²/(1+y)`. -/
noncomputable def F (y : ℝ) : ℝ := (1 - y) ^ 2 / (1 + y)

/-- **Part 1.**  With an active entry the matrix has no zero, and all active entries lie on one permutation. -/
def PartOne : Prop :=
  ∀ R : Mat, Orth R → ((∃ i j, Active R i j) → ∀ k l, R k l ≠ 0) ∧
    ∃ π : Equiv.Perm (Fin 3), ∀ i j, Active R i j → j = π i

/-- **Part 2**, the bound: if `Y = y < 1` at a nonzero entry, every other nonzero entry has `Y ≥ F(y)`. -/
def PartTwo : Prop :=
  ∀ R : Mat, Orth R → ∀ i j, Active R i j → ∀ k l, (k, l) ≠ (i, j) →
    ENNReal.ofReal (F (Y R i j).toReal) ≤ Y R k l

/-- **Part 2**, sharp: for `0 < y ≤ 1/3` a matrix with `y`, `F(y)`, `F(y)` on the diagonal. -/
def PartTwoSharp : Prop :=
  ∀ y : ℝ, 0 < y → y ≤ 1 / 3 → ∃ R : Mat, Orth R ∧ (∀ i j, R i j ≠ 0) ∧ Y R 0 0 = ENNReal.ofReal y ∧
    Y R 1 1 = ENNReal.ofReal (F y) ∧ Y R 2 2 = ENNReal.ofReal (F y)

/-- **Part 3.**  At most one nonzero entry has `Y < 1/3`. -/
def PartThree : Prop :=
  ∀ R : Mat, Orth R → ∀ i j k l, R i j ≠ 0 → R k l ≠ 0 → Y R i j < ENNReal.ofReal (1 / 3) →
    Y R k l < ENNReal.ofReal (1 / 3) → i = k ∧ j = l

/-! ### 2. Weights -/

/-- A nonnegative nonincreasing function on the positive numbers, zero from 1 on. -/
structure Weight (g : ℝ → ℝ) : Prop where
  nonneg : ∀ y, 0 < y → 0 ≤ g y
  anti : ∀ y z, 0 < y → y ≤ z → g z ≤ g y
  zero : ∀ y, 1 ≤ y → g y = 0

open Classical in
/-- `g(Y)` at the entry `i j`, 0 if the entry is 0 or `Y = ∞` (or any `Y ≥ 1`). -/
noncomputable def gY (g : ℝ → ℝ) (R : Mat) (i j : Fin 3) : ℝ := if Active R i j then g (Y R i j).toReal else 0

/-- **Condition (1).** -/
def CondOne (g : ℝ → ℝ) : Prop := g (1 / 3) ≤ 1 / 3 ∧ ∀ y, 0 < y → y < 1 / 3 → g y + 2 * g (F y) ≤ 1

/-- **Condition (1) is necessary and sufficient** for the sum of `g(Y)` over the nonzero entries to be at most 1. -/
def SharpWeights : Prop :=
  ∀ g : ℝ → ℝ, Weight g → (CondOne g ↔ ∀ R : Mat, Orth R → ∑ i, ∑ j, gY g R i j ≤ 1)

/-- `ψ(y) = 1 + y/2 - √(y² + 8y)/2`, the inverse of `F` on `[0, 1]`. -/
noncomputable def psi (y : ℝ) : ℝ := 1 + y / 2 - √(y ^ 2 + 8 * y) / 2

open Classical in
/-- The weights with equality throughout (1), `0 ≤ θ < 1/3`. -/
noncomputable def gTheta (θ y : ℝ) : ℝ :=
  if y ≤ 1 / 3 then 1 - 2 * max 0 (y - θ) / (1 - 3 * θ)
  else if y ≤ 1 then max 0 (psi y - θ) / (1 - 3 * θ) else 0

open Classical in
/-- The indicator of `Y < 1/3`. -/
noncomputable def gInd (y : ℝ) : ℝ := if y < 1 / 3 then 1 else 0

/-! ### 3. The count over the turns of a list of bases -/

section Rays
variable {V : Type}

/-- The angle between two rays, from 0 to 90 degrees. -/
noncomputable def ang (x : V → E) (u v : V) : ℝ := Real.arccos √(Turns.cosSq x u v)

/-- For `m` in the plane of two orthogonal mates of which `u` is one: the tangent of the angle from `m` to the
nearer mate. -/
noncomputable def tanNear (x : V → E) (m u : V) : ℝ := Real.tan (min (ang x m u) (Real.pi / 2 - ang x m u))

/-- `s = |y·z|` for unit vectors on the two ends. -/
noncomputable def sT (x : V → E) (p : Turns.Turn V) : ℝ := √(Turns.cosSq x p.y p.z)

/-- `t`: the tangent at the end `z`. -/
noncomputable def tT (x : V → E) (p : Turns.Turn V) : ℝ := tanNear x p.m p.w

/-- `u`: the tangent at the end `y`. -/
noncomputable def uT (x : V → E) (p : Turns.Turn V) : ℝ := tanNear x p.m p.u

/-- A list of turns in which every path `y - m - z` occurs at most once, in one of the two directions. -/
def TurnList (x : V → E) (T : Finset (Finset V)) (P : Finset (Turns.Turn V)) : Prop :=
  (∀ p ∈ P, Turns.IsTurn x T p) ∧ ∀ p ∈ P, ∀ q ∈ P, p.m = q.m → s(p.y, p.z) = s(q.y, q.z) → p = q

/-- **(2)**, for any choice of the supplying bases: `∑ g(s/(tu)) ≤ U`. -/
def TurnCount : Prop :=
  ∀ g : ℝ → ℝ, Weight g → CondOne g → ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x →
    Turns.Bases x T → ∀ P : Finset (Turns.Turn V), TurnList x T P →
      ∑ p ∈ P, g (sT x p / (tT x p * uT x p)) ≤ Turns.untouched x T

/-- The largest tangent at the end `y` of a path `y - m - …`, over the bases of `T` that contain `y` and not `m`. -/
noncomputable def tanMax (x : V → E) (T : Finset (Finset V)) (m y : V) : ℝ :=
  sSup {r | ∃ B ∈ T, y ∈ B ∧ m ∉ B ∧ ∃ u ∈ B, u ≠ y ∧ r = tanNear x m u}

/-- **(2)** as in the text, with the largest tangents.  A path `y - m - z` is the triple `(y, m, z)`; `P` is any finite set
of such paths, each at most once up to reversal. -/
def TurnCountMax : Prop :=
  ∀ g : ℝ → ℝ, Weight g → CondOne g → ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x →
    Turns.Bases x T → ∀ P : Finset (V × V × V),
      (∀ p ∈ P, Turns.Eligible x T p.2.1 p.1 ∧ Turns.Eligible x T p.2.1 p.2.2 ∧ p.1 ≠ p.2.2 ∧ ⟪x p.1, x p.2.2⟫_ℝ ≠ 0) →
      (∀ p ∈ P, (p.2.2, p.2.1, p.1) ∉ P) →
      ∑ p ∈ P, g (√(Turns.cosSq x p.1 p.2.2) / (tanMax x T p.2.1 p.2.2 * tanMax x T p.2.1 p.1)) ≤ Turns.untouched x T

/-! ### 4. The harmonic cost -/

/-- The Legendre polynomial of the even degree `2n`. -/
noncomputable def leg (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (-1) ^ (n - i) * ((2 * n + 2 * i).factorial : ℝ) /
    (4 ^ n * (n - i).factorial * (n + i).factorial * (2 * i).factorial) * t ^ (2 * i)

/-- A finite combination of Legendre polynomials of even degrees: the degrees `2n`, `n ∈ N`, with coefficients `a n`. -/
noncomputable def ker (N : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ := ∑ n ∈ N, a n * leg n t

/-- `J(R)`: the sum of the kernel over the entries. -/
noncomputable def JK (φ : ℝ → ℝ) (R : Mat) : ℝ := ∑ i, ∑ j, φ (R i j)

/-- `J` for two bases of rays: the sum of the kernel over the cosines. -/
noncomputable def JB (φ : ℝ → ℝ) (x : V → E) (B C : Finset V) : ℝ :=
  ∑ u ∈ B, ∑ v ∈ C, φ (⟪x u, x v⟫_ℝ / (‖x u‖ * ‖x v‖))

/-- The matrix `R_ε` of section 1, for `s`, `t`, `u`. -/
noncomputable def Rmat (ε s t u : ℝ) : Mat :=
  !![s, √(1 - s ^ 2) / √(1 + t ^ 2), √(1 - s ^ 2) * t / √(1 + t ^ 2);
     √(1 - s ^ 2) / √(1 + u ^ 2), (ε * t * u - s) / (√(1 + t ^ 2) * √(1 + u ^ 2)),
       (-(s * t) - ε * u) / (√(1 + t ^ 2) * √(1 + u ^ 2));
     √(1 - s ^ 2) * u / √(1 + u ^ 2), (-(s * u) - ε * t) / (√(1 + t ^ 2) * √(1 + u ^ 2)),
       (ε - s * t * u) / (√(1 + t ^ 2) * √(1 + u ^ 2))]

open Classical in
/-- The sum of `J` over the pairs of different bases of `T` that share a ray or have a right angle between them. -/
noncomputable def otherJ (φ : ℝ → ℝ) (x : V → E) (T : Finset (Finset V)) : ℝ :=
  (∑ p ∈ T.offDiag with ¬ (Disjoint p.1 p.2 ∧ ∀ b ∈ p.1, ∀ c ∈ p.2, ⟪x b, x c⟫_ℝ ≠ 0), JB φ x p.1 p.2) / 2

/-- `J* = max(J(R₊), J(R₋))` of a turn. -/
noncomputable def Jstar (φ : ℝ → ℝ) (x : V → E) (p : Turns.Turn V) : ℝ :=
  max (JK φ (Rmat 1 (sT x p) (tT x p) (uT x p))) (JK φ (Rmat (-1) (sT x p) (tT x p) (uT x p)))

/-- **(3)**, with `D = J(I)`. -/
def HarmonicCount : Prop :=
  ∀ (N : Finset ℕ) (a : ℕ → ℝ), (∀ n ∈ N, 0 ≤ a n) → ∀ g : ℝ → ℝ, Weight g → CondOne g →
    ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    ∀ P : Finset (Turns.Turn V), TurnList x T P → ∀ Z, JK (ker N a) 1 ≤ Z →
      ∑ p ∈ P, g (sT x p / (tT x p * uT x p)) * (Z - Jstar (ker N a) x p) ≤
        Z * Turns.untouched x T + T.card * JK (ker N a) 1 / 2 + otherJ (ker N a) x T

/-- A rule for the weights `w i j (R)` of (4): not negative, 0 outside the active entries, invariant under changes of
signs of rows and columns, moving with permutations of rows and columns and with transposition. -/
structure Rule (w : Mat → Fin 3 → Fin 3 → ℝ) : Prop where
  nonneg : ∀ R, Orth R → ∀ i j, 0 ≤ w R i j
  supp : ∀ R, Orth R → ∀ i j, w R i j ≠ 0 → Active R i j
  sign : ∀ R, Orth R → ∀ α β : Fin 3 → ℝ, (∀ i, α i = 1 ∨ α i = -1) → (∀ j, β j = 1 ∨ β j = -1) →
    ∀ i j, w (fun k l => α k * β l * R k l) i j = w R i j
  perm : ∀ R, Orth R → ∀ (e f : Equiv.Perm (Fin 3)) (i j), w (R.submatrix e f) i j = w R (e i) (f j)
  transpose : ∀ R, Orth R → ∀ i j, w R.transpose i j = w R j i

/-- The weight divided by the sum of the nine; 0 if all vanish. -/
noncomputable def normed (w : Mat → Fin 3 → Fin 3 → ℝ) (R : Mat) (i j : Fin 3) : ℝ := w R i j / ∑ k, ∑ l, w R k l

/-- The summand **(4)**. -/
noncomputable def summand (φ : ℝ → ℝ) (q : Mat → Fin 3 → Fin 3 → ℝ) (Z : ℝ) (x : V → E) (p : Turns.Turn V) : ℝ :=
  min (q (Rmat 1 (sT x p) (tT x p) (uT x p)) 0 0 * (Z - JK φ (Rmat 1 (sT x p) (tT x p) (uT x p))))
    (q (Rmat (-1) (sT x p) (tT x p) (uT x p)) 0 0 * (Z - JK φ (Rmat (-1) (sT x p) (tT x p) (uT x p))))

open Classical in
/-- **(3) with the summand (4)**, over the turns with `s < tu`. -/
def RuleCount : Prop :=
  ∀ (N : Finset ℕ) (a : ℕ → ℝ), (∀ n ∈ N, 0 ≤ a n) → ∀ w, Rule w →
    ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T →
    ∀ P : Finset (Turns.Turn V), TurnList x T P → ∀ Z, JK (ker N a) 1 ≤ Z →
      ∑ p ∈ P with sT x p < tT x p * uT x p, summand (ker N a) (normed w) Z x p ≤
        Z * Turns.untouched x T + T.card * JK (ker N a) 1 / 2 + otherJ (ker N a) x T

end Rays

end ExceptionalTurn
