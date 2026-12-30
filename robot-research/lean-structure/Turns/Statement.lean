import BowTies.Statement
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Turns through a ray: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 040 (`turn-count/040-turns-between-bases.md`).

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (joined: different rays, orthogonal)
(`lean-rules`); `BowTies.IsRays x`: nonzero vectors on different lines.  The vectors need not have
length 1.
-/

open scoped InnerProductSpace
open TriangleRules

namespace Turns

/-! ### 1. The matrix inequality -/

/-- The row imbalance at the entry `i j`: the difference of the squares of the two other entries of
the row, divided by their sum `1 - (R i j)²`.  It is 0 if `(R i j)² = 1` (division by 0 is 0). -/
noncomputable def rowImb (R : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : ℝ :=
  |R i (j + 1) ^ 2 - R i (j + 2) ^ 2| / (1 - R i j ^ 2)

/-- The column imbalance at the entry `i j`. -/
noncomputable def colImb (R : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : ℝ :=
  |R (i + 1) j ^ 2 - R (i + 2) j ^ 2| / (1 - R i j ^ 2)

/-- `L = 2a² + c(d² + e²)` at the entry `i j`. -/
noncomputable def L (c : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : ℝ :=
  2 * R i j ^ 2 + c * (rowImb R i j ^ 2 + colImb R i j ^ 2)

/-- The condition on the coefficient `c`: it is at least `(1/12 - t²)(1+t)²/(1-3t)²` for
`0 ≤ t ≤ 1/√12`.  The least such `c` is the `c*` of the text. -/
def Admissible (c : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → 12 * t ^ 2 ≤ 1 → (1 / 12 - t ^ 2) * (1 + t) ^ 2 ≤ c * (1 - 3 * t) ^ 2

/-- `R` is a real orthogonal matrix. -/
abbrev Orth (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop := R ∈ Matrix.orthogonalGroup (Fin 3) ℝ

/-- **Fact 1** for the coefficient `c`: the sum of `(1/3 - L)₊` over the nine entries is at most `1/3`. -/
def FactOne (c : ℝ) : Prop :=
  ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Orth R → ∑ i, ∑ j, max 0 (1 / 3 - L c R i j) ≤ 1 / 3

/-- **Fact 2** for the coefficient `c`: if some entry is 0, only entries 0 can have `L < 1/3`. -/
def FactTwo (c : ℝ) : Prop :=
  ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Orth R → (∃ k l, R k l = 0) → ∀ i j, L c R i j < 1 / 3 → R i j = 0

/-! ### 2. Turns -/

section Rays
variable {V : Type}

/-- The squared cosine of the angle between the rays `u` and `v`. -/
noncomputable def cosSq (x : V → E) (u v : V) : ℝ :=
  ⟪x u, x v⟫_ℝ ^ 2 / (‖x u‖ ^ 2 * ‖x v‖ ^ 2)

/-- `cos² (2θ)`, with `θ` the angle between the rays `u` and `v`. -/
noncomputable def cosTwoSq (x : V → E) (u v : V) : ℝ := (1 - 2 * cosSq x u v) ^ 2

/-- A path `y - m - z` with a base `B` for `y`, a base `C` for `z`, a mate `u` of `y` in `B` and a
mate `w` of `z` in `C`.  (`B`, `C` are the chosen supplying bases.  Which mates are named is of no
importance: `mate_irrelevant`.) -/
structure Turn (V : Type) where
  y : V
  m : V
  z : V
  B : Finset V
  C : Finset V
  u : V
  w : V

/-- The conditions of the text: `m ⟂ y`, `m ⟂ z`, the rays `y`, `z` different and not orthogonal, `B`
and `C` bases of the list `T`, `B` contains `y` and not `m`, `C` contains `z` and not `m`. -/
structure IsTurn (x : V → E) (T : Finset (Finset V)) (p : Turn V) : Prop where
  my : ⟪x p.m, x p.y⟫_ℝ = 0
  mz : ⟪x p.m, x p.z⟫_ℝ = 0
  ne : p.y ≠ p.z
  not_orth : ⟪x p.y, x p.z⟫_ℝ ≠ 0
  hB : p.B ∈ T
  hC : p.C ∈ T
  yB : p.y ∈ p.B
  zC : p.z ∈ p.C
  mB : p.m ∉ p.B
  mC : p.m ∉ p.C
  uB : p.u ∈ p.B
  wC : p.w ∈ p.C
  uy : p.u ≠ p.y
  wz : p.w ≠ p.z

/-- `1/3 - 2a² - c(d² + e²)`. -/
noncomputable def Turn.term (c : ℝ) (x : V → E) (p : Turn V) : ℝ :=
  1 / 3 - 2 * cosSq x p.y p.z - c * (cosTwoSq x p.m p.w + cosTwoSq x p.m p.u)

open Classical in
/-- `U`: the number of sets of two bases of `T` that are disjoint and have no right angle between them. -/
noncomputable def untouched (x : V → E) (T : Finset (Finset V)) : ℕ :=
  ((T.powersetCard 2).filter fun P => ∀ B ∈ P, ∀ C ∈ P, B ≠ C →
    Disjoint B C ∧ ∀ b ∈ B, ∀ c ∈ C, ⟪x b, x c⟫_ℝ ≠ 0).card

/-- `T` is a list of bases: sets of three rays that are orthogonal two by two. -/
def Bases (x : V → E) (T : Finset (Finset V)) : Prop := ∀ B ∈ T, (orthGraph x).IsNClique 3 B

/-- **The theorem on turns.**  `x` rays (any number), `T` a finite list of bases among them, `P` a finite
set of turns in which every path `y - m - z` occurs at most once, in one of the two directions:
the sum of `(1/3 - 2a² - c(d² + e²))₊` over `P` is at most `U/3`. -/
def TurnTheorem (c : ℝ) : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Bases x T →
    ∀ P : Finset (Turn V), (∀ p ∈ P, IsTurn x T p) →
      (∀ p ∈ P, ∀ q ∈ P, p.m = q.m → s(p.y, p.z) = s(q.y, q.z) → p = q) →
      ∑ p ∈ P, max 0 (p.term c x) ≤ untouched x T / 3

/-! ### 3. One term per ray -/

/-- `y` is an eligible neighbour of `m`: orthogonal to it, and some base of `T` contains `y` and not `m`. -/
def Eligible (x : V → E) (T : Finset (Finset V)) (m y : V) : Prop :=
  ⟪x m, x y⟫_ℝ = 0 ∧ ∃ B ∈ T, y ∈ B ∧ m ∉ B

/-- `D(y, m)`: the least value of `(1 - 2 cos² (m, u))²`, for `u` a mate of `y` in a base of `T` that
contains `y` and not `m`.  (The least element of a finite set; it is used only for eligible `y`.) -/
noncomputable def D (x : V → E) (T : Finset (Finset V)) (y m : V) : ℝ :=
  sInf {r | ∃ B ∈ T, y ∈ B ∧ m ∉ B ∧ ∃ u ∈ B, u ≠ y ∧ r = cosTwoSq x m u}

/-- `M` is a matching of eligible neighbours of `m`, with pairs of different rays that are not
orthogonal: a set of pairs, no ray in two of them. -/
def IsMatching (x : V → E) (T : Finset (Finset V)) (m : V) (M : Finset (V × V)) : Prop :=
  (∀ p ∈ M, Eligible x T m p.1 ∧ Eligible x T m p.2 ∧ p.1 ≠ p.2 ∧ ⟪x p.1, x p.2⟫_ℝ ≠ 0) ∧
  ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- `M(m)`: the largest sum of `(1/3 - 2 cos² (y, z))₊` over a matching at `m`. -/
noncomputable def best (x : V → E) (T : Finset (Finset V)) (m : V) : ℝ :=
  sSup {r | ∃ M, IsMatching x T m M ∧ r = ∑ p ∈ M, max 0 (1 / 3 - 2 * cosSq x p.1 p.2)}

open Classical in
/-- **Inequality (3).**  Finitely many rays: the sum over all rays `m` of `M(m) - c ∑ D(m, v)`, `v` over the
rays that have `m` as an eligible neighbour, is at most `U/3`. -/
def RaySum (c : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Bases x T →
    ∑ m, (best x T m - c * ∑ v with Eligible x T v m, D x T m v) ≤ untouched x T / 3

/-! ### 4. Low rays -/

/-- `u` lies in exactly one base of `T`. -/
def Private (T : Finset (Finset V)) (u : V) : Prop := ∃! B, B ∈ T ∧ u ∈ B

/-- `v` is an extra neighbour of `u`: orthogonal to it, and in no base of `T` together with it. -/
def Extra (x : V → E) (T : Finset (Finset V)) (u v : V) : Prop :=
  ⟪x u, x v⟫_ℝ = 0 ∧ ∀ B ∈ T, u ∈ B → v ∉ B

open Classical in
/-- The set of extra neighbours of `u`. -/
noncomputable def extras [Fintype V] (x : V → E) (T : Finset (Finset V)) (u : V) : Finset V :=
  Finset.univ.filter (Extra x T u)

/-- A low ray: in exactly one base, and with at most two extra neighbours. -/
def Low [Fintype V] (x : V → E) (T : Finset (Finset V)) (u : V) : Prop :=
  Private T u ∧ (extras x T u).card ≤ 2

open Classical in
/-- The low rays with exactly two extra neighbours, both low; `L` in the text is their number. -/
noncomputable def lowTurns [Fintype V] (x : V → E) (T : Finset (Finset V)) : Finset V :=
  Finset.univ.filter fun m => Low x T m ∧ (extras x T m).card = 2 ∧ ∀ v ∈ extras x T m, Low x T v

open Classical in
/-- Those rays `m` of `lowTurns` whose two extra neighbours `y, z` lie in the same open quarter between the
lines of the two mates `a, b` of `m`: the products of their coordinates along `a` and `b` have the same
sign, not 0.  `S` in the text is their number. -/
noncomputable def sameQuarter [Fintype V] (x : V → E) (T : Finset (Finset V)) : Finset V :=
  (lowTurns x T).filter fun m => ∃ y ∈ extras x T m, ∃ z ∈ extras x T m, y ≠ z ∧
    ∃ B ∈ T, m ∈ B ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ m ∧ b ≠ m ∧ a ≠ b ∧
      0 < (⟪x y, x a⟫_ℝ * ⟪x y, x b⟫_ℝ) * (⟪x z, x a⟫_ℝ * ⟪x z, x b⟫_ℝ)

open Classical in
/-- **Low rays**, sharper than the text (`S/3` instead of `S`): if `T` contains all orthogonal triples,
`(1 + c) ∑ D(u, v) ≥ (L - U - S)/3`, the sum over the low rays `u` and their extra neighbours `v`. -/
def LowSum (c : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x →
    (∀ B, B ∈ T ↔ (orthGraph x).IsNClique 3 B) →
    (((lowTurns x T).card : ℝ) - untouched x T - (sameQuarter x T).card) / 3 ≤
      (1 + c) * ∑ u with Low x T u, ∑ v ∈ extras x T u, D x T u v

end Rays

end Turns
