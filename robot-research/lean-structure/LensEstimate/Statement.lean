import ExceptionalTurn.Later
import TwoAverages.Main

/-!
# Thirty-eight contacts for eleven real bases: definitions and statements

Source: math-model 057z (`turn-count/057z-thirty-eight-contacts.md`), by another model.  Definitions and statements (as `Prop`s)
only; proofs in the other files, main theorems in `Main.lean`.  Inequality (5) is `LocalBound`; it is
proved in `Cases.lean` from the numbers that `lens.cpp` calculates, the ONE hypothesis `LocalNumbers` in `Reals.lean`; the case of bases that share a ray is cited from 057y, 056p: `SharingCase`.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (joined: different rays, orthogonal), `BowTies.IsRays x` (nonzero vectors on
different lines), `GraphUncolourable G T` (every set of vertices without two joined ones misses a member of `T`), `Turns.Bases x T`
(`T`: a list of orthogonal triples), `Turns.nx x v` (the unit vector on the ray `v`), `PatternRule.dir` (the uniform probability on
directions).  For a base `A` of `T` and `v ∈ A`: `TwoAverages.partners x T A v`: the bases in contact with `A` at `v`, `m` is their number;
`marks x T A v`: the opposite rays; `numContacts x T`: the number `N` of contacts; `Turns.untouched x T`: the number `U` of missing pairs;
`ExceptionalTurn.Wb x T A v`: `v` wins `A` and a stronger mark wins its base; `Fend x A v y = cos² 2α`; `Rmat ε s t u`: the matrices `R_ε`;
`TurnsHarmonic.JJ`: `J`; `TurnList x T P`: `P` is a set of turns, every path once.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace LensEstimate

open Turns (nx Orth)
open TwoAverages (partners marks numContacts)
open ExceptionalTurn (Wb Rmat TurnList sT tT uT)
open TurnsHarmonic (Fend JJ)
open PatternRule (dir)

/-! ### 1. The lens lemma -/

/-- `g(R) = D - J(R)`, `D = 21/4`: `g(R) = 35 (3 - ∑ R⁴)/8`. -/
noncomputable def gJ (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := 21 / 4 - JJ R

/-- The directions `p` at an angle less than `ρ`, `sin ρ = r`, from one of the four body diagonals `±a ± b ± c` of an orthonormal
frame: `∑ |p · aᵢ| > √3 cos ρ |p|`. -/
def KF (r : ℝ) (a : Fin 3 → E) : Set E := {p | 3 * (1 - r ^ 2) * ‖p‖ ^ 2 < (∑ i, |⟪p, a i⟫_ℝ|) ^ 2}

/-- **The lens lemma**, inequality (1), with the factor `L`, the radius `r = sin ρ` and the level `G`. -/
def LensLemma (L r G : ℝ) : Prop :=
  ∀ a b : Fin 3 → E, Orthonormal ℝ a → Orthonormal ℝ b →
    max 0 (G - gJ (Matrix.of fun i j => ⟪a i, b j⟫_ℝ)) ≤ L * dir.real (KF r a ∩ KF r b)

section Rays
variable {V : Type}

/-- `K(A)` for a base of rays, any radius. -/
def KA (r : ℝ) (x : V → E) (A : Finset V) : Set E := {p | 3 * (1 - r ^ 2) * ‖p‖ ^ 2 < (∑ v ∈ A, |⟪p, nx x v⟫_ℝ|) ^ 2}

/-- `v` wins `A`. -/
def WinA (x : V → E) (A : Finset V) (v : V) : Set E := {p | ∀ w ∈ A, w ≠ v → ⟪p, nx x w⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2}

/-- `E_v`: `p` is in `K(A)`, `v` wins `A`, and `W_v` fails. -/
def Ev (r : ℝ) (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : Set E := (KA r x A ∩ WinA x A v) \ Wb x T A v

/-! ### 2. The costs of a ray -/

/-- `C_v = 10⁶ Pr(W_v) + 85 μ (6 - m)₊ Pr(E_v) + 1510 (2 - m)₊`, `μ = 498`, `sin ρ = 13/80`. -/
noncomputable def cost (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : ℝ :=
  10 ^ 6 * dir.real (Wb x T A v)
    + 85 * 498 * max 0 (6 - ((partners x T A v).card : ℝ)) * dir.real (Ev (13 / 80) x T A v)
    + 1510 * max 0 (2 - ((partners x T A v).card : ℝ))

/-- The coefficients `cᵢⱼ`, `j < i ≤ 4`. -/
def coef : Fin 5 → Fin 5 → ℝ :=
  ![![0, 0, 0, 0, 0], ![1222, 0, 0, 0, 0], ![5208, -35176, 0, 0, 0], ![-13699, 91308, -100000, 0, 0], ![10293, -49100, 5810, 100000, 0]]

/-- **The price** `M(X, Y)` of a contact at its end with the angle `α`, `X = cos² 2α`, `Y = cos² 2β`. -/
noncomputable def mu38 (X Y : ℝ) : ℝ :=
  498 * (-77 + 105 * (X + Y) + 35 * X * Y) / 64 + ∑ i : Fin 5, ∑ j : Fin 5, coef i j * (X ^ (i : ℕ) * Y ^ (j : ℕ) - Y ^ (i : ℕ) * X ^ (j : ℕ))

/-- `w(s) = (10 - 21 s)₊`. -/
noncomputable def w10 (s : ℝ) : ℝ := max 0 (10 - 21 * s)

/-- `(g(R) - 2)₊ w(s)/(w(s) + w(b) + w(c))`, `b`, `c` the moduli of the entries `i j`, `k l`. -/
noncomputable def rewA (R : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) (i j k l : Fin 3) : ℝ :=
  w10 s / (w10 s + w10 |R i j| + w10 |R k l|) * max 0 (gJ R - 2)

/-- **The reward `B`** of a turn, `s = |y·z|`, `t`, `u` the tangents of the angles at its ends; 0 if `s ≥ tu` or `w(s) = 0`.  The other
entries on the exceptional permutation are the places 11, 22 for `R₊` and 12, 21 for `R₋`. -/
noncomputable def rewL (s t u : ℝ) : ℝ :=
  if s < t * u then min (rewA (Rmat 1 s t u) s 1 1 2 2) (rewA (Rmat (-1) s t u) s 1 2 2 1) else 0

/-- `P` is a set of turns `y - v - z` between marks `y`, `z` of `v`, supplied by the bases in contact with `A` at `v`; every path once. -/
def TurnsAt (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) (P : Finset (Turns.Turn V)) : Prop :=
  TurnList x T P ∧ ∀ p ∈ P, p.m = v ∧ p.y ∈ marks x T A v ∧ p.z ∈ marks x T A v ∧ p.B ∈ partners x T A v ∧ p.C ∈ partners x T A v

/-- **The score** `S_v = C_v + ∑ M - μ ∑ B`, the sums over the contacts at `v` and over the turns in `P`. -/
noncomputable def score38 (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) (P : Finset (Turns.Turn V)) : ℝ :=
  cost x T A v + ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, mu38 (Fend x A v y) (Fend x B y v)
    - 498 * ∑ p ∈ P, rewL (sT x p) (tT x p) (uT x p)

/-! ### 3. The setting and the hypotheses -/

/-- The setting of sections 2 to 5: `T` consists of eleven disjoint bases and contains every orthogonal triple of the rays it covers. -/
structure Eleven (x : V → E) (T : Finset (Finset V)) : Prop where
  rays : BowTies.IsRays x
  bases : Turns.Bases x T
  card : T.card = 11
  disj : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B
  full : ∀ B, B ⊆ T.biUnion id → (orthGraph x).IsNClique 3 B → B ∈ T

/-- All marks of `v` lie in one open quarter between the mates of `v` in `A`. -/
def OneQuarter (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : Prop :=
  ∀ y ∈ marks x T A v, ∀ z ∈ marks x T A v, ∃ a ∈ A, ∃ b ∈ A, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧
    0 < (⟪x y, x a⟫_ℝ * ⟪x y, x b⟫_ℝ) * (⟪x z, x a⟫_ℝ * ⟪x z, x b⟫_ℝ)

end Rays

/-- **The local bound (5)** (a hypothesis in `Final.lean`; proved from the numbers `LocalNumbers` in `Cases.lean`), `S_v ≤ 27735 + 5130 (m - 2)` for some choice of turns at `v`, for the rays with at least one
contact (`m = 0` is proved: `zero_row`).  This is section 4 of the text with the calculation of `lens.cpp`; it is about one ray, its
two mates and its marks. -/
def LocalBound : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Eleven x T → ∀ A ∈ T, ∀ v ∈ A, (partners x T A v).card ≠ 0 →
    ∃ P, TurnsAt x T A v P ∧ score38 x T A v P ≤ 27735 + 5130 * (((partners x T A v).card : ℝ) - 2)

/-- **The same hypothesis with the rows of the table in section 5** that are needed for the case of exactly 38 contacts. -/
def LocalTable : Prop :=
  LocalBound ∧ ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Eleven x T → ∀ A ∈ T, ∀ v ∈ A,
    ((partners x T A v).card = 1 → score38 x T A v ∅ ≤ 16835 + 1510) ∧
    ((partners x T A v).card = 2 → OneQuarter x T A v → score38 x T A v ∅ ≤ 20448) ∧
    ((partners x T A v).card = 3 → OneQuarter x T A v → score38 x T A v ∅ ≤ 23705)

/-- **HYPOTHESIS: the case with a shared ray**, cited from 057y (with its section 4) and 056p: exactly eleven bases, two of them with a
common ray, uncolourable: at least 38 contacts (the cited bound is 39). -/
def SharingCase : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ B, B ∈ T ↔ (orthGraph x).IsNClique 3 B) → T.card = 11 →
    (∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ ¬Disjoint A B) → GraphUncolourable (orthGraph x) T → 38 ≤ numContacts x T

/-! ### 4. The statements -/

/-- **Inequality (3).**  The sum over the missing pairs is written over ordered pairs, with the factor 1/2. -/
def InequalityThree : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Eleven x T → GraphUncolourable (orthGraph x) T →
    (10 : ℝ) ^ 6 ≤ ∑ A ∈ T, ∑ v ∈ A, cost x T A v - 498 * ((∑ q ∈ T.offDiag with (Disjoint q.1 q.2 ∧
      ∀ b ∈ q.1, ∀ c ∈ q.2, ⟪x b, x c⟫_ℝ ≠ 0), max 0 (2 - (21 / 4 - TurnsHarmonic.Jp x q.1 q.2))) / 2)

/-- **Inequality (4)**, for any choice of turns `P A v` at the rays. -/
def InequalityFour : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Eleven x T → GraphUncolourable (orthGraph x) T →
    ∀ P : Finset V → V → Finset (Turns.Turn V), (∀ A ∈ T, ∀ v ∈ A, TurnsAt x T A v (P A v)) →
      (10 : ℝ) ^ 6 ≤ ∑ A ∈ T, ∑ v ∈ A, score38 x T A v (P A v) + 498 * (11 * (21 / 4) / 2 + Turns.untouched x T * (21 / 4 - 2))

/-- **At least 38 contacts**, eleven disjoint bases. -/
def DisjointCase : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Eleven x T → GraphUncolourable (orthGraph x) T → 38 ≤ numContacts x T

/-- **At least 38 contacts**: an uncolourable family of rays with exactly eleven orthogonal triples. -/
def ThirtyEight : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ B, B ∈ T ↔ (orthGraph x).IsNClique 3 B) → T.card = 11 →
    GraphUncolourable (orthGraph x) T → 38 ≤ numContacts x T

/-- **Exactly 38 contacts**, eleven disjoint bases: (a) every ray has a mark; (b) at most one ray has only one; (c) if a ray has only one,
no ray with two or three marks has them in one quarter; (d) at most one ray with two marks has them in one quarter; (e) a ray with three
marks has them in both quarters. -/
def Exactly38 : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Eleven x T → GraphUncolourable (orthGraph x) T → numContacts x T = 38 →
    let m := fun o : Finset V × V => (partners x T o.1 o.2).card
    let Q := fun o : Finset V × V => OneQuarter x T o.1 o.2
    let ray := fun o : Finset V × V => o.1 ∈ T ∧ o.2 ∈ o.1
    (∀ o, ray o → m o ≠ 0) ∧ (∀ o o', ray o → ray o' → m o = 1 → m o' = 1 → o = o') ∧
    (∀ o o', ray o → ray o' → m o = 1 → m o' = 2 → ¬Q o') ∧
    (∀ o o', ray o → ray o' → m o = 2 → m o' = 2 → Q o → Q o' → o = o') ∧ ∀ o, ray o → m o = 3 → ¬Q o

end LensEstimate
