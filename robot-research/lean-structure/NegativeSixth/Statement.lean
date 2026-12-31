import ExceptionalTurn.Later
import TwoAverages.Main
import ThirtyFiveContacts.Slice

/-!
# A negative sixth harmonic forces 39 contacts: definitions and statements

Source: math-model 057za (`turn-count/057za-negative-sixth-harmonic.md`), by another model.  Definitions and statements (as `Prop`s) only;
proofs in the other files, main theorems in `Main.lean`.  Hypotheses that are not proved here: `QuarterEstimate` (inequality (2) of the
text, one quarter of one ray), `LocalBound` (inequality (7), one ray, its mates and its marks), `SharingCase` (cited from 057y, 056p).
Inequality (3) of the text is proved, with the exact constant `cc`.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (joined: different rays, orthogonal), `BowTies.IsRays x` (nonzero vectors on
different lines), `GraphUncolourable G T` (every set of vertices without two joined ones misses a member of `T`), `Turns.Bases x T`
(`T`: a list of orthogonal triples), `Turns.nx x v` (the unit vector on the ray `v`), `PatternRule.dir` (the uniform probability on
directions: Lebesgue measure on the unit ball), `Polygon.Frame a b c` (orthonormal), `Turns.Orth R` (orthogonal matrix), `ExceptionalTurn.leg n`
(the Legendre polynomial of degree `2n`), `JK φ R = ∑ φ(R i j)`, `JB φ x A B` (the same for the cosines of two bases).  For a base `A` of `T`
and `v ∈ A`: `TwoAverages.partners x T A v`: the bases in contact with `A` at `v`; `marks x T A v`: the opposite rays, each once;
`numContacts x T`: the number `N` of contacts; `NoChoice`: every choice of one ray in each base chooses both ends of some contact;
`ExceptionalTurn.Wb x T A v`: `v` wins `A` and a stronger mark wins its base; `Fend x A v y = cos² 2α`; `Rmat ε s t u`: the matrices `R_ε`.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace NegativeSixth

open Turns (nx Orth)
open TwoAverages (partners marks numContacts NoChoice)
open ExceptionalTurn (leg JK JB Wb Rmat TurnList Mat)
open TurnsHarmonic (Fend)
open PatternRule (dir)
open Polygon (Frame)

/-! ### 1. The kernel with a negative sixth harmonic -/

/-- `P₄ - (20/9) P₆`. -/
noncomputable def kap (t : ℝ) : ℝ := leg 2 t - 20 / 9 * leg 3 t

/-- **The product identity (4)**, `D = 11/4`.  Only the rows have to be unit vectors. -/
def ProductIdentity : Prop :=
  ∀ R : Mat, (∀ i, R i 0 ^ 2 + R i 1 ^ 2 + R i 2 ^ 2 = 1) →
    11 / 4 - JK kap R = 385 / 4 * ∑ i, R i 0 ^ 2 * R i 1 ^ 2 * R i 2 ^ 2

/-- `J ≤ D`, with equality exactly for frames with a common ray (an entry `±1`). -/
def EqualityCase : Prop :=
  ∀ R : Mat, Orth R → JK kap R ≤ 11 / 4 ∧ (JK kap R = 11 / 4 ↔ ∃ i j, R i j ^ 2 = 1)

/-- **`J` at a contact** (the entry 00 is 0). -/
def ContactValue : Prop :=
  ∀ R : Mat, Orth R → R 0 0 = 0 →
    JK kap R = (176 - 385 * (1 - (1 - 2 * R 1 0 ^ 2) ^ 2) * (1 - (1 - 2 * R 0 1 ^ 2) ^ 2)) / 64

/-! ### 2. The degree-six vector -/

/-- The space of the vectors. -/
abbrev H : Type := EuclideanSpace ℝ (Fin 13)

/-- The 13 solid harmonics of degree six. -/
def har (x y z : ℝ) : Fin 13 → ℝ :=
  let N := x ^ 2 + y ^ 2 + z ^ 2
  ![231 * z ^ 6 - 315 * z ^ 4 * N + 105 * z ^ 2 * N ^ 2 - 5 * N ^ 3,
    z * (33 * z ^ 4 - 30 * z ^ 2 * N + 5 * N ^ 2) * x, z * (33 * z ^ 4 - 30 * z ^ 2 * N + 5 * N ^ 2) * y,
    (33 * z ^ 4 - 18 * z ^ 2 * N + N ^ 2) * (x ^ 2 - y ^ 2), (33 * z ^ 4 - 18 * z ^ 2 * N + N ^ 2) * (2 * x * y),
    z * (11 * z ^ 2 - 3 * N) * (x ^ 3 - 3 * x * y ^ 2), z * (11 * z ^ 2 - 3 * N) * (3 * x ^ 2 * y - y ^ 3),
    (11 * z ^ 2 - N) * (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4), (11 * z ^ 2 - N) * (4 * x ^ 3 * y - 4 * x * y ^ 3),
    z * (x ^ 5 - 10 * x ^ 3 * y ^ 2 + 5 * x * y ^ 4), z * (5 * x ^ 4 * y - 10 * x ^ 2 * y ^ 3 + y ^ 5),
    x ^ 6 - 15 * x ^ 4 * y ^ 2 + 15 * x ^ 2 * y ^ 4 - y ^ 6, 6 * x ^ 5 * y - 20 * x ^ 3 * y ^ 3 + 6 * x * y ^ 5]

/-- The weights that make them orthonormal, up to a common factor. -/
noncomputable def wei : Fin 13 → ℝ :=
  ![1 / 256, 21 / 64, 21 / 64, 105 / 512, 105 / 512, 105 / 128, 105 / 128, 63 / 256, 63 / 256, 693 / 128, 693 / 128, 231 / 512, 231 / 512]

/-- **`Y(p)`**, the unit evaluation vector of the harmonics of degree six at the direction of `p ≠ 0`.  Its only property that matters is
`AdditionFormula`. -/
noncomputable def YY (p : E) : H := WithLp.toLp 2 fun k => √(wei k) * har (p 0) (p 1) (p 2) k / ‖p‖ ^ 6

/-- `Y(p)·Y(q) = P₆(cos)`. -/
def AdditionFormula : Prop := ∀ p q : E, p ≠ 0 → q ≠ 0 → ⟪YY p, YY q⟫_ℝ = leg 3 (⟪p, q⟫_ℝ / (‖p‖ * ‖q‖))

/-- **The vector of an event**, `V(S) = ∫_S Y(p) dp`. -/
noncomputable def VV (S : Set E) : H := ∫ p in S, YY p ∂dir

/-- `U` of an orthonormal frame: `(∑ Y)/√(9/8)`. -/
noncomputable def UF (a b c : E) : H := (√(9 / 8))⁻¹ • (YY a + YY b + YY c)

section Rays
variable {V : Type}

/-- `U(A)` for a base of rays. -/
noncomputable def UB (x : V → E) (A : Finset V) : H := (√(9 / 8))⁻¹ • ∑ v ∈ A, YY (x v)

/-- **`E = ‖∑ U(A)‖²`**. -/
noncomputable def EE (x : V → E) (T : Finset (Finset V)) : ℝ := ‖∑ A ∈ T, UB x A‖ ^ 2

/-- `L`: the number of marks, duplicates at one occurrence removed. -/
noncomputable def LL (x : V → E) (T : Finset (Finset V)) : ℕ := ∑ A ∈ T, ∑ v ∈ A, (marks x T A v).card

/-- **Inequality (5)**, the pairs of different bases as ordered pairs, with the factor 1/2.  It holds for every list of bases. -/
def InequalityFive : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), (∀ v, x v ≠ 0) → Turns.Bases x T →
    (∑ q ∈ T.offDiag, (11 / 4 - JB kap x q.1 q.2)) / 2 ≤ 11 / 4 * (T.card : ℝ) ^ 2 / 2 + 5 * EE x T / 4

end Rays

/-! ### 3. The events in one quarter, and the moment bound -/

/-- **The error event of one quarter**: the frame is `a b c`; `p` has positive coordinates at `b`, `c` (or both negative), `a` is stronger
than `b` and `c`, and some mark `y ∈ Y` is stronger than `a`. -/
def QW (a b c : E) (Y : Finset E) : Set E :=
  {p | 0 < ⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ ∧ ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ∃ y ∈ Y, ⟪p, a⟫_ℝ ^ 2 < ⟪p, y⟫_ℝ ^ 2}

/-- The bisector of the quarter. -/
noncomputable def bis (b c : E) : E := (√2)⁻¹ • (b + c)

/-- **HYPOTHESIS (inequality (2) of the text)**, with the numbers `P` and `Q` in place of `16365·10⁻⁶` and `2250·10⁻⁶`: in one quarter with
the marks `Y`, `Pr(W) + ‖V(W) - V(W₀)‖ ≤ P + Q (|Y| - 1)`.  `W₀` has the bisector as its only mark. -/
def QuarterEstimate (P Q : ℝ) : Prop :=
  ∀ (a b c : E) (Y : Finset E), Frame a b c → (∀ y ∈ Y, ‖y‖ = 1 ∧ ⟪a, y⟫_ℝ = 0 ∧ 0 < ⟪b, y⟫_ℝ * ⟪c, y⟫_ℝ) →
    dir.real (QW a b c Y) + ‖VV (QW a b c Y) - VV (QW a b c {bis b c})‖ ≤ P + Q * (Y.card - 1)

/-- The numbers of the text. -/
def Two : Prop := QuarterEstimate (16365 / 10 ^ 6) (2250 / 10 ^ 6)

/-- **The constant `c` of (3)**, exact: `0.0422113…`. -/
noncomputable def cc : ℝ :=
  √2 * Real.sin (Real.pi / 8) * (9 + 102 * Real.cos (Real.pi / 8) ^ 2 - 6 * Real.cos (Real.pi / 8) ^ 4) /
    (80 * Real.pi * √(1 + Real.cos (Real.pi / 8) ^ 2) ^ 5)

/-- **(3) of the text**: the six quarters of a base; the negative quarters are written with `-c` for `c`. -/
def InequalityThree : Prop :=
  (∀ a b c : E, Frame a b c → VV (QW a b c {bis b c}) + VV (QW a b (-c) {bis b (-c)}) + VV (QW b c a {bis c a}) + VV (QW b c (-a) {bis c (-a)})
    + VV (QW c a b {bis a b}) + VV (QW c a (-b) {bis a (-b)}) = cc • UF a b c) ∧ 42150 / 10 ^ 6 ≤ cc

/-- **The moment bound (1) at every number of bases**, from the local estimate (2) with any numbers `P`, `Q`. -/
def MomentBound (P Q : ℝ) : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → GraphUncolourable (orthGraph x) T →
    cc * √(EE x T) ≤ 6 * T.card * P + Q * (LL x T - 6 * T.card) - 1

/-- **(1) with the numbers of the text.** -/
def MomentBoundOne : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → GraphUncolourable (orthGraph x) T →
    42150 * √(EE x T) ≤ 6 * T.card * 16365 + 2250 * (LL x T - 6 * T.card) - 10 ^ 6

/-! ### 4. The prices and the rewards -/

/-- The coefficients `aᵢⱼ`, `j < i ≤ 4`. -/
def coef : Fin 5 → Fin 5 → ℝ :=
  ![![0, 0, 0, 0, 0], ![1358, 0, 0, 0, 0], ![8412, -2011, 0, 0, 0], ![-16774, -3359, 98750, 0, 0], ![11098, 8040, -100000, 90890, 0]]

/-- **The price** `M(X, Y)` of a contact at its end with the angle `α`, `X = cos² 2α`, `Y = cos² 2β`. -/
noncomputable def mu39 (X Y : ℝ) : ℝ :=
  565 * (176 - 385 * (1 - X) * (1 - Y)) / 128 + ∑ i : Fin 5, ∑ j : Fin 5, coef i j * (X ^ (i : ℕ) * Y ^ (j : ℕ) - Y ^ (i : ℕ) * X ^ (j : ℕ))

/-- `w(s) = (10 - 19 s)₊`. -/
noncomputable def w19 (s : ℝ) : ℝ := max 0 (10 - 19 * s)

/-- `(D - J(R)) w(s)/(w(s) + w(b) + w(c))`, `b`, `c` the moduli of the entries `i j`, `k l`. -/
noncomputable def rewA (R : Mat) (s : ℝ) (i j k l : Fin 3) : ℝ :=
  w19 s / (w19 s + w19 |R i j| + w19 |R k l|) * (11 / 4 - JK kap R)

/-- **The reward `B`** of a turn, `s = |y·z|`, `t`, `u` the tangents of the angles at its ends; 0 if `s ≥ tu` or `w(s) = 0`.  The other
entries on the exceptional permutation are the places 11, 22 for `R₊` and 12, 21 for `R₋`. -/
noncomputable def rew39 (s t u : ℝ) : ℝ :=
  if s < t * u then min (rewA (Rmat 1 s t u) s 1 1 2 2) (rewA (Rmat (-1) s t u) s 1 2 2 1) else 0

/-! ### 5. The local bound (7), without a system -/

/-- One ray `a` with its mates `b`, `c`, and `m` contacts: the mark `y i` and its mates `u i`, `v i` in the opposite base.  No mark lies on
a mate, no two marks are equal or perpendicular. -/
structure Local {m : ℕ} (a b c : E) (y u v : Fin m → E) : Prop where
  base : Frame a b c
  opp : ∀ i, Frame (y i) (u i) (v i)
  orth : ∀ i, ⟪a, y i⟫_ℝ = 0
  off : ∀ i, ⟪b, y i⟫_ℝ * ⟪c, y i⟫_ℝ ≠ 0
  ne : ∀ i j, i ≠ j → y i ≠ y j ∧ y i ≠ -y j
  full : ∀ i j, i ≠ j → ⟪y i, y j⟫_ℝ ≠ 0

/-- The event of §3: `a` wins its base and a stronger mark wins the opposite base. -/
def Wloc {m : ℕ} (a b c : E) (y u v : Fin m → E) : Set E :=
  {p | ⟪p, b⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧ ⟪p, c⟫_ℝ ^ 2 < ⟪p, a⟫_ℝ ^ 2 ∧
    ∃ i, ⟪p, a⟫_ℝ ^ 2 < ⟪p, y i⟫_ℝ ^ 2 ∧ ⟪p, u i⟫_ℝ ^ 2 < ⟪p, y i⟫_ℝ ^ 2 ∧ ⟪p, v i⟫_ℝ ^ 2 < ⟪p, y i⟫_ℝ ^ 2}

/-- The tangent of the angle from `a` to the nearer of two perpendicular lines in a plane through `a`, `u` on one of them. -/
noncomputable def tanA (a u : E) : ℝ := Real.tan (min (Real.arccos |⟪a, u⟫_ℝ|) (Real.pi / 2 - Real.arccos |⟪a, u⟫_ℝ|))

/-- **The score** `S = 10⁶ Pr(W) + ∑ M - μ ∑ B`, `μ = 565`, the rewards for the turns `y i - a - y j`, `(i, j) ∈ P`. -/
noncomputable def scoreL {m : ℕ} (a b c : E) (y u v : Fin m → E) (P : Finset (Fin m × Fin m)) : ℝ :=
  10 ^ 6 * dir.real (Wloc a b c y u v) + ∑ i, mu39 ((1 - 2 * ⟪y i, b⟫_ℝ ^ 2) ^ 2) ((1 - 2 * ⟪a, u i⟫_ℝ ^ 2) ^ 2)
    - 565 * ∑ q ∈ P, rew39 |⟪y q.1, y q.2⟫_ℝ| (tanA a (u q.2)) (tanA a (u q.1))

/-- **HYPOTHESIS: the local bound (7)**, `S ≤ 27085 + 6535 (m - 2)` for some set of turns, each once.  At most ten contacts:
there are eleven disjoint bases. -/
def LocalBound : Prop :=
  ∀ {m : ℕ} (a b c : E) (y u v : Fin m → E), m ≤ 10 → Local a b c y u v →
    ∃ P : Finset (Fin m × Fin m), (∀ q ∈ P, q.1 < q.2) ∧ scoreL a b c y u v P ≤ 27085 + 6535 * ((m : ℝ) - 2)

/-! ### 6. The count -/

section Rays
variable {V : Type}

/-- The setting of section 3: disjoint bases, and `T` contains every orthogonal triple of the rays it covers. -/
structure DisjointFull (x : V → E) (T : Finset (Finset V)) : Prop where
  rays : BowTies.IsRays x
  bases : Turns.Bases x T
  disj : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B
  full : ∀ B, B ⊆ T.biUnion id → (orthGraph x).IsNClique 3 B → B ∈ T

/-- **Inequality (6)**, for any list of bases in which no choice of representatives avoids the contacts (sharing permitted) and any list `P`
of turns in which every path occurs once. -/
def InequalitySix : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → NoChoice (orthGraph x) T →
    ∀ P : Finset (Turns.Turn V), TurnList x T P →
      (10 : ℝ) ^ 6 ≤ ∑ A ∈ T, ∑ v ∈ A, (10 ^ 6 * dir.real (Wb x T A v)
          + ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, mu39 (Fend x A v y) (Fend x B y v))
        - 565 * ∑ p ∈ P, rew39 (ExceptionalTurn.sT x p) (ExceptionalTurn.tT x p) (ExceptionalTurn.uT x p)
        + 565 * (11 / 4 * ((T.card : ℝ) ^ 2 / 2 - numContacts x T) + 5 * EE x T / 4)

end Rays

/-- **HYPOTHESIS: the case with a shared ray**, cited from 057y (with its section 4) and 056p: exactly eleven bases, two of them with a
common ray, uncolourable: at least 39 contacts. -/
def SharingCase : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ B, B ∈ T ↔ (orthGraph x).IsNClique 3 B) → T.card = 11 →
    (∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ ¬Disjoint A B) → GraphUncolourable (orthGraph x) T → 39 ≤ numContacts x T

/-- **`E ≤ 6`** for an uncolourable list of eleven bases (sharing permitted) with at most 76 marks. -/
def SmallE : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → GraphUncolourable (orthGraph x) T →
    T.card = 11 → LL x T ≤ 76 → EE x T ≤ 6

/-- **At least 39 contacts**, eleven disjoint bases. -/
def DisjointCase : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), DisjointFull x T → T.card = 11 → GraphUncolourable (orthGraph x) T →
    39 ≤ numContacts x T

/-- **At least 39 contacts**: an uncolourable family of rays with exactly eleven orthogonal triples. -/
def ThirtyNine : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → (∀ B, B ∈ T ↔ (orthGraph x).IsNClique 3 B) → T.card = 11 →
    GraphUncolourable (orthGraph x) T → 39 ≤ numContacts x T

end NegativeSixth
