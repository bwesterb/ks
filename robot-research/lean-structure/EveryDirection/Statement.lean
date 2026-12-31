import Islands.Main
import Exchange.Statement
import PatternRule.Statement

/-!
# Every direction works through fourteen bases: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 039e (`islands/039e-every-direction.md`).

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (`lean-rules`); `Near q y`: the lines of `q` and `y` are
less than 45 degrees apart, `Far q y`: more than 45 degrees (`Exchange`); `cap x q`: the rays near `q`, `failing T D`: the
bases of `T` without a member in `D` (`OneMistake`); `Uncolourable x T`, `single x T` (the directions at which exactly one
base of `T` has no ray nearer than 45 degrees), `islands x T` (`Islands`, math-model 038); `gap a b c`, `c45 = 1/√2`,
`g = 3/√2 - 2` (`StarBases`); `dir`: the uniform probability measure on directions (`PatternRule`).

A direction is a nonzero vector, `q` and `-q` are the same direction.  "A cap selects `y`" means `Near q y` for its pole `q`.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands Exchange

namespace EveryDirection

open StarBases (gap g c45)
open PatternRule (dir)

variable {V : Type}

/-! ### 1. The hypothesis -/

/-- `T` is a finite list of orthogonal triples of the nonzero vectors `x v`, and **no cap hits all of them**: at every
direction some triple of `T` has no ray nearer than 45 degrees.  Weaker than `Uncolourable x T`.  Rays in no base, repeated
lines and (with repeated rays) repeated bases are allowed. -/
structure NoCap (x : V → E) (T : Finset (Finset V)) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  triples : ∀ t ∈ T, (orthGraph x).IsNClique 3 t
  stuck : ∀ q : E, q ≠ 0 → ∃ t ∈ T, ∀ v ∈ t, ¬Near q (x v)

/-- `Q` consists of orthogonal triples. -/
def Triples (x : V → E) (Q : Finset (Finset V)) : Prop := ∀ t ∈ Q, (orthGraph x).IsNClique 3 t

/-- The directions `q` at which exactly one base of `T` fails, no base of `Q` fails, all vectors in `P` are selected and
all vectors in `Z` are more than 45 degrees away.  (With `Q ⊆ T`: the failing base is none of `Q`.) -/
def region (x : V → E) (T Q : Finset (Finset V)) (P Z : Finset E) : Set E :=
  {q | q ∈ single x T ∧ (∀ t ∈ Q, ∃ v ∈ t, Near q (x v)) ∧ (∀ y ∈ P, Near q y) ∧ ∀ z ∈ Z, Far q z}

/-! ### 2. Section 1 of the text: the weighted average -/

/-- The density `3 (p·q)²` at the direction `q`, for a unit vector `p`. -/
noncomputable def wt (p q : E) : ℝ := 3 * (⟪p, q⟫_ℝ ^ 2 / ‖q‖ ^ 2)

/-- `a = 1 - 5c/4`. -/
noncomputable def ca : ℝ := 1 - 5 / 4 * c45
/-- `b = 3c/4`. -/
noncomputable def cb : ℝ := 3 / 4 * c45

/-- The squared cosine of `p` and `y`. -/
noncomputable def cs (p y : E) : ℝ := ⟪p, y⟫_ℝ ^ 2 / (‖p‖ ^ 2 * ‖y‖ ^ 2)

/-- **(1)**: `3 (p·q)²` is a probability density; it gives the cap of `y` the weight `a + b (p·y)²`, and every gap of a
base the weight `g`, whatever `p` is. -/
def SameCost : Prop :=
  ∀ p : E, ‖p‖ = 1 → ∫ q, wt p q ∂dir = 1 ∧
    (∀ y : E, y ≠ 0 → ∫ q in {q | Near q y}, wt p q ∂dir = ca + cb * cs p y) ∧
    ∀ a b c : E, a ≠ 0 → b ≠ 0 → c ≠ 0 → ⟪a, b⟫_ℝ = 0 → ⟪a, c⟫_ℝ = 0 → ⟪b, c⟫_ℝ = 0 →
      ∫ q in gap a b c, wt p q ∂dir = g

/-- **(3)**, the general rule, with bases `Q` that must not fail; (2) is the case of empty `Q`, `P`, `Z`. -/
def GeneralRule : Prop :=
  ∀ {V : Type} (x : V → E) (T Q : Finset (Finset V)) (P Z : Finset E), NoCap x T → Triples x Q →
    (∀ y ∈ P, y ≠ 0) → (∀ z ∈ Z, z ≠ 0) → ∀ p : E, ‖p‖ = 1 →
      2 - (T.card + Q.card) * g - ∑ y ∈ P, (1 - ca - cb * cs p y) - ∑ z ∈ Z, (ca + cb * cs p z) ≤
        ∫ q in region x T Q P Z, wt p q ∂dir

/-- **The matrix form of (2)**: the least eigenvalue of `∫ q qᵀ` over the directions with one failure is at least `B/3`. -/
def MatrixForm : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), NoCap x T → ∀ v : E,
    (2 - T.card * g) / 3 * ‖v‖ ^ 2 ≤ ∫ q in single x T, ⟪v, q⟫_ℝ ^ 2 / ‖q‖ ^ 2 ∂dir

/-- `∑_{y ∈ P} y yᵀ - ∑_{z ∈ Z} z zᵀ`, all vectors scaled to length 1, applied to `v`. -/
noncomputable def form (P Z : Finset E) (v : E) : E :=
  ∑ y ∈ P, (⟪y, v⟫_ℝ / ‖y‖ ^ 2) • y - ∑ z ∈ Z, (⟪z, v⟫_ℝ / ‖z‖ ^ 2) • z

/-- **The best `p` in (3) is the top eigenvector** of `form P Z`: there is an eigenvalue `μ` with a unit eigenvector `p`
for which (3) has the left side below, and no other unit vector gives a larger one (`μ` may be negative or 0). -/
def BestDirection : Prop :=
  ∀ P Z : Finset E, (∀ y ∈ P, y ≠ 0) → (∀ z ∈ Z, z ≠ 0) → ∃ (μ : ℝ) (p : E), ‖p‖ = 1 ∧ form P Z p = μ • p ∧
    (∀ p' : E, ‖p'‖ = 1 → ∑ y ∈ P, cs p' y - ∑ z ∈ Z, cs p' z ≤ μ) ∧
    ∀ {V : Type} (x : V → E) (T Q : Finset (Finset V)), NoCap x T → Triples x Q →
      2 - (T.card + Q.card) * g - P.card * (1 - ca) - Z.card * ca + cb * μ ≤ ∫ q in region x T Q P Z, wt p q ∂dir

/-! ### 3. Section 2 of the text: counts -/

/-- The islands on which the prescriptions hold on a set of positive area (so also at generic poles). -/
def good (x : V → E) (T Q : Finset (Finset V)) (P Z : Finset E) : Set (Set E) :=
  {I | I ∈ islands x T ∧ 0 < dir.real (I ∩ region x T Q P Z)}

/-- **One island** has at most the share `F(1) = 0.0205…`, without the hypothesis "no colouring": "no cap" is enough. -/
def IslandArea : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), NoCap x T → (islands x T).Finite ∧ ∀ I ∈ islands x T, dir.real I ≤ F 1

/-- On an island a prescription for a ray of a base holds everywhere or nowhere. -/
def Throughout : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), NoCap x T → ∀ I ∈ islands x T, ∀ q ∈ I, ∀ r ∈ I,
    q ∈ single x T ∧ failing T (cap x q) = failing T (cap x r) ∧
    ∀ v, (∃ t ∈ T, v ∈ t) → (Near q (x v) ↔ Near r (x v)) ∧ (Near q (x v) ∨ Far q (x v))

/-- The least numbers of islands in one row: one 1, one 0, two 0s, and a 1 with a 0 that is nearly orthogonal. -/
def Row (n n1 n0 n00 n10 : ℕ) : Prop :=
  ∀ {V : Type} (x : V → E) (T Q : Finset (Finset V)), NoCap x T → Triples x Q → T.card + Q.card ≤ n →
    (∀ y : E, y ≠ 0 → n1 ≤ (good x T Q {y} ∅).ncard) ∧
    (∀ z : E, z ≠ 0 → n0 ≤ (good x T Q ∅ {z}).ncard) ∧
    (∀ z z' : E, z ≠ 0 → z' ≠ 0 → n00 ≤ (good x T Q ∅ {z, z'}).ncard) ∧
    ∀ y z : E, y ≠ 0 → z ≠ 0 → |⟪y, z⟫_ℝ| ≤ 0.22 * (‖y‖ * ‖z‖) → n10 ≤ (good x T Q {y} {z}).ncard

/-- **The table** (0 where the text has no entry).  For `Q = ∅` these are the rows of the text; `|T| = n - k` and any `k`
bases `Q`: the failing base is none of `Q`. -/
def Table : Prop :=
  Row 11 6 19 9 4 ∧ Row 12 4 15 6 2 ∧ Row 13 2 11 4 0 ∧ Row 14 1 7 2 0 ∧ Row 15 0 3 0 0

/-- **A basis of a list of at most twelve**: each member is 1 on at least four islands, and no island counts twice. -/
def TwelveBasis : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), NoCap x T → T.card ≤ 12 → ∀ t ∈ T,
    (∀ v ∈ t, 4 ≤ {I ∈ islands x T | ∀ q ∈ I, Near q (x v)}.ncard) ∧
    ∀ v ∈ t, ∀ w ∈ t, v ≠ w →
      Disjoint {I ∈ islands x T | ∀ q ∈ I, Near q (x v)} {I ∈ islands x T | ∀ q ∈ I, Near q (x w)}

/-- **A 1 and a 0**: possible for `|y·z| ≤ 0.775` with eleven bases and for `|y·z| ≤ 0.511` with twelve. -/
def OneAndZero : Prop :=
  ∀ {V : Type} (x : V → E) (T Q : Finset (Finset V)), NoCap x T → Triples x Q → ∀ y z : E, y ≠ 0 → z ≠ 0 →
    (T.card + Q.card ≤ 11 → |⟪y, z⟫_ℝ| ≤ 0.775 * (‖y‖ * ‖z‖) → (region x T Q {y} {z}).Nonempty) ∧
    (T.card + Q.card ≤ 12 → |⟪y, z⟫_ℝ| ≤ 0.511 * (‖y‖ * ‖z‖) → (region x T Q {y} {z}).Nonempty)

/-- **Zeros orthogonal to a prescribed one are free.** -/
def FreeZeros : Prop :=
  ∀ {V : Type} (x : V → E) (T Q : Finset (Finset V)) (y : E), y ≠ 0 → ∀ q ∈ region x T Q {y} ∅,
    ∀ z : E, z ≠ 0 → ⟪y, z⟫_ℝ = 0 → Far q z

/-- **The radius version**: for `d³ < B = 2 - |T| g` a direction with one failure has `|q·p| > d`; the mass there is at
least `B - d³`. -/
def Radius : Prop :=
  ∀ {V : Type} (x : V → E) (T Q : Finset (Finset V)), NoCap x T → Triples x Q → ∀ p : E, ‖p‖ = 1 → ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
    2 - (T.card + Q.card) * g - d ^ 3 ≤ ∫ q in {q ∈ region x T Q ∅ ∅ | d * ‖q‖ < |⟪q, p⟫_ℝ|}, wt p q ∂dir

/-- The angle between the lines of `p` and `y`, at most `π/2`. -/
noncomputable def ang (p y : E) : ℝ := Real.arccos (|⟪p, y⟫_ℝ| / (‖p‖ * ‖y‖))

/-- **Clusters**: all members of a finite set of directions, each at an angle less than `45° - arccos (B^(1/3))` from `p`,
are selected together with one failure, if `|T| + |Q| ≤ 16` (so that `B > 0`; for `B ≤ 0` the text says nothing).
The angle `arccos (B^(1/3))` is less than 29.19°, 35.28°, 41.37° for 11, 12, 13 bases. -/
def Clusters : Prop :=
  (∀ {V : Type} (x : V → E) (T Q : Finset (Finset V)), NoCap x T → Triples x Q → T.card + Q.card ≤ 16 →
    ∀ p : E, p ≠ 0 → ∀ C : Finset E,
    (∀ y ∈ C, y ≠ 0 ∧ ang p y + Real.arccos ((2 - (T.card + Q.card) * g) ^ (1 / 3 : ℝ)) < Real.pi / 4) →
    (region x T Q C ∅).Nonempty) ∧
  Real.arccos ((2 - 11 * g) ^ (1 / 3 : ℝ)) < 29.19 / 180 * Real.pi ∧
  Real.arccos ((2 - 12 * g) ^ (1 / 3 : ℝ)) < 35.28 / 180 * Real.pi ∧
  Real.arccos ((2 - 13 * g) ^ (1 / 3 : ℝ)) < 41.37 / 180 * Real.pi

/-! ### 4. Section 3 of the text: fourteen bases -/

/-- **Every direction works through fourteen bases.**  No cap hits all of the at most 14 bases `T`: for every direction
`p` (it need not be a ray of the family) some cap selects `p` and misses exactly one base. -/
def EveryDirectionWorks : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), NoCap x T → T.card ≤ 14 → ∀ p : E, p ≠ 0 →
    ∃ q : E, q ≠ 0 ∧ Near q p ∧ (failing T (cap x q)).card = 1

/-- The same for lists without a colouring. -/
def EveryDirectionUncolourable : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T → T.card ≤ 14 → ∀ p : E, p ≠ 0 →
    ∃ q : E, q ≠ 0 ∧ Near q p ∧ (failing T (cap x q)).card = 1

/-- **A plane switched off**: all rays in the plane orthogonal to `p` are 0 (strictly more than 45 degrees away) and
exactly one base fails. -/
def PlaneOff : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), NoCap x T → T.card ≤ 14 → ∀ p : E, p ≠ 0 →
    ∃ q : E, q ≠ 0 ∧ (∀ z : E, z ≠ 0 → ⟪p, z⟫_ℝ = 0 → Far q z) ∧ (failing T (cap x q)).card = 1

/-- **More**: the failing base can be kept out of any set `Q` with `|T| + |Q| ≤ 14`, and the area is more than 0.0000437. -/
def EveryDirectionAvoiding : Prop :=
  ∀ {V : Type} (x : V → E) (T Q : Finset (Finset V)), NoCap x T → Triples x Q → T.card + Q.card ≤ 14 → ∀ p : E, p ≠ 0 →
    0.0000437 < dir.real (region x T Q {p} ∅)

end EveryDirection
