import ExceptionalTurn.General
import TwoAverages.Statement
import TurnsHarmonic.Harmonic

/-!
# The later use, 057v: definitions and statements

Source: math-model 057v (`turn-count/057v-thirty-six-contacts.md`), by another model.  Definitions and statements (as
`Prop`s) only.  Its local estimates (sections 2, 3, 6: checked there by a program) are the ONE hypothesis `LocalScores`;
everything else of the text (the reward from (4), (6), `b ≤ 4`, (7), (1) and the theorem) is proved.

From `TwoAverages` (045): `partners x T A v`: the bases in contact with `A` at its ray `v` (`m` is their number);
`marks x T A v`: the opposite rays (`r` is their number); `numContacts x T`: the number `N` of contacts;
`repeats x T = ∑ (m - r)`: `D`; `NoChoice`: every choice of one ray in each base chooses both ends of some contact; `h0`;
`Cand p a`: `a` is a candidate at `p`.  From 040b: `Fend x A v y = cos² 2α`, `α` the angle between `y ⟂ v` and a mate of
`v` in `A`; `TurnsHarmonic.JJ`.
-/

open scoped InnerProductSpace
open TriangleRules Classical

namespace ExceptionalTurn

open Turns (nx)
open TwoAverages (partners marks numContacts repeats h0 Cand)
open TurnsHarmonic (Fend JJ)

section
variable {V : Type}

/-! ### 1. The score of an occurrence -/

/-- `v` wins `A`, but a stronger ray `y` wins its base `B`, in contact with `A` by `v ⟂ y`. -/
def Wb (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : Set E :=
  {p | (∀ w ∈ A, w ≠ v → ⟪p, nx x w⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2) ∧
    ∃ B ∈ partners x T A v, ∃ y ∈ B, (orthGraph x).Adj v y ∧ ⟪p, nx x v⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2 ∧
      ∀ w ∈ B, w ≠ y → ⟪p, nx x w⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2}

/-- `v`, a mate of it in `A`, and a mark are candidates.  Twice the charge `C` is `m h₀` minus its probability. -/
def Cb (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : Set E :=
  {p | Cand p (nx x v) ∧ (∃ w ∈ A, w ≠ v ∧ Cand p (nx x w)) ∧ ∃ y ∈ marks x T A v, Cand p (nx x y)}

/-- `J` of two bases in contact, from the two angles. -/
noncomputable def JXY (X Y : ℝ) : ℝ := (-77 + 105 * (X + Y) + 35 * X * Y) / 32

/-- The local price `M(X, Y)`. -/
noncomputable def price (X Y : ℝ) : ℝ := 200 * JXY X Y + 900 * (X - Y) + 2050 * (X ^ 2 - Y ^ 2)

/-- **The score `S`** (2) of the occurrence `(A, v)`: `10⁶ W + 74000 C + ∑ M(X, Y)`, the sum over its contacts. -/
noncomputable def score (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : ℝ :=
  10 ^ 6 * PatternRule.dir.real (Wb x T A v)
    + 37000 * ((partners x T A v).card * h0 - PatternRule.dir.real (Cb x T A v))
    + ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, price (Fend x A v y) (Fend x B y v)

/-! ### 2. The reward -/

/-- `w(v) = (5 - 11 v)₊`. -/
noncomputable def w5 (v : ℝ) : ℝ := max 0 (5 - 11 * v)

/-- One value of (4): `(D₀ - J(R)) w(s)/(w(s) + w(b) + w(c))`, `b`, `c` the moduli of the entries `i j`, `k l`. -/
noncomputable def rew1 (R : Mat) (s : ℝ) (i j k l : Fin 3) : ℝ :=
  w5 s / (w5 s + w5 |R i j| + w5 |R k l|) * (21 / 4 - JJ R)

/-- **The reward `B`** (4): 0 if `s ≥ tu`, else the smaller value for the two matrices `R₊`, `R₋`; the two other
exceptional entries are the places 11, 22 for `R₊` and 12, 21 for `R₋`. -/
noncomputable def rew (s t u : ℝ) : ℝ :=
  if s < t * u then min (rew1 (Rmat 1 s t u) s 1 1 2 2) (rew1 (Rmat (-1) s t u) s 1 2 2 1) else 0

/-! ### 3. Classes of occurrences -/

/-- Two marks in the same open quarter between the mates of `v` in `A`. -/
def SameQ (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : Prop :=
  ∃ y ∈ marks x T A v, ∃ z ∈ marks x T A v, y ≠ z ∧ ∃ a ∈ A, ∃ b ∈ A, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧
    0 < (⟪x y, x a⟫_ℝ * ⟪x y, x b⟫_ℝ) * (⟪x z, x a⟫_ℝ * ⟪x z, x b⟫_ℝ)

/-- `m = r = 2`, the marks perpendicular. -/
def Perp (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : Prop :=
  (partners x T A v).card = 2 ∧ (marks x T A v).card = 2 ∧
    ∃ y ∈ marks x T A v, ∃ z ∈ marks x T A v, y ≠ z ∧ ⟪x y, x z⟫_ℝ = 0

/-- The number of occurrences with a property. -/
noncomputable def cnt (T : Finset (Finset V)) (P : Finset V → V → Prop) : ℕ := ∑ A ∈ T, (A.filter (P A)).card

/-- `Z₀`, `Z₁`: occurrences without marks, with one mark. -/
noncomputable def Z0 (x : V → E) (T : Finset (Finset V)) : ℕ := cnt T fun A v => (marks x T A v).card = 0
noncomputable def Z1 (x : V → E) (T : Finset (Finset V)) : ℕ := cnt T fun A v => (marks x T A v).card = 1

/-- `L`: two marks, in the same quarter. -/
noncomputable def LL (x : V → E) (T : Finset (Finset V)) : ℕ := cnt T fun A v => (marks x T A v).card = 2 ∧ SameQ x T A v

/-- `H = ∑ (r - 3)₊`. -/
noncomputable def HH (x : V → E) (T : Finset (Finset V)) : ℕ := ∑ A ∈ T, ∑ v ∈ A, ((marks x T A v).card - 3)

/-- `b`: `m = r = 2`, perpendicular marks, and the triple of `v` and its marks is listed. -/
noncomputable def bb (x : V → E) (T : Finset (Finset V)) : ℕ :=
  cnt T fun A v => Perp x T A v ∧ insert v (marks x T A v) ∈ T

/-- `c`: the same with a triple that is not listed. -/
noncomputable def cc (x : V → E) (T : Finset (Finset V)) : ℕ :=
  cnt T fun A v => Perp x T A v ∧ insert v (marks x T A v) ∉ T

/-! ### 4. The hypothesis: the local estimates of sections 2, 3 and 6 -/

/-- **The local estimates** at one occurrence, `m` contacts, `r` marks. -/
structure LocalAt (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : Prop where
  /-- one mark: `15990`, and at most `6450` for each duplicate -/
  one : (marks x T A v).card = 1 → score x T A v ≤ 15990 + 6450 * ((partners x T A v).card - 1)
  /-- two marks in one quarter -/
  same : (marks x T A v).card = 2 → SameQ x T A v → score x T A v ≤ 22610 + 6450 * ((partners x T A v).card - 2)
  /-- two marks in different quarters, with duplicates: `18820 + 15990` -/
  dup : (marks x T A v).card = 2 → ¬SameQ x T A v → 3 ≤ (partners x T A v).card →
    score x T A v ≤ 34810 + 6450 * ((partners x T A v).card - 3)
  /-- two marks in different quarters: `2 · 15990` -/
  two : (marks x T A v).card = 2 → ¬SameQ x T A v → (partners x T A v).card = 2 → score x T A v ≤ 31980
  /-- **(5)**: the turn `p` through `v`, with the two bases in contact -/
  turn : (marks x T A v).card = 2 → ¬SameQ x T A v → (partners x T A v).card = 2 → ∀ p : Turns.Turn V, Turns.IsTurn x T p →
    p.m = v → p.y ∈ marks x T A v → p.z ∈ marks x T A v → p.B ∈ partners x T A v → p.C ∈ partners x T A v →
    score x T A v - 400 * rew (sT x p) (tT x p) (uT x p) ≤ 29760
  /-- perpendicular marks: `2 Q₁(α) - 1750 (1 - X) ≤ 30220` -/
  perp : ¬SameQ x T A v → Perp x T A v → ∀ y ∈ marks x T A v, score x T A v - 1750 * (1 - Fend x A v y) ≤ 30220
  /-- at least three marks -/
  more : 3 ≤ (marks x T A v).card → score x T A v ≤ 29760 + 8850 * ((marks x T A v).card - 2)
    + 6450 * ((partners x T A v).card - (marks x T A v).card) - 650 * ((marks x T A v).card - 3)

end

/-- **The hypothesis**: the local estimates for all occurrences in all lists of bases. -/
def LocalScores : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → ∀ A ∈ T, ∀ v ∈ A, LocalAt x T A v

/-! ### 5. The statements -/

/-- **Inequality (1) of 057v.** -/
def InequalityOne : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → T.card = 11 →
    29 ≤ (T.biUnion id).card → GraphUncolourable (orthGraph x) T →
      548970 + 1290 * repeats x T + 12060 * Z0 x T + 4920 * Z1 x T + 7150 * LL x T + 650 * HH x T ≤
        15600 * numContacts x T + 460 * bb x T + 2220 * cc x T

/-- **At least 36 contacts**, if the eleven bases are all orthogonal triples of the covered rays. -/
def ThirtySix : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), BowTies.IsRays x → Turns.Bases x T → T.card = 11 →
    29 ≤ (T.biUnion id).card → (∀ B, B ⊆ T.biUnion id → (orthGraph x).IsNClique 3 B → B ∈ T) →
    GraphUncolourable (orthGraph x) T → 36 ≤ numContacts x T

end ExceptionalTurn
