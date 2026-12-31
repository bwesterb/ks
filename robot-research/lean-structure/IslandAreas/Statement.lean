import EveryDirection.Statement
import OverlapIslands.Statement

/-!
# Areas and islands for 12 to 17 bases, weighted by the multiplicities of the rays: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 039b (`islands/039b-more-bases.md`).

From other libraries: `E` (Euclidean 3-space); `cap x p`: the rays less than 45 degrees from the direction `p`; `failing T D`:
the bases of `T` without a member in `D`; `sh A`: the share of the sphere that the cone `A` takes (`StarBases`);
`g = 3/√2 - 2`: the share of the gap of one base; `Uncolourable x T`, `single x T` (the directions at which exactly one base
of `T` has no ray at less than 45 degrees), `islands x T` (its connected parts, each with its mirror image), `AllApart x T`
(`Islands`, math-model 038); `rays T`: the rays that lie in bases of `T` (`OverlapIslands`, 039).

`NoCap x T` (`EveryDirection`, 039e): `T` is a finite list of orthogonal triples of the nonzero vectors `x v`, and at every
direction some triple of `T` has no ray at less than 45 degrees.  It follows from `Uncolourable x T` (no colouring at all:
`noCap_of_uncolourable`), so everything below holds for lists without a colouring.
-/

open Classical TriangleRules OneMistake Islands

namespace IslandAreas

open StarBases (sh g)
open OverlapIslands (rays)
open EveryDirection (NoCap)

/-! ### The number `b` -/

/-- `r(v)`: the number of bases of `T` that contain the ray `v`. -/
noncomputable def mult {V : Type} (T : Finset (Finset V)) (v : V) : ℕ := (T.filter fun t => v ∈ t).card

/-- `b = n - ∑ (r(v)-1)(r(v)-2)/2` over the `n` rays `v` in bases of `T`.  A ray in three bases subtracts 1, one in four
bases 3, one in five bases 6.  Rays in no base are not counted. -/
noncomputable def load {V : Type} (T : Finset (Finset V)) : ℤ := (rays T).card - ∑ v ∈ rays T, ((mult T v - 1).choose 2 : ℤ)

/-- **`b` and the multiplicities**: `∑ r(v)² = 9 |T| - 2 b`, `b ≤ n`, and the rays of any set `W` lower the bound. -/
def LoadFacts : Prop :=
  ∀ {V : Type} (T : Finset (Finset V)), (∀ t ∈ T, t.card = 3) →
    (∑ v ∈ rays T, (mult T v : ℤ) ^ 2 = 9 * T.card - 2 * load T) ∧ load T ≤ (rays T).card ∧
    ∀ W ⊆ rays T, load T ≤ (rays T).card - ∑ v ∈ W, ((mult T v - 1).choose 2 : ℤ)

/-! ### The table -/

/-- A row of the table: `t` bases, `b ≤ 30, 29, …, 22`; the numbers `p` are strict lower bounds for the share of the sphere
where exactly one base fails. -/
def AreaRow (t : ℕ) (p : Fin 9 → ℝ) : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), NoCap x T → T.card = t → ∀ i : Fin 9, load T ≤ 30 - (i.val : ℤ) →
    p i < sh (single x T)

/-- **The table of the text.** -/
def Table : Prop :=
  AreaRow 12 ![0.574874, 0.578697, 0.582177, 0.585411, 0.588644, 0.591877, 0.595110, 0.598343, 0.601454] ∧
  AreaRow 13 ![0.462477, 0.465810, 0.468720, 0.471630, 0.474540, 0.477450, 0.480359, 0.483269, 0.486179] ∧
  AreaRow 14 ![0.351253, 0.354265, 0.357236, 0.360168, 0.362863, 0.365288, 0.367713, 0.370138, 0.372562] ∧
  AreaRow 15 ![0.240898, 0.243619, 0.246310, 0.248916, 0.251154, 0.253393, 0.255631, 0.257869, 0.260108] ∧
  AreaRow 16 ![0.131203, 0.133686, 0.136094, 0.138172, 0.140251, 0.142329, 0.144408, 0.146486, 0.148564] ∧
  AreaRow 17 ![0.021975, 0.024240, 0.026180, 0.028119, 0.030059, 0.031999, 0.033939, 0.035879, 0.037819]

/-- **Better numbers**, with the certificates found here (degree at most 30, five steps of spread). -/
def Sharper : Prop :=
  AreaRow 12 ![0.575113, 0.578725, 0.582339, 0.585954, 0.589525, 0.592933, 0.596176, 0.599420, 0.602578] ∧
  AreaRow 13 ![0.462704, 0.465923, 0.469143, 0.472363, 0.475547, 0.478697, 0.481690, 0.484611, 0.487529] ∧
  AreaRow 14 ![0.351544, 0.354432, 0.357321, 0.360211, 0.363049, 0.365873, 0.368692, 0.371335, 0.373980] ∧
  AreaRow 15 ![0.241286, 0.243898, 0.246511, 0.249124, 0.251737, 0.254351, 0.256827, 0.259235, 0.261643] ∧
  AreaRow 16 ![0.131758, 0.134137, 0.136516, 0.138894, 0.141274, 0.143654, 0.145895, 0.148101, 0.150307] ∧
  AreaRow 17 ![0.022803, 0.024971, 0.027140, 0.029308, 0.031478, 0.033647, 0.035787, 0.037893, 0.039914]

/-- The same for numbers of islands. -/
def IslandRow (t : ℕ) (N : Fin 9 → ℕ) : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), NoCap x T → T.card = t → ∀ i : Fin 9, load T ≤ 30 - (i.val : ℤ) →
    (islands x T).Finite ∧ N i ≤ (islands x T).ncard

/-- **Islands**: the first numbers (`b ≤ 30`) are the last column of the text; the text does not list the others. -/
def IslandTable : Prop :=
  IslandRow 12 ![29, 29, 29, 29, 29, 29, 30, 30, 30] ∧ IslandRow 13 ![23, 23, 23, 24, 24, 24, 24, 24, 24] ∧
  IslandRow 14 ![18, 18, 18, 18, 18, 18, 18, 19, 19] ∧ IslandRow 15 ![12, 12, 13, 13, 13, 13, 13, 13, 13] ∧
  IslandRow 16 ![7, 7, 7, 7, 7, 7, 8, 8, 8] ∧ IslandRow 17 ![2, 2, 2, 2, 2, 2, 2, 2, 2]

/-- **At most 30 rays**, no word about multiplicities: for a list without a colouring. -/
def ThirtyRays : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T → (rays T).card ≤ 30 →
    (T.card = 12 → 0.575113 < sh (single x T) ∧ 29 ≤ (islands x T).ncard) ∧
    (T.card = 13 → 0.462704 < sh (single x T) ∧ 23 ≤ (islands x T).ncard) ∧
    (T.card = 14 → 0.351544 < sh (single x T) ∧ 18 ≤ (islands x T).ncard) ∧
    (T.card = 15 → 0.241286 < sh (single x T) ∧ 12 ≤ (islands x T).ncard) ∧
    (T.card = 16 → 0.131758 < sh (single x T) ∧ 7 ≤ (islands x T).ncard) ∧
    (T.card = 17 → 0.022803 < sh (single x T) ∧ 2 ≤ (islands x T).ncard)

/-- **For a Kochen-Specker system** on at most 30 rays, `T` all its orthogonal triples. -/
def ThirtyKS : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 →
    ((bases x).card = 12 → 29 ≤ (islands x (bases x)).ncard) ∧ ((bases x).card = 13 → 23 ≤ (islands x (bases x)).ncard) ∧
    ((bases x).card = 14 → 18 ≤ (islands x (bases x)).ncard) ∧ ((bases x).card = 15 → 12 ≤ (islands x (bases x)).ncard) ∧
    ((bases x).card = 16 → 7 ≤ (islands x (bases x)).ncard) ∧ ((bases x).card = 17 → 2 ≤ (islands x (bases x)).ncard)

/-- **The two examples of the text.**  Fifteen bases on at most 30 rays, one of them in at least four bases: 13 islands.
Fourteen bases on at most 29 rays, one in at least four bases and three others in at least three: 19 islands. -/
def TextExamples : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), NoCap x T →
    (T.card = 15 → (rays T).card ≤ 30 → (∃ v ∈ rays T, 4 ≤ mult T v) → 13 ≤ (islands x T).ncard) ∧
    (T.card = 14 → (rays T).card ≤ 29 → (∃ v ∈ rays T, 4 ≤ mult T v ∧
      ∃ W ⊆ rays T, W.card = 3 ∧ v ∉ W ∧ ∀ w ∈ W, 3 ≤ mult T w) → 19 ≤ (islands x T).ncard)

/-- If the number of islands is the least possible one, they lie in different sectors (15 and 16 bases). -/
def Apart : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), Uncolourable x T → load T ≤ 30 →
    (T.card = 15 → (islands x T).ncard = 12 → AllApart x T) ∧ (T.card = 16 → (islands x T).ncard = 7 → AllApart x T)

/-! ### Generalisations -/

/-- **More than 30 rays.**  For every `b ≥ 30`, one line for each number of bases.  `b ≤ 3 |T|` always, so the first five lines
have no real upper limit.  For 17 bases the bound is positive up to `b = 39`, in particular on at most 39 rays. -/
def MoreRays : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), NoCap x T → ∀ b : ℤ, load T ≤ b → 30 ≤ b →
    (T.card = 12 → b ≤ 36 → 0.574552 - 0.004101 * (b - 30) < sh (single x T)) ∧
    (T.card = 13 → b ≤ 39 → 0.461942 - 0.003646 * (b - 30) < sh (single x T)) ∧
    (T.card = 14 → b ≤ 42 → 0.350548 - 0.003220 * (b - 30) < sh (single x T)) ∧
    (T.card = 15 → b ≤ 45 → 0.240057 - 0.002861 * (b - 30) < sh (single x T)) ∧
    (T.card = 16 → b ≤ 48 → 0.130270 - 0.002562 * (b - 30) < sh (single x T)) ∧
    (T.card = 17 → b ≤ 39 → 0.021044 - 0.002188 * (b - 30) < sh (single x T))

/-- `b ≤ 3 |T|`. -/
def LoadMax : Prop := ∀ {V : Type} (T : Finset (Finset V)), (∀ t ∈ T, t.card = 3) → load T ≤ 3 * T.card

/-- The directions at which at most `k` bases fail. -/
def atMost {V : Type} (x : V → E) (T : Finset (Finset V)) (k : ℕ) : Set E := {p | (failing T (cap x p)).card ≤ k}

/-- **At most `k` failures, first moment**: every number of bases, no condition on the rays. -/
def FirstMoment : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), NoCap x T → ∀ k : ℕ, 1 ≤ k →
    1 - (T.card * g - 1) / k ≤ sh (atMost x T k)

/-- **At most `k` failures, second moment**: a formula in `|T|`, `b` and `k`, for all values. -/
def SecondMoment : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), NoCap x T → ∀ k : ℕ,
    (k + 1) * T.card - (T.card + k + 1) * (T.card * g) + (2 * g - 0.229501) * (T.card : ℝ) ^ 2
      + 0.014157 * (9 * T.card - 2 * load T) ≤ k * (T.card - 1) * sh (atMost x T k)

/-- **Two failures**: with at most 25 bases and `b ≤ 30` at most two bases fail on a set of positive area.
(The first moment gives this for 24 bases.) -/
def TwoFailures : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)), NoCap x T → T.card ≤ 25 → load T ≤ 30 → 0 < sh (atMost x T 2)

/-- The first moment alone says nothing for 17 bases. -/
def FirstMomentNegative : Prop := 2 - 17 * g < 0

end IslandAreas
