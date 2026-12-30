import WeightedWinners.Statement
import NoFourTies.Statement

/-!
# Centre degrees in the four bow-tie case: definitions and statements

Definitions and statements (as `Prop`s) only.  Source: math-model 026e (`flat-winners/026e-centres.md`) and the
programs behind 026g (`check_upper.py`, `rows_36.py`, `rows_later.py`, `check_37.cpp`), by another model.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x`; `EndPrices.IsShared G v`: `v` is in two
triangles or more (in this family: `v` is one of the four *centres*); `mm G v`: the number of extra neighbours of
`v` (its *extra degree*), `qq G v`: how many of them are shared; `ThreeLoose.numExtra G`: the number of extra
pairs (`E` in the text); `WeightedWinners.Sys G x`: four bow-ties and three loose bases, 29 rays, 11 bases, without
a colouring; `ThreeLoose.Pieces x L W`; `AtMost37.P`: the 29 places, `AtMost37.Layout`; `NoFourTies.FiniteCheckOn R`,
`HoldsForSystems R`, `AlwaysColouring`, `NotThreeLoose` (math-model 026g).

A *centre* is a shared ray, a *private* ray is any other ray (16 wings, 9 loose rays).
-/

namespace CentreDegrees

open Classical TriangleRules
open EndPrices (IsShared mm qq zz kk)
open ThreeLoose (numExtra Pieces)
open WeightedWinners (Sys)
open AtMost37 (P Layout)

section
variable {V : Type} [Fintype V]

/-- The number of centres of extra degree `k`. -/
noncomputable def cen (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ({v | IsShared G v ∧ mm G v = k} : Finset V).card

/-- **Twice the number of CC** (extra pairs between two centres): each is counted from both ends. -/
noncomputable def twoCC (G : SimpleGraph V) : ℕ := ∑ v with IsShared G v, qq G v

/-- **The deficiency**: `∑ (2 - m)⁺` over the private rays. -/
noncomputable def lack (G : SimpleGraph V) : ℕ := ∑ v with ¬IsShared G v, (2 - mm G v)

/-- `Deg G a b c`: `a` centres of extra degree two, `b` of degree three, `c` of degree four.  With `a + b + c = 4`
these are all.  `Deg G 1 3 0` is written 2333 in the text. -/
def Deg (G : SimpleGraph V) (a b c : ℕ) : Prop := cen G 2 = a ∧ cen G 3 = b ∧ cen G 4 = c

/-- **The table of math-model 026e**, with the numbers `b` of CC and the deficiencies that its first count leaves.
`rows_later.py` lines 8 and 44 to 48 (34, 35), `rows_36.py` lines 7 and 13 to 18 (36). -/
structure Table (G : SimpleGraph V) : Prop where
  at34 : numExtra G = 34 → lack G = 0 ∧ (Deg G 1 3 0 ∧ twoCC G ≤ 2 ∨ Deg G 0 4 0 ∧ twoCC G = 0)
  at35 : numExtra G = 35 →
    (lack G = 0 ∧ (Deg G 2 2 0 ∧ twoCC G ≤ 4 ∨ Deg G 1 3 0 ∧ twoCC G ≤ 2)) ∨
    (lack G ≤ 1 ∧ twoCC G = 0 ∧ (Deg G 0 4 0 ∨ Deg G 0 3 1))
  at36 : numExtra G = 36 →
    (lack G = 0 ∧ twoCC G ≤ 4 ∧ (Deg G 3 1 0 ∨ Deg G 2 2 0)) ∨
    (lack G ≤ 1 ∧ twoCC G ≤ 2 ∧ (Deg G 1 3 0 ∨ Deg G 1 2 1)) ∨
    (lack G ≤ 1 ∧ twoCC G = 0 ∧ (Deg G 0 4 0 ∨ Deg G 0 3 1)) ∨
    (lack G ≤ 2 ∧ twoCC G = 0 ∧ Deg G 0 2 2)

/-- **The rows that the first count of 026e leaves and its second step excludes**: 2233 with two CC and 3334 at 34;
2334 at 35; 2234 and 2344 at 36.  (The text has also 3344 at 35 with an excess of 224; the constants proved here
exclude it in the first count.) -/
def SecondRow (G : SimpleGraph V) : Prop :=
  (numExtra G = 34 ∧ (Deg G 2 2 0 ∧ twoCC G = 4 ∧ lack G = 0 ∨ Deg G 0 3 1 ∧ twoCC G = 0 ∧ lack G = 1)) ∨
  (numExtra G = 35 ∧ Deg G 1 2 1 ∧ twoCC G ≤ 2 ∧ lack G = 1) ∨
  (numExtra G = 36 ∧ (Deg G 2 1 1 ∧ twoCC G ≤ 2 ∧ lack G = 1 ∨ Deg G 1 1 2 ∧ twoCC G = 2 ∧ lack G = 2))

/-- **The ordinary allowance** at 37 extra pairs (`check_upper.py` line 93, with its numbers, unit `10⁻⁷`). -/
def Ordinary37 (G : SimpleGraph V) : Prop :=
  numExtra G = 37 → 10 ^ 7 + 26240 * (cen G 1 + 2 * cen G 2 + 3 * cen G 3 + 4 * cen G 4) ≤
    234938 * cen G 1 + 469875 * cen G 2 + 562925 * cen G 3 + 622096 * cen G 4 + 50 * 155524 + 24 * 26240

/-! ### The other conditions of the programs

Ends are counted from the ray they start at; `m - q` is the number of private extra neighbours. -/

/-- A wing: a private ray with a centre in its base. -/
def IsWing (G : SimpleGraph V) (v : V) : Prop := ¬IsShared G v ∧ zz G v = 1

/-- A loose ray. -/
def IsLoose (G : SimpleGraph V) (v : V) : Prop := ¬IsShared G v ∧ zz G v = 0

/-- Lines 14, 15 of `check_upper.py`: prices of ends at a private ray with `k = 0 … 6`, towards a private ray (`PP`)
and towards a centre (`PC`). -/
def PP (k : ℕ) : ℤ := [0, -39, -11, -3, 3, 11, 39].getD k 0
def PC (k : ℕ) : ℤ := [0, -15, -15, -15, -15, -15, -13].getD k 0

/-- `price` in `local`, lines 25 to 30 of `check_upper.py`. -/
noncomputable def price (G : SimpleGraph V) (v : V) : ℤ :=
  if IsShared G v then -((mm G v : ℤ) - qq G v) * PC (7 - kk G v)
  else ((mm G v : ℤ) - qq G v) * PP (kk G v) + qq G v * PC (kk G v)

/-- `match` (line 78): the ends at the rays with `P` that go to rays with `Q` can be paired with the ends back such
that `k + k' ≤ 7`.  Written with thresholds: at most as many ends with `k ≥ i` as ends back with `k ≤ 7 - i`. -/
def Matching (G : SimpleGraph V) (P Q : V → Prop) (f g : V → ℕ) : Prop :=
  ∑ v with P v, f v = ∑ v with Q v, g v ∧
    ∀ i ≤ 7, ∑ v with P v ∧ i ≤ kk G v, f v ≤ ∑ v with Q v ∧ kk G v ≤ 7 - i, g v

/-- A private ray with `k ≤ 2`. -/
def Low (G : SimpleGraph V) (v : V) : Prop := ¬IsShared G v ∧ kk G v ≤ 2

/-- **The combinatorial conditions of `check_upper.py`, `rows_36.py`, `rows_later.py`** on the types `(m, q)` of the
centres, wings and loose rays and the numbers of the six kinds of extra pairs. -/
structure RowRules (G : SimpleGraph V) : Prop where
  /-- `profiles`, lines 47 and 52: `k ≤ 4` for centres (`k = m + q`), `k ≤ 5` for private rays; line 50: `q ≤ m`. -/
  centre : ∀ v, IsShared G v → zz G v = 0 ∧ kk G v ≤ 4
  private_ : ∀ v, ¬IsShared G v → kk G v ≤ 5
  le : ∀ v, qq G v ≤ mm G v
  /-- line 100: all degrees. -/
  total : ∑ v, mm G v = 2 * numExtra G
  /-- `paid`, lines 23, 24, 73, 96, 102, 103. -/
  paid : ∑ v, (((zz G v + qq G v : ℕ) : ℤ) * ((zz G v + qq G v : ℕ) - 1) + if IsShared G v then (qq G v : ℤ) else 0) ≤ 12
  /-- The budget, lines 31, 55, 73, 90, 103 (`rows_later.py` 50, 58): the costs `V - (15 m - price - 5 paid)` and
  `5 (12 - paid)` add up to at most `1162 - 30 E`; as `1162 = ∑ V + 60` and `∑ m = 2 E` this is the same. -/
  budget : ∑ v, price G v ≤ 0
  /-- line 92. -/
  even : Even (twoCC G)
  cc : Matching G (IsShared G) (IsShared G) (qq G) (qq G)
  /-- line 104, and the second equation of line 100. -/
  pc : Matching G (fun v => ¬IsShared G v) (IsShared G) (qq G) (fun v => mm G v - qq G v)
  pp : Matching G (fun v => ¬IsShared G v) (fun v => ¬IsShared G v) (fun v => mm G v - qq G v) (fun v => mm G v - qq G v)
  /-- line 98 (`rows_later.py` 52). -/
  eligible : ∀ v, IsWing G v → qq G v ≤ ({y | IsShared G y ∧ kk G y ≤ 7 - kk G v} : Finset V).card
  /-- lines 105 to 114 (`rows_later.py` 62 to 71): `a` pairs WW, `b` pairs WL, `c` pairs LL. -/
  counts : ∃ a b c : ℕ, c ≤ 3 ∧ ∑ v with IsLoose G v, (mm G v - qq G v) = b + 2 * c ∧
    ∑ v with IsWing G v, (mm G v - qq G v) = b + 2 * a ∧ b + 2 * ∑ v with IsLoose G v, qq G v ≤ 24 ∧
    2 * a + 2 * ∑ v with IsWing G v, qq G v + 3 * twoCC G ≤ 36 ∧
    a + ∑ v with IsLoose G v ∧ 4 ≤ kk G v, (mm G v - qq G v - 2) ≤ ∑ v with IsWing G v ∧ kk G v ≤ 3, (mm G v - qq G v)
  /-- `rows_36.py` 22 to 31, `low_contacts` in `rows_later.py` 13 to 20. -/
  lowPairs : ∑ v with ¬IsShared G v ∧ kk G v = 5, (mm G v - qq G v).choose 2 ≤ (({v | Low G v} : Finset V).card).choose 2
  lowWing : ∀ v, IsWing G v → kk G v = 5 → mm G v - qq G v ≤
    ({u | IsWing G u ∧ Low G u} : Finset V).card + min ({u | IsLoose G u ∧ Low G u} : Finset V).card 3
  lowLoose : ∀ v, IsLoose G v → kk G v = 5 → mm G v - qq G v ≤
    ({u | IsWing G u ∧ Low G u} : Finset V).card + min ({u | IsLoose G u ∧ Low G u} : Finset V).card 2
  /-- `rows_later.py` 49: at most one CW for each two centres without CC. -/
  arrows : 2 * ∑ v with IsWing G v, qq G v + twoCC G ≤ 12
  /-- `rows_later.py` 50: a wing of type 11 for each centre of degree four. -/
  eleven : cen G 4 ≤ ({v | IsWing G v ∧ mm G v = 1 ∧ qq G v = 1} : Finset V).card

/-- **The ordinary allowance** at 36 (`rows_36.py` line 11 calls `candidates(36)`, `check_upper.py` line 93). -/
def Ordinary36 (G : SimpleGraph V) : Prop :=
  numExtra G = 36 → 10 ^ 7 + 26240 * (cen G 1 + 2 * cen G 2 + 3 * cen G 3 + 4 * cen G 4) ≤
    234938 * cen G 1 + 469875 * cen G 2 + 562925 * cen G 3 + 622096 * cen G 4 + 50 * 155524 + 22 * 26240

/-- **All conditions of the programs on a row**: the range of `E`, the table of 026e, the ordinary allowance (these
need areas on the sphere), and the combinatorial conditions. -/
structure ProgramRows (G : SimpleGraph V) : Prop where
  ge : 34 ≤ numExtra G
  le : numExtra G ≤ 37
  table : Table G
  ordinary : Ordinary37 G
  ordinary36 : Ordinary36 G
  rules : RowRules G

/-- The same with the rows of the first count only. -/
structure FirstRows (G : SimpleGraph V) : Prop where
  ge : 34 ≤ numExtra G
  table : numExtra G ≤ 36 → Table G ∨ SecondRow G
  ordinary : Ordinary37 G

end

/-! ### Statements -/

/-- **The first count of 026e** for graphs. -/
def FirstCount : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), Sys G x → FirstRows G

/-- **The second step of 026e** (the angles at the wings): the five kinds of rows do not occur. -/
def SecondStep : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), Sys G x → ¬SecondRow G

/-- **math-model 026e**: rays without a colouring whose bases are exactly four disjoint bow-ties and three loose bases
satisfy the table of centre degrees. -/
def CentreTable : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    ∀ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V), Pieces x L W → Table (orthGraph x)

end CentreDegrees
