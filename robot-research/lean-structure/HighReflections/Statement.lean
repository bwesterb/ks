import HighMultiplicity.Main

/-!
# More extra pairs when rays lie in three or more bases: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 048e (`frame-budget/048e-high-ray-reflections.md`), by another model.

`x : V → E` gives the rays, vectors of Euclidean 3-space; `G` is a graph (joined = at a right angle), `T` a finite list of bases, triangles of `G`.
From other libraries: `IsEmbedding G x` (nonzero vectors on different lines, joined ones orthogonal; `G` need not contain all right angles),
`GraphUncolourable G T` (every set of vertices without two joined ones misses some `t ∈ T`), `RayCritical G T` (`ReflectedRepairs`), `Covered`, `Shared`
(in two or more bases), `numExtra G T` = **E**, `ex G T v` = **m**, `sharedIn T t`, `priv T`, `pOne G T` = **p₁**, `surplus G T` = **H**; from
`HighMultiplicity`: `mult T v` = **r**, `occ T k v` (the bases through `v` with exactly `k` shared rays; **b** for `k = 2`, **c** for `k = 3`),
`zz T v` = **z**, `bases T k`, `numSh T`, `excess T` = **L** `= ∑ (r - 2)`, `Active G T` (every private ray, and every ray in exactly two bases with
exactly one shared mate, has an extra neighbour; follows from ray criticality), `charges`, `jj b c` = **j**, `hN r z j m` (twice the cost **U** of 046f for
`r ≥ 3`, in whole numbers), `uu a b m` (the table of 046, `r = 2`).

Units: `10⁻⁷` of the sphere.  A shared ray is *high* if it lies in three or more bases, *ordinary* if in two.
-/

open scoped InnerProductSpace

namespace HighReflections

open Classical TriangleRules HighMultiplicity
open NoFourfold (Covered Shared through)
open FlatBudget (Linear numExtra sharedIn)
open ReflectedRepairs (ex priv pOne surplus uu RayCritical)

/-! ### 1. The theorem -/

/-- **R**: the largest number of bases through a ray. -/
noncomputable def topMult {V : Type} [Fintype V] (T : Finset (Finset V)) : ℕ := Finset.univ.sup (mult T)

/-- **h**: the number of rays in three or more bases. -/
noncomputable def numHigh {V : Type} [Fintype V] (T : Finset (Finset V)) : ℕ := (Finset.univ.filter fun v => 3 ≤ mult T v).card

/-- **F** of 046g, for `n` rays and `N` bases (`0` outside `n = 29, 30`, `11 ≤ N ≤ 14`). -/
def floorF : ℕ → ℕ → ℕ
  | 29, 11 => 28 | 29, 12 => 24 | 29, 13 => 18 | 29, 14 => 13
  | 30, 11 => 30 | 30, 12 => 25 | 30, 13 => 20 | 30, 14 => 15
  | _, _ => 0

/-- **B** of 048e, for `n` rays, `N` bases, `L = ∑ (r - 2)`, `R` the largest `r`. -/
def gain (n N L R : ℕ) : ℕ :=
  if N = 12 then (if n = 30 ∧ 4 ≤ R then 1 else 0)
  else if N = 13 then 1 + (if 6 ≤ L ∨ 5 ≤ R then 1 else 0)
  else if N = 14 then (if 4 ≤ L ∨ 5 ≤ R then 1 else 0) + (if 35 - n ≤ L ∨ 6 ≤ R then 1 else 0) + (if 8 ≤ L then 1 else 0)
  else 0

/-- **The stronger form of 048e**, `E ≥ L + F + B`, under the weaker hypothesis `Active`. -/
def Improved : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) →
    GraphUncolourable G T → Active G T → ((T.biUnion id).card = 29 ∨ (T.biUnion id).card = 30) → 11 ≤ T.card → T.card ≤ 14 → 1 ≤ excess T →
    excess T + floorF (T.biUnion id).card T.card + gain (T.biUnion id).card T.card (excess T) (topMult T) ≤ numExtra G T

/-- **The stronger form of 048e** for ray-critical systems, as in the text. -/
def ImprovedCritical : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) →
    GraphUncolourable G T → RayCritical G T → ((T.biUnion id).card = 29 ∨ (T.biUnion id).card = 30) → 11 ≤ T.card → T.card ≤ 14 → 1 ≤ excess T →
    excess T + floorF (T.biUnion id).card T.card + gain (T.biUnion id).card T.card (excess T) (topMult T) ≤ numExtra G T

/-- **The first table of 048e**: the rows for `h = 1, 2, …`. -/
def tableH : List (ℕ × ℕ × List ℕ) :=
  [(29, 11, [29, 30]), (29, 12, [25, 26, 27]), (29, 13, [20, 21, 22, 23, 24]), (29, 14, [14, 15, 16, 18, 19, 21]),
   (30, 11, [31]), (30, 12, [26, 27, 28]), (30, 13, [22, 23, 24, 25]), (30, 14, [16, 17, 18, 20, 22, 23])]

/-- **The first table**: with `h ≥ 1` high rays, `h` is at most the number of entries of the row and the entry number `h` is a lower bound for `E`. -/
def FirstTable : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) →
    GraphUncolourable G T → RayCritical G T → 1 ≤ numHigh T → ∀ q ∈ tableH, (T.biUnion id).card = q.1 → T.card = q.2.1 →
    ∃ i < q.2.2.length, numHigh T = i + 1 ∧ q.2.2.getD i 0 ≤ numExtra G T

/-! ### 2. The reflection saving at a high ray (in place of section 2 of the text) -/

/-- Twice the cost of a ray in `r ≥ 2` bases with `z` shared mates, at most `j` in one base. -/
def low2 (r z j m : ℕ) : ℕ := if r = 2 then 2 * uu j (z - j) m else hN r z j m

/-- `2 (U₀ - U₁) - 800 (m + z - 1)`. -/
def drop2 (r b c m : ℕ) : ℤ :=
  hN r (b + 2 * c) (jj b c) m - low2 (r - 1) (b + 2 * c - 1) (jj (b - 1) c) (m + 1) - 800 * (m + (b + 2 * c - 1 : ℕ))

/-- Twice the largest amount paid for one base. -/
def share (r b c m k : ℕ) : ℤ :=
  let C := drop2 r b c m
  let B : ℤ := m + (b + 2 * c - 1 : ℕ)
  let g := min 71000 (max (71000 - C / k) (-((C - 142000 * B) / k)))
  max 0 (if k ≤ 2 * B ∧ 0 < B then min g (71000 - C / (2 * B)) else g)

/-- The largest number of bases with two high rays at a ray of type `(r, b, c)`. -/
def most2 (L r b : ℕ) : ℕ := min b (L + 2 - r)

/-- Twice the cost of a shared ray, with what it pays. -/
def C2 (s : Bool) (L r b c m : ℕ) : ℤ :=
  if r = 2 then 2 * uu (jj b c) (b + 2 * c - jj b c) m + (if b = 1 ∧ c = 0 then sv s else 0)
  else hN r (b + 2 * c) (jj b c) m + cond s (most2 L r b * share r b c m (max 2 (most2 L r b))) 0

/-- **Inequality (1) with the reflection savings at the high rays**, twice, for rays of any multiplicity. -/
def OfferInequality : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) →
    GraphUncolourable G T → Active G T →
    2 * 10 ^ 7 + 2 * 129284 * (surplus G T : ℤ) + 2 * 71000 * pOne G T ≤ 2 * 155524 * ∑ v ∈ priv T, (ex G T v : ℤ) +
      ∑ v with Shared T v, C2 true (excess T) (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v)

/-! ### 3. Odd cycles (section 1 of the text) -/

/-- The odd rings all whose rays lie in exactly two bases. -/
noncomputable def ordRings {V : Type} (T : Finset (Finset V)) : Finset (Finset V) :=
  (OddCycles.oddRings T).filter fun R => ∀ v ∈ R, mult T v = 2

/-- **Section 1 of 048e**: in the charge of 046f only odd cycles of candidates without a high ray matter.  Any graph, cliques of any size. -/
def OrdinaryCycles : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (C : Finset V), (∀ t ∈ T, G.IsClique t) → Linear T →
    (∀ t ∈ T, (t ∩ C).card = 1 ∨ (t ∩ C).card = 2) →
    (∀ k B v, OddCycles.IsOddCycle T k B v → (∀ i, v i ∈ C) → ∃ i, 3 ≤ mult T (v i)) → GraphUncolourable G T →
    2 ≤ ∑ v ∈ C with Covered T v, charges G T C v

/-- **At most two odd rings** through ordinary rays, if there are at most eight ordinary rays. -/
def TwoRings : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) →
    (Finset.univ.filter fun v => mult T v = 2).card ≤ 8 → (ordRings T).card ≤ 2

/-- Twice the candidate cost. -/
def cand2 (r z m : ℕ) : ℤ := 2 * (446582 * m + (if r = 2 then 122963 else 446582) * z)

/-- **Inequality (2) with the reflection savings and only the odd rings through ordinary rays**, twice. -/
def OfferJoint : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) →
    GraphUncolourable G T → Active G T →
    50 * 10 ^ 7 + 127000 * (surplus G T : ℤ) + 34 * 71000 * pOne G T ≤ 50 * 145450 * ∑ v ∈ priv T, (ex G T v : ℤ) +
      ∑ v with Shared T v, (17 * C2 true (excess T) (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) + 8 * cand2 (mult T v) (zz T v) (ex G T v)) +
      50 * 46429 * (ordRings T).card

/-! ### 4. Counts (section 3 of the text, and a case that the text excludes by prices) -/

/-- **Paths of length two from `v`** (section 3, second item): the shared mates of `v` have together at most `N - 1 + 2 c` shared mates. -/
def MatePaths : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) →
    ∀ v, Shared T v → ∑ y ∈ mates T v, zz T y + 1 ≤ numSh T + 2 * occ T 3 v

/-- **Nine shared rays, all but one ordinary, with five bases with two and three with three shared rays**: impossible. -/
def NoEight : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) →
    ∀ a, Shared T a → (∀ v, Shared T v → v ≠ a → mult T v = 2) → ¬(numSh T = 9 ∧ bases T 2 = 5 ∧ bases T 3 = 3)

end HighReflections
