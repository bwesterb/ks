import ReflectedRepairs.Statement
import SharedOnce.Statement

/-!
# Extra pairs with rays in three or more bases: definitions and statements

Definitions and statements (as `Prop`s) only; proofs in the other files, main theorems in `Main.lean`.
Source: math-model 046f and 046g (`winner-backup/046f-both-mates-and-high-rays.md`,
`winner-backup/046g-extra-pairs-with-high-rays.md`), by another model.

`x : V → E` gives the rays, vectors of Euclidean 3-space; `G` is a graph (joined = at a right angle), `T` a finite list of
bases, triangles of `G`.  From other libraries: `IsEmbedding G x` (nonzero vectors on different lines, joined ones orthogonal; `G`
need not contain all right angles), `Position G x` (the same, but different vertices may lie on one line),
`GraphUncolourable G T` (every set of vertices without two joined ones misses some `t ∈ T`); `through T v` (the bases
through `v`), `Covered T v` (in a base), `Shared T v` (in two or more), `F r k` (the circle bound of math-model 019) from
`NoFourfold`; `Linear T` (two bases have at most one common ray; automatic for rays on different lines), `sharedIn T t` (the shared rays
of `t`), `numExtra G T` = **E** (the extra pairs: joined, both covered, in no common base) from `FlatBudget`; `ex G T v` = **m** (the
extra neighbours of `v`), `cm T t v` (the shared rays of `t` other than `v`), `priv T` (the private rays: covered, not shared),
`pOne G T` = **p₁** (private rays with `m = 1`), `surplus G T` = **H** `= ∑ (m - 2)₊` over the private rays, `vv m` = **V(m)** of 046,
`uu a b m` (the table of 046), `RayCritical G T` from `ReflectedRepairs`.

Units: `10⁻⁷` of the sphere.  A shared ray is *high* if it lies in three or more bases.
-/

open scoped InnerProductSpace

namespace HighMultiplicity

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open FlatBudget (Linear numExtra sharedIn)
open ReflectedRepairs (ex cm priv pOne surplus vv uu RayCritical)
open TakeOver (Position)

/-! ### 1. The data of a shared ray -/

section Counts
variable {V : Type}

/-- **r**: the number of bases through `v`. -/
noncomputable def mult (T : Finset (Finset V)) (v : V) : ℕ := (through T v).card

/-- The number of bases `t` through `v` with `q(t) = k`: exactly `k` shared rays. -/
noncomputable def occ (T : Finset (Finset V)) (k : ℕ) (v : V) : ℕ := ((through T v).filter fun t => (sharedIn T t).card = k).card

/-- **z**: the number of shared mates of `v` in all its bases. -/
noncomputable def zz (T : Finset (Finset V)) (v : V) : ℕ := ∑ t ∈ through T v, cm T t v

/-- **j**: the largest number of shared mates of `v` in one of its bases. -/
noncomputable def most (T : Finset (Finset V)) (v : V) : ℕ := (through T v).sup fun t => cm T t v

/-- The number of listed bases with exactly `k` shared rays (`ℓ`, `a`, `b`, `c` of 046g for `k = 0, 1, 2, 3`). -/
noncomputable def bases (T : Finset (Finset V)) (k : ℕ) : ℕ := (T.filter fun t => (sharedIn T t).card = k).card

variable [Fintype V]

/-- **L** `= ∑ (r - 2)` over the shared rays. -/
noncomputable def excess (T : Finset (Finset V)) : ℕ := ∑ v with Shared T v, (mult T v - 2)

/-- **h**: the number of shared rays. -/
noncomputable def numSh (T : Finset (Finset V)) : ℕ := (Finset.univ.filter (Shared T)).card

end Counts

/-! ### 2. The raw costs (046f, section 2) -/

/-- **V(k)** of 046f: `V(k)` of 046, cut off at `404402`. -/
def capped (k : ℕ) : ℕ := min 404402 (vv k)

/-- **C(r,k)** of 046f without rounding: `10⁷ ((2r+k) G(2r/(2r+k)) - 2r G(1)) / 2`; `NoFourfold.F_eq` is this formula. -/
noncomputable def circ (r k : ℕ) : ℝ := 10 ^ 7 * NoFourfold.F r k

/-- **U** of 046f for a ray in two bases, `j` the larger and `i` the smaller number of shared mates in a base. -/
noncomputable def costTwo (j i m : ℕ) : ℝ :=
  if j = 2 then 2 * 155524 + capped (m + i)
  else if m + j + i < 4 then uu j i m
  else min ((m + j + i) * 155524) (circ 2 (m + j + i))

/-- **(4)** of 046f: the cost of a high ray in `r` bases, `z` shared mates, at most `j` in one base. -/
noncomputable def costHigh (r z j m : ℕ) : ℝ :=
  let c := min (circ r (m + z)) ((m * circ r 2 + z * circ (r - 1) 2) / 2)
  if j = 2 then min c (circ (r - 1) 2 + capped (m + z - 2)) else c

/-- **U**, the cost of a shared ray. -/
noncomputable def cost (r z j m : ℕ) : ℝ := if r = 2 then costTwo j (z - j) m else costHigh r z j m

/-- **Inequality (1) of 046f with the raw costs, without the savings `D`.**  Any multiplicities, any number of bases.
(`d = 2E - M` is the sum of `m` over the private rays.) -/
def RawInequality : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    Position G x → (∀ t ∈ T, G.IsNClique 3 t) → Linear T → GraphUncolourable G T →
    10 ^ 7 + 129284 * (surplus G T : ℝ) ≤ 155524 * ∑ v ∈ priv T, (ex G T v : ℝ) +
      ∑ v with Shared T v, cost (mult T v) (zz T v) (most T v) (ex G T v)

/-- **Inequality (1) of 046f with the saving (3)**: `71000` for every private ray with `m = 1`, less `35500` for every high ray in a
base with exactly two shared rays.  A ray in two bases pays here the older price `U⁺` of 046, not less than `U`. -/
def PaidInequality : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    Position G x → (∀ t ∈ T, G.IsNClique 3 t) → Linear T → GraphUncolourable G T →
    10 ^ 7 + 129284 * (surplus G T : ℝ) + 71000 * pOne G T ≤ 155524 * ∑ v ∈ priv T, (ex G T v : ℝ) +
      ∑ v with Shared T v, if mult T v = 2 then (ReflectedRepairs.uplus (most T v) (zz T v - most T v) (ex G T v) : ℝ)
        else cost (mult T v) (zz T v) (most T v) (ex G T v) + 35500 * occ T 2 v

/-- The number of bases through `v` with exactly two shared rays, both in three or more bases. -/
noncomputable def both {V : Type} [Fintype V] (T : Finset (Finset V)) (v : V) : ℕ :=
  ((through T v).filter fun t => (sharedIn T t).card = 2 ∧ ∀ u ∈ sharedIn T t, mult T u ≠ 2).card

/-- `35500` for a ray in two bases with one shared mate in all, else `0`. -/
def tenth (i j : ℕ) : ℕ := if max i j = 1 ∧ min i j = 0 then 35500 else 0

/-- The two consequences of ray criticality that are used: a private ray has an extra neighbour, and so has a ray in exactly two bases with
exactly one shared mate.  (046f, 046g ask for it at every shared ray with at most one shared mate.) -/
def Active {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) : Prop :=
  (∀ v ∈ priv T, 1 ≤ ex G T v) ∧ ∀ v, mult T v = 2 → zz T v = 1 → 1 ≤ ex G T v

/-- **(1) of 046f with a better distribution of the saving, in place of the table `D`** (not in the text).  `71000` for every private ray with `m = 1`;
a ray in two bases pays its price of 046, and `35500` more at code `10`; a high ray pays `35500` more only for a base with *two* high rays. -/
def SharperInequality : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    Position G x → (∀ t ∈ T, G.IsNClique 3 t) → Linear T → GraphUncolourable G T → Active G T →
    10 ^ 7 + 129284 * (surplus G T : ℝ) + 71000 * pOne G T ≤ 155524 * ∑ v ∈ priv T, (ex G T v : ℝ) +
      ∑ v with Shared T v, if mult T v = 2 then (uu (most T v) (zz T v - most T v) (ex G T v) : ℝ) + tenth (most T v) (zz T v - most T v)
        else cost (mult T v) (zz T v) (most T v) (ex G T v) + 35500 * both T v

/-! ### 3. The counts (046g, section 2) -/

/-- **(2) of 046g**: the sum of `z²` is at most `h (h - 1) + 6c`, `c` the number of bases with three shared rays. -/
def MateCount : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → ∑ v with Shared T v, zz T v ^ 2 ≤ numSh T * (numSh T - 1) + 6 * bases T 3

/-- **Pairs of bases joined by a path of length two** (contains (1) of 046g and the counts of its section 4).  `S` any part of the list `T`.  Ordered pairs of
different bases of `S`: those with a common ray `v`, and those with a base `t ∈ T` between them that meets them in different rays `q.1`, `q.2`. -/
def PathCount : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T S : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → S ⊆ T →
    ∑ v, (through S v).card * ((through S v).card - 1) +
      ∑ t ∈ T, ∑ q ∈ t.offDiag, ((through S q.1).erase t).card * ((through S q.2).erase t).card ≤ S.card * (S.card - 1)

/-- **Six wholly shared bases**: one ray in three bases, all others in at most two, twelve shared rays, six bases with three and three with two shared rays
are impossible.  (046g, section 4, with a hypothesis less: nothing about colourings or prices.) -/
def SixBases : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) →
    ¬(excess T = 1 ∧ numSh T = 12 ∧ bases T 2 = 3 ∧ bases T 3 = 6)

/-! ### 4. The theorem -/

/-- `E ≥ L + B` for the systems of `N` bases on `n` rays without a colouring and with a high ray. -/
def Bound (n N B : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → GraphUncolourable G T → Active G T → (T.biUnion id).card = n → T.card = N →
    1 ≤ excess T → excess T + B ≤ numExtra G T

/-- **The theorem of 046g**, under the weaker hypothesis `Active` that the text mentions. -/
def HighTable : Prop :=
  (Bound 29 11 28 ∧ Bound 29 12 24 ∧ Bound 29 13 18 ∧ Bound 29 14 13) ∧
    Bound 30 11 30 ∧ Bound 30 12 25 ∧ Bound 30 13 20 ∧ Bound 30 14 15

/-- **The theorem of 046g** for ray-critical systems, as in the text. -/
def HighTableCritical : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → GraphUncolourable G T → RayCritical G T → 1 ≤ excess T →
    let n := (T.biUnion id).card
    let L := excess T
    (n = 29 → T.card = 11 → L + 28 ≤ numExtra G T) ∧ (n = 29 → T.card = 12 → L + 24 ≤ numExtra G T) ∧
    (n = 29 → T.card = 13 → L + 18 ≤ numExtra G T) ∧ (n = 29 → T.card = 14 → L + 13 ≤ numExtra G T) ∧
    (n = 30 → T.card = 11 → L + 30 ≤ numExtra G T) ∧ (n = 30 → T.card = 12 → L + 25 ≤ numExtra G T) ∧
    (n = 30 → T.card = 13 → L + 20 ≤ numExtra G T) ∧ (n = 30 → T.card = 14 → L + 15 ≤ numExtra G T)

/-- **Other numbers of rays** (not in the text). -/
def MoreRows : Prop :=
  (Bound 27 10 30 ∧ Bound 27 11 25 ∧ Bound 27 12 19 ∧ Bound 27 13 14 ∧ Bound 27 14 7) ∧
  (Bound 28 10 31 ∧ Bound 28 11 27 ∧ Bound 28 12 21 ∧ Bound 28 13 16 ∧ Bound 28 14 10) ∧ Bound 30 15 8 ∧
  (Bound 31 11 31 ∧ Bound 31 12 27 ∧ Bound 31 13 22 ∧ Bound 31 14 17 ∧ Bound 31 15 11) ∧
  (Bound 32 12 28 ∧ Bound 32 13 24 ∧ Bound 32 14 19 ∧ Bound 32 15 13) ∧
  (Bound 33 12 30 ∧ Bound 33 13 26 ∧ Bound 33 14 21 ∧ Bound 33 15 16 ∧ Bound 33 16 9) ∧
  Bound 34 12 32 ∧ Bound 34 13 28 ∧ Bound 34 14 23 ∧ Bound 34 15 18 ∧ Bound 34 16 12

/-- **One inequality for all systems**, `n` rays, `N` bases, `w = 3N - n`, `h` shared rays, `p = n - h` private rays:
`2·10⁷ + 284000 p + 67356 h ≤ 906096 E + 565064 w + 62207 h (h - 1)`.  Any multiplicities.  (Not in the text.) -/
def Universal : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)), IsEmbedding G x →
    (∀ t ∈ T, G.IsNClique 3 t) → GraphUncolourable G T → Active G T →
    (2 * 10 ^ 7 + 284000 * (priv T).card + 67356 * numSh T : ℤ) ≤ 906096 * numExtra G T + 565064 * (3 * T.card - (T.biUnion id).card) +
      62207 * (numSh T * (numSh T - 1))

/-! ### 5. Inequality (2) of 046f: winners and candidates together -/

/-- **Twice the charge of 046f, section 4**, for a candidate `v`, `C` the candidates: at a high ray the candidate extra neighbours and the shared candidates
in a common base; at the other rays the charge of 045c (`SharedOnce.twiceCharge`). -/
noncomputable def charges {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (C : Finset V) (v : V) : ℕ :=
  if 3 ≤ mult T v then SharedOnce.rivals G T C v + (Finset.univ.filter fun w => w ∈ C ∧ w ≠ v ∧ Shared T w ∧ ∃ A ∈ T, v ∈ A ∧ w ∈ A).card
  else SharedOnce.twiceCharge G T C v

/-- **Section 4 of 046f**, any multiplicities, any graph and any list of cliques of any size, two with at most one common ray: `C` has one or two members in each
clique and no odd cycle of cliques has all its rays in `C`; if there is no colouring, the charges sum to at least 1. -/
def BranchingCharge : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (T : Finset (Finset V)) (C : Finset V),
    (∀ t ∈ T, G.IsClique t) → Linear T → (∀ t ∈ T, (t ∩ C).card = 1 ∨ (t ∩ C).card = 2) →
    (∀ k B v, OddCycles.IsOddCycle T k B v → ∃ i, v i ∉ C) → GraphUncolourable G T →
      2 ≤ ∑ v ∈ C with Covered T v, charges G T C v

/-- The candidate cost of a shared ray in (2): `446582` for each extra neighbour, and for each shared mate `122963` if `r = 2`, else `446582`. -/
def candCost (r z m : ℕ) : ℝ := 446582 * m + (if r = 2 then 122963 else 446582) * z

/-- **Inequality (2) of 046f with the raw costs, without `D'`.**  `o` is the number of odd cycles. -/
def JointRaw : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → GraphUncolourable G T →
    25 * 10 ^ 7 + 63500 * (surplus G T : ℝ) ≤ 25 * 145450 * ∑ v ∈ priv T, (ex G T v : ℝ) +
      ∑ v with Shared T v, (17 * cost (mult T v) (zz T v) (most T v) (ex G T v) + 8 * candCost (mult T v) (zz T v) (ex G T v)) +
      25 * 48530 * (OddCycles.oddCycles T).card

/-- **Inequality (2) of 046f with the saving (3)**; a ray in two bases pays `U⁺` of 046 as in `PaidInequality`. -/
def JointPaid : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → GraphUncolourable G T →
    25 * 10 ^ 7 + 63500 * (surplus G T : ℝ) + 17 * 71000 * pOne G T ≤ 25 * 145450 * ∑ v ∈ priv T, (ex G T v : ℝ) +
      ∑ v with Shared T v, (17 * (if mult T v = 2 then (ReflectedRepairs.uplus (most T v) (zz T v - most T v) (ex G T v) : ℝ)
        else cost (mult T v) (zz T v) (most T v) (ex G T v) + 35500 * occ T 2 v) + 8 * candCost (mult T v) (zz T v) (ex G T v)) +
      25 * 48530 * (OddCycles.oddCycles T).card

/-- **(2) of 046f with the better distribution** of `SharperInequality` (not in the text). -/
def JointSharper : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    IsEmbedding G x → (∀ t ∈ T, G.IsNClique 3 t) → GraphUncolourable G T → Active G T →
    25 * 10 ^ 7 + 63500 * (surplus G T : ℝ) + 17 * 71000 * pOne G T ≤ 25 * 145450 * ∑ v ∈ priv T, (ex G T v : ℝ) +
      ∑ v with Shared T v, (17 * (if mult T v = 2 then (uu (most T v) (zz T v - most T v) (ex G T v) : ℝ) + tenth (most T v) (zz T v - most T v)
        else cost (mult T v) (zz T v) (most T v) (ex G T v) + 35500 * both T v) + 8 * candCost (mult T v) (zz T v) (ex G T v)) +
      25 * 48530 * (OddCycles.oddCycles T).card

end HighMultiplicity
