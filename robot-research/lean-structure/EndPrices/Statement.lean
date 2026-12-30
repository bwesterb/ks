import SharedWinner.Statement

/-!
# Matching the two ends of extra right angles: definitions and statements

Only definitions and statements (as `Prop`s).  Source: math-model 021
(`transversals/021-matching-extra-ends.md`), by another model.  Proofs: `Count.lean` (counting),
`Price.lean` (prices and certificates), `Main.lean`.

`G` is a graph (joined = at a right angle).  Its *bases* are its triangles.  `G` may be the graph of
all right angles of a system (`orthGraph x`), but it need not contain all of them.

From other libraries: `IsEmbedding G x` (nonzero vectors of 3-space, different vertices on different
lines, joined vertices orthogonal), `GraphUncolourable G T` (every set of vertices without two joined
ones misses some `t ∈ T`), `IsKS x`, `orthGraph x`; `Partner G v u`: joined, without a common
neighbour, so an *extra* right angle; `ThreeLoose.numExtra G`: the number of extra right angles;
`SharedWinner.basesAt T v`: the members of `T` that contain `v`; `SharedWinner.Shared T v`: there are
at least two of them.
-/

namespace EndPrices

open Classical TriangleRules
open SharedWinner (basesAt Shared)
open ThreeLoose (numExtra)

/-- No ring of four: two different vertices have at most one common neighbour. -/
def NoSquare {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c d, a ≠ b → c ≠ d → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → False

section Graph
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The bases: the triangles of `G`. -/
noncomputable def bases : Finset (Finset V) := G.cliqueFinset 3

/-- `r`: the number of bases through `v`. -/
noncomputable def numBases (v : V) : ℕ := (basesAt (bases G) v).card

/-- `v` lies in at least two bases. -/
def IsShared (v : V) : Prop := Shared (bases G) v

/-- **Flat**: every ray lies in one base or in two. -/
def Flat : Prop := ∀ v, numBases G v = 1 ∨ numBases G v = 2

/-- The extra neighbours of `v`. -/
noncomputable def partners (v : V) : Finset V := {u | Partner G v u}

/-- The mates of `v`: its neighbours in the bases through `v`. -/
noncomputable def mates (v : V) : Finset V := {u | G.Adj v u ∧ ¬Partner G v u}

/-- `z`: the number of shared mates. -/
noncomputable def zz (v : V) : ℕ := {u ∈ mates G v | IsShared G u}.card

/-- `m`: the number of extra neighbours. -/
noncomputable def mm (v : V) : ℕ := (partners G v).card

/-- `q`: the number of shared extra neighbours. -/
noncomputable def qq (v : V) : ℕ := {u ∈ partners G v | IsShared G u}.card

/-- `k = z + m + q`. -/
noncomputable def kk (v : V) : ℕ := zz G v + mm G v + qq G v

/-- The bases that contain a neighbour of `v`. -/
noncomputable def touched (v : V) : Finset (Finset V) := {t ∈ bases G | ∃ u ∈ t, G.Adj v u}

/-- `s`: the number of shared rays. -/
noncomputable def numShared : ℕ := (Finset.univ.filter (IsShared G)).card

/-- `p`: the number of private rays, those that are not shared. -/
noncomputable def numPrivate : ℕ := (Finset.univ.filter fun v => ¬IsShared G v).card

/-- `u`: the number of shared neighbours of `v`. -/
noncomputable def sharedNbrs (v : V) : ℕ := ({u | G.Adj v u ∧ IsShared G u} : Finset V).card

/-- `v`: the number of private neighbours. -/
noncomputable def privateNbrs (v : V) : ℕ := ({u | G.Adj v u ∧ ¬IsShared G u} : Finset V).card

end Graph

/-- The value of a ray in the maximum of the text, before the maximum is taken.  `sh`: the ray is
shared; `f A B k` is the price of an end at a ray of class `A` that points to a ray of class `B`
(`true` = shared).  With `k = z + m + q`, `r = 2` or `1`, `u = z + q`, `v = 2 r + m - u`:
`h m - (m - q) f(A,P,k) - q f(A,S,k) - α (u (u - 1) + [shared] q) - β (v (v - 1) + [private] (m - q))`. -/
def value (h α β : ℤ) (f : Bool → Bool → ℕ → ℤ) (sh : Bool) (z m q : ℕ) : ℤ :=
  h * m - (m - q) * f sh false (z + m + q) - q * f sh true (z + m + q)
    - α * ((z + q) * (z + q - 1) + if sh then (q : ℤ) else 0)
    - β * (((if sh then 4 else 2) + m - (z + q)) * ((if sh then 4 else 2) + m - (z + q) - 1)
        + if sh then 0 else ((m : ℤ) - q))

/-- Condition (2) of the text: the prices of the two ends of a pair add up to at most 0. -/
def Allowed (T : ℕ) (f : Bool → Bool → ℕ → ℤ) : Prop :=
  ∀ A B k l, 1 ≤ k → 1 ≤ l → k + l + 4 ≤ T → f A B k + f B A l ≤ 0

/-! ### Statements -/

/-- **Touched bases.**  `r + z + m + q` bases contain a neighbour of the ray. -/
def TouchedTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), IsEmbedding G x → Flat G →
    ∀ v, (touched G v).card = numBases G v + kk G v

/-- **(1)** For an extra pair, `k(v) + k(u) ≤ T - 4`. -/
def PairTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), IsEmbedding G x →
    GraphUncolourable G (bases G) → Flat G →
    ∀ v u, Partner G v u → kk G v + kk G u + 4 ≤ (bases G).card

/-- **(3)** The two counts of paths of length two. -/
def PathsTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), IsEmbedding G x → Flat G →
    (∀ v, sharedNbrs G v = zz G v + qq G v) ∧
    (∀ v, sharedNbrs G v + privateNbrs G v = 2 * numBases G v + mm G v) ∧
    ∑ v, ((sharedNbrs G v : ℤ) * (sharedNbrs G v - 1) + if IsShared G v then (qq G v : ℤ) else 0)
      ≤ numShared G * (numShared G - 1) ∧
    ∑ v, ((privateNbrs G v : ℤ) * (privateNbrs G v - 1)
        + if IsShared G v then 0 else ((mm G v : ℤ) - qq G v))
      ≤ numPrivate G * (numPrivate G - 1)

/-- **(4)** For all prices with (2), all `h` and all `α, β ≥ 0`, and every weight `w` that is at
least the value at each possible `(m, q)`. -/
def PriceTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), IsEmbedding G x →
    GraphUncolourable G (bases G) → Flat G →
    ∀ (h α β : ℤ) (f : Bool → Bool → ℕ → ℤ) (w : Bool → ℕ → ℤ), 0 ≤ α → 0 ≤ β →
      Allowed (bases G).card f →
      (∀ A z m q, q ≤ m → z ≤ (if A then 4 else 2) → (m = 0 ∨ z + m + q + 5 ≤ (bases G).card) →
        value h α β f A z m q ≤ w A z) →
      2 * h * numExtra G ≤ α * (numShared G * (numShared G - 1))
        + β * (numPrivate G * (numPrivate G - 1)) + ∑ v, w (decide (IsShared G v)) (zz G v)

/-- **The table.**  A graph without a colouring (bases = triangles) with an embedding in 3-space, every
vertex in one triangle or two: upper bounds for the number of extra pairs. -/
def TableTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), IsEmbedding G x →
    GraphUncolourable G (bases G) → Flat G →
    (Fintype.card V = 29 →
      ((bases G).card = 11 → numExtra G ≤ 40) ∧ ((bases G).card = 12 → numExtra G ≤ 39) ∧
      ((bases G).card = 13 → numExtra G ≤ 38) ∧ ((bases G).card = 14 → numExtra G ≤ 36)) ∧
    (Fintype.card V = 30 →
      ((bases G).card = 11 → numExtra G ≤ 44) ∧ ((bases G).card = 12 → numExtra G ≤ 43) ∧
      ((bases G).card = 13 → numExtra G ≤ 42) ∧ ((bases G).card = 14 → numExtra G ≤ 40))

/-- **Three loose bases and four bow-ties** (29 rays): between 32 and 38 extra right angles.  The
lower bound is math-model 011 (library `SharedWinner`). -/
def PiecesTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    ∀ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V), ThreeLoose.Pieces x L W →
      32 ≤ numExtra (orthGraph x) ∧ numExtra (orthGraph x) ≤ 38

/-- The same for a smallest system with 29 rays, 11 bases and exactly three loose bases. -/
def PiecesSmallest : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsSmallestKS x → Fintype.card V = 29 →
    ((orthGraph x).cliqueFinset 3).card = 11 →
    (Exchange.loose ((orthGraph x).cliqueFinset 3)).card = 3 →
      32 ≤ numExtra (orthGraph x) ∧ numExtra (orthGraph x) ≤ 38

/-- **Near equality, 13 bases on 29 rays**: `348 E + 170 D ≤ 13386`, `D` the number of vertices of
degree three.  If `E = 38`, every degree is at least four, at most one shared ray has no extra
neighbour, and such a ray has at least three shared mates. -/
def NearThirteen : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (x : V → E), IsEmbedding G x →
    GraphUncolourable G (bases G) → Flat G → Fintype.card V = 29 → (bases G).card = 13 →
    348 * numExtra G + 170 * ({v | G.degree v = 3} : Finset V).card ≤ 13386 ∧
    (numExtra G = 38 → (∀ v, 4 ≤ G.degree v) ∧
      (∀ v u, IsShared G v → mm G v = 0 → IsShared G u → mm G u = 0 → v = u) ∧
      ∀ v, IsShared G v → mm G v = 0 → 3 ≤ zz G v)

/-- **Near equality, three loose bases and four bow-ties**: if no two shared rays (centres of
bow-ties) are at a right angle, there are at most 37 extra right angles. -/
def NearPieces : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x →
    ∀ (L : Fin 3 → Fin 3 → V) (W : Fin 4 → Fin 5 → V), ThreeLoose.Pieces x L W →
      (∀ v u, IsShared (orthGraph x) v → IsShared (orthGraph x) u → ¬(orthGraph x).Adj v u) →
        numExtra (orthGraph x) ≤ 37

end EndPrices
