import Smallest.System
import BowTies.Main

/-!
# Three loose bases, rays of degree three, and the price of a forced 0: definitions

Definitions only.  Theorems: `Main.lean` and `General.lean`; controls: `Examples.lean`.

From `lean-rules`: `E` (Euclidean 3-space), `IsKS x`, `IsSmallestKS x`, `orthGraph x` (all right
angles), `Critical G` (no colouring; every vertex is needed), `Loose G v` (`v` is in exactly one
triangle), `Partner G v w` (joined, and in no common triangle: an *extra* right angle).
From `lean-structure`: `BowTies.IsBase`, `IsBowTie`, `IsLoose`, `IsColouring`, `core`, `pairs`, `Apart`.

In a graph a *base* is a triangle.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ThreeLoose

/-! ### 1. The score of a loose base -/

/-- The score of a loose base.  `K` is the set of its blocked rays (those with a neighbour that is
1), `g` the special ray: 0 if `g` is not blocked; otherwise 1/4, 1/2, 1 if one, two or three rays
are blocked. -/
def score (K : Finset (Fin 3)) (g : Fin 3) : ℚ :=
  if g ∈ K then (if K.card = 1 then 1 / 4 else if K.card = 2 then 1 / 2 else 1) else 0

/-- Loose bases `j : J` with blocked rays `K j`, and right angles `R j a k b` (ray `a` of base `j`,
ray `b` of base `k`).  *Stopped*: whichever ray that is not blocked gets the 1 in each base, two of
these 1s are at a right angle. -/
def Stopped {J ι : Type*} (K : J → Finset ι) (R : J → ι → J → ι → Prop) : Prop :=
  ∀ s : J → ι, (∀ j, s j ∉ K j) → ∃ j k, j ≠ k ∧ R j (s j) k (s k)

/-- Right angles between loose bases, as far as the score lemma needs them: symmetric, and at most
one between two different bases. -/
structure OnePair {J ι : Type*} (R : J → ι → J → ι → Prop) : Prop where
  symm : ∀ j a k b, R j a k b → R k b j a
  unique : ∀ j k, j ≠ k → ∀ a b a' b', R j a k b → R j a' k b' → a = a' ∧ b = b'

/-- The rays of the base `B` that have a neighbour in `c` (the set of the 1s). -/
noncomputable def blocked {V : Type} (x : V → E) (c : Set V) (B : Fin 3 → V) : Finset (Fin 3) :=
  {i | ∃ v ∈ c, BowTies.Orth x v (B i)}

/-! ### 2. Extra right angles and rays with three right angles -/

section Graph
variable {V : Type}

/-- The graph of the *extra* pairs: joined, in no common triangle. -/
def extraGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj := Partner G
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨z, h1, h2⟩ => h.2 ⟨z, h2, h1⟩⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

/-- The number of extra pairs. -/
noncomputable def numExtra [Fintype V] (G : SimpleGraph V) : ℕ := (extraGraph G).edgeFinset.card

/-- A *low* vertex: in exactly one triangle, and of degree 3 (so with one extra pair).
In a graph without a ring of four, a vertex of degree 3 that lies in a triangle is low. -/
structure Low [Fintype V] (G : SimpleGraph V) (v : V) : Prop where
  loose : Loose G v
  degree : G.degree v = 3

end Graph

/-! ### 3. Three loose bases and four bow-ties -/

/-- The rays consist of loose bases `L j` and bow-ties `W i` without common rays, and there are no
other bases.  With three loose bases and four bow-ties: 29 rays and 11 bases. -/
structure Pieces {V : Type} (x : V → E) {t b : ℕ} (L : Fin t → Fin 3 → V)
    (W : Fin b → Fin 5 → V) : Prop where
  base : ∀ j, BowTies.IsBase x (L j)
  bowtie : ∀ i, BowTies.IsBowTie x (W i)
  apart_LL : ∀ j k, j ≠ k → BowTies.Apart (L j) (L k)
  apart_LW : ∀ j i, BowTies.Apart (L j) (W i)
  apart_WW : ∀ i k, i ≠ k → BowTies.Apart (W i) (W k)
  cover : ∀ v, (∃ j a, v = L j a) ∨ ∃ i a, v = W i a
  only : ∀ T, BowTies.IsBase x T → (∃ j, ∀ a, ∃ a', T a = L j a') ∨
    ∃ i h, ∀ a, ∃ a', BowTies.InHalf h a' ∧ T a = W i a'

/-! ### 4. The price of a forced 0 -/

/-- The family `F` of bases *forces* `v` to 0: no set of rays that contains `v` and no right angle
meets every base of `F`. -/
def Forces {V : Type} (x : V → E) (F : Finset (Finset V)) (v : V) : Prop :=
  ∀ c : Set V, v ∈ c → (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ¬BowTies.Orth x a b) → ∃ t ∈ F, ∀ a ∈ t, a ∉ c

/-- "A forced 0 needs `N` rays": whenever a ray `v` of a finite set of rays is 0 in every colouring
of the set, the set has at least `N` rays, `v` included.  `N = 20` is the result of a computer
search; here it is only ever a hypothesis. -/
def ZeroNeeds (N : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (v : Y), BowTies.IsRays y →
    (∀ c, BowTies.IsColouring y Set.univ c → v ∉ c) → N ≤ Fintype.card Y

end ThreeLoose
