import ClosedNeighbourhood.Statement

/-!
# The mates of a forced one: definitions (math-model 051g section 1, 051k sections 1 and 2)

Definitions only.  Theorems: `Pairs.lean` (051g), `Sizes.lean`, `Cover.lean` (051k), `Main.lean`; controls: `Examples.lean`.

From `lean-rules`: `E` (Euclidean 3-space).  From `BowTies`: `IsRays x` (nonzero vectors on different lines), `Orth x a b`
(a right angle), `IsBase x T` (`T 0`, `T 1`, `T 2` pairwise at right angles), `IsColouring x A c` (`c` is the set of the 1s
among the rays `A`: no two at a right angle, one in every base that consists of rays of `A`).  From `ForcedOne`:
`AlwaysOne x u` (`u` is 1 in every colouring), `OneNeeds N` (then there are at least `N` rays).  From `OneCut`:
`ZeroZeroNeeds N` (forbidding 00 on two rays needs `N` rays).  From `OneSide`: `horizontal x a` (all rays at a right angle to
`a`; its size is the degree of `a`).  From `Cutting`: `through x u` (the bases that contain `u`).  From
`ClosedNeighbourhood`: `LowMatesNeed N` (051g: a colourable set of rays with a forced one, all of whose mates have degree at
most three, has at least `N` rays), `OneDegree`.

All right angles and all bases of the rays count.
-/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide

namespace LowMates

variable {V : Type}

/-! ### The mates and the other rays -/

/-- `a` and `b` are the *mates* of `u` in one base. -/
structure Mates (x : V → E) (u a b : V) : Prop where
  left : Orth x u a
  right : Orth x u b
  orth : Orth x a b

/-- `R`: the rays that are neither `u` nor a mate of `u`. -/
def rest (x : V → E) (u : V) : Set V := {w | w ≠ u ∧ ∀ b, ¬Mates x u w b}

/-- `A_i`, `B_i`: the neighbours in `R` of a mate `a`. -/
def contacts (x : V → E) (u a : V) : Set V := {w | w ∈ rest x u ∧ Orth x a w}

/-- Every mate of `u` has at most `d` neighbours. -/
def MatesAtMost (x : V → E) (u : V) (d : ℕ) : Prop := ∀ a b, Mates x u a b → (horizontal x a).ncard ≤ d

/-! ### 051g, section 1: the search -/

/-- **What `low_degree_mates.cpp` checks** (`N + 1` is its argument), only ever a hypothesis.  `z` are rays (the set `R`),
each in a base; `J` is a set of at least three disjoint pairs `s k false`, `s k true` of these rays; beside them there are a
ray `p` and for each pair a base `p`, `m k false`, `m k true` with `m k b` at a right angle to `s k b`; all these rays are
different, and they are at most `N`, without `p`.  Then some colouring of the rays `z` has no pair with both rays 1. -/
def PairsSearch (N : ℕ) : Prop :=
  ∀ (R J : Type) [Fintype R] [Fintype J] (z : R → E) (p : E) (s : J → Bool → R) (m : J → Bool → E),
    3 ≤ Fintype.card J → Fintype.card R + 2 * Fintype.card J ≤ N →
    IsRays (Sum.elim z (Sum.elim (fun q : J × Bool => m q.1 q.2) fun _ : Unit => p)) →
    (∀ w, ∃ T : Fin 3 → R, IsBase z T ∧ ∃ i, T i = w) →
    (∀ k b k' b', s k b = s k' b' → k = k' ∧ b = b') →
    (∀ k b, ⟪m k b, p⟫_ℝ = 0) → (∀ k, ⟪m k false, m k true⟫_ℝ = 0) → (∀ k b, ⟪m k b, z (s k b)⟫_ℝ = 0) →
    ∃ c, IsColouring z Set.univ c ∧ ∀ k, ¬(s k false ∈ c ∧ s k true ∈ c)

/-! ### 051k, section 1: from `R` back to all rays -/

/-- A ray of `S` is at a right angle to the mate `a`: then `a` must be 0. -/
def Blocked (x : V → E) (S : Set V) (a : V) : Prop := ∃ w ∈ S, Orth x a w

/-- A base `a, p, q` without `u` has `p` and `q` outside `S`: then the mate `a` must be 1. -/
def Needed (x : V → E) (u : V) (S : Set V) (a : V) : Prop :=
  ∃ p q, p ≠ u ∧ q ≠ u ∧ Orth x a p ∧ Orth x a q ∧ Orth x p q ∧ p ∉ S ∧ q ∉ S

/-- The mate `a` is *shared*: it is in a second base. -/
def Shared (x : V → E) (u a : V) : Prop := ∃ p q, p ≠ u ∧ q ≠ u ∧ Orth x a p ∧ Orth x a q ∧ Orth x p q

/-- `a` is a mate in a base through `u` in which **both** mates are shared. -/
def Doubly (x : V → E) (u a : V) : Prop := ∃ b, Mates x u a b ∧ Shared x u a ∧ Shared x u b

/-- The number `c`: the bases through `u` in which both mates are shared.  (The number `r` is `(Cutting.through x u).card`.) -/
noncomputable def doublyCount [Fintype V] (x : V → E) (u : V) : ℕ := by
  classical exact ((Cutting.through x u).filter fun t => ∀ a ∈ t, a ≠ u → Shared x u a).card

/-! ### 051k, section 2: a least list of right angles -/

/-- The *listed* bases: those through `u`, those inside `R`, and the second bases at the doubly shared pairs. -/
def Listed (x : V → E) (u : V) (T : Fin 3 → V) : Prop :=
  IsBase x T ∧ ((∃ i, T i = u) ∨ (∀ i, T i ∈ rest x u) ∨ ∃ i, Doubly x u (T i))

/-- The right angles that are always kept: those in the listed bases, and if there is no doubly shared pair all right angles
in `R`. -/
def Required (x : V → E) (u a b : V) : Prop :=
  (∃ T, Listed x u T ∧ ∃ i j, i ≠ j ∧ T i = a ∧ T j = b) ∨
    (∀ d, ¬Doubly x u d) ∧ a ∈ rest x u ∧ b ∈ rest x u ∧ Orth x a b

/-- `c` *solves* the kept right angles `G` without the rays `W`: `u` is 0, no kept right angle has two 1s, and every listed
base without a ray of `W` has a 1. -/
structure Solves (x : V → E) (u : V) (G : SimpleGraph V) (W c : Set V) : Prop where
  zero : u ∉ c
  away : ∀ w ∈ W, w ∉ c
  indep : ∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b
  meets : ∀ T, Listed x u T → (∀ i, T i ∉ W) → ∃ i, T i ∈ c

/-- **The graph of section 2**: a set `G` of right angles of the rays that contains the required ones and forbids `u = 0`,
and from which no other right angle can be left out; and after deleting any ray except `u` the other rays have a colouring (for
*all* right angles and bases) with `u = 0`. -/
structure IsCover (x : V → E) (u : V) (G : SimpleGraph V) : Prop where
  sub : ∀ a b, G.Adj a b → Orth x a b
  required : ∀ a b, Required x u a b → G.Adj a b
  forces : ∀ c, ¬Solves x u G ∅ c
  least : ∀ a b, G.Adj a b → ¬Required x u a b → ∃ c, Solves x u (G.deleteEdges {s(a, b)}) ∅ c
  drop : ∀ w, w ≠ u → ∃ c, IsColouring x {w}ᶜ c ∧ u ∉ c

/-- **What `degree_four.cpp` checks at order `N`**, only ever a hypothesis: for `N` rays in space with mates of degree at
most four such a graph exists only with at most two bases through `u`, or with three and no doubly shared pair.
(For `N = 24` the nine runs are `(r, c)` = (5,1), (5,0), (4,3), (4,2), (4,1), (4,0), (3,3), (3,2), (3,1); all other values
are excluded by hand: `IsCover.counts`.) -/
def CoverSearch (N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (x : V → E) (u : V) (G : SimpleGraph V), IsRays x → Fintype.card V = N → MatesAtMost x u 4 →
    IsCover x u G → ((Cutting.through x u).card, doublyCount x u) ∉
      ({(5, 1), (5, 0), (4, 3), (4, 2), (4, 1), (4, 0), (3, 3), (3, 2), (3, 1)} : Set (ℕ × ℕ))

/-! ### 051k: the hypotheses of the theorem -/

/-- Assumption 1 of 051k: `u` cannot be 0, but it can after deleting any other ray. -/
structure LeastOne (x : V → E) (u : V) : Prop where
  one : ForcedOne.AlwaysOne x u
  drop : ∀ w, w ≠ u → ∃ c, IsColouring x {w}ᶜ c ∧ u ∉ c

end LowMates
