import EighteenActive.Statement

/-!
# A forced one needs many rays: definitions (math-model 037 and 037b, real rays)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.
From `lean-rules`: `E` (Euclidean 3-space), `orthGraph x` (all right angles).  From `BowTies`: `IsRays y` (nonzero
vectors on different lines), `IsColouring y S c` (`c` is the set of the 1s among the rays `S`: no two at a right
angle, one in every base that consists of rays of `S`).  From `FifteenActive`, `SeventeenActive`, `EighteenActive`:
`Active y p w` (`w` is neither on the line of `p` nor at a right angle to it), the searches `Enumeration` (at most 15
active rays) and `OnlyOne16` (16), `Minimal 17`, `Selection`, `SpanPair`.
-/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive EighteenActive

namespace ForcedOne

/-- **`u` is forced to one**: it is 1 in every colouring of the rays `y`.  All right angles and all bases of the
rays count.  (Also true if there is no colouring at all.) -/
def AlwaysOne {Y : Type} (y : Y → E) (u : Y) : Prop := ∀ c, IsColouring y Set.univ c → u ∈ c

/-- "A forced one needs at least `N` rays."  Equivalently: on fewer than `N` rays every ray is 0 in some
colouring (in particular there is one). -/
def OneNeeds (N : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (y : Y → E) (u : Y), IsRays y → AlwaysOne y u → N ≤ Fintype.card Y

/-- **The last step of 037 at 17 active rays**, only ever a hypothesis.  A minimal proof with 17 active rays
(one of the 57 graphs of 030c) has, for every direction `m` at a right angle to the state `p`, a selection `S` (as
in 030c) that leaves room for a 1 on `m`: `m` is at a right angle to no ray of `S` and to no third ray `h` of a
pair spanning `p` outside `S`. -/
def PrescribedAt17 : Prop :=
  ∀ (W : Type) [Fintype W] (y : W → E) (p : E) (C : Set (Finset W)), Minimal 17 y p C →
    ∀ m : E, m ≠ 0 → ⟪m, p⟫_ℝ = 0 → ∃ S : Set W, Selection y p S ∧ (∀ a ∈ S, ⟪m, y a⟫_ℝ ≠ 0) ∧
      ∀ b d, SpanPair y p b d → b ∉ S → d ∉ S → ∀ h : E, h ≠ 0 → ⟪h, y b⟫_ℝ = 0 → ⟪h, y d⟫_ℝ = 0 →
        ⟪m, h⟫_ℝ ≠ 0

/-- **What `horizontal.py` checks at 17**, for a list `L` of graphs with seventeen labels: in every placement of a
graph of the list and for every direction `m` at a right angle to `p` some selection leaves room for a 1 on `m`.
`PrescribedAt17` follows from this and the search `Search17 L` (`prescribedAt17_of`). -/
def PrescribedOn (L : List Case) : Prop :=
  ∀ g ∈ L, ∀ (z : ℕ → E) (p : E), Placement17 g z p → ∀ m : E, m ≠ 0 → ⟪m, p⟫_ℝ = 0 →
    ∃ S : Set (Fin 17), Selection (fun i : Fin 17 => z i) p S ∧ (∀ a ∈ S, ⟪m, z a⟫_ℝ ≠ 0) ∧
      ∀ b d : Fin 17, SpanPair (fun i : Fin 17 => z i) p b d → b ∉ S → d ∉ S → ∀ h : E, h ≠ 0 →
        ⟪h, z b⟫_ℝ = 0 → ⟪h, z d⟫_ℝ = 0 → ⟪m, h⟫_ℝ ≠ 0

/-- **The search at five mistakes** (`matching.cpp` with at most eleven vertices and five pairs), a statement about
graphs; proved in `PairsMain.lean`.  In a graph on eleven points without a cycle of length four, with five disjoint pairs
`2k`, `2k+1` (`k < 5`, the point 10 is left over) and with each point of a pair in a triangle, some set of points
without an edge meets every triangle and contains no pair.  (Fewer points: add isolated ones.) -/
def FivePairs : Prop :=
  ∀ G : SimpleGraph (Fin 11), (∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬G.Adj d a) →
    (∀ a : Fin 11, (a : ℕ) < 10 → ∃ b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) →
    ∃ S : Finset (Fin 11), (∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) ∧
      (∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → a ∈ S ∨ b ∈ S ∨ c ∈ S) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a : ℕ) < 10 → (b : ℕ) < 10 → (a : ℕ) / 2 ≠ (b : ℕ) / 2

end ForcedOne
