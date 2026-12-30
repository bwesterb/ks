import OneCut.Main
import EighteenActive.Graphs

/-!
# Exactly twenty rays to forbid 00: definitions (math-model 051c)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.
From `lean-rules`: `E` (Euclidean 3-space).  From `BowTies`: `IsRays y` (nonzero vectors on different lines),
`Orth y a b` (a right angle), `IsColouring y S c` (`c` is the set of the 1s among the rays `S`: no two at a right
angle, one in every base that consists of rays of `S`).
From `OneCut`: `ForbidsZeroZero y a b` (no colouring of the rays `y` has both `a` and `b` 0) and `ZeroZeroNeeds N`
(forbidding 00 on two different rays needs at least `N` rays).
From `FifteenActive`: `Forced y v` (`v` is 0 in every colouring), `Active y p w` (the ray `w` is neither on the line of
`p` nor at a right angle to it), `IsGHZ y p C`, `ex` (the known twenty rays: 0 to 18 and the state 19), `Enumeration`
(the search at 15 active rays); from `SeventeenActive`: `OnlyOne16` (the search at 16);
from `EighteenActive`: `Minimal 17 y p C` (a contradiction for "`p` is 1" with exactly 17 rays, all active, and with
every orthogonal triple among its contexts, from which no ray can be left out), `Case`, `Placement17`, and
`graphs17` (the 57 graphs that the search at 17 leaves).
-/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive EighteenActive

namespace TwoZeros

/-! ### The check at seventeen active rays, only ever a hypothesis -/

/-- **The check at 17 active rays.**  In a minimal contradiction with seventeen active rays the third rays of the
contexts of two rays lie in at least three directions: for any two vectors `h`, `k` some context of two rays is
completed to a base neither by `h` nor by `k`. -/
def NoTwoThirds17 : Prop :=
  ∀ (W : Type) [Fintype W] (y : W → E) (p : E) (C : Set (Finset W)), Minimal 17 y p C →
    ∀ h k : E, h ≠ 0 → k ≠ 0 →
      ∃ t ∈ C, t.card = 2 ∧ (∃ a ∈ t, ⟪h, y a⟫_ℝ ≠ 0) ∧ ∃ a ∈ t, ⟪k, y a⟫_ℝ ≠ 0

/-- **The search at 17** with result `L`, as `EighteenActive.Search17 L`, and it says in addition what the search does
with the pairs it keeps: *they are contexts of the proof*.  `NoTwoThirds17` follows for `L = graphs17`
(`noTwoThirds17_of`). -/
def Search17With (L : List Case) : Prop :=
  ∀ (W : Type) [Fintype W] (y : W → E) (p : E) (C : Set (Finset W)), Minimal 17 y p C →
    ∃ g ∈ L, ∃ l : ℕ → W, Set.BijOn l (Set.Iio 17) Set.univ ∧ Placement17 g (fun i => y (l i)) p ∧
      ∀ i < g.k, ∃ t ∈ C, ∀ w, w ∈ t ↔ w = l (2 * i) ∨ w = l (2 * i + 1)

/-! ### The known twenty rays with a forced 0 -/

/-- The rays `y` are the known twenty rays `ex 0, ..., ex 19` after an orthogonal transformation `L` (and a
rescaling of each vector); `l` gives the ray with each label, and `v` is the ray with the label 19. -/
def IsTwenty {Y : Type} (y : Y → E) (v : Y) : Prop :=
  ∃ (L : E ≃ₗᵢ[ℝ] E) (l : ℕ → Y), Set.BijOn l (Set.Iio 20) Set.univ ∧ l 19 = v ∧
    ∀ i < 20, ∃ r : ℝ, r ≠ 0 ∧ y (l i) = r • L (ex i)

/-! ### The example: twenty rays that forbid 00 -/

/-- The number `a + b √2`, with whole `a`, `b`. -/
structure Zr where
  a : ℤ
  b : ℤ
  deriving DecidableEq

/-- The value of an element of `Zr`. -/
noncomputable def Zr.val (x : Zr) : ℝ := x.a + x.b * Real.sqrt 2

/-- The coordinates of the example, in the order of the text; 17 and 18 are the boundary.  The label 20 is the common
perpendicular of 17 and 18, which is not one of the twenty rays. -/
def coords : ℕ → Fin 3 → Zr
  | 0 => ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
  | 1 => ![⟨0, 0⟩, ⟨0, -1⟩, ⟨3, 0⟩]
  | 2 => ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  | 3 => ![⟨0, -1⟩, ⟨0, 0⟩, ⟨3, 0⟩]
  | 4 => ![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]
  | 5 => ![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  | 6 => ![⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩]
  | 7 => ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩]
  | 8 => ![⟨0, -1⟩, ⟨0, 0⟩, ⟨1, 0⟩]
  | 9 => ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩]
  | 10 => ![⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩]
  | 11 => ![⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩]
  | 12 => ![⟨-3, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩]
  | 13 => ![⟨-1, 0⟩, ⟨-3, 0⟩, ⟨0, -1⟩]
  | 14 => ![⟨0, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩]
  | 15 => ![⟨-3, 0⟩, ⟨2, 0⟩, ⟨0, -1⟩]
  | 16 => ![⟨-2, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩]
  | 17 => ![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩]
  | 18 => ![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩]
  | 19 => ![⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩]
  | _ => ![⟨0, -1⟩, ⟨0, -1⟩, ⟨3, 0⟩]

/-- The vector with the label `i` in Euclidean space. -/
noncomputable def vec20 (i : ℕ) : E := !₂[(coords i 0).val, (coords i 1).val, (coords i 2).val]

/-- **The twenty rays of the example.** -/
noncomputable def twenty (i : Fin 20) : E := vec20 i

/-- The eleven bases of the example. -/
def bases20 : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 17), (0, 2, 4), (0, 6, 7), (2, 3, 18), (2, 8, 9), (4, 5, 19), (5, 10, 11), (6, 10, 12), (7, 14, 15),
    (8, 11, 13), (9, 14, 16)]

/-- The five right angles of the example that lie in no base. -/
def pairs20 : List (ℕ × ℕ) := [(1, 13), (1, 16), (3, 12), (3, 15), (14, 19)]

end TwoZeros
