import Smallest.Reduction

/-!
# Right angles between bases and bow-ties: definitions

Definitions only.  Theorems: `Main.lean`.  Controls: `Examples.lean`.

Rays are given as in `TriangleRules`: `x : V → E` gives a nonzero vector of ℝ³ for every
vertex, and different vertices lie on different lines.  `V` may be infinite.
A piece (base, bow-tie) is a list of vertices, `Fin 3 → V` or `Fin 5 → V`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace BowTies

variable {V : Type}

/-- The vectors `x v` stand for different rays: nonzero, on different lines. -/
structure IsRays (x : V → E) : Prop where
  ne_zero : ∀ v, x v ≠ 0
  not_parallel : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v

/-- The rays `v` and `w` are at a right angle. -/
def Orth (x : V → E) (v w : V) : Prop := ⟪x v, x w⟫_ℝ = 0

/-- `B 0`, `B 1`, `B 2` are pairwise at right angles: a base. -/
def IsBase (x : V → E) (B : Fin 3 → V) : Prop := ∀ i j, i ≠ j → Orth x (B i) (B j)

/-- A bow-tie: five different rays, the centre `W 0` and the arms `W 1`, `W 2`, `W 3`, `W 4`,
such that `{W 0, W 1, W 2}` and `{W 0, W 3, W 4}` are bases. -/
structure IsBowTie (x : V → E) (W : Fin 5 → V) : Prop where
  different : Function.Injective W
  base₁ : IsBase x ![W 0, W 1, W 2]
  base₂ : IsBase x ![W 0, W 3, W 4]

/-- The pieces `P` and `Q` have no ray in common. -/
def Apart {m n : ℕ} (P : Fin m → V) (Q : Fin n → V) : Prop := ∀ i j, P i ≠ Q j

/-- The right angles between the pieces `P` and `Q`, as pairs of places. -/
noncomputable def pairs (x : V → E) {m n : ℕ} (P : Fin m → V) (Q : Fin n → V) :
    Finset (Fin m × Fin n) := {ij | Orth x (P ij.1) (Q ij.2)}

/-- `c` (the set of the 1s) is a colouring of the set of rays `S`: a part of `S`, no two different
members at a right angle, a member in every base that consists of rays of `S`. -/
structure IsColouring (x : V → E) (S c : Set V) : Prop where
  subset : c ⊆ S
  not_orth : ∀ v ∈ c, ∀ w ∈ c, v ≠ w → ¬Orth x v w
  meets : ∀ T : Fin 3 → V, IsBase x T → (∀ i, T i ∈ S) → ∃ i, T i ∈ c

/-- `B` is a loose base: a base, and every base with a ray of `B` consists of rays of `B`. -/
structure IsLoose (x : V → E) (B : Fin 3 → V) : Prop where
  base : IsBase x B
  loose : ∀ T : Fin 3 → V, IsBase x T → (∃ i j, T i = B j) → ∀ i, ∃ j, T i = B j

/-- The lines of `p` and `v` are less than 45 degrees apart: `cos² > 1/2`. -/
def Near (p v : E) : Prop := ‖p‖ ^ 2 * ‖v‖ ^ 2 < 2 * ⟪p, v⟫_ℝ ^ 2

/-- `p` lies in the gap of the base `B`: 45 degrees or more from each of its three rays.
(The border, exactly 45 degrees from a ray and not nearer to another, belongs to the gap.) -/
def InGap (x : V → E) (B : Fin 3 → V) (p : E) : Prop := ∀ i, ¬Near p (x (B i))

/-- The core: the rays that lie in none of the bases `B j`. -/
def core {J : Type} (B : J → Fin 3 → V) : Set V := {v | ∀ j i, v ≠ B j i}

/-- The cross product in `E`. -/
noncomputable def cross (u v : E) : E :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

end BowTies
