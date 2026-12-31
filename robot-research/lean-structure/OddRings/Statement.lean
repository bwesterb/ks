import OddRings.Scalar
import OddRings.Path
import TriangleRules.Statement

/-!
# The turning budget of an odd ring of right angles: definitions (math-model 060d)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`.

From other files: `half a = arccos ((1 + cos a)/2)` and `best m = arccos (2 cos(π/m) - 1)` (`Scalar.lean`); `om u v = arccos |⟪u, v⟫|`, the
angle between two lines (`Path.lean`); `E`, Euclidean 3-space (`lean-rules`).  All angles are in radians: `π` is 180 degrees.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open Real Finset

namespace OddRings
section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **An odd ring**: unit vectors `r 0, …, r (m-1)`, `m` odd, each orthogonal to the next one and the last one to the first.
Repetitions are allowed.  (`m = 1` is impossible, so `m ≥ 3`: `IsRing.three_le`.) -/
structure IsRing (m : ℕ) (r : ZMod m → F) : Prop where
  odd : Odd m
  unit : ∀ i, ‖r i‖ = 1
  orth : ∀ i, ⟪r i, r (i + 1)⟫_ℝ = 0

variable {m : ℕ}

/-- The signed scalar product of the two neighbours of `r i`. -/
noncomputable def diag (r : ZMod m → F) (i : ZMod m) : ℝ := ⟪r (i - 1), r (i + 1)⟫_ℝ

/-- The turn `αᵢ` at `r i`: the angle, at most 90 degrees, between the lines of its two neighbours. -/
noncomputable def turn (r : ZMod m → F) (i : ZMod m) : ℝ := arccos |diag r i|

/-- The regular sequence of length `m` for three vectors `b 0, b 1, b 2`: with `c = cos(π/m)` and `f = π - π/m`,
`(cos(i f) b₀ + sin(i f) b₁ + √c b₂) / √(1 + c)`. -/
noncomputable def reg (b : Fin 3 → F) (m : ℕ) (i : ℕ) : F :=
  (√(1 + cos (π / m)))⁻¹ • (cos (i * (π - π / m)) • b 0 + sin (i * (π - π / m)) • b 1 + √(cos (π / m)) • b 2)

/-- **The ring is regular**: for some orthonormal vectors and some choice of representatives it is the regular sequence. -/
def IsRegular (r : ZMod m → F) : Prop :=
  ∃ b : Fin 3 → F, Orthonormal ℝ b ∧ ∃ t : ZMod m → ℝ, (∀ i, t i = 1 ∨ t i = -1) ∧ ∀ i, r i = t i • reg b m i.val

/-! ### Overlapping rings -/

variable {V : Type*}

/-- The wedge of the ring of points `y` at the place `i`: the pivot, and the unordered pair of its two neighbours. -/
def wedge (y : ZMod m → V) (i : ZMod m) : V × Sym2 V := (y i, s(y (i - 1), y (i + 1)))

/-- The turn of a wedge: the angle between the lines of the two neighbours. -/
noncomputable def wedgeTurn (x : V → F) (κ : V × Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u w => om (x u) (x w), fun _ _ => om_comm _ _⟩ κ.2

/-- The total weight of a wedge: each ring `k` counts with its weight as often as it runs through the wedge. -/
noncomputable def load {ι : Type*} (I : Finset ι) (w : ι → ℝ) (len : ι → ℕ) (y : ∀ k, ZMod (len k) → V) (κ : V × Sym2 V) : ℝ :=
  ∑ k ∈ I, w k * Nat.card {i // wedge (y k) i = κ}

/-! ### Turns about two current axes (section 3) -/

end

/-- The turn by the angle `a` about the first (`false`) or second (`true`) coordinate axis. -/
noncomputable def rot : Bool → ℝ → Matrix (Fin 3) (Fin 3) ℝ
  | false, a => !![1, 0, 0; 0, cos a, -sin a; 0, sin a, cos a]
  | true, a => !![cos a, 0, sin a; 0, 1, 0; -sin a, 0, cos a]

/-- The axis of the turn number `i`, if the first one is `b`: they alternate. -/
def axis (b : Bool) (i : ℕ) : Bool := b ^^ (i % 2 == 1)

/-- The product of the first `n` turns, by the angles `a 0, a 1, …`, alternately about the two axes, `b` first.  Factors are added on the right:
each turn is about the current axis. -/
noncomputable def word (b : Bool) (a : ℕ → ℝ) : ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => 1
  | n + 1 => word b a n * rot (axis b n) (a n)

/-- The turn by 90 degrees (`e = 1`) or -90 degrees (`e = -1`) about the third axis. -/
def quarter (e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, -e, 0; e, 0, 0; 0, 0, 1]

end OddRings
