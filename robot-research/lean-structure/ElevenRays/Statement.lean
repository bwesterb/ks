import OddTransversal.Main
import TwelveEquality.Statement
import Fields.System

/-!
# Eleven rays and the lost signs: definitions (math-model 070c)

Definitions only.  Theorems: `Main1.lean` (070c sections 1 to 3), `Dodecahedron.lean` (section 5), `Main2.lean` (section 4), `Main3.lean` (section 6).  Controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS`, `orthGraph` (`lean-rules`); `BowTies.IsRays x` (nonzero vectors on different lines); `CosineField.cosSq p q` (squared cosine of the
angle of two lines), `CosineField.cosField x` (the field `L = ℚ(all squared cosines)`), `CosineField.Congruent x y` (an orthogonal map takes the line of each `x v` to the line of `y v`,
the same label); `SignField.tri p q r` (**the product of the three pairwise inner products of the unit vectors**); `SignField.OneRoot L F` (`F = L(s)`, `s² ∈ L`);
`Fields.invariant x a l` (**the cyclic product of unit inner products along the closed walk `a, l, a`**, repetitions allowed), `Fields.coordField x` (**the field `K` of all cyclic
products**), `Fields.HasCoordinates ι M y x` (the rays `x v` have coordinates `y v` in `K³` in a basis whose matrix of inner products is `M`); `OddTransversal.LongCycle`.
-/

open scoped InnerProductSpace
open TriangleRules

namespace ElevenRays

export CosineField (Congruent)

variable {V : Type}

/-- There are at least `n` labels (the set of labels may be infinite). -/
def AtLeast (n : ℕ) (V : Type) : Prop := ∃ s : Finset V, n ≤ s.card

/-- **The same measurements**: every labelled pair has the same squared cosine in both placements. -/
def SameCosines (x y : V → E) : Prop := ∀ v w, CosineField.cosSq (y v) (y w) = CosineField.cosSq (x v) (x w)

/-- `v` is a **non-axis ray of the coordinate plane `i`** of `e`: just the coordinate `i` is zero. -/
def InPlane (e : Fin 3 → E) (x : V → E) (i : Fin 3) (v : V) : Prop := ⟪e i, x v⟫_ℝ = 0 ∧ ∀ j, j ≠ i → ⟪e j, x v⟫_ℝ ≠ 0

/-- **The exception, in the frame `e`**: `e` is orthonormal, every ray has at least one zero coordinate, and in each coordinate plane there is a ray with just that coordinate zero. -/
structure ThreePlanes (e : Fin 3 → E) (x : V → E) : Prop where
  frame : Orthonormal ℝ e
  cover : ∀ v, ∃ i, ⟪e i, x v⟫_ℝ = 0
  each : ∀ i, ∃ v, InPlane e x i v

/-- The rays are exceptional: such a frame exists.  Its axes need not be among the rays. -/
def Exceptional (x : V → E) : Prop := ∃ e, ThreePlanes e x

/-- Reflection of `p` in the plane at a right angle to the unit vector `n`. -/
noncomputable def mirror (n p : E) : E := p - (2 * ⟪n, p⟫_ℝ) • n

open Classical in
/-- **The switch**: the non-axis rays of the plane `i` are reflected in the axis `j` of that plane, all other rays stay.  For a ray in the plane, reflection in one axis is negation of
the coordinate at the other axis `k`; `flip e k i x` negates the coordinate `k`.  (`k` is one of the two axes `≠ i`; the two choices give the same rays, `flip_other`.) -/
noncomputable def flip (e : Fin 3 → E) (k i : Fin 3) (x : V → E) (v : V) : E := if InPlane e x i v then mirror (e k) (x v) else x v

/-- Three pairwise different labels whose rays are coplanar in both placements. -/
def CommonPlane (x y : V → E) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∃ n : E, n ≠ 0 ∧ ⟪n, x a⟫_ℝ = 0 ∧ ⟪n, x b⟫_ℝ = 0 ∧ ⟪n, x c⟫_ℝ = 0) ∧
    ∃ n : E, n ≠ 0 ∧ ⟪n, y a⟫_ℝ = 0 ∧ ⟪n, y b⟫_ℝ = 0 ∧ ⟪n, y c⟫_ℝ = 0

/-! ### The classification 047f, a hypothesis in section 6 only -/

/-- Rays with integer coordinates in the format of `TwelveEquality`. -/
def ints (l : List (ℤ × ℤ × ℤ)) : List TwelveEquality.Ray := l.map fun r => ((r.1, 0), (r.2.1, 0), (r.2.2, 0))

/-- The axes and all signed coordinate permutations of (0,1,1) and (0,1,2), up to sign: 21 rays on the coordinate planes. -/
def planes21 : List (ℤ × ℤ × ℤ) :=
  [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, -1), (1, 0, 1), (1, 0, -1), (1, 1, 0), (1, -1, 0), (0, 1, 2), (0, 1, -2), (0, 2, 1), (0, 2, -1), (1, 0, 2), (1, 0, -2), (2, 0, 1),
    (2, 0, -1), (1, 2, 0), (1, -2, 0), (2, 1, 0), (2, -1, 0)]

/-- The integer system of 34 rays (047c). -/
def int34 : List TwelveEquality.Ray := ints (planes21 ++ [(1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1), (2, 1, 1), (2, 1, -1), (2, -1, 1), (1, 2, -1), (1, -2, 1), (1, -2, -1), (1, 1, 2),
  (1, 1, -2), (1, -1, -2)])

/-- The integer system of 33 rays (047f): without (1,2,0) and (2,-1,0). -/
def int33 : List TwelveEquality.Ray := ints (planes21.filter (fun r => r ≠ (1, 2, 0) ∧ r ≠ (2, -1, 0)) ++ [(1, -2, -1), (1, -2, 1), (1, -1, -2), (1, -1, -1), (1, -1, 1), (1, -1, 2),
  (1, 1, -1), (1, 1, 1), (1, 1, 2), (1, 2, -2), (2, -2, -1), (2, 1, -1), (2, 1, 1), (2, 1, 2)])

/-- The integer system of 35 rays (047f). -/
def int35 : List TwelveEquality.Ray := ints (planes21 ++ [(1, -2, -1), (1, -1, -2), (1, -1, -1), (1, -1, 1), (1, -1, 2), (1, 1, -2), (1, 1, -1), (1, 1, 1), (1, 2, 1), (1, 4, -2),
  (2, -1, -1), (2, -1, 1), (2, 1, 1), (2, 1, 3)])

open Classical in
/-- **The theorem of 047f, a hypothesis here** (computer-assisted in the text): an uncolourable system with at most fourteen rays off the three planes of an orthonormal frame contains, up to
permuting and reflecting the axes, one of five systems. -/
def FourteenInteriors : Prop :=
  ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → ∀ e : Fin 3 → E, Orthonormal ℝ e → (Finset.univ.filter fun v => ∀ i, ⟪e i, x v⟫_ℝ ≠ 0).card ≤ 14 →
    ∃ e', TwelveEquality.SignedPerm e e' ∧ ∃ L ∈ [TwelveEquality.ck31, TwelveEquality.peres33, int34, int33, int35],
      ∀ z ∈ L, ∃ v, ∃ c : ℝ, c ≠ 0 ∧ x v = c • TwelveEquality.place e' z

end ElevenRays
