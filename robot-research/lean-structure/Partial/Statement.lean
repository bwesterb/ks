import Pentagon.Statement
import Cutting.Statement
import Interval.Statement
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Partial: definitions and statements

Sources: math-model 014 (the cut for three rings of five, without the gluing theorem), 012 (blocked rays of a
partial selection), 018 (a single row of squared cosines).  No proofs here, except the symmetry of a relation.
The theorems are in `Main.lean`; `Moment4`, `ThreeRings5`, `ThreeRingsFamily`, `ThreeRingsAll`, `ThreeBlocked` are more
general than the text.
-/

open scoped InnerProductSpace

namespace Partial

open TriangleRules

/-! ## 014: three rings of five right angles

`IsRing r`: five nonzero vectors of real 3-space, each orthogonal to the next, cyclically (they may coincide).
`diag r i`: `cos²` of the angle between the two neighbours of `r i`; `defect x = 2 - Σ x i` (the text's `D`);
`wt x i = 1 - x (i-1) - x (i+1) - defect x`.  All from the library `Pentagon` (math-model 001, 005). -/

section Rings
open Pentagon

/-- 014: `T = 6 w₀ + w₂ + 2 w₃ - 13 D`, a linear form in the five diagonals. -/
def T (x : Fin 5 → ℝ) : ℝ := 6 * wt x 0 + wt x 2 + 2 * wt x 3 - 13 * defect x

/-- 014, "the outer tangents control a moment": `T ≥ x₀ (x₀ - 1/2)²` for every ring. -/
def Moment : Prop := ∀ r, IsRing r → diag r 0 * (diag r 0 - 1 / 2) ^ 2 ≤ T (diag r)

/-- **014, the cut.**  Rings `a`, `c` meet the ring `b` with `x₀(a) = x₀(b)` and `x₀(c) = x₁(b)`; then
`5 D(b) ≤ 2 w₃(b) + 128 (T(a) + T(c))`. -/
def ThreeRings : Prop := ∀ a b c, IsRing a → IsRing b → IsRing c →
  diag a 0 = diag b 0 → diag c 0 = diag b 1 →
  5 * defect (diag b) ≤ 2 * wt (diag b) 3 + 128 * (T (diag a) + T (diag c))

/-- The moment bound, four times stronger than in 014: `T ≥ x₀ (1 - 2 x₀)²`. -/
def Moment4 : Prop := ∀ r, IsRing r → diag r 0 * (1 - 2 * diag r 0) ^ 2 ≤ T (diag r)

/-- **The cut with 5 in place of 128**: `5 D(b) ≤ 2 w₃(b) + 5 (T(a) + T(c))`. -/
def ThreeRings5 : Prop := ∀ a b c, IsRing a → IsRing b → IsRing c →
  diag a 0 = diag b 0 → diag c 0 = diag b 1 →
  5 * defect (diag b) ≤ 2 * wt (diag b) 3 + 5 * (T (diag a) + T (diag c))

/-- The family: for every `s > 0`, `(3 - s) D(b) ≤ w₃(b) + (8 / s) (T(a) + T(c))`. -/
def ThreeRingsFamily : Prop := ∀ a b c, IsRing a → IsRing b → IsRing c →
  diag a 0 = diag b 0 → diag c 0 = diag b 1 → ∀ s : ℝ, 0 < s →
  (3 - s) * defect (diag b) ≤ wt (diag b) 3 + 8 / s * (T (diag a) + T (diag c))

/-- 014 allows every numbering: the shared diagonals may have any indices in the outer rings, and in the
middle ring they are `i` and `i + 1`; the outer rings may also be read backwards (`w (j+3)` for `w (j+2)`). -/
def ThreeRingsAll : Prop := ∀ a b c, IsRing a → IsRing b → IsRing c → ∀ i j k,
  diag a j = diag b i → diag c k = diag b (i + 1) →
  let R (x : Fin 5 → ℝ) (n : Fin 5) := 6 * wt x n + wt x (n + 2) + 2 * wt x (n + 3) - 13 * defect x
  let R' (x : Fin 5 → ℝ) (n : Fin 5) := 6 * wt x n + wt x (n + 3) + 2 * wt x (n + 2) - 13 * defect x
  5 * defect (diag b) ≤ 2 * wt (diag b) (i + 3) +
    5 * (min (R (diag a) j) (R' (diag a) j) + min (R (diag c) k) (R' (diag c) k))

end Rings

/-! ## 012: blocked rays

`F` is a finite list of bases that forces the ray `v` to 0 (`Cutting.Forces`).  `S` is any set of rays with
`v`, no two orthogonal (a *compatible partial selection*).  A base of `F` with no ray in `S` is *left over*.
A ray of a left-over base is *blocked* if it is orthogonal to a member of `S`.
`Cutting.RayPrice 20`: a finite set of rays in which some ray is 0 in every colouring has at least 20 rays, that ray
counted (a computer result, round 32; only ever a hypothesis). -/

section Blocked
open Exchange Cutting

variable {V : Type}

open Classical in
/-- The bases of `F` without a ray in `S`. -/
noncomputable def leftOver (F : Finset (Finset V)) (S : Set V) : Finset (Finset V) :=
  {t ∈ F | ∀ a ∈ t, a ∉ S}

open Classical in
/-- The bases of `F` that `v` does not touch: no ray of them is orthogonal to `v`. -/
noncomputable def untouched (x : V → E) (F : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  {t ∈ F | ∀ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0}

/-- The rays of the bases `R` that are orthogonal to a member of `S`. -/
def blocked (x : V → E) (R : Finset (Finset V)) (S : Set V) : Set V :=
  {z | (∃ t ∈ R, z ∈ t) ∧ ∃ s ∈ S, ⟪x s, x z⟫_ℝ = 0}

open Classical in
/-- All rays of the bases `R`. -/
noncomputable def raysOf (R : Finset (Finset V)) : Finset V := R.biUnion id

/-- "Fewer than `k` bases have a colouring", for a **list** of bases: rays outside the list and unlisted bases on
the listed rays put no condition, but right angles between listed rays are respected.  `ColourPrice 10` is proved in
`TenList.lean`. -/
def ColourPrice (k : ℕ) : Prop :=
  ∀ {V : Type} (x : V → E) (F : Finset (Finset V)), IsRays x → (∀ t ∈ F, IsBase x t) → F.card < k →
    ∃ c, NoRightAngle x c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c

/-- **012, general form.**  Let a forced 0 need `r` rays.  If at most `k` bases are left over, `3 k + 1 < r`,
then three blocked rays are linearly independent. -/
def ThreeBlocked : Prop := ∀ {r k : ℕ}, RayPrice r → 3 * k + 1 < r →
  ∀ {V : Type} (x : V → E) (v : V) (F : Finset (Finset V)) (S : Set V), IsRays x → (∀ t ∈ F, IsBase x t) →
    Forces x F v → v ∈ S → NoRightAngle x S → (leftOver F S).card ≤ k →
    ∃ z : Fin 3 → V, (∀ i, z i ∈ blocked x (leftOver F S) S) ∧ LinearIndependent ℝ fun i => x (z i)

open Classical in
/-- **012, "every compatible partial selection hitting at least three bases must block three independent
rays".**  `F` has at most nine bases, `S` has a ray in at least three of them; a forced 0 needs 20 rays. -/
def ThreeHit : Prop := RayPrice 20 →
  ∀ {V : Type} (x : V → E) (v : V) (F : Finset (Finset V)) (S : Set V), IsRays x → (∀ t ∈ F, IsBase x t) →
    Forces x F v → F.card ≤ 9 → v ∈ S → NoRightAngle x S → 3 ≤ (F \ leftOver F S).card →
    ∃ z : Fin 3 → V, (∀ i, z i ∈ blocked x (leftOver F S) S) ∧ LinearIndependent ℝ fun i => x (z i)

/-- `S` is a *full selection* for `v`: contains `v`, no right angle, a ray in every touched base of `F`. -/
structure IsSelection (x : V → E) (F : Finset (Finset V)) (v : V) (S : Set V) : Prop where
  mem : v ∈ S
  noRightAngle : NoRightAngle x S
  hits : ∀ t ∈ F, (∃ a ∈ t, ⟪x v, x a⟫_ℝ = 0) → ∃ a ∈ t, a ∈ S

/-- **012**: "at least one choice exists by taking the highs". -/
def SelectionExists : Prop := ∀ {V : Type} (x : V → E) (v : V) (F : Finset (Finset V)), IsRays x →
  (∀ t ∈ F, IsBase x t ∧ v ∉ t) → ∃ S, IsSelection x F v S

/-- **012, the list.**  `F` forces `v` to 0, `S` is any full selection, `U` the untouched bases; a forced 0
needs 20 rays.  (`F` may have any number of bases; 012 has nine.)
1. At most six untouched bases: three independent blocked rays, and two different members of `S` block something.
2. Seven: two different blocked rays; if the blocked rays lie in a plane, `U` has at least 19 rays.
3. Eight: a blocked ray `z`; if it is the only one, every other ray `y` of a base of `U` through `z` is forced to
0 by the bases of `U` that miss `y`, and these are at least seven.
4. If `F` has at most nine bases, some base is touched. -/
def List012 : Prop := RayPrice 20 →
  ∀ {V : Type} (x : V → E) (v : V) (F : Finset (Finset V)) (S : Set V), IsRays x → (∀ t ∈ F, IsBase x t) →
    Forces x F v → IsSelection x F v S → let U := untouched x F v
    (U.card ≤ 6 → (∃ z : Fin 3 → V, (∀ i, z i ∈ blocked x U S) ∧ LinearIndependent ℝ fun i => x (z i)) ∧
      ∃ s ∈ S, ∃ s' ∈ S, s ≠ s' ∧ (∃ z ∈ blocked x U S, ⟪x s, x z⟫_ℝ = 0) ∧
        ∃ z ∈ blocked x U S, ⟪x s', x z⟫_ℝ = 0) ∧
    (U.card = 7 → (∃ y ∈ blocked x U S, ∃ z ∈ blocked x U S, y ≠ z) ∧
      ((∃ p : E, p ≠ 0 ∧ ∀ z ∈ blocked x U S, ⟪p, x z⟫_ℝ = 0) → 19 ≤ (raysOf U).card)) ∧
    (U.card = 8 → ∃ z ∈ blocked x U S, blocked x U S = {z} → ∀ t ∈ U, z ∈ t → ∀ y ∈ t, y ≠ z →
      Forces x {s | s ∈ U ∧ y ∉ s} y ∧ 7 ≤ {s | s ∈ U ∧ y ∉ s}.ncard) ∧
    (F.card ≤ 9 → U ≠ F)

end Blocked

/-! ## 018: one row of squared cosines

`p` is an axis, `r 0, ..., r (n-1)` a closed walk of rays, each orthogonal to the next (rays may repeat).
`csq p v` is `cos²` of the angle between the lines of `p` and `v`.  `K` is a subfield of the real numbers that
contains all the numbers `csq p (r i)`; no `r i` is on the axis ("no poles"). -/

section Row
open Interval

/-- `a` and `b` are in the same square class of the real field `K`: `a = b k²` with `k ≠ 0` in `K`. -/
def SameClass (K : Subfield ℝ) (a b : ℝ) : Prop := ∃ k ∈ K, k ≠ 0 ∧ a = b * k ^ 2

/-- 018: the number `d = (1 - X - Y) / (X Y)` of a right angle whose rays have squared cosines `X`, `Y`. -/
noncomputable def lab (X Y : ℝ) : ℝ := (1 - X - Y) / (X * Y)

/-- The right angle `X`, `Y` carries a label: neither is 0, and `X + Y` is not 1. -/
def Labelled (X Y : ℝ) : Prop := X ≠ 0 ∧ Y ≠ 0 ∧ X + Y ≠ 1

/-- The hypotheses of the splitting theorem. -/
structure IsRow {n : ℕ} [NeZero n] (K : Subfield ℝ) (p : E) (r : Fin n → E) : Prop where
  axis : p ≠ 0
  ne_zero : ∀ i, r i ≠ 0
  orth : ∀ i, ⟪r i, r (i + 1)⟫_ℝ = 0
  no_pole : ∀ i, csq p (r i) ≠ 1
  mem : ∀ i, csq p (r i) ∈ K

/-- the label of the step `i` of the walk -/
noncomputable def stepLab {n : ℕ} [NeZero n] (p : E) (r : Fin n → E) (i : Fin n) : ℝ :=
  lab (csq p (r i)) (csq p (r (i + 1)))

/-- the step `i` of the walk carries a label -/
def StepLabelled {n : ℕ} [NeZero n] (p : E) (r : Fin n → E) (i : Fin n) : Prop :=
  Labelled (csq p (r i)) (csq p (r (i + 1)))

/-- `v` seen along the axis, as a complex number; `e₁`, `e₂` span the plane orthogonal to the axis. -/
noncomputable def seen (e₁ e₂ v : E) : ℂ := ⟪e₁, v⟫_ℝ + ⟪e₂, v⟫_ℝ * Complex.I

/-- the doubled phase of a step: the square of the quotient of the two directions of modulus one -/
noncomputable def doubled (e₁ e₂ v w : E) : ℂ :=
  (seen e₁ e₂ w / ‖seen e₁ e₂ w‖ / (seen e₁ e₂ v / ‖seen e₁ e₂ v‖)) ^ 2

open Classical in
/-- **018, the splitting theorem.**  For every step `b` with a label: the product of the doubled phases of the steps
whose label is in the square class of the label of `b` is `1` or `-1`.  `e₁`, `e₂` is any orthonormal pair orthogonal
to the axis. -/
def SplittingTheorem : Prop := ∀ {n : ℕ} [NeZero n] (K : Subfield ℝ) (p : E) (r : Fin n → E), IsRow K p r →
  ∀ e₁ e₂ : E, ‖e₁‖ = 1 → ‖e₂‖ = 1 → ⟪e₁, e₂⟫_ℝ = 0 → ⟪e₁, p⟫_ℝ = 0 → ⟪e₂, p⟫_ℝ = 0 →
  ∀ b, StepLabelled p r b →
    let c := ∏ i with StepLabelled p r i ∧ SameClass K (stepLab p r i) (stepLab p r b), doubled e₁ e₂ (r i) (r (i + 1))
    c = 1 ∨ c = -1

/-- **018, the test.**  On a closed walk without poles no square class occurs once; and if a class occurs exactly
twice, its two labels are equal or reciprocal. -/
def RowTest : Prop := ∀ {n : ℕ} [NeZero n] (K : Subfield ℝ) (p : E) (r : Fin n → E), IsRow K p r →
  ∀ b, StepLabelled p r b →
    (∃ i, i ≠ b ∧ StepLabelled p r i ∧ SameClass K (stepLab p r i) (stepLab p r b)) ∧
    ∀ c, c ≠ b → StepLabelled p r c → SameClass K (stepLab p r c) (stepLab p r b) →
      (∀ i, StepLabelled p r i → SameClass K (stepLab p r i) (stepLab p r b) → i = b ∨ i = c) →
      stepLab p r b = stepLab p r c ∨ stepLab p r b * stepLab p r c = 1

/-- 018: on a base with three positive numbers in `K` the three labels are in one class, that of `X Y Z`. -/
def BaseClass : Prop := ∀ (K : Subfield ℝ) (p a b c : E), p ≠ 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 →
  ⟪a, b⟫_ℝ = 0 → ⟪a, c⟫_ℝ = 0 → ⟪b, c⟫_ℝ = 0 → csq p a ∈ K → csq p b ∈ K → csq p c ∈ K →
  csq p a ≠ 0 → csq p b ≠ 0 → csq p c ≠ 0 →
  SameClass K (lab (csq p a) (csq p b)) (csq p a * csq p b * csq p c)

/-! ### On a graph

`x : V → E` places the vertices of a graph `G`; adjacent vertices are orthogonal (further right angles are allowed). -/

variable {V : Type*}

/-- the label of the pair `u, v` -/
noncomputable def edgeLab (p : E) (x : V → E) (u v : V) : ℝ := lab (csq p (x u)) (csq p (x v))

/-- the pair `u, v` carries a label in the square class of `d` -/
def InClass (K : Subfield ℝ) (p : E) (x : V → E) (d : ℝ) (u v : V) : Prop :=
  Labelled (csq p (x u)) (csq p (x v)) ∧ SameClass K (edgeLab p x u v) d

theorem edgeLab_comm (p : E) (x : V → E) (u v : V) : edgeLab p x u v = edgeLab p x v u := by
  unfold edgeLab lab; ring

theorem inClass_comm {K : Subfield ℝ} {p : E} {x : V → E} {d : ℝ} {u v : V} (h : InClass K p x d u v) :
    InClass K p x d v u :=
  ⟨⟨h.1.2.1, h.1.1, by rw [add_comm]; exact h.1.2.2⟩, by rw [edgeLab_comm]; exact h.2⟩

/-- `G` without the edges whose label is in the class of `d`; edges without a label stay. -/
def without (G : SimpleGraph V) (K : Subfield ℝ) (p : E) (x : V → E) (d : ℝ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬InClass K p x d u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i => h.2 (inClass_comm i)⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

/-- A placed graph with a row of numbers in `K`, without poles. -/
structure IsPlaced (G : SimpleGraph V) (K : Subfield ℝ) (p : E) (x : V → E) : Prop where
  axis : p ≠ 0
  ne_zero : ∀ v, x v ≠ 0
  orth : ∀ u v, G.Adj u v → ⟪x u, x v⟫_ℝ = 0
  no_pole : ∀ v, csq p (x v) ≠ 1
  mem : ∀ v, csq p (x v) ∈ K

/-- **018, the graph test.**  Delete all edges with a label in one class.  1. No deleted edge has both ends in one
connected piece.  2. Two deleted edges between the same two pieces have equal or reciprocal labels. -/
def GraphTest : Prop := ∀ {V : Type} (G : SimpleGraph V) (K : Subfield ℝ) (p : E) (x : V → E), IsPlaced G K p x →
  ∀ d : ℝ, let H := without G K p x d
    (∀ u v, G.Adj u v → InClass K p x d u v → ¬H.Reachable u v) ∧
    ∀ u v u' v', G.Adj u v → InClass K p x d u v → G.Adj u' v' → InClass K p x d u' v' →
      H.Reachable u u' → H.Reachable v v' →
      edgeLab p x u v = edgeLab p x u' v' ∨ edgeLab p x u v * edgeLab p x u' v' = 1

/-- **018, field propagation.**  `G` connected, all numbers `csq p (x v)` nonzero and in `K`, no edge with
`X + Y = 1`.  If `csq (x i) (x k)` is in `K` for all pairs at distance two, it is in `K` for all pairs. -/
def FieldPropagation : Prop := ∀ {V : Type} (G : SimpleGraph V) (K : Subfield ℝ) (p : E) (x : V → E),
  G.Connected → p ≠ 0 → (∀ v, x v ≠ 0) → (∀ u v, G.Adj u v → ⟪x u, x v⟫_ℝ = 0) →
  (∀ v, csq p (x v) ∈ K ∧ csq p (x v) ≠ 0) → (∀ u v, G.Adj u v → csq p (x u) + csq p (x v) ≠ 1) →
  (∀ i k, G.dist i k = 2 → csq (x i) (x k) ∈ K) → ∀ i k, csq (x i) (x k) ∈ K

end Row

end Partial
