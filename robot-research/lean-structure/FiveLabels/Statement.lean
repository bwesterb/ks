import FiveClasses.Statement

/-!
# The pattern at five square classes: definitions

Definitions only.  Texts: `math-model/turn-fields/081c-equality-at-five-classes.md` and `081d-equality-at-four-angles.md`.

From `FiveClasses`: `RationalSquaredCosines x`; `IsTurn x v y z` (`y`, `z` are different rays at a right angle to `v`, not at a
right angle to each other), `turnAngle x y z`, `InClass s t` (`t = s r²` with `r ≠ 0` rational), `turnClasses x` (the squarefree
numbers of the classes of `tan² θ`, over all turns), `irrationalTurnClasses x`, `turnRank x`, `intRay z`, `normSq z`.
-/

open scoped InnerProductSpace
open TriangleRules CosineField FiveClasses

namespace FiveLabels

variable {V : Type}

/-- A Kochen-Specker system in which every ray is needed: without the ray `v` the others have a colouring. -/
def RayCritical (x : V → E) : Prop := IsKS x ∧ ∀ v, ¬IsKS fun w : {w // w ≠ v} => x w.1

/-- `s` is a label of the ray `v`: the squarefree number of the class of `tan² θ` at a turn through `v`. -/
def HasLabel (x : V → E) (v : V) (s : ℕ) : Prop :=
  Squarefree s ∧ ∃ y z, IsTurn x v y z ∧ InClass s (Real.tan (turnAngle x y z) ^ 2)

/-- Three rays pairwise at a right angle. -/
structure IsBase (x : V → E) (u v w : V) : Prop where
  uv : ⟪x u, x v⟫_ℝ = 0
  uw : ⟪x u, x w⟫_ℝ = 0
  vw : ⟪x v, x w⟫_ℝ = 0

/-- The labels of `u, v, w`, in this order. -/
def Labels (x : V → E) (u v w : V) (r s t : ℕ) : Prop := HasLabel x u r ∧ HasLabel x v s ∧ HasLabel x w t

/-- A right angle between rays with labels `r` and `s` that is not part of a base. -/
def ExtraRightAngle (x : V → E) (v w : V) (r s : ℕ) : Prop :=
  ⟪x v, x w⟫_ℝ = 0 ∧ HasLabel x v r ∧ HasLabel x w s ∧ ∀ u, ¬IsBase x u v w

/-- Whole-number coordinates `z v` of the rays, each with an odd coordinate: inner products agree up to a factor for each ray.
(So the rays `z v` are the image of the rays `x v` under an isometry.  A primitive vector has an odd coordinate.) -/
def WholeCoordinates (x : V → E) (z : V → Fin 3 → ℤ) : Prop :=
  (∀ v, ∃ i, z v i % 2 = 1) ∧ ∃ k : V → ℝ, (∀ v, k v ≠ 0) ∧ ∀ v w, ⟪intRay (z v), intRay (z w)⟫_ℝ = k v * k w * ⟪x v, x w⟫_ℝ

/-- The index of a vector with one or two odd coordinates is `i`: coordinate `i` is the exceptional one, odd if the other two
are even, even if the other two are odd. -/
def HasIndex (z : Fin 3 → ℤ) (i : Fin 3) : Prop := ∀ j, j ≠ i → (z j - z i) % 2 = 1

/-- The rational rank modulo `π` of the turns of class `s`. -/
noncomputable def turnRankAt (x : V → E) (s : ℕ) : Cardinal :=
  Module.rank ℚ (Submodule.span ℚ ((Submodule.span ℚ {Real.pi}).mkQ ''
    {θ | ∃ v y z, IsTurn x v y z ∧ InClass s (Real.tan (turnAngle x y z) ^ 2) ∧ θ = turnAngle x y z}))

/-- **The pattern of 081c**, as far as it does not speak about coordinates.  `1, a, c, d, b` are the labels of the parts
A, B, C, D, W of the text. -/
structure Pattern (x : V → E) (a c d b : ℕ) : Prop where
  /-- these are all labels -/
  labels : turnClasses x = {1, a, c, d, b}
  /-- each ray has exactly one label -/
  label : ∀ v, ∃! s, HasLabel x v s
  a8 : a % 8 = 5
  c8 : c % 8 = 2
  d8 : d % 8 = 6
  b8 : b % 8 = 3
  /-- `b = c d` up to a square -/
  prod : InClass b (c * d)
  /-- `a` and `c` are sums of two rational squares -/
  sum_a : ∃ s t : ℚ, (a : ℚ) = s ^ 2 + t ^ 2
  sum_c : ∃ s t : ℚ, (c : ℚ) = s ^ 2 + t ^ 2
  /-- the only types of bases: AAA, ABB, ACC, WCD -/
  bases : ∀ x' y' z', IsBase x x' y' z' → ∃ u v w, ({u, v, w} : Multiset V) = {x', y', z'} ∧
    (Labels x u v w 1 1 1 ∨ Labels x u v w 1 a a ∨ Labels x u v w 1 c c ∨ Labels x u v w b c d)
  /-- the last three are compulsory -/
  abb : ∃ u v w, IsBase x u v w ∧ Labels x u v w 1 a a
  acc : ∃ u v w, IsBase x u v w ∧ Labels x u v w 1 c c
  wcd : ∃ u v w, IsBase x u v w ∧ Labels x u v w b c d
  /-- there is a right angle of type BD outside all bases -/
  bd : ∃ v w, ExtraRightAngle x v w a d

/-- Two rays with labels `r` and `s` have a common neighbour of label 1. -/
def Joined (x : V → E) (r s : ℕ) : Prop :=
  ∃ v y z, HasLabel x v 1 ∧ ⟪x v, x y⟫_ℝ = 0 ∧ ⟪x v, x z⟫_ℝ = 0 ∧ HasLabel x y r ∧ HasLabel x z s

end FiveLabels
