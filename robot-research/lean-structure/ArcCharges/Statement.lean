import FrameRings.Statement

/-!
# Counting overlapping rings on the same loops: definitions (math-model 060k)

Definitions only.  Theorems: `Main.lean`, `Certificates.lean`, `General.lean`; controls: `Examples.lean`.

`E` is Euclidean 3-space, `lineAngle a b` the angle between two lines (0 to `π/2`), both from other libraries.  A system of rays is a
map `x : V → E` with values different from 0; the lengths of the vectors are of no importance.  Angles are in radians, so a
quarter-turn is `π/2`; prices are in units of 1/40 quarter-turn, as in the text.
-/

open scoped InnerProductSpace
open TriangleRules FrameRings

namespace ArcCharges

/-! ### The loop of a ray, and arcs on it -/

/-- `f`, `g` are the two other axes of a **frame at the ray `v`**: unit vectors at right angles to `v` and to each other.
These frames are the points of the loop of `v`. -/
structure IsFrame (v f g : E) : Prop where
  f_unit : ‖f‖ = 1
  g_unit : ‖g‖ = 1
  f_orth : ⟪f, v⟫_ℝ = 0
  g_orth : ⟪g, v⟫_ℝ = 0
  orth : ⟪f, g⟫_ℝ = 0

/-- The product of the two coordinates of `a` in the frame.  It is 0 exactly if `a` (at a right angle to `v`) is one of the two axes:
then the frame is the mark of `a` on the loop. -/
noncomputable def mark (f g a : E) : ℝ := ⟪a, f⟫_ℝ * ⟪a, g⟫_ℝ

/-- **The bit of a neighbour** (section 3): is the product of its two coordinates positive? -/
noncomputable def bit (f g a : E) : Bool := by classical exact decide (0 < mark f g a)

/-- A **turn**: the arc on the loop of `pivot` between the marks of `left` and `right`.  `far = false` is the arc A of the text (the line
`left` goes to the line `right` through the acute angle), `far = true` the complementary arc B. -/
structure Turn (V : Type*) where
  pivot : V
  left : V
  right : V
  far : Bool

variable {V : Type*}

/-- Does the arc contain the frame in which the neighbours have the bits `b`?  Arc A: the bits of its two ends differ; arc B: they agree.
(That this is the arc is `mem_arc_iff`, and that it has the right length is `arc_length`.) -/
def Turn.hit (b : V → Bool) (τ : Turn V) : Bool := (b τ.left == b τ.right) == τ.far

/-- The length of the arc, in radians. -/
noncomputable def Turn.length (x : V → E) (τ : Turn V) : ℝ :=
  if τ.far then Real.pi / 2 - lineAngle (x τ.left) (x τ.right) else lineAngle (x τ.left) (x τ.right)

/-! ### Charges -/

/-- The three letters of the certificates. -/
inductive Kind
  /-- the arc A at every ray of the ring -/
  | A
  /-- the arc B at every ray of the ring -/
  | B
  /-- the arc A at the positions 0, 2, 4, ..., m - 3 -/
  | H
  deriving DecidableEq

/-- A **charge**: a letter and a ring of `len` rays in cyclic order, `ray 0, ..., ray (len - 1)`. -/
structure Charge (V : Type*) where
  kind : Kind
  len : ℕ
  ray : ℕ → V

/-- The ray at the position `i`, counted around the ring. -/
def Charge.at (c : Charge V) (i : ℕ) : V := c.ray (i % c.len)

/-- The turn at the position `i`, between the ray before and the ray after it. -/
def Charge.turnAt (c : Charge V) (far : Bool) (i : ℕ) : Turn V := ⟨c.at i, c.at (i + (c.len - 1)), c.at (i + 1), far⟩

/-- The arcs that a charge uses. -/
def Charge.turns (c : Charge V) : List (Turn V) :=
  match c.kind with
  | .A => (List.range c.len).map (c.turnAt false)
  | .B => (List.range c.len).map (c.turnAt true)
  | .H => (List.range (c.len / 2)).map fun j => c.turnAt false (2 * j)

/-- **The price** of a charge, in units of 1/40 quarter-turn.  A5: 115, A7: 114, B5: 80, H5 and H7: 40, as in the text.  Every other
odd length: A 113, H 40. -/
def Charge.price (c : Charge V) : ℕ :=
  match c.kind with
  | .A => if c.len = 5 then 115 else if c.len = 7 then 114 else 113
  | .B => 80
  | .H => 40

/-- Two vectors on the same line (or the second one 0). -/
def Parallel (a b : E) : Prop := ∃ r : ℝ, b = r • a

/-- **What a charge has to satisfy** in the system `x`: an odd ring of right angles; B only for five rays; H for at least five
(for three rays the arc is exactly a quarter-turn, `three_ring`); for B and H, two rays of the ring
with one ray between them are different lines.  (It is not asked that they are not orthogonal, nor that other rays of the ring are
different, and A7 needs no condition on signs.) -/
structure Charge.Valid (x : V → E) (c : Charge V) : Prop where
  ne_zero : ∀ i, x (c.at i) ≠ 0
  orth : ∀ i, ⟪x (c.at i), x (c.at (i + 1))⟫_ℝ = 0
  odd : Odd c.len
  five : c.kind = .B → c.len = 5
  long : c.kind = .H → 5 ≤ c.len
  spread : c.kind ≠ .A → ∀ i, ¬Parallel (x (c.at i)) (x (c.at (i + 2)))

/-! ### Loads -/

/-- A list of charges with multiplicities. -/
abbrev Book (V : Type*) := List (ℕ × Charge V)

/-- How often the charge `c` uses the frame with the bits `b` on the loop of `v`. -/
def Charge.uses [DecidableEq V] (c : Charge V) (v : V) (b : V → Bool) : ℕ :=
  c.turns.countP fun τ => decide (τ.pivot = v) && τ.hit b

/-- **The load** at a frame on the loop of `v` in which the neighbours have the bits `b`: the number of uses, with multiplicities. -/
def load [DecidableEq V] (C : Book V) (v : V) (b : V → Bool) : ℕ := (C.map fun p => p.1 * p.2.uses v b).sum

/-- The sum of the prices, with multiplicities: the right side of (1). -/
def total (C : Book V) : ℕ := (C.map fun p => p.1 * p.2.price).sum

/-- `a` is a neighbour that some arc of the book on the loop of `v` starts or ends at. -/
def Marks (C : Book V) (v a : V) : Prop := ∃ p ∈ C, ∃ τ ∈ p.2.turns, τ.pivot = v ∧ (a = τ.left ∨ a = τ.right)

/-- The frame lies in an open gap between the marks on the loop of `v`. -/
def Generic (x : V → E) (C : Book V) (v : V) (f g : E) : Prop := IsFrame (x v) f g ∧ ∀ a, Marks C v a → mark f g (x a) ≠ 0

/-- All arcs of the book lie on the loops of the rays in `P`. -/
def PivotsIn (C : Book V) (P : Finset V) : Prop := ∀ p ∈ C, ∀ τ ∈ p.2.turns, τ.pivot ∈ P

/-! ### The two tests -/

/-- Section 3: the bits split every right angle between two neighbours of `v`. -/
def Splits (R : V → V → Prop) (v : V) (b : V → Bool) : Prop := ∀ a a', R v a → R v a' → R a a' → b a ≠ b a'

/-- The determinant of three vectors. -/
def det3 (u v w : E) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Section 4: `s(a, b)` on the loop of `v`, before taking the sign: a positive multiple of `sin 2φ`, with `φ` the angle from `a` to `b` about
`v`. -/
noncomputable def side (v a b : E) : ℝ := det3 v a b * ⟪a, b⟫_ℝ

/-- **`x` has the right angles of `y`, and at those the same signs `s`.**  For each ray `v` the signs may all be opposite (`x v` may point the
other way).  Nothing is said about other pairs. -/
structure SameSigns (y x : V → E) : Prop where
  orth : ∀ i j, ⟪y i, y j⟫_ℝ = 0 → ⟪x i, x j⟫_ℝ = 0
  signs : ∀ v, ∃ e : SignType, e ≠ 0 ∧ ∀ a b, ⟪y v, y a⟫_ℝ = 0 → ⟪y v, y b⟫_ℝ = 0 →
    SignType.sign (side (x v) (x a) (x b)) = e * SignType.sign (side (y v) (y a) (y b))

/-- A system of rays: no vector is 0, and no two are on the same line. -/
structure Rays (x : V → E) : Prop where
  ne_zero : ∀ i, x i ≠ 0
  apart : ∀ i j, i ≠ j → ¬Parallel (x i) (x j)

end ArcCharges
