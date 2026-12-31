import EssentialBases.Statement

/-!
# Seven bases remain after deleting a frame, on at most thirty rays: definitions (math-model 056e, 056f, 056g)

Only definitions.  From other libraries: `Vec` (three coordinates), `dot`; `Pl i u` (`u` lies in the coordinate plane `i` and
on no axis); `InOct q u` (`u` lies in the open octant `q`); `HasKind t w` (the base `t` has three interior rays and the octant
`m` is absent, `w = inl m`; or it is a side base with label `i` and sign `b`, `w = inr (i, b)`); `residual x T e` (the listed
bases without a ray on an axis of the frame `e`); `times T v` (the number of listed bases through `v`); `away T b` (the listed
bases disjoint from `b`).

A *family* `c : κ → Fin 3 → Vec` is a list of bases without an axis; `N i` is the set of the rays of the system that lie in
the plane `i` and on no axis.  The rays of the system are given by one vector each, so "the same ray" is "the same vector".
-/

open scoped InnerProductSpace
open TriangleRules SixResidual
open TwelveInterior hiding pos

namespace SevenApart30

/-- All coordinates are nonzero. -/
def Interior (u : Vec) : Prop := ∀ i, u i ≠ 0

/-! ### Choices, with the plane rays that are really present -/

section
variable {κ : Type*} (c : κ → Fin 3 → Vec) (N : Fin 3 → Finset Vec)

/-- **A choice**: the axis `a` gets the value 1, and `f k` is the chosen ray of the base `c k`.  No chosen ray is orthogonal to
the axis or to another chosen ray, and of any two orthogonal rays of a plane `i ≠ a` one is orthogonal to no chosen ray. -/
def Choice (a : Fin 3) (f : κ → Fin 3) : Prop :=
  (∀ k, c k (f k) a ≠ 0) ∧ (∀ k l, dot (c k (f k)) (c l (f l)) ≠ 0) ∧
    ∀ i, i ≠ a → ∀ h ∈ N i, ∀ h' ∈ N i, dot h h' = 0 →
      (∀ k, dot h (c k (f k)) ≠ 0) ∨ ∀ k, dot h' (c k (f k)) ≠ 0

/-- No choice exists (the "blocking rows" of the texts). -/
def Blocked : Prop := ¬∃ a f, Choice c N a f

open Classical in
/-- The bases untouched by the axis `i`: no ray lies in the plane `i`. -/
noncomputable def far [Fintype κ] (i : Fin 3) : Finset κ := {k | ∀ j, c k j i ≠ 0}

open Classical in
/-- The weight of the octant `q` in the group of the rays that are orthogonal to `h` or to `h'`: the number of untouched bases
that contain such a ray in this octant. -/
noncomputable def load [Fintype κ] (i : Fin 3) (h h' : Vec) (q : Fin 4) : ℕ :=
  {k ∈ far c i | ∃ j, InOct q (c k j) ∧ (dot h (c k j) = 0 ∨ dot h' (c k j) = 0)}.card

open Classical in
/-- **The bounds for the projection groups in the plane `i`** (051l), `M` the rays of the plane, `u` untouched bases: a ray
`h` of the plane without a perpendicular partner has neighbours in at most `u - 4` untouched bases; the four weights of the group
of a pair have sum at most `u` and differ by at most `u - 4`; an interior ray without a neighbour in the plane occurs in at
most `u - 4` untouched bases. -/
structure Weights [Fintype κ] (M : Finset Vec) (i : Fin 3) : Prop where
  single : ∀ h ∈ M, (∀ h' ∈ M, dot h h' ≠ 0) → {k ∈ far c i | ∃ j, dot h (c k j) = 0}.card + 4 ≤ (far c i).card
  sum : ∀ h ∈ M, ∀ h' ∈ M, dot h h' = 0 → ∑ q, load c i h h' q ≤ (far c i).card
  range : ∀ h ∈ M, ∀ h' ∈ M, dot h h' = 0 → ∀ q q', load c i h h' q + 4 ≤ load c i h h' q' + (far c i).card
  alone : ∀ k j, Interior (c k j) → (∀ h ∈ M, dot h (c k j) ≠ 0) →
    {l ∈ far c i | ∃ j', c l j' = c k j}.card + 4 ≤ (far c i).card

/-- The set `N` belongs to the family: `N i` lies in the plane `i`, contains the plane rays of the bases, and different vectors
are on different lines. -/
structure Planes : Prop where
  plane : ∀ i, ∀ h ∈ N i, Pl i h
  present : ∀ k j i, Pl i (c k j) → c k j ∈ N i
  lines : ∀ i, ∀ h ∈ N i, ∀ h' ∈ N i, ∀ s : ℝ, h' = s • h → h' = h
  rays : ∀ k j l j', ∀ s : ℝ, c l j' = s • c k j → c l j' = c k j

end

/-! ### Words -/

/-- The kind of a base from its word, the list of the octants of its interior rays, as in the texts: `[0, 1, 2]` is a base of
three interior rays without a ray in octant 3; `[2, 3]` is a side base, its label is the plane for which the octants 2 and 3
have the same sign. -/
def kind : List (Fin 4) → Fin 4 ⊕ (Fin 3 × Bool)
  | [0, 1, 2] => .inl 3
  | [0, 1, 3] => .inl 2
  | [0, 2, 3] => .inl 1
  | [1, 2, 3] => .inl 0
  | [0, 1] => .inr (0, true)
  | [2, 3] => .inr (0, false)
  | [0, 2] => .inr (1, true)
  | [1, 3] => .inr (1, false)
  | [0, 3] => .inr (2, true)
  | [1, 2] => .inr (2, false)
  | _ => .inl 0

/-! ### 056e: six bases -/

/-- The seven pairs of words that the table of 056e, section 6, adds to `012, 013, 023, 123` (rows `g ≥ 4`). -/
def extras : Fin 7 → List (Fin 4) × List (Fin 4) :=
  ![([0, 1], [0, 1]), ([0, 1], [2, 3]), ([0, 1], [0, 2]), ([0, 1, 2], [0, 1]), ([0, 1, 2], [0, 3]),
    ([0, 1, 2], [0, 1, 2]), ([0, 1, 2], [0, 1, 3])]

/-- The six words of row `r`. -/
def sixWords (r : Fin 7) : Fin 6 → List (Fin 4) :=
  ![[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3], (extras r).1, (extras r).2]

open Classical in
/-- **What sections 1 to 3 of 056e prove about six remaining bases**: `m` different interior rays, `k i` perpendicular pairs in
the plane `i`. -/
structure Six (c : Fin 6 → Fin 3 → Vec) (N : Fin 3 → Finset Vec) (m : ℕ) (k : Fin 3 → ℕ) : Prop where
  planes : Planes c N
  /-- every plane ray belongs to one of the six bases, or has a perpendicular partner -/
  known : ∀ i, ∀ u ∈ N i, (∃ k j, c k j = u) ∨ ∃ h ∈ N i, dot u h = 0
  /-- two of the six bases have at most one common ray -/
  different : ∀ k l, k ≠ l → ∀ j j' i i', c k j = c l j' → c k i = c l i' → i = j
  blocked : Blocked c N
  weights : ∀ i, Weights c (N i) i
  interiors : ((Finset.univ.image fun p : Fin 6 × Fin 3 => c p.1 p.2).filter Interior).card = m
  pairs : ∀ i, ((N i).filter fun h => ∃ h' ∈ N i, dot h h' = 0).card = 2 * k i
  size : 14 ≤ m ∧ m ≤ 17
  /-- inequality (1) -/
  two_planes : ∀ i j, i ≠ j → 3 ≤ k i + k j
  /-- `k ≤ K = ⌊(27 - m) / 2⌋`, or `k ≤ ⌊(28 - m) / 2⌋` and some plane has no ray (then its axis was absent) -/
  budget : 2 * (k 0 + k 1 + k 2) + m ≤ 27 ∨ 2 * (k 0 + k 1 + k 2) + m ≤ 28 ∧ ∃ i, N i = ∅
  /-- at 17 interior rays every plane ray has a partner -/
  full : m = 17 → ∀ i, ∀ h ∈ N i, ∃ h' ∈ N i, dot h h' = 0

/-- **The computer search of 056e** (`seven.py`), rows with four or more interior triples; the row `g = 3` is not needed
(`EssentialBases`, 056d).  No six bases with these words satisfy the conditions. -/
def SevenSearch : Prop :=
  ∀ (r : Fin 7) (c : Fin 6 → Fin 3 → Vec) (N : Fin 3 → Finset Vec) (m : ℕ) (k : Fin 3 → ℕ),
    (∀ n, HasKind (c n) (kind (sixWords r n))) → ¬Six c N m k

open Classical in
/-- **math-model 047c** (computer-assisted, not proved here): in a Kochen-Specker system on at most thirty rays every frame has
at least fourteen interior rays. -/
def FourteenInterior : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ e : Fin 3 → E, Orthonormal ℝ e →
    14 ≤ (Finset.univ.filter fun v => Interior (coords e (x v))).card

/-! ### 056f and 056g: a base of shared rays among eleven bases -/

/-- **The seven forms** of 056f, section 2. -/
def forms : Fin 7 → Fin 7 → List (Fin 4) :=
  ![![[0, 1, 2], [0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
    ![[0, 1, 2], [0, 1, 3], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
    ![[0, 1, 2], [0, 1, 3], [0, 2, 3], [2, 3], [1, 3], [1, 2], [2, 3]],
    ![[0, 1, 2], [0, 1, 3], [0, 2, 3], [2, 3], [1, 3], [1, 2], [0, 1]],
    ![[0, 1, 2], [0, 1, 3], [0, 2, 3], [2, 3], [1, 3], [1, 2], [0, 1, 2]],
    ![[0, 1, 2], [0, 1, 3], [0, 2, 3], [2, 3], [1, 3], [1, 2], [1, 2, 3]],
    ![[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3], [0, 1], [0, 2], [0, 3]]]

/-- `u` is a ray of two of the seven bases, or of one of them and of a base through an axis. -/
def Twice (c : Fin 7 → Fin 3 → Vec) (N : Fin 3 → Finset Vec) (u : Vec) : Prop :=
  (∃ k l, k ≠ l ∧ (∃ j, c k j = u) ∧ ∃ j, c l j = u) ∨ (∃ k j, c k j = u) ∧ ∃ i, u ∈ N i ∧ ∃ h ∈ N i, dot u h = 0

/-- `u` is a ray of a base or a plane ray. -/
def Present (c : Fin 7 → Fin 3 → Vec) (N : Fin 3 → Finset Vec) (u : Vec) : Prop := (∃ k j, c k j = u) ∨ ∃ i, u ∈ N i

/-- **What 056f, sections 1 and 3, and 056g, sections 1 to 3, prove** about the seven bases that avoid a base of shared rays,
if there are eleven bases and all bases are listed. -/
structure Star (c : Fin 7 → Fin 3 → Vec) (N : Fin 3 → Finset Vec) : Prop where
  planes : Planes c N
  /-- every plane ray belongs to one of the seven bases, or to the perpendicular pair -/
  known : ∀ i, ∀ u ∈ N i, (∃ k j, c k j = u) ∨ ∃ h ∈ N i, dot u h = 0
  blocked : Blocked c N
  weights : ∀ i, Weights c (N i) i
  /-- in every plane there is exactly one perpendicular pair -/
  pair : ∀ i, ∃ h ∈ N i, ∃ h' ∈ N i, dot h h' = 0 ∧ ∀ g ∈ N i, ∀ g' ∈ N i, dot g g' = 0 → g = h ∨ g = h'
  /-- both rays of the pair have an interior neighbour -/
  mates : ∀ i, ∀ h ∈ N i, (∃ h' ∈ N i, dot h h' = 0) → ∃ k j, Interior (c k j) ∧ dot h (c k j) = 0
  /-- a plane ray without a partner has an interior neighbour that is in none of its own bases -/
  further : ∀ i, ∀ h ∈ N i, (∀ h' ∈ N i, dot h h' ≠ 0) →
    ∃ k j, Interior (c k j) ∧ dot h (c k j) = 0 ∧ ∀ l, (∃ j', c l j' = h) → ∀ j', c l j' ≠ c k j
  /-- three pairwise orthogonal rays, none of them an axis, are one of the seven bases -/
  closed : ∀ u v w, Present c N u → Present c N v → Present c N w → dot u v = 0 → dot u w = 0 → dot v w = 0 →
    ∃ k, (∃ j, c k j = u) ∧ (∃ j, c k j = v) ∧ ∃ j, c k j = w
  /-- at most one ray occurs twice, and none three times -/
  once : ∀ u v, Twice c N u → Twice c N v → u = v
  not_thrice : ∀ k l m j j' j'', k ≠ l → k ≠ m → l ≠ m → c k j = c l j' → c k j ≠ c m j''
  not_thrice' : ∀ k l j j', k ≠ l → c k j = c l j' → ∀ i, c k j ∈ N i → ∀ h ∈ N i, dot (c k j) h ≠ 0

/-- **The computer search of 056f** (`star.py`): thirty rays, no ray occurs twice. -/
def StarSearch30 : Prop :=
  ∀ (r : Fin 7) (c : Fin 7 → Fin 3 → Vec) (N : Fin 3 → Finset Vec), (∀ n, HasKind (c n) (kind (forms r n))) →
    Star c N → ∃ u, Twice c N u

/-- **The computer search of 056g** (`star29.py`): twenty-nine rays, one ray occurs twice. -/
def StarSearch29 : Prop :=
  ∀ (r : Fin 7) (c : Fin 7 → Fin 3 → Vec) (N : Fin 3 → Finset Vec), (∀ n, HasKind (c n) (kind (forms r n))) →
    Star c N → ¬∃ u, Twice c N u

end SevenApart30
