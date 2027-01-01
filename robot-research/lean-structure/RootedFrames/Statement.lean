import TwoThreefold.Place

/-!
# One base as the coordinate frame, for any list of bases: definitions (math-model 087 section 2, 085e sections 1-2, 056v section 4)

Definitions only.  Theorems: `Labels.lean` (facts about labels, no geometry), `Main.lean` (rays); controls: `Examples.lean`; axioms: `Ax.lean`.

From other libraries: `E` (Euclidean 3-space); `orthGraph x`: the graph of ALL right angles between the vectors `x v`; `GraphUncolourable G T`: every set without a pair joined in `G` misses some member of `T`
completely; `Cutting.IsRays x`: nonzero vectors on different lines; `SixResidual.OnLine x p v`: the vector `x v` is a multiple of `p`.
`TwoThreefold.Place`: the *label* of a ray for a frame: `axis i`; `plane i s`: in the coordinate plane `i` (at a right angle to the axis `i`) and on no axis; `inner q`: no coordinate is 0, in the octant `q`.
`TwoThreefold.placeOf x e v`: the label of `x v` for the frame `e`.

The coordinates `1, 2, 3` of the text are `0, 1, 2` here; the octants are `0, 1, 2, 3` in both: in the octant 0 all signs are equal, in the octant `i + 1` the coordinate `i` has the exceptional sign.
`pos q i`: in the octant `q` the two coordinates other than `i` have equal signs; this holds for `q = 0` and `q = i + 1`.  The sign `s` of `plane i s` is true if the two nonzero coordinates have different signs:
then the interior rays at a right angle to it are in the octants `0`, `i + 1`; if `s` is false, in the two others.
-/

open TriangleRules SixResidual TwoThreefold

namespace RootedFrames

open Place

/-- There are thirteen labels: 3 axes, 6 for the planes, 4 octants. -/
instance : Fintype Place where
  elems := {axis 0, axis 1, axis 2, plane 0 true, plane 0 false, plane 1 true, plane 1 false, plane 2 true, plane 2 false, inner 0, inner 1, inner 2, inner 3}
  complete := by rintro (i | ⟨i, _ | _⟩ | q) <;> first | (fin_cases i <;> decide) | (fin_cases q <;> decide)

/-- **The labels that two rays at a right angle can have.** -/
def May : Place → Place → Bool
  | axis i, axis j => i ≠ j
  | axis i, plane j _ => i = j
  | plane j _, axis i => i = j
  | axis _, .inner _ => false
  | .inner _, axis _ => false
  | plane i s, plane j r => i = j ∧ s ≠ r
  | plane i s, .inner q => pos q i = s
  | .inner q, plane i s => pos q i = s
  | .inner q, .inner r => q ≠ r

section
variable {V : Type} (lab : V → Place)

/-- An *interior triple*: a base with three interior rays. -/
def Triple (t : Finset V) : Prop := ∀ v ∈ t, ∃ q, lab v = inner q

/-- A *side* in the plane `i`: a base without an axis and with a ray in the plane `i` (its *normal*). -/
def Side (i : Fin 3) (t : Finset V) : Prop := (∀ v ∈ t, ∀ j, lab v ≠ axis j) ∧ ∃ v ∈ t, ∃ s, lab v = plane i s

/-- **`t` omits the octant `q`, for the plane `i`**: `t` contains no axis, no ray of a plane other than `i`, and no ray in the octant `q`.  So `t` is an interior triple or a side in the plane `i`, and `q` is not in
its word. -/
def Omits (q : Fin 4) (i : Fin 3) (t : Finset V) : Prop :=
  (∀ v ∈ t, ∀ j, lab v ≠ axis j) ∧ (∀ v ∈ t, ∀ j s, lab v = plane j s → j = i) ∧ ∀ v ∈ t, lab v ≠ inner q

/-- **What a search with the frame `F 0, F 1, F 2` may assume** of the labels, for the list `T` of bases. -/
structure Form (F : Fin 3 → V) (T : Finset (Finset V)) : Prop where
  /-- only the rays of the frame are on the axes -/
  frame : ∀ v i, lab v = axis i ↔ v = F i
  /-- the labels in each base are possible -/
  shape : ∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → May (lab v) (lab w) = true
  /-- two different sides in one plane have no common interior ray -/
  share : ∀ t ∈ T, ∀ t' ∈ T, ∀ i, Side lab i t → Side lab i t' → (∃ v ∈ t, v ∈ t' ∧ ∃ q, lab v = inner q) → t = t'
  /-- **the repair test** -/
  repair : ∀ q i, ∃ t ∈ T, Omits lab q i t

end

/-! ### The test for a program -/

/-- The base of a triple of numbers. -/
def trio {V : Type} [DecidableEq V] (t : V × V × V) : Finset V := {t.1, t.2.1, t.2.2}

/-- The list as a set of bases. -/
def basesOf {V : Type} [DecidableEq V] (L : List (V × V × V)) : Finset (Finset V) := (L.map trio).toFinset

/-- On no axis, in no plane other than `i`, not in the octant `q`. -/
def Avoid (q : Fin 4) (i : Fin 3) : Place → Bool
  | axis _ => false
  | plane j _ => j = i
  | .inner r => r ≠ q

def isAxis : Place → Bool
  | axis _ => true
  | _ => false
def isPlane (i : Fin 3) : Place → Bool
  | plane j _ => j = i
  | _ => false
def isInner : Place → Bool
  | .inner _ => true
  | _ => false

section
variable {V : Type} [DecidableEq V] (lab : V → Place)

/-- Is the triple a side in the plane `i`? -/
def sideB (i : Fin 3) (t : V × V × V) : Bool :=
  !isAxis (lab t.1) && !isAxis (lab t.2.1) && !isAxis (lab t.2.2) && (isPlane i (lab t.1) || isPlane i (lab t.2.1) || isPlane i (lab t.2.2))

/-- Do the triples have a common interior ray? -/
def commonB (t u : V × V × V) : Bool := [t.1, t.2.1, t.2.2].any fun v => isInner (lab v) && (v == u.1 || v == u.2.1 || v == u.2.2)

/-- **The test**: the four conditions of `Form`, for a list of triples. -/
def passes [Fintype V] (F : Fin 3 → V) (L : List (V × V × V)) : Bool :=
  decide (∀ v i, lab v = axis i ↔ v = F i) &&
  (L.all fun t => May (lab t.1) (lab t.2.1) && May (lab t.1) (lab t.2.2) && May (lab t.2.1) (lab t.2.2)) &&
  (L.all fun t => L.all fun u => [0, 1, 2].all fun i => !(sideB lab i t && sideB lab i u && commonB lab t u) || decide (trio t = trio u)) &&
  ([0, 1, 2, 3].all fun q => [0, 1, 2].all fun i => L.any fun t => Avoid q i (lab t.1) && Avoid q i (lab t.2.1) && Avoid q i (lab t.2.2))

end

/-- The labels chosen in the repair for the octant `q` and the plane `i`: the axis `i`, the octant `q`, and in the two other planes the rays in the closure of the octant. -/
def Sel (q : Fin 4) (i : Fin 3) : Place → Bool
  | axis j => j = i
  | plane j s => j ≠ i ∧ s ≠ pos q j
  | .inner r => r = q

/-- The labels in the closure of the octant `q`, without the axes. -/
def Clo (q : Fin 4) : Place → Bool
  | axis _ => false
  | plane j s => s ≠ pos q j
  | .inner r => r = q

/-- The octant `q` after turning round the axes with the signs of the octant `r`. -/
def turn (r q : Fin 4) : Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] r q

/-- The labels after turning round the axes with the signs of the octant `r`. -/
def shift (r : Fin 4) : Place → Place
  | axis i => axis i
  | plane i s => plane i (s == pos r i)
  | .inner q => inner (turn r q)

/-- The labels after a permutation `ρ` of the axes: the old axis `i` is the new axis `ρ i`. -/
def permute (ρ : Equiv.Perm (Fin 3)) : Place → Place
  | axis i => axis (ρ i)
  | plane i s => plane (ρ i) s
  | .inner q => inner (Fin.cases 0 (fun i => (ρ i).succ) q)

/-- **Another form of the same kind**: the rays renamed by `σ`, the axes permuted by `ρ` and turned round with the signs of the octant `r`. -/
def act {V : Type} (σ : Equiv.Perm V) (ρ : Equiv.Perm (Fin 3)) (r : Fin 4) (lab : V → Place) : V → Place := fun v => shift r (permute ρ (lab (σ v)))

/-- `σ` is a symmetry of the list that takes the frame to itself, with the permutation `ρ` of the axes. -/
structure IsSymm {V : Type} [DecidableEq V] (F : Fin 3 → V) (L : List (V × V × V)) (σ : Equiv.Perm V) (ρ : Equiv.Perm (Fin 3)) : Prop where
  bases : ∀ t ∈ basesOf L, t.map σ.toEmbedding ∈ basesOf L
  frame : ∀ i, σ (F (ρ i)) = F i

/-- The list contains ALL bases of the system. -/
def Exact {V : Type} [DecidableEq V] (x : V → E) (L : List (V × V × V)) : Prop := ∀ t, (orthGraph x).IsNClique 3 t ↔ t ∈ basesOf L

/-- **The search for one form `lab`**, a statement about graphs on `V` with real numbers `l` that occur only in linear equations and comparisons: no graph with these labels (`Placed`: the elementary geometry of a frame,
056n and 047d) whose triangles are exactly the list, and which satisfies the further rules `R` of the search, is without a colouring. -/
def FormExcluded {V : Type} [Fintype V] [DecidableEq V] (F : Fin 3 → V) (L : List (V × V × V)) (R : SimpleGraph V → (V → Place) → (Fin 3 → V → ℝ) → Prop) (lab : V → Place) : Prop :=
  ∀ (G : SimpleGraph V) (l : Fin 3 → V → ℝ), Placed G lab F l → (∀ t, G.IsNClique 3 t ↔ t ∈ basesOf L) → R G lab l → ¬GraphUncolourable G (basesOf L)

/-- **The list `S` of start forms is complete**: every labelling that passes the test, and satisfies the further conditions `K`, is equal to a member of `S` up to a symmetry of the list and the signs of the axes.
Finite: for given `V`, `F`, `L`, `S` and decidable `K` a program can check it. -/
def Complete {V : Type} [Fintype V] [DecidableEq V] (F : Fin 3 → V) (L : List (V × V × V)) (K : (V → Place) → Prop) (S : Set (V → Place)) : Prop :=
  ∀ lab : V → Place, passes lab F L = true → K lab → ∃ σ ρ r, IsSymm F L σ ρ ∧ act σ ρ r lab ∈ S

/-- **A colouring for a list of bases**: a set without right angles (ALL right angles count) that meets every listed base. -/
def Coloured {V : Type} (x : V → E) (T : Finset (Finset V)) : Prop := ∃ c : Set V, (∀ v ∈ c, ∀ w ∈ c, ¬(orthGraph x).Adj v w) ∧ ∀ t ∈ T, ∃ v ∈ t, v ∈ c

end RootedFrames
