import Islands.Main

/-!
# When islands touch: definitions (math-model 038b)

Definitions only; theorems in `Main.lean`, controls in `Examples.lean`.
Source: `islands/038b-touching-islands.md`.

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (joined: different rays, orthogonal) and `GraphUncolourable G T` (`lean-rules`);
`BowTies.IsRays x`: nonzero vectors on different lines; `Islands.Uncolourable x T`: `T` is a finite list of orthogonal triples without a
colouring (nonzero vectors, `T` need not contain all orthogonal triples); `Islands.islands x T`: the islands; `cap x p`: the rays less than
45 degrees from `p`; `failing T D`: the bases of `T` without a member in `D`; `through T v`: the bases through `v`; `Indep G D`: no two joined
members; `OneMistakeAt G T S F`: `S` has no two joined members and `F` is the only base that `S` misses; `NoRing G`: no four-cycle, not even
with chords; `StarBases.un v = v/‖v‖`; `StarBases.Near p v`: the lines of `p` and `v` are less than 45 degrees apart.

An island is a set of nonzero vectors closed under positive multiples and `p ↦ -p`; `p` and `-p` are the same direction.
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake

namespace TouchingIslands

/-! ### 1. Graphs -/

section Graph
variable {V : Type}

/-- **The combinatorial setting**: a list of triangles of a graph without a four-cycle, and no colouring.  `T` need not contain all triangles. -/
structure Sys (G : SimpleGraph V) (T : Finset (Finset V)) : Prop where
  tri : ∀ t ∈ T, G.IsNClique 3 t
  noRing : NoRing G
  uncol : GraphUncolourable G T

/-- The vertices in some base of the list. -/
def used (T : Finset (Finset V)) : Set V := {v | ∃ t ∈ T, v ∈ t}

/-- **r(v)**: the number of bases of the list through `v`.  `v` is private if this is 1. -/
noncomputable def mult (T : Finset (Finset V)) (v : V) : ℕ := (through T v).card

/-- The number of bases of the list that contain all of `e`.  For a joined pair this is the `t(x,y)` of the text, 0 or 1. -/
noncomputable def common (T : Finset (Finset V)) (e : Finset V) : ℕ := {t ∈ T | e ⊆ t}.card

/-- **A single failure**: `S` consists of vertices in bases, has no two joined members, and misses exactly one base, `F`. -/
structure SingleFailure (G : SimpleGraph V) (T : Finset (Finset V)) (S : Set V) (F : Finset V) : Prop where
  sub : S ⊆ used T
  one : OneMistakeAt G T S F

/-- `K` is matched: every member is joined to at most one other member. -/
def Matched (G : SimpleGraph V) (K : Set V) : Prop := ∀ v ∈ K, ∀ y ∈ K, ∀ y' ∈ K, G.Adj v y → G.Adj v y' → y = y'

/-- **A silent exchange**: `x` and `y` are joined, both private, and lie in one base of the list. -/
def Silent (G : SimpleGraph V) (T : Finset (Finset V)) (x y : V) : Prop :=
  G.Adj x y ∧ mult T x = 1 ∧ mult T y = 1 ∧ common T {x, y} = 1

/-- **A transfer** of the failure from `F` to `F'` by the exchange of `x` for `y`: `y` lies in `F`, `x` in `F'`, the two bases are disjoint, and
either both rays are private and in no common base, or both lie in exactly two bases of which one is common. -/
structure Transfer (G : SimpleGraph V) (T : Finset (Finset V)) (F F' : Finset V) (x y : V) : Prop where
  adj : G.Adj x y
  mem : y ∈ F ∧ x ∈ F'
  disjoint : Disjoint F F'
  kind : (mult T x = 1 ∧ mult T y = 1 ∧ common T {x, y} = 0) ∨ (mult T x = 2 ∧ mult T y = 2 ∧ common T {x, y} = 1)

/-- The joined pairs inside `K`. -/
noncomputable def pairs (G : SimpleGraph V) (K : Finset V) : Finset (Finset V) :=
  {e ∈ K.powersetCard 2 | ∀ v ∈ e, ∀ w ∈ e, v ≠ w → G.Adj v w}

/-- The contribution of a pair to (1): the smaller multiplicity, minus the number of common bases. -/
noncomputable def cost (T : Finset (Finset V)) (e : Finset V) : ℕ := (if h : e.Nonempty then e.inf' h (mult T) else 0) - common T e

/-- **The number (1)** for the strict selections `N` and the ties `K`: the bases with neither a tie nor a strict selection, plus the
contributions of the joined pairs of ties. -/
noncomputable def leastFailures (G : SimpleGraph V) (T : Finset (Finset V)) (N : Set V) (K : Finset V) : ℕ :=
  {t ∈ T | ∀ v ∈ t, v ∉ N ∧ v ∉ K}.card + ∑ e ∈ pairs G K, cost T e

end Graph

/-! ### 2. Islands -/

section Space
variable {V : Type}

/-- **The systems of the text**: rays on different lines and a finite list of bases without a colouring.  (Rays in no base are allowed.) -/
structure RaySystem (x : V → E) (T : Finset (Finset V)) : Prop where
  rays : BowTies.IsRays x
  uncol : Islands.Uncolourable x T

/-- The unit representative of the ray `v`. -/
noncomputable def ray (x : V → E) (v : V) : E := StarBases.un (x v)

/-- The selection at `p`: the rays in bases that are less than 45 degrees from `p`. -/
def sel (x : V → E) (T : Finset (Finset V)) (p : E) : Set V := {v | v ∈ used T ∧ StarBases.Near p (x v)}

/-- `P` is an island, `S` is its selection and `F` the base that it misses. -/
def IsIsland (x : V → E) (T : Finset (Finset V)) (P : Set E) (S : Set V) (F : Finset V) : Prop :=
  ∃ p ∈ Islands.single x T, P = Islands.island x T p ∧ S = sel x T p ∧ failing T (cap x p) = {F}

/-- The intersection of the open 45 degree caps of `S`. -/
def openCaps (x : V → E) (S : Set V) : Set E := {p | ∀ v ∈ S, StarBases.Near p (x v)}

/-- The unit vectors in the intersection of the closed 45 degree caps of `S`. -/
def closedCaps (x : V → E) (S : Set V) : Set E := {p | ‖p‖ = 1 ∧ ∀ v ∈ S, 1 / 2 ≤ ⟪p, ray x v⟫_ℝ ^ 2}

/-- The closure, on the unit sphere, of the part of `P` on it. -/
def border (P : Set E) : Set E := closure (P ∩ Metric.sphere 0 1)

/-- Two sets of directions touch: their closures on the sphere meet. -/
def Touch (P Q : Set E) : Prop := (border P ∩ border Q).Nonempty

/-- The ties at `p`: the rays in bases at exactly 45 degrees from the unit vector `p`. -/
def ties (x : V → E) (T : Finset (Finset V)) (p : E) : Set V := {v | v ∈ used T ∧ ⟪p, ray x v⟫_ℝ ^ 2 = 1 / 2}

/-- The unit vectors in which an island `P` with missed base `F` touches some island with another missed base. -/
def transferPoints (x : V → E) (T : Finset (Finset V)) (P : Set E) (F : Finset V) : Set E :=
  {p | p ∈ border P ∧ ∃ Q S' F', IsIsland x T Q S' F' ∧ F' ≠ F ∧ p ∈ border Q}

/-- The closed octant of `p` for the base `A`: up to sign, the vectors whose coordinates along the axes in `A` have weakly the same signs as
those of `p`.  (`Islands.sector x A p` is the open octant: strict inequalities.) -/
def closedSector (x : V → E) (A : Finset V) (p : E) : Set E :=
  {q | ∀ a ∈ A, ∀ b ∈ A, 0 ≤ (⟪p, x a⟫_ℝ * ⟪p, x b⟫_ℝ) * (⟪q, x a⟫_ℝ * ⟪q, x b⟫_ℝ)}

/-- `t` is a side base of the axis `a ∈ F` in the octant of `q`: it has a member `v`, no axis, in the plane orthogonal to `a`, with matching
nonzero signs at the two other axes, and its other members are orthogonal to no axis. -/
def SideBase (x : V → E) (T : Finset (Finset V)) (F : Finset V) (q : E) (a : V) (t : Finset V) : Prop :=
  t ∈ T ∧ ∃ v ∈ t, v ∉ F ∧ ⟪x v, x a⟫_ℝ = 0 ∧
    (∀ b ∈ F, ∀ c ∈ F, b ≠ a → c ≠ a → 0 < (⟪q, x b⟫_ℝ * ⟪q, x c⟫_ℝ) * (⟪x v, x b⟫_ℝ * ⟪x v, x c⟫_ℝ)) ∧
    ∀ w ∈ t, w ≠ v → ∀ e ∈ F, ⟪x w, x e⟫_ℝ ≠ 0

/-- **The structure of an island with three transfer points**, `q` any direction in it, `u a` the blocker of the axis `a`. -/
structure ThreeCase (x : V → E) (T : Finset (Finset V)) (S : Set V) (F : Finset V) (q : E) (u : V → V) : Prop where
  /-- each axis has exactly one blocker, of the same multiplicity, 1 or 2 -/
  blocker : ∀ a ∈ F, u a ∈ S ∧ (orthGraph x).Adj a (u a) ∧ (∀ z ∈ S, (orthGraph x).Adj a z → z = u a) ∧
    mult T (u a) = mult T a ∧ (mult T a = 1 ∨ mult T a = 2)
  /-- the blockers are different -/
  inj : ∀ a ∈ F, ∀ b ∈ F, u a = u b → a = b
  /-- the two other coordinates of a blocker have the signs of the octant -/
  face : ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, b ≠ a → c ≠ a → 0 < (⟪q, x b⟫_ℝ * ⟪q, x c⟫_ℝ) * (⟪x (u a), x b⟫_ℝ * ⟪x (u a), x c⟫_ℝ)
  /-- all other selected rays lie in the open octant -/
  inner : ∀ z ∈ S, (∀ a ∈ F, z ≠ u a) → x z ∈ Islands.sector x F q
  /-- the selection consists of all rays in bases that lie in the closed octant and are no axes -/
  all : ∀ v, v ∈ S ↔ v ∈ used T ∧ v ∉ F ∧ x v ∈ closedSector x F q
  /-- the rays in the open octant meet exactly `|T| - 4 - h` bases, `h` the number of axes in two bases -/
  count : {t ∈ T | ∃ v ∈ t, x v ∈ Islands.sector x F q}.card + 4 + {a ∈ F | mult T a = 2}.card = T.card
  /-- a base without a ray orthogonal to an axis contains a ray in the open octant -/
  triple : ∀ t ∈ T, (∀ v ∈ t, ∀ a ∈ F, ⟪x v, x a⟫_ℝ ≠ 0) → ∃ v ∈ t, x v ∈ Islands.sector x F q
  /-- each axis has exactly one side base in this octant -/
  side : ∀ a ∈ F, ∃! t, SideBase x T F q a t

/-- The three-ray test of section 4: the product of the three scalar products is positive, and `u + v + w + 2√(uvw) > 1` for their
absolute values. -/
def TripleTest (a b c : E) : Prop :=
  0 < ⟪a, b⟫_ℝ * ⟪b, c⟫_ℝ * ⟪c, a⟫_ℝ ∧
    1 < |⟪a, b⟫_ℝ| + |⟪b, c⟫_ℝ| + |⟪c, a⟫_ℝ| + 2 * √(|⟪a, b⟫_ℝ| * |⟪b, c⟫_ℝ| * |⟪c, a⟫_ℝ|)

end Space
end TouchingIslands
