import OneOffPlanes.Statement

/-!
# Local field tests with one parameter: definitions (math-model 072h section 1, and 072i)

Definitions only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.  No Kochen-Specker system occurs here.

A ray is given by a nonzero vector of `E` (Euclidean 3-space).  `K` is a subfield of the real numbers, `b` a basis of `E` whose inner products
have values in `K` (`GramIn K b`: any positive definite metric over `K`); coordinates are those in the basis `b`.

From `LinearRelations` (049h): `IsKRay K b p` (some nonzero multiple of `p ≠ 0` has all coordinates in `K`); `OnKPlane K b p` (the coordinates of `p`
satisfy a linear equation with coefficients in `K`, not all 0; the same as a right angle with some `K`-ray).
From `OneOffPlanes` (072d): `partField K b y C` (generated over `K` by all ratios of two coordinates of one vector `y w`, `w` in `C`);
`RootOfDegree K n t` (`t` is a root of a polynomial over `K`, not 0, of degree at most `n`).
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations OneOffPlanes

namespace LinkedWings

/-- A ray outside `K`. -/
def Unknown (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (p : E) : Prop := p ≠ 0 ∧ ¬IsKRay K b p

/-- A **mark**: a ray outside `K` in a plane defined over `K`. -/
def Mark (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (p : E) : Prop := Unknown K b p ∧ OnKPlane K b p

/-- `p` and `q` are different rays (for nonzero vectors: different lines). -/
def Differ (p q : E) : Prop := ∀ r : ℝ, q ≠ r • p

/-- Three rays, pairwise at right angles. -/
structure Base (x u v : E) : Prop where
  xu : ⟪x, u⟫_ℝ = 0
  xv : ⟪x, v⟫_ℝ = 0
  uv : ⟪u, v⟫_ℝ = 0

/-- `p` and `q` lie in a common plane defined over `K`; `h` is its normal. -/
def CommonPlane (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (p q : E) : Prop := ∃ h, IsKRay K b h ∧ ⟪h, p⟫_ℝ = 0 ∧ ⟪h, q⟫_ℝ = 0

/-- `u'` is the perpendicular mate of `u` in a plane defined over `K`. -/
structure Mate (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (u u' : E) : Prop where
  ne : u' ≠ 0
  orth : ⟪u, u'⟫_ℝ = 0
  plane : CommonPlane K b u u'

/-- **All rays of `C` together have degree at most `n` over `K`.**  (`relfinrank` is 0 for an infinite degree.) -/
def DegreeAtMost (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (n : ℕ) (C : Set E) : Prop :=
  K.relfinrank (partField K b id C) ≠ 0 ∧ K.relfinrank (partField K b id C) ≤ n

/-- The field of all rays of `C` is `K(t)`, with `t` outside `K` and a root of a polynomial of degree at most `n`. -/
def OneRoot (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (n : ℕ) (C : Set E) : Prop :=
  ∃ t, t ∉ K ∧ RootOfDegree K n t ∧ partField K b id C = Subfield.closure ((K : Set ℝ) ∪ {t})

/-! ### 072i, first pattern -/

/-- **One basis.**  `x,u,v` is a base, `z` another neighbour of `x`; `u,p,q,z` is a path of right angles with `p`, `q` in a common `K`-plane;
`u,v,z,p,q` are marks and `x` is outside `K`. -/
structure OneBasis (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (x u v z p q : E) : Prop where
  x_unknown : Unknown K b x
  u_mark : Mark K b u
  v_mark : Mark K b v
  z_mark : Mark K b z
  p_mark : Mark K b p
  q_mark : Mark K b q
  base : Base x u v
  xz : ⟪x, z⟫_ℝ = 0
  /-- "another neighbour": of the distinctness of the labels only this is used -/
  another : Differ v z
  up : ⟪u, p⟫_ℝ = 0
  pq : ⟪p, q⟫_ℝ = 0
  qz : ⟪q, z⟫_ℝ = 0
  common : CommonPlane K b p q

/-! ### 072i, second pattern -/

/-- **Two bases.**  `x,u,v` and `y,p,q` are disjoint bases with `x` at a right angle to `y`; `u,v,p,q` are marks, `x` and `y` are outside `K`. -/
structure TwoBases (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (x u v y p q : E) : Prop where
  x_unknown : Unknown K b x
  y_unknown : Unknown K b y
  u_mark : Mark K b u
  v_mark : Mark K b v
  p_mark : Mark K b p
  q_mark : Mark K b q
  base : Base x u v
  base' : Base y p q
  xy : ⟪x, y⟫_ℝ = 0
  disjoint : ∀ a ∈ ({x, u, v} : Set E), ∀ c ∈ ({y, p, q} : Set E), Differ a c

/-! ### 072h, section 1 -/

/-- A **group**: one ray, or two rays at a right angle, outside `K` and in one plane defined over `K` (with normal `n`). -/
def Group (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (G : Set E) : Prop :=
  ((∃ p, G = {p}) ∨ ∃ p p', ⟪p, p'⟫_ℝ = 0 ∧ G = {p, p'}) ∧ ∃ n, IsKRay K b n ∧ ∀ p ∈ G, Unknown K b p ∧ ⟪n, p⟫_ℝ = 0

/-- **Three groups**, all rays distinct, every two groups with a contact (a right angle between a ray of one and a ray of the other).  The three
planes are not assumed to be different. -/
structure ThreeGroups (K : Subfield ℝ) (b : Module.Basis (Fin 3) ℝ E) (G : Fin 3 → Set E) : Prop where
  group : ∀ i, Group K b (G i)
  distinct : ∀ i j, i ≠ j → ∀ p ∈ G i, ∀ q ∈ G j, Differ p q
  contact : ∀ i j, i ≠ j → ∃ p ∈ G i, ∃ q ∈ G j, ⟪p, q⟫_ℝ = 0

end LinkedWings
