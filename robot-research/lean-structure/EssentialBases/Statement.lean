import SixResidual.Peres
import CubicSystem.Statement

/-!
# An essential base with six disjoint bases: definitions (math-model 056d)

Only definitions.  From other libraries: `E` (Euclidean 3-space); `IsRays x` (nonzero vectors on different lines);
`Realizes x T` (every member of the list `T` is a set of three rays with nonzero, pairwise orthogonal vectors);
`VectorUncolourable x T` (no set of rays without two orthogonal members meets every member of `T`); `residual x T e` (the
listed bases without a ray on an axis of the frame `e`), `Selectable`, `Word`, `InOct` (`SixResidual`); `coords e v` (the three
coordinates `⟪e i, v⟫`), `Vec`, `dot`, `Same`, `Opp` (`TwelveInterior`); the 33 rays `Peres.z` and the 39 rays `CubicSystem.ray`.
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior SixResidual

namespace EssentialBases

section
variable {V : Type*} (x : V → E) (T : Finset (Finset V))

/-- **The requirement to hit `b` is essential**: without it there is a colouring (all right angles are kept). -/
def Essential (b : Finset V) : Prop :=
  ∃ c : Set V, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) ∧ ∀ t ∈ T, t ≠ b → ∃ v ∈ t, v ∈ c

/-- Every ray is needed: without `v` and the requirements through `v` there is a colouring. -/
def RayCritical : Prop :=
  ∀ v, ∃ c : Set V, v ∉ c ∧ (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) ∧ ∀ t ∈ T, v ∉ t → ∃ u ∈ t, u ∈ c

open Classical in
/-- `t(b)`: the listed bases disjoint from `b`. -/
noncomputable def away (b : Finset V) : Finset (Finset V) := {t ∈ T | Disjoint b t}

/-- **The contact condition** of section 1: some remaining base has a ray in the plane orthogonal to the axis `e i`. -/
def Contact (e : Fin 3 → E) (i : Fin 3) : Prop := ∃ t ∈ residual x T e, ∃ v ∈ t, ⟪e i, x v⟫_ℝ = 0

end

/-! ### The two systems in coordinates -/

/-- The 33 rays of Peres. -/
noncomputable def peresVec (v : Fin 33) : Vec := fun i => ((Peres.z v i).1 : ℝ) + (Peres.z v i).2 * √2

/-- The 39 rays over `ℚ(∛2)`. -/
noncomputable def cubicVec (v : CubicSystem.Ray) : Vec := CubicSystem.model CubicSystem.t v

/-- The sixteen bases of the cubic system as sets. -/
def cubicBases : Finset (Finset CubicSystem.Ray) := (CubicSystem.bases.map fun b => Finset.univ.image b).toFinset

/-- A permutation and reflections of the axes. -/
def move (π : Equiv.Perm (Fin 3)) (σ : Fin 3 → ℝ) (u : Vec) : Vec := fun i => σ i * u (π i)

/-- **`f` is a copy of the system `m` in `x` with the frame `e` as coordinate axes**, up to a permutation and reflections of
the axes: the ray `f w` has the coordinates `m w` up to a factor, different `w` give different rays, and the images of the
bases in `B` are listed and essential. -/
structure Copy {W V : Type*} [DecidableEq V] (m : W → Vec) (B : Finset (Finset W)) (x : V → E) (T : Finset (Finset V))
    (e : Fin 3 → E) (f : W → V) : Prop where
  coordinates : ∃ (π : Equiv.Perm (Fin 3)) (σ : Fin 3 → ℝ), (∀ i, σ i = 1 ∨ σ i = -1) ∧
    ∀ w, ∃ s : ℝ, s ≠ 0 ∧ coords e (x (f w)) = s • move π σ (m w)
  injective : Function.Injective f
  listed : ∀ b ∈ B, b.image f ∈ T
  essential : ∀ b ∈ B, Essential x T (b.image f)

/-! ### The computer-assisted part -/

/-- A side base: rays in the octants `p`, `q`, the third ray in the plane `i` and on no axis. -/
def Edge (i : Fin 3) (p q : Fin 4) (t : Fin 3 → Vec) : Prop :=
  Orth t ∧ InOct p (t 0) ∧ InOct q (t 1) ∧ t 2 i = 0 ∧ ∀ l, l ≠ i → t 2 l ≠ 0

/-- `u` is, up to a factor, a ray of the system `m`. -/
def IsRayOf {W : Type*} (m : W → Vec) (u : Vec) : Prop := ∃ w, ∃ s : ℝ, s ≠ 0 ∧ u = s • m w

/-- **The computer search of section 3 (and of 047b), as one statement**; proved in `Search.lean`.
Three triples with the octant words `012, 013, 023` and three side bases with the edges `23, 13, 12`: some choice passes the
test, or all their rays are rays of the cubic system, possibly with two axes exchanged.
Six side bases, one for each edge: some choice passes the test, or all their rays are rays of Peres. -/
def EqualitySearch : Prop :=
  (∀ A B C D F G : Fin 3 → Vec, Word 0 1 2 A → Word 0 1 3 B → Word 0 2 3 C → Edge 0 2 3 D → Edge 1 1 3 F → Edge 2 1 2 G →
    ¬Selectable ![A, B, C, D, F, G] →
      ∃ π : Equiv.Perm (Fin 3), ∀ k j, IsRayOf (fun w => move π 1 (cubicVec w)) (![A, B, C, D, F, G] k j)) ∧
  ∀ A B C D F G : Fin 3 → Vec, Edge 0 0 1 A → Edge 0 2 3 B → Edge 1 0 2 C → Edge 1 1 3 D → Edge 2 0 3 F → Edge 2 1 2 G →
    ¬Selectable ![A, B, C, D, F, G] → ∀ k j, IsRayOf peresVec (![A, B, C, D, F, G] k j)

end EssentialBases
