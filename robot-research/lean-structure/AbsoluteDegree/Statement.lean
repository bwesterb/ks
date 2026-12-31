import OneCut.Statement
import NoFourfold.Statement
import ThreeSquares.Statement
import SmallDegreeZeros.Statement

/-!
# An absolute degree bound: definitions and statements

Source: math-model 074b (`field-overview/074b-an-absolute-degree-bound.md`), sections 1 to 3 and the
theorem.  Definitions and statements (as `Prop`s) only; proofs in `Graph.lean` (frames),
`Count.lean` (sections 2, 3), `Chart.lean`, `Place.lean` (section 1), `Main.lean`.

From other libraries: `E` (Euclidean 3-space), `IsKS x`, `orthGraph x` (the graph of ALL right angles
between different rays), `BowTies.IsRays y` (nonzero vectors on different lines),
`OneCut.RayCritical x` (a KS system that has a colouring after deleting any one ray),
`NoFourfold.NoSquare G` (no ring of four).  `n` is `Fintype.card V`.
-/

open Classical TriangleRules
open NoFourfold (NoSquare)
open BowTies (IsRays)

namespace AbsoluteDegree

/-! ### 1. The numbers of a frame -/

section Counts
variable {V : Type} [Fintype V]

/-- What is used of the graph of a ray-critical system: no ring of four right angles, every ray in a
base, every ray at a right angle to at least three others. -/
structure Hyp (G : SimpleGraph V) : Prop where
  sq : NoSquare G
  tri : ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b
  three : ∀ v, 3 ≤ G.degree v

/-- `e` lists the three rays of a base. -/
def Frame (G : SimpleGraph V) (e : Fin 3 → V) : Prop := ∀ a b, a ≠ b → G.Adj (e a) (e b)

/-- The plane rays with coordinate `c` zero: joined to `e c`, not in the base. -/
noncomputable def plane (G : SimpleGraph V) (e : Fin 3 → V) (c : Fin 3) : Finset V :=
  Finset.univ.filter fun v => G.Adj (e c) v ∧ ∀ a, v ≠ e a

/-- The interiors: not in the base and joined to none of its rays (all coordinates nonzero). -/
noncomputable def interior (G : SimpleGraph V) (e : Fin 3 → V) : Finset V :=
  Finset.univ.filter fun v => (∀ a, v ≠ e a) ∧ ∀ a, ¬G.Adj (e a) v

/-- The number of interior neighbours. -/
noncomputable def inn (G : SimpleGraph V) (e : Fin 3 → V) (v : V) : ℕ :=
  ((interior G e).filter fun y => G.Adj v y).card

/-- A fixed numbering of the rays, to break ties. -/
noncomputable def idx (v : V) : ℕ := (Fintype.equivFin V v : ℕ)

/-- `v` is preferred to `w`: more interior neighbours, ties by a fixed numbering. -/
def Beats (G : SimpleGraph V) (e : Fin 3 → V) (v w : V) : Prop :=
  inn G e w < inn G e v ∨ inn G e w = inn G e v ∧ idx w < idx v

/-- All unpaired rays and one member of each pair of the plane `c`. -/
noncomputable def chosen (G : SimpleGraph V) (e : Fin 3 → V) (c : Fin 3) : Finset V :=
  (plane G e c).filter fun v => ∀ w ∈ plane G e c, G.Adj v w → Beats G e v w

/-- The other members of the pairs of the plane `c`. -/
noncomputable def dropped (G : SimpleGraph V) (e : Fin 3 → V) (c : Fin 3) : Finset V :=
  plane G e c \ chosen G e c

/-- `F_c` of the text: the right angles between chosen rays of the plane `c` and interiors. -/
noncomputable def F (G : SimpleGraph V) (e : Fin 3 → V) (c : Fin 3) : ℕ :=
  ∑ v ∈ chosen G e c, inn G e v

/-- `f = F_j + F_k` of the text, for the coordinate `i`. -/
noncomputable def ff (G : SimpleGraph V) (e : Fin 3 → V) (i : Fin 3) : ℕ := ∑ c ∈ Finset.univ.erase i, F G e c

/-- `r`: the number of pairs of plane rays. -/
noncomputable def rr (G : SimpleGraph V) (e : Fin 3 → V) : ℕ := ∑ c, (dropped G e c).card

end Counts

/-! ### 2. Charts -/

/-- All coordinates of all rays lie in one number field of degree at most `M`. -/
def CoordDegreeLE {V : Type} (y : V → E) (M : ℕ) : Prop :=
  ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ M ∧ ∀ v c, y v c ∈ K

/-- **A quadratic chart** of the rays `x` in the frame of the base `e`, with `N` variables.  After the
rotation or reflection `R`, which puts `e` on the axes, and after rescaling each ray by `s v ≠ 0`, the
coordinates are the values at the point `a` of polynomials `Φ` with rational coefficients; each right
angle of `x` becomes a polynomial equation of degree at most two; the base `e` stays on the axes. -/
structure QuadraticChart {V : Type} (x : V → E) (e : Fin 3 → V) (N : ℕ) (R : E ≃ₗᵢ[ℝ] E) (s : V → ℝ)
    (Φ : V → Fin 3 → MvPolynomial (Fin N) ℚ) (a : Fin N → ℝ) : Prop where
  scale : ∀ v, s v ≠ 0
  value : ∀ v c, MvPolynomial.aeval a (Φ v c) = s v * R (x v) c
  quadratic : ∀ v w, (orthGraph x).Adj v w → (∑ c, Φ v c * Φ w c).totalDegree ≤ 2
  axes : ∀ b c, Φ (e b) c = if c = b then 1 else 0

/-- `y` has the same labelled graph of right angles as `x`, its rays are different, and the base `e`
lies on the coordinate axes. -/
structure Placement {V : Type} (x : V → E) (e : Fin 3 → V) (y : V → E) : Prop where
  rays : IsRays y
  graph : orthGraph y = orthGraph x
  axes : ∀ b c, y (e b) c = if c = b then 1 else 0

/-! ### 3. Statements -/

/-- **Section 1, bound (1)**: different rays, each in a base and at a right angle to at least three others.
In every frame `e` and for every coordinate `i` there is a quadratic chart with
`N ≤ n - 3 - r + ⌊(m - f) / √2⌋` variables, `m` the number of interiors.  Any number of rays; no
colouring is mentioned. -/
def ChartTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsRays x → Hyp (orthGraph x) →
    ∀ e, Frame (orthGraph x) e → ∀ i, ∃ (N : ℕ) (R : E ≃ₗᵢ[ℝ] E) (s : V → ℝ)
      (Φ : V → Fin 3 → MvPolynomial (Fin N) ℚ) (a : Fin N → ℝ), QuadraticChart x e N R s Φ a ∧
      (N : ℤ) ≤ Fintype.card V - 3 - rr (orthGraph x) e +
        ⌊((interior (orthGraph x) e).card - ff (orthGraph x) e i : ℝ) / √2⌋

/-- **Sections 2 and 3**: a ray-critical system of at most 31 rays has a frame with a quadratic chart
in at most `n + 6` variables. -/
def VariablesTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 31 →
    ∃ (e : Fin 3 → V) (N : ℕ) (R : E ≃ₗᵢ[ℝ] E) (s : V → ℝ)
      (Φ : V → Fin 3 → MvPolynomial (Fin N) ℚ) (a : Fin N → ℝ),
      Frame (orthGraph x) e ∧ QuadraticChart x e N R s Φ a ∧ N ≤ Fintype.card V + 6

/-- **The theorem of 074b.**  A ray-critical system `x` of `n ≤ 31` real rays.  For some base `e`, some
rotation or reflection `R` and some scaling of the rays, there are arbitrarily close placements `y`
with exactly the same graph, `e` on the axes, and all coordinates in one number field of degree at
most `3 ^ (n + 6)`.  (`e`, `R`, `s` do not depend on `ε`.) -/
def DegreeTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 31 →
    ∃ (e : Fin 3 → V) (R : E ≃ₗᵢ[ℝ] E) (s : V → ℝ), Frame (orthGraph x) e ∧ (∀ v, s v ≠ 0) ∧
      ∀ ε > 0, ∃ y : V → E, Placement x e y ∧ (∀ v, ‖y v - s v • R (x v)‖ < ε) ∧
        CoordDegreeLE y (3 ^ (Fintype.card V + 6))

/-- The squared cosines of such a placement generate a field of at most the same degree. -/
def CosineTheorem : Prop :=
  ∀ {V : Type} (y : V → E) (M : ℕ), CoordDegreeLE y M →
    let K := IntermediateField.adjoin ℚ {r : ℝ | ∃ v w, r = ThreeSquares.cosSq (y v) (y w)}
    FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ M

/-- **The shape of `x` is isolated**: every system of different rays with the same graph and close enough
to `x` comes from `x` by a rotation or reflection and rescaling of the rays. -/
def IsolatedShape {V : Type} (x : V → E) : Prop :=
  ∃ δ > 0, ∀ y : V → E, IsRays y → orthGraph y = orthGraph x → (∀ v, ‖y v - x v‖ < δ) →
    ∃ (U : E ≃ₗᵢ[ℝ] E) (r : V → ℝ), ∀ v, r v ≠ 0 ∧ y v = r v • U (x v)

/-- **The isolated case**: the bound holds for the original rays themselves, rotated so that a base lies
on the axes and rescaled. -/
def IsolatedTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), OneCut.RayCritical x → Fintype.card V ≤ 31 → IsolatedShape x →
    ∃ (e : Fin 3 → V) (U : E ≃ₗᵢ[ℝ] E) (r : V → ℝ), Frame (orthGraph x) e ∧ (∀ v, r v ≠ 0) ∧
      Placement x e (fun v => r v • U (x v)) ∧
      CoordDegreeLE (fun v => r v • U (x v)) (3 ^ (Fintype.card V + 6))

end AbsoluteDegree
