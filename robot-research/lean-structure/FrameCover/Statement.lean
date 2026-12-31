import Islands.Main

/-!
# Coverings of the space of frames: definitions (math-model 062 and 062b)

Only definitions.  Source: `math-model/frame-cover/062-three-missing-labels.md`, `062b-spinning-a-frame.md`, by another model.
Main theorems: `Main.lean`; controls: `Examples.lean`.

From other libraries: `E` (Euclidean 3-space); `orthGraph x`: different members, orthogonal; `Islands.Uncolourable x T`: the `x v`
are nonzero, `T` is a finite list of orthogonal triples of them, and every set of rays without two orthogonal members misses a
member of `T` (rays in no base, and repeated lines, are allowed; `T` need not contain all orthogonal triples);
`StarBases.sh A`: the share of the unit ball that `A` takes (for a cone: the share of the sphere); `StarBases.g = 3 √(1/2) - 2`.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace FrameCover

/-! ### 1. Coordinates of a ray in a frame -/

/-- The absolute coordinate `|x_i|` of the unit vector on the ray of `u`, for the axes `e 0, e 1, e 2`. -/
noncomputable def ab (e : Fin 3 → E) (u : E) (i : Fin 3) : ℝ := |⟪u, e i⟫_ℝ| / ‖u‖

/-- `u` has the label `i`: its `i`-th squared coordinate exceeds `1/2`. -/
def Label (e : Fin 3 → E) (u : E) (i : Fin 3) : Prop := 1 / 2 < ab e u i ^ 2

/-- `u` is a gap: every squared coordinate is less than `1/2`.  (Here for absolute coordinates `c`.) -/
def Gp (c : Fin 3 → ℝ) : Prop := ∀ i, c i ^ 2 < 1 / 2

/-- **Inequality (1)** of 062 for the label `i`: `2|x_i| + √((1-2p_j)(1-2p_k)) > 1`, `p = c²`. -/
def One (c : Fin 3 → ℝ) (i : Fin 3) : Prop :=
  1 < 2 * c i + √((1 - 2 * c (i + 1) ^ 2) * (1 - 2 * c (i + 2) ^ 2))

/-- The weak form, inequality (4) of 062b. -/
def OneW (c : Fin 3 → ℝ) (i : Fin 3) : Prop :=
  1 ≤ 2 * c i + √((1 - 2 * c (i + 1) ^ 2) * (1 - 2 * c (i + 2) ^ 2))

/-! ### 2. Systems -/

section System
variable {V : Type} (x : V → E) (T : Finset (Finset V))

/-- The rays in listed bases. -/
noncomputable def rays : Finset V := T.biUnion id

/-- `r(v)`: the number of listed bases through `v`. -/
noncomputable def r (v : V) : ℕ := (OneMistake.through T v).card

/-- The frame is generic: no squared coordinate of a ray in a base equals `1/2`. -/
def Generic (e : Fin 3 → E) : Prop := ∀ v ∈ rays T, ∀ i, ab e (x v) i ^ 2 ≠ 1 / 2

/-- **The bases through `v` span at most `L`** (radians): on the circle of directions orthogonal to `x v` there is an arc of
length `L`, from the direction `f` towards `g`, in which every listed base through `v` has a ray.  (The other mate is 90 degrees
away; so this is the span on the circle of length 90 degrees.) -/
def SpanLe (v : V) (L : ℝ) : Prop :=
  ∃ f g : E, ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ ⟪f, g⟫_ℝ = 0 ∧ ⟪f, x v⟫_ℝ = 0 ∧ ⟪g, x v⟫_ℝ = 0 ∧
    ∀ B ∈ OneMistake.through T v, ∃ w ∈ B, ∃ a ∈ Set.Icc 0 L, ∃ s : ℝ, x w = s • (Real.cos a • f + Real.sin a • g)

/-- `δ = arcsin ((√2-1)/2)`, 11.95… degrees. -/
noncomputable def δ : ℝ := Real.arcsin ((√2 - 1) / 2)

/-- The rays with at least three bases that span more than `δ`; their number is `h` in 062. -/
noncomputable def wide : Finset V := {v ∈ rays T | 3 ≤ r T v ∧ ¬SpanLe x T v δ}

/-- The rays in at least two bases; their number is `m` in 062. -/
noncomputable def shared : Finset V := {v ∈ rays T | 2 ≤ r T v}

end System

/-! ### 3. Random frames -/

/-- **A rotation-invariant probability measure on frames**: a probability measure on triples of vectors, almost surely
orthonormal, whose law does not change when the whole triple is turned by any rotation of space (determinant 1). -/
structure Uniform (μ : Measure (Fin 3 → E)) : Prop where
  prob : IsProbabilityMeasure μ
  orthonormal : ∀ᵐ e ∂μ, Orthonormal ℝ e
  invariant : ∀ S : E ≃ₗᵢ[ℝ] E, LinearMap.det (S.toLinearEquiv : E →ₗ[ℝ] E) = 1 →
    μ.map (fun e i => S (e i)) = μ

/-- The coordinate axes. -/
noncomputable def ax (i : Fin 3) : E := EuclideanSpace.single i 1

/-- **The number `b`**: the share of the sphere taken by the directions that are gaps for the coordinate axes and satisfy all
three inequalities (1). -/
noncomputable def b : ℝ := StarBases.sh {p : E | Gp (ab ax p) ∧ ∀ i, One (ab ax p) i}

/-! ### 4. Spinning a frame about its first axis -/

/-- The frame `e` turned by the angle `θ` about `e 0`. -/
noncomputable def spin (e : Fin 3 → E) (θ : ℝ) : Fin 3 → E :=
  ![e 0, Real.cos θ • e 1 + Real.sin θ • e 2, -Real.sin θ • e 1 + Real.cos θ • e 2]

/-- The rotation-invariant probability measure on the circle of angles: Lebesgue measure on `(0, 2π]` divided by `2π`. -/
noncomputable def circ : Measure ℝ := (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

/-- Absolute coordinates of a unit vector with first coordinate `t` and phase `θ`. -/
noncomputable def cy (t θ : ℝ) : Fin 3 → ℝ := ![t, √(1 - t ^ 2) * |Real.cos θ|, √(1 - t ^ 2) * |Real.sin θ|]

/-- **`A(t)`**: the share of the phases at which a unit vector with first coordinate `t` is a gap. -/
noncomputable def A (t : ℝ) : ℝ := circ.real {θ | Gp (cy t θ)}

/-- **`B(t)`**: the share of the phases at which it is a gap and satisfies all three inequalities (4). -/
noncomputable def B (t : ℝ) : ℝ := circ.real {θ | Gp (cy t θ) ∧ ∀ i, OneW (cy t θ) i}

section Pole
variable {V : Type} (x : V → E) (T : Finset (Finset V)) (v : E)

/-- `t = |v · x|` for unit representatives. -/
noncomputable def ht (u : V) : ℝ := |⟪x u, v⟫_ℝ| / ‖x u‖

/-- The ties: rays at exactly 45 degrees from the pole. -/
noncomputable def ties : Finset V := {u ∈ rays T | ht x v u ^ 2 = 1 / 2}

/-- **An admissible selection for the first label** `S`: rays in bases, no two orthogonal; all rays nearer than 45 degrees, none
farther. -/
structure Selection (S : Finset V) : Prop where
  sub : S ⊆ rays T
  indep : ∀ u ∈ S, ∀ w ∈ S, ¬(orthGraph x).Adj u w
  near : ∀ u ∈ rays T, 1 / 2 < ht x v u ^ 2 → u ∈ S
  far : ∀ u ∈ S, 1 / 2 ≤ ht x v u ^ 2

/-- **The selection of the text**: moreover all unpaired ties and one of each perpendicular pair of ties are selected, i.e. every
tie that is not selected is orthogonal to a selected tie. -/
structure TextSelection (S : Finset V) : Prop extends Selection x T v S where
  full : ∀ u ∈ ties x T v, u ∉ S → ∃ w ∈ ties x T v, w ∈ S ∧ (orthGraph x).Adj u w

/-- The members of `p` are pairwise orthogonal. -/
def AllOrth (p : Finset V) : Prop := ∀ u ∈ p, ∀ w ∈ p, u ≠ w → ⟪x u, x w⟫_ℝ = 0

/-- `D`: the number of perpendicular pairs of ties. -/
noncomputable def D : ℕ := {p ∈ (ties x T v).powersetCard 2 | AllOrth x p}.card

/-- `M`: the listed bases that `S` misses. -/
noncomputable def M (S : Finset V) : Finset (Finset V) := {t ∈ T | Disjoint t S}

/-- `P`: the rays with `0 < t < 1/√2`. -/
noncomputable def P : Finset V := {u ∈ rays T | 0 < ht x v u ∧ ht x v u ^ 2 < 1 / 2}

/-- `K`: the rays of `P` in every base of `M`, in at least `m + 2` bases, that span more than `δ`. -/
noncomputable def K (S : Finset V) : Finset V :=
  {u ∈ P x T v | (∀ t ∈ M T S, u ∈ t) ∧ (M T S).card + 2 ≤ r T u ∧ ¬SpanLe x T u δ}

end Pole

end FrameCover
