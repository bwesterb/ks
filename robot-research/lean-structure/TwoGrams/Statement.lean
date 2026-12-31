import RamseyTest.Main

/-!
# Multiplying the Gram matrices of two placements: definitions (math-model 078b, 078c)

Definitions only.  Theorems: `Far.lean` (078c, any distance), `Motions.lean`, `Speed.lean` (078c, infinitesimal motions), `Near.lean` (078b, sections 1 to 3), `Completion.lean`,
`Order.lean`, `Apply.lean` (078b, section 4); controls: `Examples.lean`; axioms: `Ax.lean`.

From other libraries: `E` (Euclidean 3-space); `ThreeSquares.cr` (the cross product); `OneCut.RayCritical`, `OneCut.without`; `RamseyTest.Private`, `RamseyTest.Choice`.
`x v` and `y v` are unit vectors on the ray `v` in the first and in the second placement.
-/

open scoped InnerProductSpace
open TriangleRules ThreeSquares

namespace TwoGrams

/-! ### The two matrices -/

section matrices
variable {L : Type*} (X Y : L → E)

/-- **`G₁ ∘ G₂`**: the entries of the Gram matrices of the two lists, multiplied place by place. -/
noncomputable def product : Matrix L L ℝ := Matrix.of fun k l => ⟪X k, X l⟫_ℝ * ⟪Y k, Y l⟫_ℝ

/-- **`J`**, the matrix of all ones. -/
def ones (L : Type*) : Matrix L L ℝ := Matrix.of fun _ _ => 1

/-- **The conclusion**: ranks nine and ten, the largest possible ones. -/
def FullRank [Fintype L] : Prop := (product X Y).rank = 9 ∧ (ones L + product X Y).rank = 10

end matrices

/-! ### The lists of paired rows -/

/-- **The enlarged paired list** `(X l, Y l)` for the pairs `(x i, y i)`: every pair occurs, and for every two joined `i`, `j` the pair of bisectors `(x i ± x j)/√2`, `(y i ± y j)/√2`,
with one choice of the sign, the same in both placements (`i`, `j` in one of the two orders).  More labels are allowed. -/
structure Enlarged {I L : Type*} (r : I → I → Prop) (x y : I → E) (X Y : L → E) : Prop where
  ray : ∀ i, ∃ l, X l = x i ∧ Y l = y i
  bisector : ∀ i j, r i j → ∃ l, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ((X l = (√2)⁻¹ • (x i + s • x j) ∧ Y l = (√2)⁻¹ • (y i + s • y j)) ∨ (X l = (√2)⁻¹ • (x j + s • x i) ∧ Y l = (√2)⁻¹ • (y j + s • y i)))

/-! ### The systems of 078c -/

/-- **The family of 078c**: different rays with unit vectors `x v`; `G` is the graph of the prescribed right angles; the bases `t b` cover all rays; `G` is connected, also without any one ray.
Nothing about colourings, and no bound on the number of rays. -/
structure Family {V B : Type*} (G : SimpleGraph V) (t : B → Fin 3 → V) (x : V → E) : Prop where
  unit : ∀ v, ‖x v‖ = 1
  lines : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  right : ∀ v w, G.Adj v w → ⟪x v, x w⟫_ℝ = 0
  base : ∀ b k l, k ≠ l → G.Adj (t b k) (t b l)
  cover : ∀ v, ∃ b k, t b k = v
  connected : G.Connected
  without : ∀ v, (G.comap (Subtype.val : {w // w ≠ v} → V)).Preconnected

/-- **Another placement** that keeps the prescribed right angles (rays may coincide). -/
structure Placement {V : Type*} (G : SimpleGraph V) (y : V → E) : Prop where
  unit : ∀ v, ‖y v‖ = 1
  right : ∀ v w, G.Adj v w → ⟪y v, y w⟫_ℝ = 0

/-- The oriented determinant of three vectors. -/
noncomputable def orient (f : Fin 3 → E) : ℝ := ⟪f 0, cr (f 1) (f 2)⟫_ℝ

/-- Congruent as labelled ray systems: an isometry takes each ray to the ray with the same label. -/
def SameRays {V : Type*} (x y : V → E) : Prop := ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ v, y v = Q (x v) ∨ y v = -Q (x v)

/-- **Independent signs of the frames**: `z b k` is `y (t b k)` or its opposite, chosen for each base separately, so that the frame map of each base is a rotation. -/
structure FrameSigns {V B : Type*} (t : B → Fin 3 → V) (x y : V → E) (z : B → Fin 3 → E) : Prop where
  sign : ∀ b k, z b k = y (t b k) ∨ z b k = -y (t b k)
  orient : ∀ b, orient (z b) = orient fun k => x (t b k)

/-! ### The lists of 078b -/

/-- **The paired list of 078b** for the added directions of 078: `(x v, y v)` for every ray and, for every ray `v` in only one base, the pair of common perpendiculars of `v` and `f v` in the
two placements.  More labels are allowed. -/
structure Completed {V L : Type} (x y : V → E) (f : V → V) (X Y : L → E) : Prop where
  ray : ∀ v, ∃ l, X l = x v ∧ Y l = y v
  normal : ∀ v, RamseyTest.Private x v → ∃ l, (X l = cr (x v) (x (f v)) ∧ Y l = cr (y v) (y (f v))) ∨ (X l = -cr (x v) (x (f v)) ∧ Y l = -cr (y v) (y (f v)))

/-! ### Several infinitesimal motions -/

/-- Velocities `v i` of the unit vectors `x i` that keep the lengths and the right angles of `G` to first order. -/
structure Motion {V : Type*} (G : SimpleGraph V) (x v : V → E) : Prop where
  unit : ∀ i, ⟪x i, v i⟫_ℝ = 0
  right : ∀ i j, G.Adj i j → ⟪v i, x j⟫_ℝ + ⟪x i, v j⟫_ℝ = 0

/-- **Linearly independent modulo common rotations.** -/
def IndependentMotions {V : Type*} {d : ℕ} (x : V → E) (v : Fin d → V → E) : Prop :=
  ∀ c : Fin d → ℝ, (∃ ω : E, ∀ i, ∑ j, c j • v j i = cr ω (x i)) → c = 0

/-- The places of the six symmetric coordinates of `x xᵀ`. -/
abbrev Six := {p : Fin 3 × Fin 3 // p.1 ≤ p.2}

/-- **The `6 + 3d` columns** `x xᵀ`, `x × v₁(x)`, …, `x × v_d(x)`; one row for each label. -/
noncomputable def columns {L : Type*} {d : ℕ} (X : L → E) (W : Fin d → L → E) : Matrix L (Six ⊕ Fin d × Fin 3) ℝ :=
  Matrix.of fun l => Sum.elim (fun p => X l p.1.1 * X l p.1.2) fun q => cr (X l) (W q.1 l) q.2

/-- The list with the velocities: the derivative of the formula of the bisector at the added labels. -/
structure EnlargedMotions {V L : Type*} {d : ℕ} (G : SimpleGraph V) (x : V → E) (v : Fin d → V → E) (X : L → E) (W : Fin d → L → E) : Prop where
  ray : ∀ i, ∃ l, X l = x i ∧ ∀ j, W j l = v j i
  bisector : ∀ i k, G.Adj i k → ∃ l, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ((X l = (√2)⁻¹ • (x i + s • x k) ∧ ∀ j, W j l = (√2)⁻¹ • (v j i + s • v j k)) ∨ (X l = (√2)⁻¹ • (x k + s • x i) ∧ ∀ j, W j l = (√2)⁻¹ • (v j k + s • v j i)))

end TwoGrams
