import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TriangleRules.Statement

/-!
# The cubic of a frame: definitions

Texts: robot-research/math-model/frame-cubics/067, 067g, 067i, 067j.

`x : V → E` gives a vector of ℝ³ for every label.  `T : Set (Finset V)` is the family of *listed*
bases, finite or infinite; it need not contain all orthogonal triples.  Repeated rays are allowed.
To a basis `{a, b, c}` belongs the polynomial `s ↦ (a·s)(b·s)(c·s)`.
-/

open scoped InnerProductSpace
open TriangleRules (E)

namespace FrameCubics

variable {V : Type*}

/-! ### Families of bases and colourings -/

/-- Every listed set consists of three labels with nonzero, pairwise orthogonal vectors. -/
def Bases (x : V → E) (T : Set (Finset V)) : Prop :=
  ∀ t ∈ T, t.card = 3 ∧ (∀ v ∈ t, x v ≠ 0) ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → ⟪x v, x w⟫_ℝ = 0

/-- `c` (the 1s) is a colouring: no two different members are perpendicular, and every listed basis
has a member in `c`. -/
def IsColouring (x : V → E) (T : Set (Finset V)) (c : Set V) : Prop :=
  (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) ∧ ∀ t ∈ T, ∃ v ∈ t, v ∈ c

/-- There is no colouring. -/
def Uncolourable (x : V → E) (T : Set (Finset V)) : Prop := ∀ c, ¬IsColouring x T c

/-- `v` is 1 in every colouring. -/
def ForcesOne (x : V → E) (T : Set (Finset V)) (v : V) : Prop := ∀ c, IsColouring x T c → v ∈ c

/-! ### Polynomials -/

/-- The polynomial `s ↦ (a·s)(b·s)(c·s)`, as a function on ℝ³. -/
noncomputable def framePoly (a b c : E) : E → ℝ := fun s => ⟪a, s⟫_ℝ * ⟪b, s⟫_ℝ * ⟪c, s⟫_ℝ

/-- The polynomial of a listed basis. -/
noncomputable def basePoly (x : V → E) (t : Finset V) : E → ℝ := fun s => ∏ v ∈ t, ⟪x v, s⟫_ℝ

/-- `C` is a symmetric trilinear form on ℝ³ (a cubic, polarised). -/
structure IsCubic (C : E → E → E → ℝ) : Prop where
  add : ∀ x x' y z, C (x + x') y z = C x y z + C x' y z
  smul : ∀ (r : ℝ) x y z, C (r • x) y z = r * C x y z
  swap : ∀ x y z, C x y z = C y x z
  swap' : ∀ x y z, C x y z = C x z y

/-- The cubic is harmonic: the trace of `C(·, ·, z)` is 0. -/
def IsHarmonic (C : E → E → E → ℝ) : Prop :=
  ∀ z, ∑ i : Fin 3, C (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) z = 0

/-- The harmonic cubic polynomials `s ↦ C(s, s, s)`. -/
def harmonicCubics : Submodule ℝ (E → ℝ) where
  carrier := {f | ∃ C, IsCubic C ∧ IsHarmonic C ∧ ∀ s, f s = C s s s}
  zero_mem' := ⟨fun _ _ _ => 0, ⟨by simp, by simp, by simp, by simp⟩, by simp [IsHarmonic], by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC, hC', hf⟩ ⟨D, hD, hD', hg⟩
    refine ⟨fun x y z => C x y z + D x y z, ⟨fun x x' y z => ?_, fun r x y z => ?_, fun x y z => ?_,
      fun x y z => ?_⟩, fun z => ?_, fun s => ?_⟩
    · simp only [hC.add, hD.add]; ring
    · simp only [hC.smul, hD.smul]; ring
    · rw [hC.swap, hD.swap]
    · rw [hC.swap', hD.swap']
    · rw [Finset.sum_add_distrib, hC' z, hD' z, add_zero]
    · rw [Pi.add_apply, hf, hg]
  smul_mem' := by
    rintro r f ⟨C, hC, hC', hf⟩
    refine ⟨fun x y z => r * C x y z, ⟨fun x x' y z => ?_, fun s x y z => ?_, fun x y z => ?_,
      fun x y z => ?_⟩, fun z => ?_, fun s => ?_⟩
    · simp only [hC.add]; ring
    · simp only [hC.smul]; ring
    · rw [hC.swap]
    · rw [hC.swap']
    · rw [← Finset.mul_sum, hC' z, mul_zero]
    · rw [Pi.smul_apply, hf, smul_eq_mul]

/-- The polynomials of the listed bases span all harmonic cubics, and seven of them are linearly
independent.  (`finrank_harmonicCubics`: the dimension is seven.) -/
def FullRank (x : V → E) (T : Set (Finset V)) : Prop :=
  Submodule.span ℝ (basePoly x '' T) = harmonicCubics ∧
    ∃ b : Fin 7 → Finset V, (∀ i, b i ∈ T) ∧ LinearIndependent ℝ fun i => basePoly x (b i)

/-! ### Zero frames and selections -/

/-- Three nonzero, pairwise orthogonal vectors. -/
structure IsFrame (a b c : E) : Prop where
  ne_a : a ≠ 0
  ne_b : b ≠ 0
  ne_c : c ≠ 0
  ab : ⟪a, b⟫_ℝ = 0
  ac : ⟪a, c⟫_ℝ = 0
  bc : ⟪b, c⟫_ℝ = 0

/-- `S` is a set of rays (it does not change under scaling) without two perpendicular members, and
every zero frame of `C` (an orthogonal frame with `C(a, b, c) = 0`) has a member in `S`. -/
structure IsSelection (C : E → E → E → ℝ) (S : Set E) : Prop where
  ray : ∀ (r : ℝ) x, r ≠ 0 → (r • x ∈ S ↔ x ∈ S)
  indep : ∀ x ∈ S, ∀ y ∈ S, ⟪x, y⟫_ℝ ≠ 0
  hits : ∀ a b c, IsFrame a b c → C a b c = 0 → a ∈ S ∨ b ∈ S ∨ c ∈ S

/-- The rays of `S` have representatives with pairwise positive inner products. -/
def Coherent (S : Set E) : Prop :=
  ∃ R : Set E, (∀ x ∈ R, ∀ y ∈ R, 0 < ⟪x, y⟫_ℝ) ∧ ∀ x ∈ S, ∃ r : ℝ, r ≠ 0 ∧ r • x ∈ R

/-- **The colouring statement of 067i** (067e to 067h): the zero frames of every nonzero harmonic
cubic have one common selection.  A hypothesis of the theorems here. -/
def ZeroFramesColourable : Prop :=
  ∀ C, IsCubic C → IsHarmonic C → (∃ a b c, C a b c ≠ 0) → ∃ S, IsSelection C S

/-- **The colouring statement of 067j**: three selections without a common ray. -/
def ThreeSelections : Prop :=
  ∀ C, IsCubic C → IsHarmonic C → (∃ a b c, C a b c ≠ 0) →
    ∃ S₁ S₂ S₃, IsSelection C S₁ ∧ IsSelection C S₂ ∧ IsSelection C S₃ ∧
      ∀ x, ¬(x ∈ S₁ ∧ x ∈ S₂ ∧ x ∈ S₃)

/-- `a` is special: `C` vanishes on every orthogonal frame through `a`. -/
def Special (C : E → E → E → ℝ) (a : E) : Prop :=
  ∀ b c, ⟪a, b⟫_ℝ = 0 → ⟪a, c⟫_ℝ = 0 → ⟪b, c⟫_ℝ = 0 → C a b c = 0

/-- `C` is zonal with axis `v`: a multiple of `5(v·s)³ - 3(v·v)(v·s)(s·s)`. -/
def Zonal (C : E → E → E → ℝ) (v : E) : Prop :=
  ∃ k : ℝ, ∀ s, C s s s = k * (5 * ⟪v, s⟫_ℝ ^ 3 - 3 * ⟪v, v⟫_ℝ * ⟪v, s⟫_ℝ * ⟪s, s⟫_ℝ)

/-! ### Squared cosines -/

/-- The squared cosine of the angle between two rays. -/
noncomputable def cosSq (a b : E) : ℝ := ⟪a, b⟫_ℝ ^ 2 / (⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ)

/-- The determinant of the nine squared cosines between two ordered frames. -/
noncomputable def cosDet (F G : Fin 3 → E) : ℝ := Matrix.det (Matrix.of fun i j => cosSq (F i) (G j))

/-- The symmetric trilinear form of `framePoly a b c`. -/
noncomputable def frameForm (a b c : E) : E → E → E → ℝ := fun x y z =>
  (⟪a, x⟫_ℝ * ⟪b, y⟫_ℝ * ⟪c, z⟫_ℝ + ⟪a, x⟫_ℝ * ⟪b, z⟫_ℝ * ⟪c, y⟫_ℝ
    + ⟪a, y⟫_ℝ * ⟪b, x⟫_ℝ * ⟪c, z⟫_ℝ + ⟪a, y⟫_ℝ * ⟪b, z⟫_ℝ * ⟪c, x⟫_ℝ
    + ⟪a, z⟫_ℝ * ⟪b, x⟫_ℝ * ⟪c, y⟫_ℝ + ⟪a, z⟫_ℝ * ⟪b, y⟫_ℝ * ⟪c, x⟫_ℝ) / 6

/-- The inner product of coefficient tensors, all ordered entries counted. -/
noncomputable def tensorInner (C D : E → E → E → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    C (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) *
      D (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)

end FrameCubics
