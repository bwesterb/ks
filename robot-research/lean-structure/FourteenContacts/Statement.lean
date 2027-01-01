import StrongLinks.Statement

/-!
# When 31 contacting pairs of nine bases use only fourteen right angles: definitions and statements (math-model 056bp45)

Definitions and statements (as `Prop`s) only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.
From other libraries: `E` (Euclidean 3-space); `orthGraph x` (all right angles between the rays `x v`); `StrongLinks`: `Bases x e`: nonzero vectors `x v` on different lines, and different bases `e i` (orthogonal triples of these
rays; common rays are allowed, other bases among the rays too); `touching x e`: the pairs `i < j` of bases without a common ray and in contact, **their number is `J`**; `contacts x e`: the different right angles between bases
without a common ray, **their number is `E`**.
-/

open scoped InnerProductSpace
open TriangleRules StrongLinks

namespace FourteenContacts

/-- **The assumption**: nine different bases with `J = 31`, and `J ≤ 25` on every eight of them. -/
structure Extreme {V : Type} (x : V → E) (e : Fin 9 → Fin 3 → V) : Prop where
  bases : Bases x e
  pairs : (touching x e).card = 31
  eights : ∀ k : Fin 9, (touching x fun i : Fin 8 => e (k.succAbove i)).card ≤ 25

/-- The six bases that do not contain the threefold ray, in integer coordinates. -/
def lines : Fin 6 → Fin 3 → Fin 3 → ℤ :=
  ![![![0, 0, 1], ![1, 1, 0], ![1, -1, 0]],
    ![![0, 1, 0], ![1, 0, 1], ![1, 0, -1]],
    ![![0, 1, 1], ![2, 1, -1], ![1, -1, 1]],
    ![![0, 1, 1], ![2, -1, 1], ![1, 1, -1]],
    ![![0, 1, -1], ![2, 1, 1], ![1, -1, -1]],
    ![![0, 1, -1], ![2, -1, -1], ![1, 1, 1]]]

/-- The vector with integer coordinates `z` in the frame `f`. -/
noncomputable def along (f : Fin 3 → E) (z : Fin 3 → ℤ) : E := ∑ k, (z k : ℝ) • f k

/-- **The figure**: in some orthonormal frame, and after renumbering the bases, the bases `0, ..., 5` are those of `lines` and the bases `6, 7, 8` contain the first axis.
(An orthonormal frame is the same as an orthogonal map of space.) -/
def Figure {V : Type} (x : V → E) (e : Fin 9 → Fin 3 → V) (f : Fin 3 → E) (σ : Equiv.Perm (Fin 9)) : Prop :=
  Orthonormal ℝ f ∧ (∀ i : Fin 6, ∃ τ : Equiv.Perm (Fin 3), ∀ a, ∃ r : ℝ, x (e (σ (Fin.castLE (by decide) i)) (τ a)) = r • along f (lines i a)) ∧
    ∀ i : Fin 3, ∃ a, ∃ r : ℝ, x (e (σ (Fin.natAdd 6 i)) a) = r • f 0

/-- **The three free pairs** avoid the four directions of `lines` in the plane at a right angle to the first axis. -/
def Free {V : Type} (x : V → E) (e : Fin 9 → Fin 3 → V) (f : Fin 3 → E) (σ : Equiv.Perm (Fin 9)) : Prop :=
  ∀ i : Fin 3, ∀ a, ∀ z ∈ [![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![0, 1, -1]], ∀ r : ℝ, x (e (σ (Fin.natAdd 6 i)) a) ≠ r • along f z

/-- **The theorem of 056bp45**: `E ≥ 16`, or `E = 14` and the bases form the figure. -/
def FourteenOrSixteen : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V), Extreme x e →
  16 ≤ (contacts x e).card ∨ (contacts x e).card = 14 ∧ ∃ f σ, Figure x e f σ ∧ Free x e f σ

/-- **The converse**: every such figure has `J = 31`, `J ≤ 25` on every eight, and `E = 14`. -/
def EveryFigure : Prop := ∀ (V : Type) (x : V → E) (e : Fin 9 → Fin 3 → V) (f : Fin 3 → E) (σ : Equiv.Perm (Fin 9)), Bases x e → Figure x e f σ → Free x e f σ →
  Extreme x e ∧ (contacts x e).card = 14

/-- **The product obstruction of section 3**: `B` is at a right angle to `A` and `C`, and `A`, `C` are not at a right angle and on different lines.  Two bases `A, p i, q i` through `A` and two bases `C, s j, t j` through `C`, on different lines
and none containing the line of `B`, cannot have all four contacts across. -/
def ProductObstruction : Prop := ∀ (A B C : E) (p q s t : Fin 2 → E), B ≠ 0 → ⟪A, B⟫_ℝ = 0 → ⟪C, B⟫_ℝ = 0 → ⟪A, C⟫_ℝ ≠ 0 → (∀ r : ℝ, C ≠ r • A) →
  (∀ i, p i ≠ 0 ∧ q i ≠ 0 ∧ ⟪A, p i⟫_ℝ = 0 ∧ ⟪A, q i⟫_ℝ = 0 ∧ ⟪p i, q i⟫_ℝ = 0) → (∀ j, s j ≠ 0 ∧ t j ≠ 0 ∧ ⟪C, s j⟫_ℝ = 0 ∧ ⟪C, t j⟫_ℝ = 0 ∧ ⟪s j, t j⟫_ℝ = 0) →
  (∀ i, ∀ r : ℝ, p i ≠ r • B ∧ q i ≠ r • B) → (∀ j, ∀ r : ℝ, s j ≠ r • B ∧ t j ≠ r • B) →
  (∀ r : ℝ, p 1 ≠ r • p 0 ∧ q 1 ≠ r • p 0) → (∀ r : ℝ, s 1 ≠ r • s 0 ∧ t 1 ≠ r • s 0) →
  ¬∀ i j, ∃ u ∈ [A, p i, q i], ∃ v ∈ [C, s j, t j], ⟪u, v⟫_ℝ = 0

/-- The thirteen rays of Yu and Oh: the nonzero triples on `{-1, 0, 1}` up to sign, one of each pair. -/
def yuOh : List (Fin 3 → ℤ) := [![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 1, 1], ![0, 1, -1], ![1, 0, 1], ![1, 0, -1], ![1, 1, 0], ![1, -1, 0], ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]]
/-- The four further rays. -/
def four : List (Fin 3 → ℤ) := [![2, 1, 1], ![2, 1, -1], ![2, -1, 1], ![2, -1, -1]]

end FourteenContacts
