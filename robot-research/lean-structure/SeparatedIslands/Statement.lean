import TouchingIslands.Statement
import FrameRings.Statement

/-!
# How far apart two islands are, and how large one is: definitions (math-model 038d, 038e)

Definitions only; theorems in `Main.lean`, controls in `Examples.lean`.
Sources: `islands/038d-separated-islands.md`, `islands/038e-diameter.md`.

From other libraries: `RaySystem x T`: rays on different lines and a finite list `T` of bases without a colouring; `IsIsland x T P S F`: `P` is an
island, `S` its selection, `F` the base it misses; `SingleFailure G T S F`: `S` is an independent set of points in bases that misses only `F`;
`border P`: closure of `P` on the unit sphere; `openCaps x S`: the directions less than 45 degrees from all rays of `S`; `ray x v`: the unit vector of
the ray `v` (`TouchingIslands`); `lineAngle a b`: the angle between two lines, from 0 to `π/2`; `IsAxes f`: three nonzero orthogonal vectors;
`SameLine a b` (`FrameRings`).

All angles are in radians.
-/

open scoped InnerProductSpace
open Classical TriangleRules TouchingIslands
open FrameRings (lineAngle SameLine IsAxes)

namespace SeparatedIslands

/-! ### 038d, section 1 -/

/-- **d(θ)** `= (1/2) arcsin (tan² (θ/2))`: the distance that two blockers at the angle `θ` force. -/
noncomputable def apart (θ : ℝ) : ℝ := Real.arcsin (Real.tan (θ / 2) ^ 2) / 2

/-- **b(θ)** `= 1 - √(1 - tan² (θ/2))`. -/
noncomputable def drop (θ : ℝ) : ℝ := 1 - √(1 - Real.tan (θ / 2) ^ 2)

/-- **The distance of two islands**: the infimum of the angles between a line in the closure of `P` and one in the closure of `Q`. -/
noncomputable def islandDist (P Q : Set E) : ℝ := sInf {t | ∃ p ∈ border P, ∃ q ∈ border Q, t = lineAngle p q}

section Graph
variable {V : Type}

/-- `z` is a **blocker** of `y` in `S`: a member of `S` joined to `y`. -/
def Blocks (G : SimpleGraph V) (S : Set V) (y z : V) : Prop := z ∈ S ∧ G.Adj y z

/-! ### 038d, section 2 -/

/-- **The directed path between two missed bases.**  `S` misses `F`, `S'` misses `F'`.  With `k ≥ 1` contacts

  `a 0 → b 0 → a 1 → b 1 → ... → a (k - 1) → b (k - 1)`,   bases `B 0 = F', B 1, ..., B k = F`:

`a i ∈ S \ S'` and `b i ∈ S' \ S`; `a i` and `b i` are joined; `a i ∈ B i`, `b i ∈ B (i + 1)`; no point and no base is repeated; next bases are disjoint
and the contact is the only joined pair between them.  (The text writes `b_(i+1)` for `b i`, `G` for `F`, `F` for `F'`.) -/
structure FailurePath (G : SimpleGraph V) (T : Finset (Finset V)) (S S' : Set V) (F F' : Finset V) (k : ℕ) (a b : ℕ → V) (B : ℕ → Finset V) :
    Prop where
  pos : 0 < k
  first : B 0 = F'
  last : B k = F
  base : ∀ i ≤ k, B i ∈ T
  a_mem : ∀ i < k, a i ∈ S ∧ a i ∉ S' ∧ a i ∈ B i
  b_mem : ∀ i < k, b i ∈ S' ∧ b i ∉ S ∧ b i ∈ B (i + 1)
  contact : ∀ i < k, G.Adj (a i) (b i)
  a_inj : ∀ i < k, ∀ j < k, a i = a j → i = j
  b_inj : ∀ i < k, ∀ j < k, b i = b j → i = j
  base_inj : ∀ i ≤ k, ∀ j ≤ k, B i = B j → i = j
  next : ∀ i < k, Disjoint (B i) (B (i + 1)) ∧ ∀ u ∈ B i, ∀ w ∈ B (i + 1), G.Adj u w → u = a i ∧ w = b i

end Graph

/-- **α(δ)** `= 2 arctan √(sin (2δ))`: the largest turn that two islands at the distance `δ ≤ π/4` allow. -/
noncomputable def maxTurn (δ : ℝ) : ℝ := 2 * Real.arctan √(Real.sin (2 * δ))

/-- The **angle of a rotation** `R` of space, from its trace `1 + 2 cos φ`. -/
noncomputable def rotAngle (R : E ≃ₗᵢ[ℝ] E) : ℝ := Real.arccos ((LinearMap.trace ℝ E R.toLinearMap - 1) / 2)

/-- `R` is a rotation that takes the three lines of `f` to the three lines of `g`, in any order. -/
def TakesFrame (f g : Fin 3 → E) (R : E ≃ₗᵢ[ℝ] E) : Prop :=
  LinearMap.det R.toLinearMap = 1 ∧ ∃ π : Equiv.Perm (Fin 3), ∀ i, SameLine (R (f i)) (g (π i))

/-! ### 038d, section 3 -/

section Test
variable {V : Type}

/-- `(1 - sin 2d) / (1 + sin 2d)`. -/
noncomputable def ratio (d : ℝ) : ℝ := (1 - Real.sin (2 * d)) / (1 + Real.sin (2 * d))

/-- Two selections are joined if they belong to different islands at distance strictly below `d`. -/
def closeGraph (x : V → E) (T : Finset (Finset V)) (d : ℝ) : SimpleGraph (Set V) where
  Adj S S' := S ≠ S' ∧ ∃ P Q F F', IsIsland x T P S F ∧ IsIsland x T Q S' F' ∧ (islandDist P Q < d ∨ islandDist Q P < d)
  symm := ⟨fun _ _ ⟨h, P, Q, F, F', a, b, c⟩ => ⟨h.symm, Q, P, F', F, b, a, c.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **The test**: two different single failures are joined if for every changed ray any two blockers in the other selection have an absolute
scalar product above `ratio d`. -/
def testGraph (x : V → E) (T : Finset (Finset V)) (d : ℝ) : SimpleGraph (Set V) where
  Adj S S' := S ≠ S' ∧ (∃ F, SingleFailure (orthGraph x) T S F) ∧ (∃ F, SingleFailure (orthGraph x) T S' F) ∧
    (∀ y ∈ S' \ S, ∀ z w, Blocks (orthGraph x) S y z → Blocks (orthGraph x) S y w → ratio d < |⟪ray x z, ray x w⟫_ℝ|) ∧
    ∀ y ∈ S \ S', ∀ z w, Blocks (orthGraph x) S' y z → Blocks (orthGraph x) S' y w → ratio d < |⟪ray x z, ray x w⟫_ℝ|
  symm := ⟨fun _ _ ⟨h, a, b, c, d⟩ => ⟨h.symm, b, a, d, c⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Test

/-! ### 038e -/

section Arc
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **The great circle** through the orthogonal unit vectors `p` and `w`, at unit speed. -/
noncomputable def circ (p w : H) (u : ℝ) : H := Real.cos u • p + Real.sin u • w

/-- **The open gap** of the vectors `e i`: the vectors more than 45 degrees from each of their lines. -/
def openGap {ι : Type*} (e : ι → H) : Set H := {p | ∀ i, 2 * ⟪p, e i⟫_ℝ ^ 2 < ‖p‖ ^ 2 * ‖e i‖ ^ 2}

/-- The closed gap: at least 45 degrees. -/
def closedGap {ι : Type*} (e : ι → H) : Set H := {p | ∀ i, 2 * ⟪p, e i⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 * ‖e i‖ ^ 2}

end Arc

end SeparatedIslands
