import SevenStarts.Statement
import SevenStarts.General

/-!
# Six starting rays beyond any base; one starting ray makes complex positions real

Only definitions and statements (as `Prop`s).  Sources: math-model 034b
(`skeleton-general/034b-six-starting-rays.md`) and math-model 035
(`one-generator/035-reconstructing-from-one-ray.md`), by another model.  Both build on math-model 034,
library `SevenStarts`.  Proofs: `Realify.lean` (035); `Small.lean` (graphs on at most 12 vertices),
`Block.lean` (one step), `Run.lean` (choice of the next ray), `Angles.lean`, `Charge.lean` (areas),
`Contacts.lean`, `Count.lean` (the last case), `Main.lean` (034b).

From other libraries: `E` (Euclidean 3-space), `orthGraph x` (different rays, orthogonal), `Critical`,
`IsSmallestKS` (`lean-rules`); `BowTies.IsRays x` (nonzero vectors on different lines);
`SevenStarts.Built G K v` (`v` is obtained from the set `K` by repeating: a vertex joined to two different
vertices that we have is added), `SevenStarts.RayCritical H T` (no colouring for the listed bases `T`, one for
every vertex when it is dropped with its bases), `SevenStarts.perpGraph 𝕜 x` (`orthGraph` over `𝕜`).
-/

open scoped InnerProductSpace

namespace SixStarts

open TriangleRules SevenStarts

/-- **The theorem (math-model 034b).**  `x` a finite set of at most 30 rays of real 3-space, `H` a list of
right angles among them and `T` a list of bases that is ray-critical, `B` any base (listed or not).  Then at
most **six** further rays, none with a zero coordinate in the frame `B`, give together with `B` all rays by
repeated common perpendiculars. -/
def SixTheorem : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E) (H : SimpleGraph V) (T : Finset (Finset V)),
    BowTies.IsRays x → H ≤ orthGraph x → RayCritical H T → Fintype.card V ≤ 30 →
    ∀ B : Finset V, (orthGraph x).IsNClique 3 B → ∃ D : Finset V, D.card ≤ 6 ∧
      (∀ v ∈ D, ∀ b ∈ B, ⟪x v, x b⟫_ℝ ≠ 0) ∧ ∀ v, Built (orthGraph x) (B ∪ D : Set V) v

/-- A vector of `ℝ³` as a vector of `ℂ³`. -/
noncomputable def cplx (y : E) : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 fun i => (y i : ℂ)

/-- **The theorem (math-model 035).**  `x` a family of rays (any number) in a complex 3-space `H`, `G` a list of
right angles among them (there may be more), `B` a triangle of `G` and `u` one more ray such that `B` and
`u` give all rays by common perpendiculars along `G`.  Then a unitary map takes every ray to a real one:
`φ (x v)` is a multiple of `y v`, where the `y v` are nonzero vectors of `ℝ³` on different lines with
exactly the same right angles. -/
def RealTheorem : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H], Module.finrank ℂ H = 3 →
    ∀ {V : Type} (x : V → H), (∀ v, x v ≠ 0) → (∀ v w, v ≠ w → ∀ r : ℂ, x w ≠ r • x v) →
    ∀ G : SimpleGraph V, G ≤ perpGraph ℂ x → ∀ (B : Finset V) (u : V), G.IsNClique 3 B →
    (∀ v, Built G (B ∪ {u} : Set V) v) →
    ∃ (φ : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3)) (y : V → E), BowTies.IsRays y ∧
      (∀ v, ∃ c : ℂ, c ≠ 0 ∧ φ (x v) = c • cplx (y v)) ∧
      ∀ v w, ⟪x v, x w⟫_ℂ = 0 ↔ ⟪y v, y w⟫_ℝ = 0

end SixStarts
