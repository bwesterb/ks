import StrongLinks.Statement

/-! # The extreme eights in at most 29 rays: statements (math-model 056bp35, five further rays)

Only definitions of the statements; theorems in `Main.lean`, controls in `Examples.lean`, axioms in `Ax.lean`.
From other libraries: `RealRays x`: nonzero vectors on different lines; `IsKS x`: the same and no colouring; `Exactly x e (pattern m)`: the eight disjoint bases `e i` have exactly the right angles of the table
`pattern m` (`m = 0`: A, `m = 1`: B; 26 contacts); `Bases x e`: different bases; `contacts x e`: the different right angles between disjoint bases.  `V` are all rays: every orthogonal triple is a base. -/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks

namespace CaseTrees

/-- One ray in each orthogonal triple, no two at a right angle. -/
def Colourable {V : Type} (x : V → E) : Prop := ∃ S : Set V, (∀ u ∈ S, ∀ v ∈ S, ⟪x u, x v⟫_ℝ ≠ 0) ∧ ∀ u v w, ⟪x u, x v⟫_ℝ = 0 → ⟪x u, x w⟫_ℝ = 0 → ⟪x v, x w⟫_ℝ = 0 → u ∈ S ∨ v ∈ S ∨ w ∈ S

/-- **At most `n` rays with one of the two extreme eights among them are colourable.** -/
def EightColourable (n : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E) (e : Fin 8 → Fin 3 → V) (m : Fin 2), RealRays x → Exactly x e (pattern m) → Fintype.card V ≤ n → Colourable x

/-- A set of at most `n` rays without a colouring has no extreme eight. -/
def NoExtremeEight (n : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ n → ¬∃ (e : Fin 8 → Fin 3 → V) (m : Fin 2), Exactly x e (pattern m)

/-- A set of at most `n` rays without a colouring has at most 25 contacts on eight bases (`ExtremeEights.NoEight n`). -/
def AtMost25 (n : ℕ) : Prop := ∀ (V : Type) [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ n → ∀ e : Fin 8 → Fin 3 → V, Bases x e → (contacts x e).card ≤ 25

end CaseTrees
