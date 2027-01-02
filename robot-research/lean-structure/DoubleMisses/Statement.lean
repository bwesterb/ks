import RotatingSectors.Main

/-!
# Which pairs of bases can fail together? (math-model 107zl): statements

`proj u y = ⟪u,y⟫²/(‖u‖²‖y‖²)`, `IsB x t` (three mutually orthogonal rays): M638 (107zk).  A distribution is a weight function `μ` on the finite sets of rays. -/

open scoped InnerProductSpace
open TriangleRules Finset RotatingSectors

namespace DoubleMisses

section
variable {V : Type} (x : V → E) (u : V)

/-- **A coherent selection containing `u`**: after orienting its members towards `u` all inner products are positive.  (For `a = b` this says that `a` is not orthogonal to `u`.) -/
structure Coh (S : Finset V) : Prop where
  mem : u ∈ S
  pos : ∀ a ∈ S, ∀ b ∈ S, 0 < ⟪x u, x a⟫_ℝ * ⟪x u, x b⟫_ℝ * ⟪x a, x b⟫_ℝ

open Classical in
/-- The listed bases that `S` misses. -/
noncomputable def miss (T : Finset (Finset V)) (S : Finset V) : Finset (Finset V) := {t ∈ T | ∀ v ∈ t, v ∉ S}

/-- **The graph of the text**: `B` and `C` are joined if some coherent selection misses exactly these two. -/
def Pair (T : Finset (Finset V)) (B C : Finset V) : Prop := B ≠ C ∧ ∃ S, Coh x u S ∧ ∀ t, t ∈ miss T S ↔ t = B ∨ t = C

/-- `U` is the set of vertices of a collection of disjoint edges and odd cycles of the relation `R`: a permutation moves every vertex of `U` to a neighbour in `U`, and its cycles in `U` have two elements or an odd number. -/
def Covered {α : Type} (R : α → α → Prop) (U : Finset α) : Prop := ∃ σ : Equiv.Perm α, ∀ B ∈ U, σ B ∈ U ∧ R B (σ B) ∧ (Function.minimalPeriod σ B = 2 ∨ Odd (Function.minimalPeriod σ B))

end

open Classical in
/-- **The finite rational certificate** of sections 2 and 3: a distribution on coherent selections containing `u` in which every ray `v` is selected with probability at least `4327/5000 (u·v)²`. -/
def Certificate : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ u : V, ∃ μ : Finset V → ℝ, (∀ S, 0 ≤ μ S) ∧ ∑ S, μ S = 1 ∧ (∀ S, μ S ≠ 0 → Coh x u S) ∧ ∀ v, 4327 / 5000 * proj (x u) (x v) ≤ ∑ S with v ∈ S, μ S

/-- **The theorem**: if every coherent selection containing `u` misses at least two of the `t` bases, then `t ≥ 15` and disjoint edges and odd cycles cover at least `45 - 2t` of them; so all of them at `t = 15`, thirteen at `16`, eleven
at `17`. -/
def Cover : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ (u : V) (T : Finset (Finset V)), (∀ t ∈ T, IsB x t ∧ u ∉ t) → (∀ S, Coh x u S → 2 ≤ #(miss T S)) →
  15 ≤ #T ∧ ∃ U ⊆ T, 45 ≤ #U + 2 * #T ∧ Covered (Pair x u T) U

open Classical in
/-- **Fifteen bases**: the cover is spanning, it has an odd cycle with at least three vertices, and there is a distribution on coherent selections that miss exactly two bases, each base with probability `2/15`. -/
def Fifteen : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ (u : V) (T : Finset (Finset V)), (∀ t ∈ T, IsB x t ∧ u ∉ t) → (∀ S, Coh x u S → 2 ≤ #(miss T S)) → #T = 15 →
  (∃ σ : Equiv.Perm (Finset V), (∀ B ∈ T, σ B ∈ T ∧ Pair x u T B (σ B) ∧ (Function.minimalPeriod σ B = 2 ∨ Odd (Function.minimalPeriod σ B))) ∧ ∃ B ∈ T, Odd (Function.minimalPeriod σ B) ∧ 3 ≤ Function.minimalPeriod σ B) ∧
  ∃ μ : Finset V → ℝ, (∀ S, 0 ≤ μ S) ∧ ∑ S, μ S = 1 ∧ (∀ S, μ S ≠ 0 → Coh x u S ∧ #(miss T S) = 2) ∧ ∀ B ∈ T, ∑ S with B ∈ miss T S, μ S = 2 / 15

/-- **One miss**: if every coherent selection containing `u` misses at least one of the `t` bases, at least `15 - t` bases can be the only one missed. -/
def Single : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ (u : V) (T : Finset (Finset V)), (∀ t ∈ T, IsB x t ∧ u ∉ t) → (∀ S, Coh x u S → 1 ≤ #(miss T S)) →
  ∃ Q ⊆ T, 15 ≤ #Q + #T ∧ ∀ B ∈ Q, ∃ S, Coh x u S ∧ miss T S = {B}

end DoubleMisses
