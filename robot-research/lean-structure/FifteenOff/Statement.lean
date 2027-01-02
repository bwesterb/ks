import DoubleMisses.Main
import SeventyFive.Main

/-!
# Fifteen bases off a prescribed ray (math-model 107zm): statements

`proj u y = ⟪u,y⟫²/(‖u‖²‖y‖²)`, `IsB x t`: M638 (107zk).  `miss T S`, `Covered R U` (disjoint edges and odd cycles): M640 (107zl).  The bound 104d is a theorem (M567).  No uncolourability and no bound on the number of rays. -/

open scoped InnerProductSpace
open TriangleRules Finset RotatingSectors DoubleMisses

namespace FifteenOff

/-- No two members are at a right angle. -/
def Indep {V : Type} (x : V → E) (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0

open Classical in
/-- **Section 3, the finite rational certificate**: for every direction `u` there is a random set of rays (weights `μ` on the finite sets) that contains each ray `v` with probability at least `0.871729 (u·v)²`, and contains both rays of any
right angle with probability at most `0.000527`. -/
def Overlap : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ u : E, u ≠ 0 → ∃ μ : Finset V → ℝ, (∀ S, 0 ≤ μ S) ∧ ∑ S, μ S = 1 ∧ (∀ v, 871729 / 1000000 * proj u (x v) ≤ ∑ S with v ∈ S, μ S) ∧
  ∀ a b, a ≠ b → ⟪x a, x b⟫_ℝ = 0 → ∑ S with a ∈ S ∧ b ∈ S, μ S ≤ 527 / 1000000

open Classical in
/-- The smaller weight at a right angle, zero at other pairs. -/
noncomputable def J {V : Type} (x : V → E) (w : V → ℝ) (a b : V) : ℝ := if a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0 then min (w a) (w b) else 0

/-- `m`: the sum of the smaller weights over the right angles (half the sum over ordered pairs). -/
noncomputable def mass {V : Type} [Fintype V] (x : V → E) (w : V → ℝ) : ℝ := (∑ a, ∑ b, J x w a b) / 2

/-- **(1)**, for every direction `u` in place of the top eigenvector (`∑ w v (u·v)² = uᵀAu` for a unit vector `u`, at most `λ`, with equality at a top eigenvector). -/
def First : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → ∀ u : E, u ≠ 0 →
  ∃ I, Indep x I ∧ 871729 / 1000000 * ∑ v, w v * proj u (x v) - 527 / 1000000 * mass x w ≤ ∑ v ∈ I, w v

open Classical in
/-- **(2)**: with at most fifty rays of positive weight the constant is `0.8666698 > 13/15`; with at most thirty it is `0.8677765`. -/
def Second : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → ∀ u : E, u ≠ 0 →
  (#{v | 0 < w v} ≤ 50 → ∃ I, Indep x I ∧ 8666698 / 10000000 * ∑ v, w v * proj u (x v) ≤ ∑ v ∈ I, w v) ∧
  (#{v | 0 < w v} ≤ 30 → ∃ I, Indep x I ∧ 8677765 / 10000000 * ∑ v, w v * proj u (x v) ≤ ∑ v ∈ I, w v)

open Classical in
/-- **The theorem**: if at most fifteen bases of a list omit the ray `u`, some independent selection that contains `u` meets all but at most one base of the list. -/
def Prescribed15 : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ (u : V) (T : Finset (Finset V)), (∀ t ∈ T, IsB x t) → #{t ∈ T | u ∉ t} ≤ 15 →
  ∃ S : Finset V, u ∈ S ∧ Indep x S ∧ #T ≤ #{t ∈ T | ∃ v ∈ t, v ∈ S} + 1

open Classical in
/-- **A distribution after prescribing**: on any at most fifty rays `D`, independent selections that contain `u`. -/
def Distribution : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ (u : V) (D : Finset V), #D ≤ 50 →
  ∃ μ : Finset V → ℝ, (∀ S, 0 ≤ μ S) ∧ ∑ S, μ S = 1 ∧ (∀ S, μ S ≠ 0 → u ∈ S ∧ Indep x S) ∧ ∀ v ∈ D, 8666698 / 10000000 * proj (x u) (x v) ≤ ∑ S with v ∈ S, μ S

/-- `B` and `C` are joined if some independent selection with `u` misses exactly these two. -/
def Pair2 {V : Type} (x : V → E) (u : V) (T : Finset (Finset V)) (B C : Finset V) : Prop := B ≠ C ∧ ∃ S, (u ∈ S ∧ Indep x S) ∧ ∀ t, t ∈ miss T S ↔ t = B ∨ t = C

/-- **Sixteen bases off `u`**, if no independent selection with `u` misses at most one of them: every base has a neighbour, and disjoint edges and odd cycles cover at least fourteen of the bases. -/
def Sixteen : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ (u : V) (T : Finset (Finset V)), (∀ t ∈ T, IsB x t ∧ u ∉ t) → #T = 16 → (∀ S, u ∈ S → Indep x S → 2 ≤ #(miss T S)) →
  (∀ B ∈ T, ∃ C, Pair2 x u T B C) ∧ ∃ U ⊆ T, 14 ≤ #U ∧ Covered (Pair2 x u T) U

end FifteenOff
