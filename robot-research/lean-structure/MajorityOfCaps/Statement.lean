import FifteenOff.Main

/-!
# All colourings by majority of ordinary caps (math-model 109b, section 1): statements

Regions are sets of vectors of Euclidean 3-space `E`; a ray is a nonzero vector, and every region below depends only on its line. -/

open scoped InnerProductSpace
open TriangleRules Finset

namespace MajorityOfCaps

/-- The open cap of 45 degrees about `p`: `|p·y| > 1/√2` for unit vectors. -/
def cap (p : E) : Set E := {y | ‖p‖ ^ 2 * ‖y‖ ^ 2 < 2 * ⟪p, y⟫_ℝ ^ 2}

/-- The points in at least two of three regions. -/
def maj (A B C : Set E) : Set E := {y | y ∈ A ∧ y ∈ B ∨ y ∈ B ∧ y ∈ C ∨ y ∈ C ∧ y ∈ A}

/-- **The regions after at most `k` rounds.** -/
inductive Region : ℕ → Set E → Prop
  | cap (p : E) (h : p ≠ 0) : Region 0 (cap p)
  | maj (k : ℕ) (A B C : Set E) (a : Region k A) (b : Region k B) (c : Region k C) : Region (k + 1) (maj A B C)

/-- The number of prescriptions that `k` rounds can meet. -/
def reach : ℕ → ℕ
  | 0 => 2
  | k + 1 => 3 * reach k / 2

/-- **Every region avoids right angles** in the whole projective plane. -/
def Safe : Prop := ∀ k R, Region k R → ∀ y z : E, y ∈ R → z ∈ R → ⟪y, z⟫_ℝ ≠ 0

/-- **Any `reach k` prescriptions**: the ones `S` are independent, `D` are the rays with a prescribed value. -/
def Prescriptions : Prop := ∀ (V : Type) (x : V → E), BowTies.IsRays x → ∀ S : Finset V, FifteenOff.Indep x S → ∀ (k : ℕ) (D : Finset V), #D ≤ reach k → ∃ R, Region k R ∧ ∀ v ∈ D, x v ∈ R ↔ v ∈ S

/-- **The theorem**: on a finite set of rays the traces of the regions are exactly the independent sets. -/
def Traces : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ S : Finset V, FifteenOff.Indep x S ↔ ∃ k R, Region k R ∧ ∀ v, x v ∈ R ↔ v ∈ S

/-- For a maximal independent set only the ones count. -/
def Maximal : Prop := ∀ (V : Type) [Fintype V] (x : V → E), BowTies.IsRays x → ∀ S : Finset V, FifteenOff.Indep x S → (∀ v ∉ S, ∃ s ∈ S, ⟪x s, x v⟫_ℝ = 0) → ∀ k, #S ≤ reach k → ∃ R, Region k R ∧ ∀ v, x v ∈ R ↔ v ∈ S

end MajorityOfCaps
