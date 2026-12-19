import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-!
# A symmetric Kochen-Specker system in ℝ³ gives a graph automorphism of prime order
# with few fixed vertices: definitions and statement

This file contains only definitions and the statement (as a `Prop`); it is proved in
`Symmetry/Main.lean` (`KSSym.symmetryReduction`).

A system is a finite set `S` of nonzero vectors of `E = ℝ³`, each standing for the ray
it spans.  The definitions `Orth`, `bases`, `IsColouring`, `IsKS`, `RaysDistinct` are
copied verbatim from `lean-ten-bases/TenBases/Statement.lean`.
-/

open scoped InnerProductSpace Classical

namespace KSSym

/-- Euclidean 3-space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The vectors of `b` are pairwise orthogonal. -/
def Orth (b : Finset E) : Prop :=
  ∀ v ∈ b, ∀ w ∈ b, v ≠ w → ⟪v, w⟫_ℝ = 0

/-- The bases of `S`: its subsets of three pairwise orthogonal vectors. -/
noncomputable def bases (S : Finset E) : Finset (Finset E) :=
  {b ∈ S.powerset | b.card = 3 ∧ Orth b}

/-- `f` is a 010-colouring of `S`: no two orthogonal vectors of `S` both have colour 1,
and every base has a vector of colour 1 (hence exactly one). -/
def IsColouring (S : Finset E) (f : E → Bool) : Prop :=
  (∀ v ∈ S, ∀ w ∈ S, ⟪v, w⟫_ℝ = 0 → ¬(f v = true ∧ f w = true)) ∧
  (∀ b ∈ bases S, ∃ v ∈ b, f v = true)

/-- `S` is a Kochen-Specker system: it consists of nonzero vectors and has no 010-colouring. -/
def IsKS (S : Finset E) : Prop :=
  (∀ v ∈ S, v ≠ 0) ∧ ¬∃ f : E → Bool, IsColouring S f

/-- Distinct vectors of `S` span distinct rays. -/
def RaysDistinct (S : Finset E) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, ∀ r : ℝ, w = r • v → w = v

/-- The degree of `v` in the orthogonality graph of `S`. -/
noncomputable def deg (S : Finset E) (v : E) : ℕ := {w ∈ S | ⟪v, w⟫_ℝ = 0}.card

/-- Every vector of `S` is orthogonal to at least three others and lies in a base. -/
def Reduced (S : Finset E) : Prop :=
  ∀ v ∈ S, 3 ≤ deg S v ∧ ∃ b ∈ bases S, v ∈ b

/-- The orthogonal map `g` is a symmetry of `S`: it maps every ray of `S` to a ray of `S`
and does not map every ray of `S` to itself. -/
def IsSymmetry (g : E ≃ₗᵢ[ℝ] E) (S : Finset E) : Prop :=
  (∀ v ∈ S, ∃ w ∈ S, ∃ r : ℝ, g v = r • w) ∧ ∃ v ∈ S, ∀ r : ℝ, g v ≠ r • v

/-- The number of vectors of `S` fixed by the permutation `σ`. -/
noncomputable def numFixed {S : Finset E} (σ : Equiv.Perm S) : ℕ :=
  (Finset.univ.filter fun v : S => σ v = v).card

/-- **Theorem** (`KSSym.symmetryReduction`).  Let `S` be a Kochen-Specker system with
distinct rays and `g` a symmetry of it.  Then there are a Kochen-Specker subsystem `S'` in
which every vector has degree at least 3 and lies in a base, a prime `p`, and a
permutation `σ` of `S'` such that
* `σ` has order `p`;
* `σ` is the action on the rays of `S'` of a power of `g`;
* `σ` preserves orthogonality and non-orthogonality;
* a vector not fixed by `σ` is fixed by `σ ^ k` only if `p ∣ k` (its orbit has size `p`);
* the number `F` of fixed vectors satisfies `|S'| ≡ F (mod p)`;
* `F ≤ 1` if `p` is odd, and `3 F ≤ |S'| + 2` if `p = 2`. -/
def SymmetryReduction : Prop :=
  ∀ (S : Finset E) (g : E ≃ₗᵢ[ℝ] E), IsKS S → RaysDistinct S → IsSymmetry g S →
    ∃ S' ⊆ S, IsKS S' ∧ Reduced S' ∧ ∃ (p : ℕ) (σ : Equiv.Perm S'),
      p.Prime ∧ orderOf σ = p ∧
      (∃ k : ℕ, ∀ v : S', ∃ r : ℝ, (g ^ k) (v : E) = r • (σ v : E)) ∧
      (∀ v w : S', ⟪(σ v : E), (σ w : E)⟫_ℝ = 0 ↔ ⟪(v : E), (w : E)⟫_ℝ = 0) ∧
      (∀ (v : S') (k : ℕ), (σ ^ k) v = v → σ v = v ∨ p ∣ k) ∧
      S'.card ≡ numFixed σ [MOD p] ∧
      (p ≠ 2 → numFixed σ ≤ 1) ∧
      (p = 2 → 3 * numFixed σ ≤ S'.card + 2)

end KSSym
