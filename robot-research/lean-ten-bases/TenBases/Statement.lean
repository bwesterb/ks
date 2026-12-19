import TenBases.Defs

/-!
# A Kochen-Specker system in ℝ³ has at least ten bases: definitions and statements

This file contains only definitions and the statements (as `Prop`s) of the results;
they are proved in `TenBases/Main.lean`
(`TenBases.inequality`, `TenBases.inequality_t0`, `TenBases.ten_bases`).

A system is a finite set `S` of nonzero vectors of `E = ℝ³`, each standing for the ray
it spans.  Nothing below requires unit length.
-/

open MeasureTheory
open scoped InnerProductSpace ENNReal Classical

namespace TenBases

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

/-! ### The theorem -/

/-- **Theorem** (`TenBases.ten_bases`).  A Kochen-Specker system in ℝ³ has at least 10 bases.

No `RaysDistinct` hypothesis: if `S` contains parallel vectors, a base of rays is counted
once for each choice of representatives, so the statement for such `S` follows from (and is
weaker than) the statement for a set of representatives, to which the proof reduces. -/
def TenBasesTheorem : Prop :=
  ∀ S : Finset E, IsKS S → 10 ≤ (bases S).card

/-! ### The inequality `T z + (E' + S2) q ≥ 1` -/

/-- `k_v`: the number of bases through `v`. -/
noncomputable def k (S : Finset E) (v : E) : ℕ := {b ∈ bases S | v ∈ b}.card

/-- `E'`: the number of orthogonal pairs of vectors lying in bases that are not
contained in a common base. -/
noncomputable def E' (S : Finset E) : ℕ :=
  {p ∈ ((bases S).biUnion id).powersetCard 2 | Orth p ∧ ∀ b ∈ bases S, ¬p ⊆ b}.card

/-- `S2`: the sum of `k_v` over the `v` with `k_v ≥ 2`. -/
noncomputable def S2 (S : Finset E) : ℕ := ∑ v ∈ S with 2 ≤ k S v, k S v

/-- The measure hypotheses for threshold `t`: with `x_a(u) = ⟪u,a⟫² / ‖u‖²`,
* `μ {all three x ≤ t} ≤ Z` for every orthonormal frame `a, b, c`;
* `μ {x_a > t and x_b > t} ≤ Q` for all orthonormal `a, b`;
* `μ {x_b ≥ x_a > t} ≤ Q / 2` for all orthonormal `a, b`. -/
def MeasureHyp (μ : Measure E) (t : ℝ) (Z Q : ℝ≥0∞) : Prop :=
  (∀ a b c : E, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → ⟪a, b⟫_ℝ = 0 → ⟪a, c⟫_ℝ = 0 → ⟪b, c⟫_ℝ = 0 →
    μ {u : E | ⟪u, a⟫_ℝ ^ 2 ≤ t * ‖u‖ ^ 2 ∧ ⟪u, b⟫_ℝ ^ 2 ≤ t * ‖u‖ ^ 2 ∧
      ⟪u, c⟫_ℝ ^ 2 ≤ t * ‖u‖ ^ 2} ≤ Z) ∧
  (∀ a b : E, ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫_ℝ = 0 →
    μ {u : E | t * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2 ∧ t * ‖u‖ ^ 2 < ⟪u, b⟫_ℝ ^ 2} ≤ Q) ∧
  (∀ a b : E, ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫_ℝ = 0 →
    2 * μ {u : E | t * ‖u‖ ^ 2 < ⟪u, a⟫_ℝ ^ 2 ∧ ⟪u, a⟫_ℝ ^ 2 ≤ ⟪u, b⟫_ℝ ^ 2} ≤ Q)

/-- **The inequality, parametrised** (`TenBases.inequality`).  For any measure `μ` on ℝ³,
any threshold `t` and any bounds `Z`, `Q` as in `MeasureHyp`, a Kochen-Specker system
satisfies `μ(ℝ³) ≤ T Z + (E' + S2) Q`.  (For a probability measure the left side is 1.
The proof does not need `RaysDistinct`; the write-up's reading is the case where it holds.) -/
def InequalityTheorem : Prop :=
  ∀ (μ : Measure E) (t : ℝ) (Z Q : ℝ≥0∞), MeasureHyp μ t Z Q →
    ∀ S : Finset E, IsKS S →
      μ Set.univ ≤ (bases S).card * Z + (E' S + S2 S : ℕ) * Q

/-- **The counting bound** (`TenBases.counting`): `E' + S2 ≤ C(T,2) + ⌊3T/2⌋`. -/
def CountingTheorem : Prop :=
  ∀ S : Finset E, (∀ v ∈ S, v ≠ 0) → RaysDistinct S →
    E' S + S2 S ≤ ((bases S).card).choose 2 + 3 * (bases S).card / 2

/-- **The parametrised theorem** (`TenBases.ten_bases_of_measureHyp`): if the measure
hypotheses hold with `9 Z + 49 Q < μ(ℝ³)`, every Kochen-Specker system has at least 10 bases. -/
def ParametrisedTheorem : Prop :=
  ∀ (μ : Measure E) (t : ℝ) (Z Q : ℝ≥0∞), MeasureHyp μ t Z Q → 9 * Z + 49 * Q < μ Set.univ →
    ∀ S : Finset E, IsKS S → 10 ≤ (bases S).card

/-- **The measure hypotheses hold** (`TenBases.measureHyp_t0`) for Lebesgue measure on the unit
ball (total mass `4π/3`), `t = 607/1250`, and the constants `Z0`, `Q0` of `Defs.lean`,
which satisfy `9 Z0 + 49 Q0 < 4π/3`. -/
def MeasureTheorem : Prop :=
  MeasureHyp ballMeasure t0 (ENNReal.ofReal Z0) (ENNReal.ofReal Q0) ∧
    ballMeasure Set.univ = ENNReal.ofReal (4 / 3 * Real.pi) ∧
    9 * Z0 + 49 * Q0 < 4 / 3 * Real.pi

/-- **The inequality at `t = 607/1250`** (`TenBases.inequality_t0`), in real numbers and
normalised to total mass 1: with `z = Z0 / (4π/3) ≈ 0.09696` and `q = Q0 / (4π/3) ≈ 0.0021356`
(upper bounds for the `z(t)`, `q(t)` of the write-up), `T z + (E' + S2) q ≥ 1`. -/
def InequalityT0Theorem : Prop :=
  ∀ S : Finset E, IsKS S →
    1 ≤ (bases S).card * (Z0 / (4 / 3 * Real.pi)) + (E' S + S2 S : ℕ) * (Q0 / (4 / 3 * Real.pi))

/-! ### Lower bounds on `E' + S2` for a given number of bases -/

/-- **Ten bases** (`TenBases.lower_bound_ten`): a Kochen-Specker system with exactly 10 bases
has `E' + S2 ≥ 39`.  (From the inequality at `t = 8/17`; no `RaysDistinct` needed.) -/
def LowerBoundTenTheorem : Prop :=
  ∀ S : Finset E, IsKS S → (bases S).card = 10 → 39 ≤ E' S + S2 S

/-- **11 to 17 bases** (`TenBases.lower_bound_table`).  The write-up's table has
31, 27, 24, 22, 21, 20, 19; the entries for 12, 15, 16, 17 bases proved here are one less. -/
def LowerBoundTableTheorem : Prop :=
  ∀ S : Finset E, IsKS S →
    ((bases S).card = 11 → 31 ≤ E' S + S2 S) ∧
    ((bases S).card = 12 → 26 ≤ E' S + S2 S) ∧
    ((bases S).card = 13 → 24 ≤ E' S + S2 S) ∧
    ((bases S).card = 14 → 22 ≤ E' S + S2 S) ∧
    ((bases S).card = 15 → 20 ≤ E' S + S2 S) ∧
    ((bases S).card = 16 → 19 ≤ E' S + S2 S) ∧
    ((bases S).card = 17 → 18 ≤ E' S + S2 S)

end TenBases
