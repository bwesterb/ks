import SixResidual.Profiles

/-!
# At least six bases remain after deleting a frame: main theorems (math-model 056)

`H : ThreePatterns` is the finite check of section 4 (`Statement.lean`).  It is a hypothesis in this file only;
`Patterns.lean` proves it and states the theorems without `H`.
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior Cutting

namespace SixResidual

section Any
variable {V : Type*} {x : V → E} {T : Finset (Finset V)}

/-- **The theorem.**  `T`: any finite list of bases without a colouring (exactly one 1 is asked only in the listed
bases, at most one on every orthogonal pair).  `e`: any orthonormal frame, present, partly present or absent, listed
or not.  At least six listed bases contain no ray on an axis of the frame. -/
theorem six_residual (H : ThreePatterns) (hT : Realizes x T) (hK : VectorUncolourable x T) {e : Fin 3 → E}
    (he : Orthonormal ℝ e) : 6 ≤ (residual x T e).card :=
  six_of_patterns H hT hK he subset_rfl fun t ht => ⟨t, ht, fun v hv => ⟨v, hv, 1, (one_smul _ _).symm⟩⟩

/-- **The same for different triples of lines**, if vectors of `x` may repeat: a part `R` of the remaining bases that
contains every remaining base as a triple of lines has at least six members. -/
theorem six_residual_lines (H : ThreePatterns) (hT : Realizes x T) (hK : VectorUncolourable x T) {e : Fin 3 → E}
    (he : Orthonormal ℝ e) {R : Finset (Finset V)} (hs : R ⊆ residual x T e)
    (hR : ∀ t ∈ residual x T e, ∃ t' ∈ R, ∀ v' ∈ t', ∃ v ∈ t, OnLine x (x v') v) : 6 ≤ R.card :=
  six_of_patterns H hT hK he hs hR

/-- **What is proved without the finite check**: if fewer than six bases remain, then there are four or five, at least
four of them have three interior rays, and at most one has not. -/
theorem less_than_six (hT : Realizes x T) (hK : VectorUncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e)
    (h : (residual x T e).card < 6) : 4 ≤ (interiorTriples x T e).card ∧
      (interiorTriples x T e).card ≤ (residual x T e).card := by
  classical
  have h1 := interior_triples hT hK he
  dsimp only at h1
  have h2 : (interiorTriples x T e).card ≤ (residual x T e).card :=
    Finset.card_le_card fun t ht => (mem_triples.1 ht).1
  omega

/-- **At least four bases remain**, without the finite check. -/
theorem four_residual (hT : Realizes x T) (hK : VectorUncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e) :
    4 ≤ (residual x T e).card := by
  by_contra h
  have := less_than_six hT hK he (by omega)
  omega

end Any

section Rays
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

lemma sixLeft (H : ThreePatterns) (hT : Realizes x T) (hK : VectorUncolourable x T) : SixLeft x T :=
  fun _ he => six_residual H hT hK he

open Classical in
/-- **Inequality (1)**: `r(a) + r(b) + r(c) ≤ T - 6 + 2 [B listed]` for three nonzero, pairwise orthogonal vectors. -/
theorem main_one (H : ThreePatterns) (hT : Realizes x T) (hK : VectorUncolourable x T) (hx : IsRays x) {p : Fin 3 → E}
    (h0 : ∀ i, p i ≠ 0) (ho : ∀ i j, i ≠ j → ⟪p i, p j⟫_ℝ = 0) :
    mult x T (p 0) + mult x T (p 1) + mult x T (p 2) + 6 ≤ T.card + if Listed x T p then 2 else 0 :=
  inequality_one hT hx (sixLeft H hT hK) h0 ho

/-- (1) for a listed base: the multiplicities of its rays add up to at most `T - 4`. -/
theorem main_listed (H : ThreePatterns) (hT : Realizes x T) (hK : VectorUncolourable x T) (hx : IsRays x)
    {b : Finset V} (hb : b ∈ T) : ∑ v ∈ b, times T v + 4 ≤ T.card := listed_sum hT hx (sixLeft H hT hK) hb

/-- (1) for two orthogonal rays in no common listed base. -/
theorem main_pair (H : ThreePatterns) (hT : Realizes x T) (hK : VectorUncolourable x T) (hx : IsRays x) {v w : V}
    (hvw : ⟪x v, x w⟫_ℝ = 0) (hn : ¬∃ t ∈ T, v ∈ t ∧ w ∈ t) : times T v + times T w + 6 ≤ T.card :=
  pair_le hT hx (sixLeft H hT hK) hvw hn

/-- **The sum of squares**: `∑ r(v)² ≤ T (T - 4)`. -/
theorem main_squares (H : ThreePatterns) (hT : Realizes x T) (hK : VectorUncolourable x T) (hx : IsRays x)
    (S : Finset V) : ∑ v ∈ S, times T v ^ 2 + 4 * T.card ≤ T.card ^ 2 := sum_squares hT hx (sixLeft H hT hK) S

/-- `T = 12`: no listed base has the multiplicities `(3, 3, 3)`; the sum is at most 8. -/
theorem main_twelve_bases (H : ThreePatterns) (hT : Realizes x T) (hK : VectorUncolourable x T) (hx : IsRays x)
    (h : T.card = 12) {b : Finset V} (hb : b ∈ T) : ∑ v ∈ b, times T v ≤ 8 ∧ ¬∀ v ∈ b, times T v = 3 := by
  have h1 := main_listed H hT hK hx hb
  refine ⟨by omega, fun h3 => ?_⟩
  rw [Finset.sum_congr rfl h3, Finset.sum_const, (hT b hb).1] at h1
  simp only [smul_eq_mul] at h1
  omega

/-- `T = 13`: two orthogonal rays in four listed bases each lie in a common listed base. -/
theorem main_thirteen_bases (H : ThreePatterns) (hT : Realizes x T) (hK : VectorUncolourable x T) (hx : IsRays x)
    (h : T.card = 13) {v w : V} (hvw : ⟪x v, x w⟫_ℝ = 0) (hv : times T v = 4) (hw : times T w = 4) :
    ∃ t ∈ T, v ∈ t ∧ w ∈ t := by
  by_contra hn
  have := main_pair H hT hK hx hvw hn
  omega

open Classical in
/-- **For a Kochen-Specker system with all its bases**: deleting the rays of a base leaves at least six bases. -/
theorem main_ks [Fintype V] (H : ThreePatterns) (h : IsKS x) {e : Fin 3 → E} (he : Orthonormal ℝ e) :
    6 ≤ (residual x (allBases x) e).card := six_residual H (ks_system h).1 (ks_system h).2 he

end Rays

end SixResidual
