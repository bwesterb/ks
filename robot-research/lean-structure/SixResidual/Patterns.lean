import SixResidual.World
import SixResidual.SearchSide
import SixResidual.SearchTriple
import SixResidual.Examples

/-!
# The finite check of section 4 is proved, and the main theorems without a hypothesis
-/

open TriangleRules TwelveInterior Cutting
open scoped InnerProductSpace

namespace SixResidual
open SixSearch

/-- **The finite check of section 4.** -/
theorem threePatterns : ThreePatterns := by
  intro A B C D hA hB hC hD
  have tail3 : ∀ k, 15 ≤ k → oc P3.C k = 0 := fun k hk => by
    show ((P3.C >>> (2 * k)) &&& 3) = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le (show P3.C < 2 ^ 30 by decide)
      (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
  have tail2 : ∀ k, 14 ≤ k → oc P2.C k = 0 := fun k hk => by
    show ((P2.C >>> (2 * k)) &&& 3) = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le (show P2.C < 2 ^ 28 by decide)
      (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
  have five : ∀ F, Word 0 1 2 F → Selectable ![A, B, C, D, F] := by
    intro F hF
    by_contra h
    refine triple.none _ (world_of_family P3 rfl tail3 _ ?_ ?_ (fun e => absurd e (by decide)) h)
    · intro k; fin_cases k
      exacts [hA.1, hB.1, hC.1, hD.1, hF.1]
    · intro k hk
      change k < 15 at hk
      interval_cases k
      exacts [⟨0, rfl, hA.2.1⟩, ⟨1, rfl, hA.2.2.1⟩, ⟨2, rfl, hA.2.2.2⟩, ⟨0, rfl, hB.2.1⟩, ⟨1, rfl, hB.2.2.1⟩,
        ⟨3, rfl, hB.2.2.2⟩, ⟨0, rfl, hC.2.1⟩, ⟨2, rfl, hC.2.2.1⟩, ⟨3, rfl, hC.2.2.2⟩, ⟨1, rfl, hD.2.1⟩, ⟨2, rfl, hD.2.2.1⟩,
        ⟨3, rfl, hD.2.2.2⟩, ⟨0, rfl, hF.2.1⟩, ⟨1, rfl, hF.2.2.1⟩, ⟨2, rfl, hF.2.2.2⟩]
  refine ⟨Examples.duplicate_pattern (five A hA), fun F hF => ?_, five⟩
  by_contra h
  refine side.none _ (world_of_family P2 rfl tail2 _ ?_ ?_ (fun _ => ⟨hF.2.2.2.1, fun i hi => ?_, by decide⟩) h)
  · intro k; fin_cases k
    exacts [hA.1, hB.1, hC.1, hD.1, hF.1]
  · intro k hk
    change k < 14 at hk
    interval_cases k
    exacts [⟨0, rfl, hA.2.1⟩, ⟨1, rfl, hA.2.2.1⟩, ⟨2, rfl, hA.2.2.2⟩, ⟨0, rfl, hB.2.1⟩, ⟨1, rfl, hB.2.2.1⟩,
      ⟨3, rfl, hB.2.2.2⟩, ⟨0, rfl, hC.2.1⟩, ⟨2, rfl, hC.2.2.1⟩, ⟨3, rfl, hC.2.2.2⟩, ⟨1, rfl, hD.2.1⟩, ⟨2, rfl, hD.2.2.1⟩,
      ⟨3, rfl, hD.2.2.2⟩, ⟨0, rfl, hF.2.1⟩, ⟨1, rfl, hF.2.2.1⟩]
  · fin_cases i
    exacts [absurd rfl hi, hF.2.2.2.2.1, hF.2.2.2.2.2]

/-! ### The theorems of `Main.lean` without the hypothesis -/

section Any
variable {V : Type*} {x : V → E} {T : Finset (Finset V)}

/-- **The theorem of 056.**  `T`: any finite list of bases without a colouring.  `e`: any orthonormal frame, present,
partly present or absent, listed or not.  At least six listed bases contain no ray on an axis of the frame. -/
theorem at_least_six (hT : Realizes x T) (hK : VectorUncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e) :
    6 ≤ (residual x T e).card := six_residual threePatterns hT hK he

/-- The same for different triples of lines, if vectors of `x` may repeat. -/
theorem at_least_six_lines (hT : Realizes x T) (hK : VectorUncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e)
    {R : Finset (Finset V)} (hs : R ⊆ residual x T e)
    (hR : ∀ t ∈ residual x T e, ∃ t' ∈ R, ∀ v' ∈ t', ∃ v ∈ t, OnLine x (x v') v) : 6 ≤ R.card :=
  six_residual_lines threePatterns hT hK he hs hR
end Any

section Rays
variable {V : Type} {x : V → E} {T : Finset (Finset V)} (hT : Realizes x T) (hK : VectorUncolourable x T)
include hT hK

open Classical in
/-- **Inequality (1).** -/
theorem frame_multiplicities (hx : IsRays x) {p : Fin 3 → E} (h0 : ∀ i, p i ≠ 0)
    (ho : ∀ i j, i ≠ j → ⟪p i, p j⟫_ℝ = 0) :
    mult x T (p 0) + mult x T (p 1) + mult x T (p 2) + 6 ≤ T.card + if Listed x T p then 2 else 0 :=
  main_one threePatterns hT hK hx h0 ho

/-- A listed base: sum of the multiplicities at most `T - 4`. -/
theorem listed_multiplicities (hx : IsRays x) {b : Finset V} (hb : b ∈ T) : ∑ v ∈ b, times T v + 4 ≤ T.card :=
  main_listed threePatterns hT hK hx hb

/-- Two orthogonal rays in no common listed base: at most `T - 6`. -/
theorem pair_multiplicities (hx : IsRays x) {v w : V} (hvw : ⟪x v, x w⟫_ℝ = 0) (hn : ¬∃ t ∈ T, v ∈ t ∧ w ∈ t) :
    times T v + times T w + 6 ≤ T.card := main_pair threePatterns hT hK hx hvw hn

/-- **The sum of squares** is at most `T (T - 4)`. -/
theorem square_multiplicities (hx : IsRays x) (S : Finset V) : ∑ v ∈ S, times T v ^ 2 + 4 * T.card ≤ T.card ^ 2 :=
  main_squares threePatterns hT hK hx S

/-- `T = 12`. -/
theorem twelve_bases (hx : IsRays x) (h : T.card = 12) {b : Finset V} (hb : b ∈ T) :
    ∑ v ∈ b, times T v ≤ 8 ∧ ¬∀ v ∈ b, times T v = 3 := main_twelve_bases threePatterns hT hK hx h hb

/-- `T = 13`. -/
theorem thirteen_bases (hx : IsRays x) (h : T.card = 13) {v w : V} (hvw : ⟪x v, x w⟫_ℝ = 0) (hv : times T v = 4)
    (hw : times T w = 4) : ∃ t ∈ T, v ∈ t ∧ w ∈ t := main_thirteen_bases threePatterns hT hK hx h hvw hv hw
end Rays

open Classical in
/-- For a Kochen-Specker system with all its bases. -/
theorem ks_at_least_six {V : Type} [Fintype V] {x : V → E} (h : IsKS x) {e : Fin 3 → E} (he : Orthonormal ℝ e) :
    6 ≤ (residual x (allBases x) e).card := main_ks threePatterns h he

end SixResidual
