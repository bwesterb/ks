import LensEstimate.Cases

/-! # 057z: main theorems.  Hypotheses only where they are written: `LocalNumbers` (inequalities between real functions, what `lens.cpp` calculates)
and `SharingCase` (cited from 057y).  `LocalBound` and `LocalTable`, the inequality (5) for rays, follow from `LocalNumbers`. -/

open MeasureTheory
open scoped InnerProductSpace
open TriangleRules Classical

namespace LensEstimate

/-- **The lens lemma (1)**: `(2 - g(R))₊ ≤ 85 Pr[K(A) ∩ K(B)]`, `sin ρ = 13/80`.  No hypothesis. -/
theorem lens_lemma : LensLemma 85 (13 / 80) 2 := lens

/-- **The lens lemma, general form**: any factor, any radius with `sin² ρ ≤ 1/3`, any level up to `35/16`, from an inequality for one
real variable.  No hypothesis. -/
theorem lens_lemma_general {L r G : ℝ} (L0 : 0 ≤ L) (r0 : 0 < r) (hr : r ^ 2 ≤ 1 / 3) (hG : G ≤ 35 / 16) (hN : LensNumbers L r G) :
    LensLemma L r G := fun a b ha hb => by
  have := lens_of_numbers L0 r0 hr hG hN ha hb
  rw [gg_eq] at this; exact this

/-- **Inequality (3)**, no hypothesis. -/
theorem ineq_three : InequalityThree := inequality_three

/-- **Inequality (4)**, no hypothesis. -/
theorem ineq_four : InequalityFour := inequality_four

/-- **At least 38 contacts, eleven disjoint bases**, from the local bound (5). -/
theorem disjoint_case : LocalBound → DisjointCase := disjointCase

/-- **At least 38 contacts for eleven real bases**, from (5) and the cited case with a shared ray. -/
theorem thirty_eight : LocalBound → SharingCase → ThirtyEight := thirtyEight

/-- **Exactly 38 contacts**, from (5) and three rows of the table. -/
theorem exactly_38 : LocalTable → Exactly38 := exactly38

/-! ### Section 4, and the local bound from numbers -/

/-- **Inequality (6)**, integrated over the height, for one quarter: any marks, any radius, any valid window and radii.  No hypothesis. -/
theorem missed_cap_quarter {ρ : ℝ} {H r s : ℝ → ℝ} (R : Radii ρ H r s) {a b c : E} (F : Polygon.Frame a b c) {n₁ n₂ : ℝ → E} {xs : List ℝ}
    (hx : ∀ x ∈ xs, 0 < x ∧ x < Real.pi / 2) (N : ∀ x ∈ xs, Polygon.Frame (Mates.at' b c x) (n₁ x) (n₂ x)) :
    PatternRule.dir (EvQ ρ a b c n₁ n₂ xs) ≤
      ENNReal.ofReal (1 / (2 * Real.pi)) * ∫⁻ t in Set.Ioo (0:ℝ) 1, ENNReal.ofReal (six H r s xs t) := quarter_cap R F hx N

/-- The window and the radii of the text are valid.  No hypothesis. -/
theorem text_radii (ρ : ℝ) : Radii ρ (H0 ρ) r0 s0 := radii_exact ρ

/-- **The local bound (5) and the rows of the table, from the numbers.** -/
theorem local_from_numbers : LocalNumbers → LocalTable := local_of_numbers

/-- **At least 38 contacts, eleven disjoint bases**, from the numbers alone. -/
theorem disjoint_case_numbers (H : LocalNumbers) : DisjointCase := disjointCase (local_of_numbers H).1

/-- **At least 38 contacts for eleven real bases**, from the numbers and the cited case with a shared ray. -/
theorem thirty_eight_numbers (H : LocalNumbers) (S : SharingCase) : ThirtyEight := thirtyEight (local_of_numbers H).1 S

/-- **Exactly 38 contacts**, from the numbers alone. -/
theorem exactly_38_numbers (H : LocalNumbers) : Exactly38 := exactly38 (local_of_numbers H)

end LensEstimate
