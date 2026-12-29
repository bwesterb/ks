import Exchange.General
import Exchange.Examples

/-! Controls for `General.lean`. -/

open scoped InnerProductSpace
open TriangleRules

namespace Exchange.General

/-- Five triples through the point 0 and six loose ones: 11 triples on 29 points.  So 5 in
`star_29` is the best that counting gives. -/
def famStar : Finset (Finset (Fin 29)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {0, 7, 8}, {0, 9, 10}, {11, 12, 13}, {14, 15, 16},
    {17, 18, 19}, {20, 21, 22}, {23, 24, 25}, {26, 27, 28}}

theorem star_sharp : (∀ v, ∃ t ∈ famStar, v ∈ t) ∧ famStar.card = 11 ∧ deg famStar 0 = 5 ∧
    (loose famStar).card = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The hypotheses of `linked_space` and `lemmaH_space` hold for every Kochen-Specker system, with
`T` its bases; so for the 31 rays of Conway and Kochen (`Examples.ck_isKS`). -/
theorem ks_hyp {V : Type} {x : V → E} (h : IsKS x) :
    let T : Set (Set V) := {s | ∃ t : Finset V, IsBase x t ∧ s = t}
    (∀ t ∈ T, ∀ v ∈ t, ∀ w ∈ t, v ≠ w → ⟪x v, x w⟫_ℝ = 0) ∧
    ∀ e : Set V, (∀ v ∈ e, ∀ w ∈ e, v ≠ w → ⟪x v, x w⟫_ℝ ≠ 0) → ∃ t ∈ T, ∀ v ∈ t, v ∉ e := by
  refine ⟨?_, fun e he => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩ v hv w hw hne
    exact (ht.isClique hv hw hne).2
  · obtain ⟨t, ht, hm⟩ := ks_miss h e he
    exact ⟨_, ⟨t, ht, rfl⟩, hm⟩

/-- 45 degrees is the largest angle: with "at most 45" in place of "less than 45" two orthogonal
rays can both be near `p`. -/
theorem angle_sharp : ∃ p a b : E, p ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ ⟪a, b⟫_ℝ = 0 ∧
    ‖p‖ ^ 2 * ‖a‖ ^ 2 ≤ 2 * ⟪p, a⟫_ℝ ^ 2 ∧ ‖p‖ ^ 2 * ‖b‖ ^ 2 ≤ 2 * ⟪p, b⟫_ℝ ^ 2 := by
  have h := Examples.ck_wrongOnlyAt
  obtain ⟨p, hp, h1, h2⟩ := bisector (Examples.ck_isKS.ne_zero 8) (Examples.ck_isKS.ne_zero 6) h.orth
  exact ⟨p, _, _, hp, Examples.ck_isKS.ne_zero 8, Examples.ck_isKS.ne_zero 6, h.orth, h1.ge, h2.ge⟩

end Exchange.General
