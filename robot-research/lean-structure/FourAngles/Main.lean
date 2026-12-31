import FourAngles.Sharp
import FourAngles.Partition

/-!
# The sharp angle for four contacts at two bases: main theorems (math-model 057zzq)

* `four_angles` (`Angle.lean`): the theorem; `sharp` (`Sharp.lean`): the bound cannot be improved; `sharp_angle` below: both together;
* `family`, `sum_squares` (`Family.lean`): the inequalities of section 1; `no_cap_thirty`: the cap of 30 degrees;
* `single_base_test`, `forced_triple`, `forced_cap` (`Cap.lean`): section 5; `exceptional_pair`, `exceptional_cap` (`Partition.lean`).
-/

open scoped InnerProductSpace
open TriangleRules ThreeSquares

namespace FourAngles

/-- Four different unit rays with contacts at two bases, `x ⟂ y`, exist with all six overlaps at least `k`. -/
def Possible (k : ℝ) : Prop := ∃ (p q s t : E) (f g : Fin 3 → E), TwoBases p q s t f g ∧ (‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ‖s‖ = 1 ∧ ‖t‖ = 1) ∧
  (Different p q ∧ Different p s ∧ Different p t ∧ Different q s ∧ Different q t ∧ Different s t) ∧
  k ≤ |⟪p, q⟫_ℝ| ∧ k ≤ |⟪p, s⟫_ℝ| ∧ k ≤ |⟪p, t⟫_ℝ| ∧ k ≤ |⟪q, s⟫_ℝ| ∧ k ≤ |⟪q, t⟫_ℝ| ∧ k ≤ |⟪s, t⟫_ℝ|

/-- **`μ` is the supremum of the smallest overlap, and it is not attained.** -/
theorem sharp_angle {m : ℝ} (hm : IsMu m) : IsLUB {k | Possible k} m ∧ ¬Possible m := by
  have no : ¬Possible m := by
    rintro ⟨p, q, s, t, f, g, h, ⟨n1, n2, n3, n4⟩, ⟨d1, d2, d3, d4, d5, d6⟩, h1, h2, h3, h4, h5, h6⟩
    rcases four_angles hm h n1 n2 n3 n4 d1 d2 d3 d4 d5 d6 with e | e | e | e | e | e <;> linarith
  refine ⟨⟨fun k hk => ?_, fun u hu => ?_⟩, no⟩
  · by_contra hn
    obtain ⟨p, q, s, t, f, g, h, n, d, h1, h2, h3, h4, h5, h6⟩ := hk
    have := (not_le.1 hn).le
    exact no ⟨p, q, s, t, f, g, h, n, d, this.trans h1, this.trans h2, this.trans h3, this.trans h4, this.trans h5, this.trans h6⟩
  · refine le_of_forall_lt fun k hk => ?_
    obtain ⟨k', h1, h2⟩ := exists_between hk
    obtain ⟨p, q, s, t, f, g, h, n, d, a1, a2, a3, a4, a5, a6⟩ := sharp hm h2
    exact h1.trans_le (hu ⟨p, q, s, t, f, g, h, n, d, a1.le, a2.le, a3.le, a4.le, a5.le, a6.le⟩)

end FourAngles
