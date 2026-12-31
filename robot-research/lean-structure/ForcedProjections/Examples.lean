import ForcedProjections.Projections
import ForcedProjections.Pairings
import ForcedProjections.Avoid

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles

namespace ForcedProjections.Examples

/-- The three numbers for `(1,b), (1,-b), (1,g), (1,-g)`. -/
theorem roots {b g c : ℝ} (g0 : 0 < g) (gb : g < b) (b1 : b < 1) (c0 : 0 ≤ c) (hc : c ^ 2 = (1 - b ^ 2) * (1 - g ^ 2)) :
    root !₂[1, b, 0] !₂[1, -b, 0] !₂[1, g, 0] !₂[1, -g, 0] = c ∧ root !₂[1, b, 0] !₂[1, g, 0] !₂[1, -b, 0] !₂[1, -g, 0] = 1 + b * g ∧
      root !₂[1, b, 0] !₂[1, -g, 0] !₂[1, -b, 0] !₂[1, g, 0] = 1 - b * g := by
  have k1 : b * g < 1 := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> rw [root, in3, in3]
  · rw [show (1 * 1 + b * -b + 0 * 0) * (1 * 1 + g * -g + 0 * 0) = c ^ 2 by rw [hc]; ring]; exact Real.sqrt_sq c0
  · rw [show (1 * 1 + b * g + 0 * 0) * (1 * 1 + -b * -g + 0 * 0) = (1 + b * g) ^ 2 by ring]; exact Real.sqrt_sq (by nlinarith)
  · rw [show (1 * 1 + b * -g + 0 * 0) * (1 * 1 + -b * g + 0 * 0) = (1 - b * g) ^ 2 by ring]; exact Real.sqrt_sq (by linarith)

/-- **Equality occurs** (rational rays `(5,±4,0), (5,±3,0)`), so `equality_two` is about something; and there only the best pairing works:
"extremes together" blocks two bases, `(p,t), (q,s)` does not. -/
theorem equality_ex : ∃ p q s t : E, Four p q s t ∧ 2 * root p q s t = |root p s q t - root p t q s| ∧ Blocks p q s t ∧ ¬Blocks p t q s := by
  have H := four_ex (b := 4 / 5) (g := 3 / 5) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨e1, e2, e3⟩ := roots (b := 4 / 5) (g := 3 / 5) (c := 12 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : 2 * root !₂[1, (4 / 5 : ℝ), 0] !₂[1, -(4 / 5 : ℝ), 0] !₂[1, (3 / 5 : ℝ), 0] !₂[1, -(3 / 5 : ℝ), 0] = |root !₂[1, (4 / 5 : ℝ), 0] !₂[1, (3 / 5 : ℝ), 0]
      !₂[1, -(4 / 5 : ℝ), 0] !₂[1, -(3 / 5 : ℝ), 0] - root !₂[1, (4 / 5 : ℝ), 0] !₂[1, -(3 / 5 : ℝ), 0] !₂[1, -(4 / 5 : ℝ), 0] !₂[1, (3 / 5 : ℝ), 0]| := by
    rw [e1, e2, e3, abs_of_nonneg (by norm_num)]; norm_num
  refine ⟨_, _, _, _, H, e, (blocks_iff H).2 e.le, fun B => ?_⟩
  have := (blocks_iff H.third).1 B
  rw [e3, root, real_inner_comm !₂[1, (3 / 5 : ℝ), 0], ← root, e1, root, real_inner_comm !₂[1, -(4 / 5 : ℝ), 0] !₂[1, -(3 / 5 : ℝ), 0], ← root, e2,
    abs_of_nonpos (by norm_num)] at this
  norm_num at this

/-- **Strict inequality occurs.** -/
theorem strict_ex : ∃ p q s t : E, Four p q s t ∧ 2 * root p q s t < |root p s q t - root p t q s| := by
  have H := four_ex (b := 9 / 10) (g := 8 / 10) (by norm_num) (by norm_num) (by norm_num)
  have h2 : √(0.19 * 0.36 : ℝ) ^ 2 = 0.19 * 0.36 := Real.sq_sqrt (by norm_num)
  obtain ⟨e1, e2, e3⟩ := roots (b := 9 / 10) (g := 8 / 10) (c := √(0.19 * 0.36)) (by norm_num) (by norm_num) (by norm_num) (Real.sqrt_nonneg _)
    (by rw [h2]; norm_num)
  refine ⟨_, _, _, _, H, ?_⟩
  rw [e1, e2, e3, abs_of_nonneg (by norm_num)]
  nlinarith [Real.sqrt_nonneg (0.19 * 0.36 : ℝ)]

/-- **The condition can fail**: four different coplanar rays, positive inner products, no two such bases. -/
theorem fails_ex : ∃ p q s t : E, Four p q s t ∧ ¬Blocks p q s t :=
  ⟨_, _, _, _, four_ex (b := 1 / 2) (g := 1 / 4) (by norm_num) (by norm_num) (by norm_num), fun h => by
    have := (four_ex_iff (by norm_num) (by norm_num) (by norm_num)).1 h
    norm_num at this⟩

/-- **Coplanar is needed** in `coplanar_third`: `(2,1,±1), (1,2,±1)` block two bases, and all six cosines are at least `1/2`. -/
theorem needs_coplanar : ∃ p q s t : E, Blocks p q s t ∧ (Different p q ∧ Different p s ∧ Different p t ∧ Different q s ∧ Different q t ∧
    Different s t) ∧ ⟪p, p⟫_ℝ = 6 ∧ ⟪q, q⟫_ℝ = 6 ∧ ⟪s, s⟫_ℝ = 6 ∧ ⟪t, t⟫_ℝ = 6 ∧ 3 ≤ ⟪p, q⟫_ℝ ∧ 3 ≤ ⟪s, t⟫_ℝ ∧ 3 ≤ ⟪p, s⟫_ℝ ∧ 3 ≤ ⟪p, t⟫_ℝ ∧
    3 ≤ ⟪q, s⟫_ℝ ∧ 3 ≤ ⟪q, t⟫_ℝ := by
  refine ⟨_, _, _, _, ⟨_, _, FourAngles.Examples.bases_ex⟩, ⟨diff3 ?_, diff3 ?_, diff3 ?_, diff3 ?_, diff3 ?_, diff3 ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  iterate 6 (intro r h1 h2 h3; linarith)
  all_goals rw [in3]; norm_num

end ForcedProjections.Examples
