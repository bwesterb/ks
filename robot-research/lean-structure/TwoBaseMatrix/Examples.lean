import TwoBaseMatrix.Main
import FourAngles.Examples

/-! # Controls -/

open scoped InnerProductSpace Matrix
open TriangleRules ThreeSquares FourAngles ForcedProjections

namespace TwoBaseMatrix.Examples

/-- **`|Y - Z| ≥ 2X` is not necessary without coplanarity, and (3) is really stronger**: `(2,1,±1), (1,2,±1)` block two bases with `X = 4`,
`Y = 5`, `Z = 3`; and (3) holds for them (with equality). -/
theorem scalar_stronger : ∃ p q s t : E, Oriented p q s t ∧ Blocks p q s t ∧ (root p q s t = 4 ∧ root p s q t = 5 ∧ root p t q s = 3) ∧
    root p s q t + root p t q s = 1 * ((root p s q t ^ 2 - root p t q s ^ 2) / (2 * root p q s t)) + √(root p s q t * root p t q s) * |D p q s t 1| := by
  have sq : ∀ {a b : ℝ}, 0 ≤ b → a = b ^ 2 → √a = b := fun hb h => by rw [h]; exact Real.sqrt_sq hb
  have e1 : root !₂[2, 1, 1] !₂[2, 1, -1] !₂[1, 2, 1] !₂[1, 2, -1] = 4 := by rw [root, in3, in3]; exact sq (by norm_num) (by norm_num)
  have e2 : root !₂[2, 1, 1] !₂[1, 2, 1] !₂[2, 1, -1] !₂[1, 2, -1] = 5 := by rw [root, in3, in3]; exact sq (by norm_num) (by norm_num)
  have e3 : root !₂[2, 1, 1] !₂[1, 2, -1] !₂[2, 1, -1] !₂[1, 2, 1] = 3 := by rw [root, in3, in3]; exact sq (by norm_num) (by norm_num)
  refine ⟨_, _, _, _, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, diff3 ?_, diff3 ?_⟩, ⟨_, _, FourAngles.Examples.bases_ex⟩, ⟨e1, e2, e3⟩, ?_⟩
  iterate 6 (rw [in3]; norm_num)
  iterate 2 (intro r h1 h2 h3; linarith)
  have w : √(60 : ℝ) = 2 * √15 := by
    rw [show (60 : ℝ) = 2 ^ 2 * 15 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have w0 : 0 < √(15 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have d : D !₂[2, 1, 1] !₂[2, 1, -1] !₂[1, 2, 1] !₂[1, 2, -1] 1 = -(6 / √15) := by
    have r1 : r !₂[2, 1, 1] !₂[1, 2, 1] !₂[1, 2, -1] = -6 / (2 * √60) := by
      rw [r, in3, in3, in3, vol, Matrix.det_fin_three]; norm_num
    have r2 : r !₂[2, 1, -1] !₂[1, 2, 1] !₂[1, 2, -1] = -6 / (2 * √60) := by
      rw [r, in3, in3, in3, vol, Matrix.det_fin_three]; norm_num
    have r3 : r !₂[2, 1, 1] !₂[2, 1, -1] !₂[1, 2, 1] = 6 / (2 * √60) := by
      rw [r, in3, in3, in3, vol, Matrix.det_fin_three]; norm_num
    have r4 : r !₂[2, 1, 1] !₂[2, 1, -1] !₂[1, 2, -1] = 6 / (2 * √60) := by
      rw [r, in3, in3, in3, vol, Matrix.det_fin_three]; norm_num
    rw [D, r1, r2, r3, r4, w]; field_simp; norm_num
  rw [e1, e2, e3, d, abs_neg, abs_of_pos (by positivity), show (5 : ℝ) * 3 = 15 by norm_num, mul_div_cancel₀ _ w0.ne']
  norm_num

theorem det_four (a b c d e f g i j k : ℝ) : Matrix.det !![a, b, c, d; b, e, f, g; c, f, i, j; d, g, j, k] =
    a * (e * (i * k - j ^ 2) - f * (f * k - j * g) + g * (f * j - i * g)) - b * (b * (i * k - j ^ 2) - f * (c * k - j * d) + g * (c * j - i * d))
      + c * (b * (f * k - j * g) - e * (c * k - j * d) + g * (c * g - f * d)) - d * (b * (f * j - i * g) - e * (c * j - i * d) + f * (c * g - f * d)) := by
  have h1 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h2 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h3 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, h1, h2, h3]
  ring

/-- The matrix of section 4 for `(1,0,5), (0,1,5), (-1,0,5), (0,-1,5)` and the number 0. -/
theorem matrix_ex : fieldMatrix !₂[1, 0, 5] !₂[0, 1, 5] !₂[-5, -5, 1] !₂[-1, 0, 5] !₂[0, -1, 5] !₂[5, 5, 1] 0 =
    (2601 : ℝ) • !![15000, 125, 125, 0; 125, 625, -49 / 2, 5; 125, -49 / 2, 625, 5; 0, 5, 5, 24] := by
  rw [fieldMatrix, gram, gram]
  simp only [gen, in3]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- **A certificate at work**: these four rays, not in one plane, do not block two bases; the rational number is 0. -/
theorem impossible_ex : Oriented !₂[1, 0, 5] !₂[0, 1, 5] !₂[-1, 0, 5] !₂[0, -1, 5] ∧ vol !₂[1, 0, 5] !₂[0, 1, 5] !₂[-1, 0, 5] ≠ 0 ∧
    ¬Blocks !₂[1, 0, 5] !₂[0, 1, 5] !₂[-1, 0, 5] !₂[0, -1, 5] := by
  have O : Oriented !₂[1, 0, 5] !₂[0, 1, 5] !₂[-1, 0, 5] !₂[0, -1, 5] := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, diff3 ?_, diff3 ?_⟩
    iterate 6 (rw [in3]; norm_num)
    · intro r h1 h2 h3; linarith
    · intro r h1 h2 h3; linarith
  refine ⟨O, by rw [vol, Matrix.det_fin_three]; norm_num, ?_⟩
  refine (rational_test O.pos.1 O.pos.2.1 O.pos.2.2.1 O.pq O.st (n := !₂[-5, -5, 1]) (m := !₂[5, 5, 1]) (ne3 (by simp)) (by rw [in3]; norm_num)
    (by rw [in3]; norm_num) (ne3 (by simp)) (by rw [in3]; norm_num) (by rw [in3]; norm_num)).2.2 ⟨0, ?_⟩
  rw [Rat.cast_zero, matrix_ex]
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num
  · rw [Matrix.det_fin_two]; norm_num
  · rw [Matrix.det_fin_three]; norm_num
  · rw [Matrix.det_smul, det_four]; norm_num

/-- **The representatives must be oriented** in section 4 (or "definite" must allow both signs, `definite_test`): with `-q` for `q` the contact
problem is the same and still impossible, but no number makes the matrix positive definite. -/
theorem orientation_needed : ∃ p q s t n m : E, ¬Blocks p q s t ∧ (n ≠ 0 ∧ ⟪n, p⟫_ℝ = 0 ∧ ⟪n, q⟫_ℝ = 0) ∧ (m ≠ 0 ∧ ⟪m, s⟫_ℝ = 0 ∧ ⟪m, t⟫_ℝ = 0) ∧
    (Different p q ∧ Different s t) ∧ ∀ k : ℝ, ¬(fieldMatrix p q n s t m k).PosDef := by
  refine ⟨!₂[1, 0, 5], !₂[0, -1, -5], !₂[-1, 0, 5], !₂[0, -1, 5], !₂[-5, -5, 1], !₂[5, 5, 1], fun ⟨f, g, B⟩ => ?_,
    ⟨ne3 (by simp), by rw [in3]; norm_num, by rw [in3]; norm_num⟩, ⟨ne3 (by simp), by rw [in3]; norm_num, by rw [in3]; norm_num⟩,
    ⟨diff3 ?_, diff3 ?_⟩, fun k h => ?_⟩
  · refine impossible_ex.2.2 ⟨f, g, ?_⟩
    have := B.scale 1 (-1) 1 1
    rw [one_smul, one_smul, one_smul] at this
    convert this using 1
    ext i; fin_cases i <;> simp
  · intro r h1 h2 h3; linarith
  · intro r h1 h2 h3; linarith
  · have := h.diag_pos (i := 0)
    have e : fieldMatrix !₂[1, 0, 5] !₂[0, -1, -5] !₂[-5, -5, 1] !₂[-1, 0, 5] !₂[0, -1, 5] !₂[5, 5, 1] k 0 0 =
      ⟪(!₂[1, 0, 5] : E), !₂[0, -1, -5]⟫_ℝ * ⟪(!₂[-5, -5, 1] : E), !₂[-5, -5, 1]⟫_ℝ * (⟪(!₂[-1, 0, 5] : E), !₂[0, -1, 5]⟫_ℝ *
        ⟪(!₂[5, 5, 1] : E), !₂[5, 5, 1]⟫_ℝ) * ⟪(!₂[1, 0, 5] : E), !₂[-1, 0, 5]⟫_ℝ := rfl
    rw [e] at this
    simp only [in3] at this
    norm_num at this

/-- The rays of the coplanar theorem are oriented, and there `|Y - Z| ≥ 2X` is also necessary (`ForcedProjections.blocks_iff`). -/
theorem coplanar_case {p q s t : E} (F : Four p q s t) : Oriented p q s t ∧
    ((∃ L M : ℝ, Balanced p q s t L M ∧ (H p q s t L M).PosDef) ↔ |root p s q t - root p t q s| < 2 * root p q s t) := by
  have O : Oriented p q s t := ⟨F.pos, F.diff.1, F.diff.2.1⟩
  exact ⟨O, by rw [← matrix_test O, blocks_iff F, not_le]⟩

end TwoBaseMatrix.Examples
