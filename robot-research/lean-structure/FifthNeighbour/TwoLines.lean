import FifthNeighbour.Completion

/-! Formula (6): what two lines can do.  The lines are spanned by `e` and `f`, not normalised; `ratio e f` is the text's `q²`. -/

namespace FifthNeighbour

/-- The squared cosine of the angle between two lines. -/
noncomputable def ratio (e f : ℝ × ℝ) : ℝ := dot e f * dot e f * (dot e e)⁻¹ * (dot f f)⁻¹

/-- Everything that is reached from one root `z`. -/
def Orb (e f z y : ℝ × ℝ) : Prop := y = z ∨ ∃ m : ℕ,
  y = (ratio e f ^ m * (dot z e * (dot e e)⁻¹)) • e ∨ y = (ratio e f ^ m * (dot z e * dot e f * (dot e e)⁻¹ * (dot f f)⁻¹)) • f ∨
  y = (ratio e f ^ m * (dot z f * (dot f f)⁻¹)) • f ∨ y = (ratio e f ^ m * (dot z f * dot e f * (dot e e)⁻¹ * (dot f f)⁻¹)) • e

theorem onto_scale {r : ℝ} (hr : r ≠ 0) (e z : ℝ × ℝ) : onto (r • e) z = onto e z := by
  unfold onto
  rw [dot_smul', dot_smul, dot_smul', smul_smul]
  congr 1
  rw [← mul_div_mul_left (dot z e) (dot e e) (mul_ne_zero hr hr)]
  rw [div_mul_eq_mul_div]; congr 1 <;> ring

theorem orb_step {e f z y : ℝ × ℝ} (he : e ≠ 0) (hf : f ≠ 0) (h : Orb e f z y) :
    Orb e f z (onto e y) ∧ Orb e f z (onto f y) := by
  have he := mul_inv_cancel₀ (dot_self_pos he).ne'
  have hf := mul_inv_cancel₀ (dot_self_pos hf).ne'
  have fe := dot_comm f e
  unfold Orb onto
  rcases h with rfl | ⟨m, rfl | rfl | rfl | rfl⟩
  · exact ⟨Or.inr ⟨0, Or.inl (by rw [pow_zero, one_mul, div_eq_mul_inv])⟩,
      Or.inr ⟨0, Or.inr (Or.inr (Or.inl (by rw [pow_zero, one_mul, div_eq_mul_inv])))⟩⟩
  all_goals rw [dot_smul, dot_smul, div_eq_mul_inv, div_eq_mul_inv]
  · refine ⟨Or.inr ⟨m, Or.inl ?_⟩, Or.inr ⟨m, Or.inr (Or.inl ?_)⟩⟩ <;> congr 1
    · linear_combination (ratio e f ^ m * (dot z e * (dot e e)⁻¹)) * he
    · ring
  · refine ⟨Or.inr ⟨m + 1, Or.inl ?_⟩, Or.inr ⟨m, Or.inr (Or.inl ?_)⟩⟩ <;> congr 1
    · rw [fe, pow_succ]; unfold ratio; ring
    · linear_combination (ratio e f ^ m * (dot z e * dot e f * (dot e e)⁻¹ * (dot f f)⁻¹)) * hf
  · refine ⟨Or.inr ⟨m, Or.inr (Or.inr (Or.inr ?_))⟩, Or.inr ⟨m, Or.inr (Or.inr (Or.inl ?_))⟩⟩ <;> congr 1
    · rw [fe]; ring
    · linear_combination (ratio e f ^ m * (dot z f * (dot f f)⁻¹)) * hf
  · refine ⟨Or.inr ⟨m, Or.inr (Or.inr (Or.inr ?_))⟩, Or.inr ⟨m + 1, Or.inr (Or.inr (Or.inl ?_))⟩⟩ <;> congr 1
    · linear_combination (ratio e f ^ m * (dot z f * dot e f * (dot e e)⁻¹ * (dot f f)⁻¹)) * he
    · rw [pow_succ]; unfold ratio; ring

/-- Only the two lines matter. -/
theorem reach_orb {e f : ℝ × ℝ} (he : e ≠ 0) (hf : f ≠ 0) {L Q : Set (ℝ × ℝ)}
    (hL : ∀ l ∈ L, ∃ r : ℝ, r ≠ 0 ∧ (l = r • e ∨ l = r • f)) {y : ℝ × ℝ} (h : Reach L Q y) : ∃ z ∈ Q, Orb e f z y := by
  induction h with
  | root h => exact ⟨_, h, Or.inl rfl⟩
  | step hl _ ih =>
    obtain ⟨z, hz, o⟩ := ih
    obtain ⟨r, r0, rfl | rfl⟩ := hL _ hl
    · rw [onto_scale r0]; exact ⟨z, hz, (orb_step he hf o).1⟩
    · rw [onto_scale r0]; exact ⟨z, hz, (orb_step he hf o).2⟩

/-- **Formula (6), for any two roots `z`, `w`**: the dot products between slopes reached from `z` and slopes reached from `w`
are `z · w` and four geometric sequences. -/
theorem products {e f z w y y' : ℝ × ℝ} (he : e ≠ 0) (hf : f ≠ 0) (hy : Orb e f z y) (hy' : Orb e f w y') :
    dot y y' = dot z w ∨ ∃ m : ℕ, dot y y' = ratio e f ^ m * (dot z e * dot w e * (dot e e)⁻¹) ∨
      dot y y' = ratio e f ^ m * (dot z f * dot w f * (dot f f)⁻¹) ∨
      dot y y' = ratio e f ^ m * (dot z e * dot e f * dot w f * (dot e e)⁻¹ * (dot f f)⁻¹) ∨
      dot y y' = ratio e f ^ m * (dot z f * dot e f * dot w e * (dot e e)⁻¹ * (dot f f)⁻¹) := by
  have he := mul_inv_cancel₀ (dot_self_pos he).ne'
  have hf := mul_inv_cancel₀ (dot_self_pos hf).ne'
  have fe := dot_comm f e
  have we := dot_comm e w
  have wf := dot_comm f w
  have kr : ratio e f = dot e f * dot e f * (dot e e)⁻¹ * (dot f f)⁻¹ := rfl
  rcases hy with rfl | ⟨m, rfl | rfl | rfl | rfl⟩ <;> rcases hy' with rfl | ⟨n, rfl | rfl | rfl | rfl⟩
  · exact Or.inl rfl
  all_goals right
  all_goals simp only [dot_smul, dot_smul', fe, we, wf]
  · exact ⟨n, Or.inl (by ring)⟩
  · exact ⟨n, Or.inr (Or.inr (Or.inr (by ring)))⟩
  · exact ⟨n, Or.inr (Or.inl (by ring))⟩
  · exact ⟨n, Or.inr (Or.inr (Or.inl (by ring)))⟩
  · exact ⟨m, Or.inl (by ring)⟩
  · exact ⟨m + n, Or.inl (by rw [pow_add]; linear_combination (ratio e f ^ m * ratio e f ^ n * dot z e * dot w e * (dot e e)⁻¹) * he)⟩
  · exact ⟨m + n + 1, Or.inl (by rw [pow_succ, pow_add]; unfold ratio; ring)⟩
  · exact ⟨m + n, Or.inr (Or.inr (Or.inl (by rw [pow_add]; ring)))⟩
  · exact ⟨m + n, Or.inr (Or.inr (Or.inl (by rw [pow_add]; linear_combination (ratio e f ^ m * ratio e f ^ n * dot z e * dot e f * dot w f * (dot e e)⁻¹ * (dot f f)⁻¹) * he)))⟩
  · exact ⟨m, Or.inr (Or.inr (Or.inl (by ring)))⟩
  · exact ⟨m + n + 1, Or.inl (by rw [pow_succ, pow_add]; unfold ratio; ring)⟩
  · exact ⟨m + n + 1, Or.inl (by rw [pow_succ, pow_add]; linear_combination (ratio e f ^ m * ratio e f ^ n * dot z e * dot w e * dot e f * dot e f * (dot e e)⁻¹ * (dot e e)⁻¹ * (dot f f)⁻¹) * hf - (ratio e f ^ m * ratio e f ^ n * dot z e * dot w e * (dot e e)⁻¹) * kr)⟩
  · exact ⟨m + n, Or.inr (Or.inr (Or.inl (by rw [pow_add]; linear_combination (ratio e f ^ m * ratio e f ^ n * dot z e * dot e f * dot w f * (dot e e)⁻¹ * (dot f f)⁻¹) * hf)))⟩
  · exact ⟨m + n + 1, Or.inr (Or.inr (Or.inl (by rw [pow_succ, pow_add]; unfold ratio; ring)))⟩
  · exact ⟨m, Or.inr (Or.inl (by ring))⟩
  · exact ⟨m + n, Or.inr (Or.inr (Or.inr (by rw [pow_add]; ring)))⟩
  · exact ⟨m + n, Or.inr (Or.inr (Or.inr (by rw [pow_add]; linear_combination (ratio e f ^ m * ratio e f ^ n * dot z f * dot e f * dot w e * (dot e e)⁻¹ * (dot f f)⁻¹) * hf)))⟩
  · exact ⟨m + n, Or.inr (Or.inl (by rw [pow_add]; linear_combination (ratio e f ^ m * ratio e f ^ n * dot z f * dot w f * (dot f f)⁻¹) * hf))⟩
  · exact ⟨m + n + 1, Or.inr (Or.inl (by rw [pow_succ, pow_add]; unfold ratio; ring))⟩
  · exact ⟨m, Or.inr (Or.inr (Or.inr (by ring)))⟩
  · exact ⟨m + n, Or.inr (Or.inr (Or.inr (by rw [pow_add]; linear_combination (ratio e f ^ m * ratio e f ^ n * dot z f * dot e f * dot w e * (dot e e)⁻¹ * (dot f f)⁻¹) * he)))⟩
  · exact ⟨m + n + 1, Or.inr (Or.inr (Or.inr (by rw [pow_succ, pow_add]; unfold ratio; ring)))⟩
  · exact ⟨m + n + 1, Or.inr (Or.inl (by rw [pow_succ, pow_add]; unfold ratio; ring))⟩
  · exact ⟨m + n + 1, Or.inr (Or.inl (by rw [pow_succ, pow_add]; linear_combination (ratio e f ^ m * ratio e f ^ n * dot z f * dot w f * dot e f * dot e f * (dot f f)⁻¹ * (dot f f)⁻¹ * (dot e e)⁻¹) * he - (ratio e f ^ m * ratio e f ^ n * dot z f * dot w f * (dot f f)⁻¹) * kr))⟩

theorem ratio_nonneg (e f : ℝ × ℝ) : 0 ≤ ratio e f := by
  have h : ∀ z : ℝ × ℝ, 0 ≤ dot z z := fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  unfold ratio
  have := inv_nonneg.2 (h e); have := inv_nonneg.2 (h f); have := mul_self_nonneg (dot e f)
  positivity

/-- **Roots of one sign never conflict.** -/
theorem same_sign {e f z w y y' : ℝ × ℝ} (he : e ≠ 0) (hf : f ≠ 0) (ef : 0 ≤ dot e f) (h0 : 0 ≤ dot z w)
    (h1 : 0 ≤ dot z e * dot w e) (h2 : 0 ≤ dot z f * dot w f) (h3 : 0 ≤ dot z e * dot w f) (h4 : 0 ≤ dot z f * dot w e)
    (hy : Orb e f z y) (hy' : Orb e f w y') : dot y y' ≠ -1 := by
  have i1 := inv_pos.2 (dot_self_pos he)
  have i2 := inv_pos.2 (dot_self_pos hf)
  have r := ratio_nonneg e f
  have : 0 ≤ dot y y' := by
    rcases products he hf hy hy' with h | ⟨m, h | h | h | h⟩ <;> rw [h]
    · exact h0
    · positivity
    · positivity
    · rw [show dot z e * dot e f * dot w f = dot e f * (dot z e * dot w f) by ring]; positivity
    · rw [show dot z f * dot e f * dot w e = dot e f * (dot z f * dot w e) by ring]; positivity
  linarith

/-- **Formula (6)**: the first root on the line of `e`. -/
theorem on_line {e f w y y' : ℝ × ℝ} {P : ℝ} (he : e ≠ 0) (hf : f ≠ 0)
    (hy : Orb e f (P • e) y) (hy' : Orb e f w y') : ∃ m : ℕ, dot y y' = P * dot w e * ratio e f ^ m ∨
      dot y y' = P * (dot e f * dot w f * (dot f f)⁻¹) * ratio e f ^ m := by
  have i1 := mul_inv_cancel₀ (dot_self_pos he).ne'
  rcases products he hf hy hy' with h | ⟨m, h | h | h | h⟩ <;> rw [h] <;> simp only [dot_smul, dot_comm e w]
  · exact ⟨0, Or.inl (by ring)⟩
  · exact ⟨m, Or.inl (by linear_combination (ratio e f ^ m * P * dot w e) * i1)⟩
  · exact ⟨m, Or.inr (by ring)⟩
  · exact ⟨m, Or.inr (by linear_combination (ratio e f ^ m * P * dot e f * dot w f * (dot f f)⁻¹) * i1)⟩
  · exact ⟨m + 1, Or.inl (by rw [pow_succ]; unfold ratio; ring)⟩

theorem ratio_comm (e f : ℝ × ℝ) : ratio f e = ratio e f := by unfold ratio; rw [dot_comm f e]; ring

theorem orb_comm {e f z y : ℝ × ℝ} (h : Orb e f z y) : Orb f e z y := by
  rcases h with h | ⟨m, h | h | h | h⟩
  · exact Or.inl h
  all_goals refine Or.inr ⟨m, ?_⟩; rw [ratio_comm, dot_comm f e]
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (by rw [h]; congr 1; ring)))
  · exact Or.inl h
  · exact Or.inr (Or.inl (by rw [h]; congr 1; ring))

/-- **Formula (6)**: the first root on the line of `f`. -/
theorem on_line' {e f w y y' : ℝ × ℝ} {P : ℝ} (he : e ≠ 0) (hf : f ≠ 0)
    (hy : Orb e f (P • f) y) (hy' : Orb e f w y') : ∃ m : ℕ, dot y y' = P * dot w f * ratio e f ^ m ∨
      dot y y' = P * (dot e f * dot w e * (dot e e)⁻¹) * ratio e f ^ m := by
  obtain ⟨m, h⟩ := on_line hf he (orb_comm hy) (orb_comm hy')
  rw [ratio_comm, dot_comm f e] at h
  exact ⟨m, h⟩

end FifthNeighbour
