import FrameRings.Space

/-! # The distance of two circles of frames (math-model 060, section 1)

The frames of lines through `v` and those through `w`, two different lines at the angle `θ`: a rotation that takes one
of the first to one of the second moves some axis by at least `min θ (90° - θ)`, so its angle is at least that; and a
turn about the common perpendicular of `v` and `w` by exactly this angle does it. -/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace FrameRings

theorem lineAngle_congr {a b c : E} (h : SameLine a b) (ha : a ≠ 0) : lineAngle a c = lineAngle b c := by
  have h1 := lineAngle_triangle a b c
  have h2 := lineAngle_triangle b a c
  rw [h.lineAngle ha] at h1
  rw [lineAngle_comm b a, h.lineAngle ha] at h2
  linarith

/-- **At least `min θ (90° - θ)`**, whatever the frames and the matching of their axes. -/
theorem circles_apart {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) {f g : Fin 3 → E} (hg : IsAxes g) {i j : Fin 3}
    (h1 : SameLine v (f i)) (h2 : SameLine w (g j)) (β : Equiv.Perm (Fin 3)) :
    min (lineAngle v w) (Real.pi / 2 - lineAngle v w) ≤ lineAngle (f i) (g (β i)) := by
  rw [← lineAngle_congr h1 hv]
  by_cases h : β i = j
  · refine (min_le_left _ _).trans (le_of_eq ?_)
    rw [h, lineAngle_comm v w, lineAngle_congr h2 hw, lineAngle_comm]
  · refine (min_le_right _ _).trans ?_
    have o : ⟪g (β i), w⟫_ℝ = 0 := sym0 (h2.symm.orth (hg.orth _ _ (Ne.symm h)))
    have t := lineAngle_triangle (g (β i)) v w
    rw [lineAngle_orth o, lineAngle_comm _ v] at t
    linarith

/-- **Exactly `min θ (90° - θ)`** by a turn about the common perpendicular `p` of `v` and `w`. -/
theorem circles_near {v w : E} (hv : v ≠ 0) (hw : ∀ r : ℝ, w ≠ r • v) :
    ∃ (f g : Fin 3 → E) (β : Equiv.Perm (Fin 3)), IsAxes f ∧ IsAxes g ∧ f 1 = v ∧ g 1 = w ∧ f 0 = g (β 0) ∧
      turning f (fun i => g (β i)) = min (lineAngle v w) (Real.pi / 2 - lineAngle v w) := by
  have w0 : w ≠ 0 := by rintro rfl; exact hw 0 (by simp)
  obtain ⟨p, p0, pv, pw⟩ := OneCut.exists_perp2 hv hw
  have mk : ∀ u : E, u ≠ 0 → ⟪p, u⟫_ℝ = 0 → ∃ q : E, IsAxes ![p, u, q] := by
    intro u u0 pu
    have np : ∀ r : ℝ, u ≠ r • p := by
      rintro r rfl
      rw [real_inner_smul_right] at pu
      rcases mul_eq_zero.1 pu with h | h
      · exact u0 (by rw [h, zero_smul])
      · exact p0 (inner_self_eq_zero.1 h)
    obtain ⟨q, q0, qp, qu⟩ := OneCut.exists_perp2 p0 np
    refine ⟨q, fun i => by fin_cases i <;> assumption, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (apply sym0; assumption)
  obtain ⟨q, hf⟩ := mk v hv pv
  obtain ⟨q', hg⟩ := mk w w0 pw
  have a1 : turning ![p, v, q] ![p, w, q'] = lineAngle v w :=
    (turning_eq (i := 0) (j := 1) hf hg (by decide) (SameLine.refl _)).symm
  have a2 : turning ![p, v, q] (fun i => ![p, w, q'] (Equiv.swap 1 2 i)) = Real.pi / 2 - lineAngle v w := by
    have hs : SameLine (![p, v, q] 0) (![p, w, q'] (Equiv.swap (1 : Fin 3) 2 0)) := by
      rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]; exact SameLine.refl _
    rw [← turning_eq (i := 0) (j := 1) hf (hg.comp (Equiv.swap 1 2)) (by decide) hs]
    have c := (about hf hg (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (SameLine.refl _)).1
    have c' : cosSq v w + cosSq v q' = 1 := c
    show lineAngle v q' = _
    rw [lineAngle_eq, lineAngle_eq, ← Real.arcsin_eq_pi_div_two_sub_arccos, Real.arcsin_eq_arccos (Real.sqrt_nonneg _),
      Real.sq_sqrt (cosSq_nonneg _ _)]
    congr 2; linarith
  rcases le_total (lineAngle v w) (Real.pi / 2 - lineAngle v w) with h | h
  · exact ⟨_, _, 1, hf, hg, rfl, rfl, rfl, by rw [min_eq_left h]; exact a1⟩
  · refine ⟨_, _, Equiv.swap 1 2, hf, hg, rfl, rfl, ?_, by rw [min_eq_right h]; exact a2⟩
    rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]; rfl

/-- **The two matchings about a common axis turn by angles with sum 90 degrees.**  So "at most 45 degrees" in
`IsShortest` means exactly "not longer than the other one", and both are allowed exactly at a tie. -/
theorem turning_add {f g : Fin 3 → E} (hf : IsAxes f) (hg : IsAxes g) {i j k : Fin 3} (h1 : i ≠ j) (h2 : i ≠ k)
    (h3 : j ≠ k) (h : SameLine (f i) (g i)) :
    turning f g + turning f (fun l => g (Equiv.swap j k l)) = Real.pi / 2 := by
  have hs : SameLine (f i) (g (Equiv.swap j k i)) := by rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact h
  have c := (about hf hg h1 h2 h3 h).1
  rw [← turning_eq hf hg h1 h, ← turning_eq hf (hg.comp (Equiv.swap j k)) h1 hs, Equiv.swap_apply_left, lineAngle_eq,
    lineAngle_eq (f j) (g k)]
  have e : √(cosSq (f j) (g k)) = √(1 - √(cosSq (f j) (g j)) ^ 2) := by
    rw [Real.sq_sqrt (cosSq_nonneg _ _)]; congr 1; linarith
  rw [e, ← Real.arcsin_eq_arccos (Real.sqrt_nonneg _), Real.arcsin_eq_pi_div_two_sub_arccos]
  ring

end FrameRings
