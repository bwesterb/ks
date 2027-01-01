import PathTwoInteriors.Exclude

/-! # Type 14 (064zy): the theorem

A right angle at `B` between the blockers `A, C` is a hypothesis: together with the words at `A` and `C` it is the type 4. -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes PairTypes ReturnTypes SamePairTwice CycleOfBlockers

namespace PathTwoInteriors

/-- **064zy**: type 14 does not occur, if there is no right angle at `B` between `A` and `C`. -/
theorem type_fourteen {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five x F t₀ single z ax)
    (rA : R x (z 0) (z 1) (z 3)) (rB : R x (z 1) (z 2) (z 4)) (rC : R x (z 2) (z 3) (z 4)) (no : ¬R x (z 1) (z 0) (z 2)) : False := by
  have kk := k.perm (pat' := single) (σ := ![1, 2, 0, 4, 3]) (τ := ![1, 2, 0]) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨y, b, p, q, d, e, f, a, same, k', hb, hd, a0, eq, y0, y1, y2, y3, y4, fA, fB, fC⟩ := front kk rB
  have rC' := (same _ _ _).2 rC
  have rA' := (same _ _ _).2 rA
  change y (z 1) = _ at y0; change y (z 2) = _ at y1; change y (z 0) = _ at y2; change y (z 4) = _ at y3; change y (z 3) = _ at y4
  unfold R at rA' rC'
  rw [y1, y3, y4, ip3, ip3, ip3, ip3] at rC'
  rw [y2, y0, y4, ip3, ip3, ip3, ip3] at rA'
  have q0 : q ≠ 0 := by
    -- coplanar blockers: then `A, E` also make a right angle at `B`, which is type 10 (064zb)
    rintro rfl
    refine BothInteriors.type_ten k rA ?_ rC
    rw [← same]; unfold R; rw [y0, y2, y3, ip3, ip3, ip3, ip3]; ring
  have p0 : p ≠ 0 := by
    rintro rfl; apply no; rw [← same]; unfold R; rw [y0, y1, y2, ip3, ip3, ip3, ip3]; ring
  have f0 : f ≠ 0 := by
    rintro rfl
    have eb : e = b := by refine mul_left_cancel₀ hb.ne' ?_; linarith
    exact k'.sys.rays.not_parallel (z 2) (z 3) (k.inj _ _ (by decide)) 1 (by rw [y1, y4, eb, one_smul])
  obtain ⟨u, hu⟩ : ∃ u, u = p / q := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 1 / (b * q) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = d / b := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (b * f) + n := ⟨_, rfl⟩
  have eT : b * T * q = 1 := by rw [hT]; field_simp
  have eu : u * q = p := by rw [hu]; field_simp
  have en : b * n = d := by rw [hn]; field_simp
  have et : b * (t - n) * f = 1 := by rw [ht]; field_simp; ring
  have ee : (b ^ 2 * t + n) * f = e := by
    refine mul_left_cancel₀ hb.ne' ?_; rw [← en] at rC'; linear_combination b ^ 2 * et + rC'
  have u0 : u ≠ 0 := by rw [hu]; exact div_ne_zero p0 q0
  have T0 : T ≠ 0 := by rw [hT]; exact one_div_ne_zero (mul_ne_zero hb.ne' q0)
  have n0 : n ≠ 0 := by rw [hn]; exact div_ne_zero hd.ne' hb.ne'
  have tn : t - n ≠ 0 := by intro h; rw [h, mul_zero, zero_mul] at et; exact zero_ne_one et
  have t0 : t ≠ 0 := by
    have := k.non 2 3 (by decide); have h2 := k'.sys.rays
    have h3 := k'.non 1 4 (by decide)
    change ⟪y (z 2), y (z 3)⟫_ℝ ≠ 0 at h3; rw [y1, y4, ip3] at h3
    intro h; apply h3; rw [← ee, h]; rw [h] at et; linear_combination (-1 : ℝ) * et
  have hT' : T * (1 + a ^ 2) = a - u := by rw [hT, hu]; field_simp; linarith
  have ht' : t * (1 + u * (u - b ^ 2 * T)) = n * (1 + u * (u + T)) + T := by
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 q0) f0) ?_
    have h1 : (1 * 1 + p * p + q * q) * (1 * 1 + 0 * e + 0 * f) = (1 * 1 + p * 0 + q * 0) * (1 * 1 + p * e + q * f) ∨ True := Or.inr trivial
    rw [← eu, ← ee] at rA'
    have h2 : q ^ 2 * f * ((1 + u ^ 2) * (t - n) - T * (u * (b ^ 2 * t + n) + 1)) * b = 0 := by
      linear_combination (q ^ 2 * (1 + u ^ 2)) * et + rA' - (q * f * (u * (b ^ 2 * t + n) + 1) + 0) * eT
    have h3 := (mul_eq_zero.1 h2).resolve_right hb.ne'
    linear_combination h3
  have g0 : u + T ≠ 0 := by
    have h3 := k'.non 1 2 (by decide)
    change ⟪y (z 2), y (z 0)⟫_ℝ ≠ 0 at h3; rw [y1, y2, ip3] at h3
    intro h0; apply h3
    have : 1 * 1 + b * p + 0 * q = b * q * (u + T) := by rw [← eu]; linear_combination (-1 : ℝ) * eT
    rw [this, h0, mul_zero]
  have Δ0 : 1 + u * (u - b ^ 2 * T) ≠ 0 := by
    intro h0
    have k2 := k.perm (pat' := single) (σ := ![0, 1, 2, 4, 3]) (τ := ![0, 1, 2]) (by decide) (by decide) (by decide) (by decide)
    refine ChainOfThree.type_six k2 ?_ rB rC.symm
    change R x (z 0) (z 1) (z 2)
    rw [← same]; unfold R; rw [y0, y1, y2, ip3, ip3, ip3, ip3]
    rw [← eu]; linear_combination q ^ 2 * h0 + (b * u * q) * eT
  have e0 : 1 + n * (u - b ^ 2 * T) ≠ 0 := by
    intro h0
    have k2 := k.perm (pat' := single) (σ := ![2, 0, 1, 3, 4]) (τ := ![2, 0, 1]) (by decide) (by decide) (by decide) (by decide)
    refine type_twelve k2 ?_ rA rB
    change R x (z 2) (z 0) (z 3)
    rw [← same]; unfold R; rw [y1, y2, y4, ip3, ip3, ip3, ip3]
    rw [← eu, ← ee]; linear_combination (q * f * (1 + b ^ 2)) * h0 - (b ^ 2 - b * ((b ^ 2 * t + n) * f)) * eT - (b ^ 2 * (b * T * q) - b * (u * q)) * et
  obtain ⟨w, k2, w5, w3⟩ := FirstTypes.rescale k' (fun i => if i = 2 then 1 / q else if i = 4 then 1 / f else 1) (fun i => by split_ifs; exacts [one_div_ne_zero q0, one_div_ne_zero f0, one_ne_zero])
  have k3 := k2.perm (pat' := single) (σ := ![2, 0, 1, 4, 3]) (τ := ![2, 0, 1]) (by decide) (by decide) (by decide) (by decide)
  have h : Pa b u a T n t := by
    refine ⟨hb, a0, hT', ht', ⟨u0, T0, n0, t0⟩, V, w, F, t₀, _, _, k3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change w (z 0) = _; have := w5 2; change w (z 0) = _ • y (z 0) at this
      rw [this]; simp only [ite_true, y2, smv]; exact v3 (by rw [mul_one, div_eq_iff q0]; linarith) (by rw [← eu]; field_simp) (by field_simp)
    · change w (z 1) = _; have := w5 0; change w (z 1) = _ • y (z 1) at this
      rw [this]; simp [y0]
    · change w (z 2) = _; have := w5 1; change w (z 2) = _ • y (z 2) at this
      rw [this]; simp [y1]
    · change w (z 3) = _; have := w5 4; change w (z 3) = _ • y (z 3) at this
      rw [this]; simp only [show ¬(4 : Fin 5) = 2 by decide, ite_false, ite_true, y4, smv]; exact v3 (by rw [mul_one, div_eq_iff f0]; linarith) (by rw [← ee]; field_simp) (by field_simp)
    · change w (z 4) = _; have := w5 3; change w (z 4) = _ • y (z 4) at this
      rw [this]; simp [y3, en]
    · change ∃ κ : ℝ, κ ≠ 0 ∧ w (ax 0) = _; have := w3 2; change w (ax 0) = y (ax 0) at this; rw [this]; exact fC
    · change ∃ κ : ℝ, κ ≠ 0 ∧ w (ax 1) = _; have := w3 0; change w (ax 1) = y (ax 1) at this; rw [this]; exact fA
    · change ∃ κ : ℝ, κ ≠ 0 ∧ w (ax 2) = _; have := w3 1; change w (ax 2) = y (ax 2) at this; rw [this]; exact fB
  have fin : ∀ {u a T n t : ℝ}, Pa b u a T n t → 0 < u → u + T ≠ 0 → 1 + u * (u - b ^ 2 * T) ≠ 0 → t - n ≠ 0 → 1 + n * (u - b ^ 2 * T) ≠ 0 → False := fun {u a T n t} h u0 g0 Δ0 tn e0 => by
    obtain ⟨-, -, -, h1, ⟨-, T0, -, -⟩, -⟩ := id h
    obtain ⟨M, L, Z, w, g, X, Δ, J, q, j, V, W, e, m⟩ := h.co
    rcases lt_or_gt_of_ne T0 with T1 | T1
    · exact h.negT rfl m u0 T1 (by rw [m.hg]; exact g0)
    · refine h.posAll rfl m u0 T1 (by rw [m.hΔ, m.hw]; exact Δ0) ?_ (by rw [m.he, m.hw]; exact e0)
      intro J0
      have : (t - n) * (1 + u * (u - b ^ 2 * T)) = T * J := by rw [m.hJ, m.hM]; linear_combination h1
      rw [J0, mul_zero] at this; exact (mul_ne_zero tn Δ0) this
  rcases lt_or_gt_of_ne u0 with u1 | u1
  · exact fin h.mirror (neg_pos.2 u1) (fun h0 => g0 (by linarith)) (fun h0 => Δ0 (by linarith)) (fun h0 => tn (by linarith)) (fun h0 => e0 (by linarith))
  · exact fin h u1 g0 Δ0 tn e0

end PathTwoInteriors
