import DirectContacts.Statement

/-! # Section 1: the coordinate estimates -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open FrameRings SixPaths PathsGenerate

namespace DirectContacts

variable {f : Fin 3 → E} {u w z : E}

theorem others : ∀ r s t : Fin 3, s ≠ r → t ≠ r → s ≠ t → (s = r + 1 ∧ t = r + 2) ∨ (s = r + 2 ∧ t = r + 1) := by decide

/-- `D` in terms of the logarithms of the coordinates. -/
theorem D_eq (hf : IsAxes f) (hu : Off f u) {r s t : Fin 3} (hs : s ≠ r) (ht : t ≠ r) (hst : s ≠ t) :
    D f r u = Real.logb 2 (size f u r) - (Real.logb 2 (size f u s) + Real.logb 2 (size f u t)) / 2 := by
  have p := size_pos hf hu
  have key : D f r u = Real.logb 2 (size f u r) - (Real.logb 2 (size f u (r + 1)) + Real.logb 2 (size f u (r + 2))) / 2 := by
    unfold D
    rw [Real.logb_div (p r).ne' (Real.sqrt_pos.2 (mul_pos (p _) (p _))).ne', Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (mul_pos (p _) (p _)),
      Real.logb_mul (p _).ne' (p _).ne']
    ring
  have : (s = r + 1 ∧ t = r + 2) ∨ (s = r + 2 ∧ t = r + 1) := others _ _ _ hs ht hst
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · rw [key]; ring

/-- The three numbers of one ray have the sum zero. -/
theorem D_sum (hf : IsAxes f) (hu : Off f u) {r s t : Fin 3} (hs : s ≠ r) (ht : t ≠ r) (hst : s ≠ t) : D f r u + D f s u + D f t u = 0 := by
  rw [D_eq hf hu hs ht hst, D_eq hf hu hs.symm hst.symm ht.symm, D_eq hf hu ht.symm hst hs.symm]; ring

/-- `A = B + C` gives `2 log A ≥ 2 + log B + log C`. -/
theorem log_mean {A B C : ℝ} (hB : 0 < B) (hC : 0 < C) (h : A = B + C) : 2 + Real.logb 2 B + Real.logb 2 C ≤ 2 * Real.logb 2 A := by
  have hA : 0 < A := by rw [h]; positivity
  have e : 2 + Real.logb 2 B + Real.logb 2 C = Real.logb 2 (2 ^ 2 * B * C) := by
    rw [Real.logb_mul (by positivity) hC.ne', Real.logb_mul (by norm_num) hB.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have e' : 2 * Real.logb 2 A = Real.logb 2 (A ^ 2) := by rw [Real.logb_pow]; norm_num
  rw [e, e']
  refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
  rw [h]; nlinarith [sq_nonneg (B - C)]

/-- **The inequality (1)** at the slot in which the octants differ. -/
theorem one_le (hf : IsAxes f) (hu : Off f u) (hw : Off f w) (o : ⟪u, w⟫_ℝ = 0) :
    1 ≤ D f (slot (octant f u) (octant f w)) u + D f (slot (octant f u) (octant f w)) w := by
  obtain ⟨s, t, hs, ht, hst⟩ : ∃ s t, s ≠ slot (octant f u) (octant f w) ∧ t ≠ slot (octant f u) (octant f w) ∧ s ≠ t := by
    generalize slot (octant f u) (octant f w) = r; revert r; decide
  have p := size_pos hf hu
  have q := size_pos hf hw
  have := log_mean (mul_pos (p s) (q s)) (mul_pos (p t) (q t)) (opposite hf hu hw o hs ht hst)
  rw [Real.logb_mul (p _).ne' (q _).ne', Real.logb_mul (p _).ne' (q _).ne', Real.logb_mul (p _).ne' (q _).ne'] at this
  rw [D_eq hf hu hs ht hst, D_eq hf hw hs ht hst]
  linarith

/-- The slots of the three rays of a base. -/
theorem slots : ∀ m a b c : Fin 4, a ≠ m → b ≠ m → c ≠ m → a ≠ b → a ≠ c → b ≠ c →
    slot a b = slot m c ∧ slot b c = slot m a ∧ slot a c = slot m b ∧ slot m a ≠ slot m b ∧ slot m a ≠ slot m c ∧ slot m b ≠ slot m c := by decide

/-- **The numbers behind (2)**: positive numbers with the three equations of a base. -/
theorem two_slots_real {ur us ut wr ws wt zr zs zt : ℝ} (h1 : 0 < ur) (h2 : 0 < us) (h3 : 0 < ut) (h4 : 0 < wr) (h5 : 0 < ws) (h6 : 0 < wt) (h7 : 0 < zr)
    (h8 : 0 < zs) (h9 : 0 < zt) (e1 : ut * wt = ur * wr + us * ws) (e2 : wr * zr = ws * zs + wt * zt) (e3 : us * zs = ur * zr + ut * zt) :
    2 * (ur * ws) ^ 2 < (us * wr) * (ut * wt) := by
  have g : ur * ws < us * wr := by
    have : (ur * ws) * (zr * zs) < (us * wr) * (zr * zs) := by
      have : (us * wr) * (zr * zs) = (ws * zs + wt * zt) * (ur * zr + ut * zt) := by rw [← e2, ← e3]; ring
      rw [this]; nlinarith [mul_pos (mul_pos h5 h8) (mul_pos h3 h9), mul_pos (mul_pos h6 h9) (mul_pos h1 h7), mul_pos (mul_pos h6 h9) (mul_pos h3 h9)]
    exact lt_of_mul_lt_mul_right this (mul_pos h7 h8).le
  have P : 0 < ur * ws := mul_pos h1 h5
  have Q : 0 < us * wr := mul_pos h2 h4
  have A : 4 * ((ur * ws) * (us * wr)) ≤ (ut * wt) ^ 2 := by rw [e1]; nlinarith [sq_nonneg (ur * wr - us * ws)]
  have R : 0 < ut * wt := mul_pos h3 h6
  generalize ur * ws = p at *
  generalize us * wr = q at *
  generalize ut * wt = r at *
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  have : p ^ 3 < q ^ 3 := pow_lt_pow_left₀ g P.le (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left A (sq_nonneg q), mul_lt_mul_of_pos_left this P]

section base
variable (hf : IsAxes f) (hu : Off f u) (hw : Off f w) (hz : Off f z) (o1 : ⟪u, w⟫_ℝ = 0) (o2 : ⟪u, z⟫_ℝ = 0) (o3 : ⟪w, z⟫_ℝ = 0) {m : Fin 4}
  (mu : octant f u ≠ m) (mw : octant f w ≠ m) (mz : octant f z ≠ m)
include hf hu hw hz o1 o2 o3 mu mw mz

/-- **The inequality (2)**: two slots of a base. -/
theorem two_slots : d f m u + d f m w < -1 / 2 := by
  have n1 := octant_ne hf hu hw o1
  have n2 := octant_ne hf hu hz o2
  have n3 := octant_ne hf hw hz o3
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := slots m _ _ _ mu mw mz n1 n2 n3
  have p := size_pos hf hu
  have q := size_pos hf hw
  have e1 := opposite hf hu hw o1 (t1 ▸ t5) (t1 ▸ t6) t4
  have e2 := opposite hf hw hz o3 (t2 ▸ t4.symm) (t2 ▸ t5.symm) t6
  have e3 := opposite hf hu hz o2 (t3 ▸ t4) (t3 ▸ t6.symm) t5
  rw [t1] at e1; rw [t2] at e2; rw [t3] at e3
  have g := two_slots_real (p _) (p _) (p _) (q _) (q _) (q _) (size_pos hf hz _) (size_pos hf hz _) (size_pos hf hz _) e1 e2 e3
  unfold d
  rw [D_eq hf hu t4.symm t5.symm t6, D_eq hf hw t4 t6.symm t5]
  have l := Real.logb_lt_logb (b := 2) (by norm_num) (by have := p (slot m (octant f u)); have := q (slot m (octant f w)); positivity) g
  rw [Real.logb_mul (by norm_num) (by have := p (slot m (octant f u)); have := q (slot m (octant f w)); positivity), Real.logb_self_eq_one (by norm_num), Real.logb_pow, Real.logb_mul (p _).ne' (q _).ne',
    Real.logb_mul (mul_pos (p _) (q _)).ne' (mul_pos (p _) (q _)).ne', Real.logb_mul (p _).ne' (q _).ne', Real.logb_mul (p _).ne' (q _).ne'] at l
  push_cast at l
  linarith

/-- **The sum over the three slots of a base** is at most `-3`. -/
theorem three_slots : d f m u + d f m w + d f m z ≤ -3 := by
  have n1 := octant_ne hf hu hw o1
  have n2 := octant_ne hf hu hz o2
  have n3 := octant_ne hf hw hz o3
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := slots m _ _ _ mu mw mz n1 n2 n3
  have e1 := one_le hf hu hw o1
  have e2 := one_le hf hw hz o3
  have e3 := one_le hf hu hz o2
  rw [t1] at e1; rw [t2] at e2; rw [t3] at e3
  have s1 := D_sum hf hu t4.symm t5.symm t6
  have s2 := D_sum hf hw t4 t6.symm t5
  have s3 := D_sum hf hz t5 t6 t4
  unfold d
  linarith

end base

end DirectContacts
