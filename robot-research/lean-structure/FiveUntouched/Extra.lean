import FiveUntouched.Metric

/-!
# One more horizontal direction (math-model 024d, "Four acute lines")

Up to a quarter-turn and a factor it is `y J P(g+1) - x P(g+1)` with `y = J P(g+1) · P(g+2)`, `0 < x < 1`.
-/

open Classical Ring

namespace FiveUntouched

theorem n12 (g : Fin 3) : g + 1 + 1 = g + 2 := by rw [add_assoc]; rfl
theorem n22 (g : Fin 3) : g + 1 + 2 = g := by rw [add_assoc]; exact add_zero _
theorem n21 (g : Fin 3) : g + 2 + 1 = g := by rw [add_assoc]; exact add_zero _

theorem rot_smul (q : Fin 4) (t : ℝ) (z : P2) : rot q (t • z) = t • rot q z := by
  fin_cases q
  · rfl
  · exact J_smul t z
  · exact (smul_neg t z).symm
  · show -J (t • z) = t • -J z; rw [J_smul, smul_neg]

namespace Core
variable {V : Type} {F : Flat V} (C : Core F)

noncomputable def y (g : Fin 3) : ℝ := pd (J (C.P (g + 1))) (C.P (g + 2))

/-- The extra direction. -/
noncomputable def dir (g : Fin 3) (x : ℝ) : P2 := C.y g • J (C.P (g + 1)) - x • C.P (g + 1)

theorem y_mul (g : Fin 3) : C.y g * C.y (g + 1) = (C.c (g + 2))⁻¹ := by
  have k : ∀ x y z : P2, pd (J x) y * pd (J y) z = pd x y * pd y z - pd x z * pd y y := by
    intro x y z; simp only [pd, J]; ring
  unfold y
  rw [n12, n22, k, C.prod _ _ (i12 g), C.prod _ _ (i2 g).symm, C.prod _ _ (i1 g).symm, C.hc]
  have := C.c_pos (g + 2)
  field_simp; ring

theorem y_mul' (g : Fin 3) : C.y g * pd (J (C.P g)) (C.P (g + 1)) = (C.c (g + 1))⁻¹ := by
  have := C.y_mul (g + 2)
  rw [n21, show g + 2 + 2 = g + 1 by rw [add_assoc]; rfl] at this
  rw [← this, mul_comm]; unfold y; rw [n21, show g + 2 + 2 = g + 1 by rw [add_assoc]; rfl]

theorem y_sq (g : Fin 3) : C.y g ^ 2 = C.c g / (C.c (g + 1) * C.c (g + 2)) := by
  have := C.cross_sq (g + 1)
  rw [n12, n22] at this; exact this

theorem y'_sq (g : Fin 3) : pd (J (C.P g)) (C.P (g + 1)) ^ 2 = C.c (g + 2) / (C.c g * C.c (g + 1)) := C.cross_sq g

variable (g : Fin 3) (x : ℝ)

theorem v_u0 : pd (C.dir g x) (C.P (g + 1)) = -(x * pd (C.P (g + 1)) (C.P (g + 1))) := by
  unfold dir; rw [sub_eq_add_neg, pd_add_left, pd_neg_left, pd_smul_left, pd_smul_left, pd_self_J]; ring
theorem v_u1 : pd (C.dir g x) (J (C.P (g + 1))) = C.y g * pd (C.P (g + 1)) (C.P (g + 1)) := by
  unfold dir; rw [sub_eq_add_neg, pd_add_left, pd_neg_left, pd_smul_left, pd_smul_left, pd_J_J, pd_J_self]; ring
theorem v_w0 : pd (C.dir g x) (C.P (g + 2)) = C.y g ^ 2 + x := by
  unfold dir; rw [sub_eq_add_neg, pd_add_left, pd_neg_left, pd_smul_left, pd_smul_left, C.prod _ _ (i12 g)]
  unfold y; ring
theorem v_w1 : pd (C.dir g x) (J (C.P (g + 2))) = -(C.y g * (1 - x)) := by
  unfold dir; rw [sub_eq_add_neg, pd_add_left, pd_neg_left, pd_smul_left, pd_smul_left, pd_J_J, C.prod _ _ (i12 g), pd_J_right]
  unfold y; ring
theorem v_g0 : pd (C.dir g x) (C.P g) = x - (C.c (g + 1))⁻¹ := by
  unfold dir; rw [sub_eq_add_neg, pd_add_left, pd_neg_left, pd_smul_left, pd_smul_left, C.prod _ _ (i1 g).symm,
    ← C.y_mul' g, pd_comm (J (C.P (g + 1))), pd_J_right]; ring
theorem v_g1 : pd (C.dir g x) (J (C.P g)) = -(C.y g + x * pd (J (C.P g)) (C.P (g + 1))) := by
  unfold dir; rw [sub_eq_add_neg, pd_add_left, pd_neg_left, pd_smul_left, pd_smul_left, pd_J_J, C.prod _ _ (i1 g).symm,
    pd_comm (C.P (g + 1))]; ring

theorem v_self : pd (C.dir g x) (C.dir g x) = (1 - C.c (g + 1)) * den C.c g x / (C.c (g + 1) ^ 2 * C.c (g + 2)) := by
  have h := pd2' (C.dir g x) (C.dir g x) (C.P (g + 1))
  rw [v_u0, v_u1] at h
  have hp := (pd_pos (C.P0 (g + 1))).ne'
  have h2 : pd (C.dir g x) (C.dir g x) = (x ^ 2 + C.y g ^ 2) * pd (C.P (g + 1)) (C.P (g + 1)) := by
    apply mul_right_cancel₀ hp; rw [h]; ring
  rw [h2, y_sq, C.hc]
  have c0 := (C.c_pos g).ne'; have c1 := (C.c_pos (g + 1)).ne'; have c2 := (C.c_pos (g + 2)).ne'
  unfold den; field_simp; ring

theorem den_pos : 0 < den C.c g x := by
  have c0 := C.c_pos g; have c1 := C.c_pos (g + 1); have c2 := C.c_pos (g + 2)
  unfold den; positivity

/-- The table of the squared cosines of the extra direction. -/
theorem ang_eq (t : Fin 3) (q : Fin 4) :
    pd (C.dir g x) (rot q (C.P t)) ^ 2 / (pd (C.dir g x) (C.dir g x) * pd (C.P t) (C.P t)) = ang C.c g x t (par q) := by
  have red : pd (C.dir g x) (rot q (C.P t)) ^ 2 = if par q = 0 then pd (C.dir g x) (C.P t) ^ 2 else pd (C.dir g x) (J (C.P t)) ^ 2 := by
    fin_cases q
    · rfl
    · rfl
    · show pd _ (-_) ^ 2 = pd _ _ ^ 2; rw [pd_neg_right, neg_sq]
    · show pd _ (-_) ^ 2 = pd _ _ ^ 2; rw [pd_neg_right, neg_sq]
  have c0 := (C.c_pos g).ne'; have c1 := (C.c_pos (g + 1)).ne'; have c2 := (C.c_pos (g + 2)).ne'
  have d0 := (C.hc1 g).ne'; have d1 := (C.hc1 (g + 1)).ne'; have d2 := (C.hc1 (g + 2)).ne'
  have dp := (C.den_pos g x).ne'
  rw [red]
  have ht : t = g + 1 ∨ t = g + 2 ∨ t = g := (by decide : ∀ t g : Fin 3, t = g + 1 ∨ t = g + 2 ∨ t = g) t g
  have two : par q = 0 ∨ par q = 1 := by generalize par q = p; revert p; decide
  have n1 : g + 2 ≠ g + 1 := (i12 g).symm
  have n2 : g ≠ g + 1 := i1 g
  have n3 : g ≠ g + 2 := i2 g
  have o1 : (0 : Fin 2) ≠ 1 := by decide
  have ys := C.y_sq g
  have ys' := C.y'_sq g
  have ym := C.y_mul' g
  unfold ang
  rcases ht with rfl | rfl | rfl <;> rcases two with h | h <;> rw [h, v_self]
  · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right o1, v_u0, C.hc]; field_simp
  · rw [ite_eq_right o1.symm, ite_eq_left rfl, ite_eq_left rfl, v_u1, mul_pow, ys, C.hc]; field_simp
  · rw [ite_eq_left rfl, ite_eq_right n1, ite_eq_left rfl, ite_eq_left rfl, v_w0, ys, C.hc]; field_simp
  · rw [ite_eq_right o1.symm, ite_eq_right n1, ite_eq_left rfl, ite_eq_right o1.symm, v_w1, neg_sq, mul_pow, ys, C.hc]; field_simp
  · rw [ite_eq_left rfl, ite_eq_right n2, ite_eq_right n3, ite_eq_left rfl, v_g0, C.hc]; field_simp; ring
  · rw [ite_eq_right o1.symm, ite_eq_right n2, ite_eq_right n3, ite_eq_right o1.symm, v_g1, neg_sq]
    have : (C.y t + x * pd (J (C.P t)) (C.P (t + 1))) ^ 2 = C.y t ^ 2 + 2 * x * (C.y t * pd (J (C.P t)) (C.P (t + 1))) +
      x ^ 2 * pd (J (C.P t)) (C.P (t + 1)) ^ 2 := by ring
    rw [this, ys, ys', ym, C.hc]; field_simp; ring

variable {g x}

/-- One sector: when a direction is a multiple of `dir g x`. -/
theorem crit {e : P2} (hy : 0 < C.y g) (hA : 0 < pd e (J (C.P (g + 1)))) (hB : 0 < -pd e (C.P (g + 1)))
    (h : C.y g * -pd e (C.P (g + 1)) < pd e (J (C.P (g + 1)))) :
    ∃ x t : ℝ, 0 < x ∧ x < 1 ∧ t ≠ 0 ∧ e = t • C.dir g x := by
  set A := pd e (J (C.P (g + 1))) with hAd
  set B := -pd e (C.P (g + 1)) with hBd
  have hp := pd_pos (C.P0 (g + 1))
  refine ⟨C.y g * B / A, A / (C.y g * pd (C.P (g + 1)) (C.P (g + 1))), by positivity, (div_lt_one hA).2 h, by positivity, ?_⟩
  -- compare the products with `P` and `J P`
  have ext' : ∀ z z' p : P2, p ≠ 0 → pd z p = pd z' p → pd z (J p) = pd z' (J p) → z = z' := by
    intro z z' p p0 h1 h2
    have e1 := pd2' (z + -z') (z + -z') p
    rw [pd_add_left _ _ p, pd_add_left _ _ (J p), pd_neg_left, pd_neg_left, h1, h2] at e1
    have : z + -z' = 0 := by
      by_contra hn
      have := mul_pos (pd_pos hn) (pd_pos p0); rw [e1] at this; norm_num at this
    exact add_neg_eq_zero.1 this
  refine ext' _ _ _ (C.P0 (g + 1)) ?_ ?_
  · rw [pd_smul_left, v_u0]
    have : pd e (C.P (g + 1)) = -B := by rw [hBd, neg_neg]
    rw [this]; field_simp
  · rw [pd_smul_left, v_u1]; field_simp; rw [hAd]

theorem Nice.y_pos {C : Core F} (h : C.Nice) (g : Fin 3) : 0 < C.y g := by
  have := h.or (g + 1); rw [n12] at this; exact this

/-- Every other horizontal direction is, up to quarter-turns, one of the `dir g x`. -/
theorem exists_dir {C : Core F} (hn : C.Nice) {d : P2} (hd : ∀ q i, pd d (rot q (C.P i)) ≠ 0) :
    ∃ (g : Fin 3) (x t : ℝ) (q : Fin 4), 0 < x ∧ x < 1 ∧ t ≠ 0 ∧ rot q d = t • C.dir g x := by
  -- turn into the sector from `J P 0` to `-P 0`
  obtain ⟨n, hA, hB⟩ : ∃ n : Fin 4, 0 < pd (rot n d) (J (C.P 0)) ∧ 0 < -pd (rot n d) (C.P 0) := by
    have a := hd 0 0; have b := hd 1 0
    change pd d (C.P 0) ≠ 0 at a
    change pd d (J (C.P 0)) ≠ 0 at b
    have e1 : pd (J d) (J (C.P 0)) = pd d (C.P 0) := pd_J_J _ _
    have e2 : pd (J d) (C.P 0) = -pd d (J (C.P 0)) := by rw [pd_J_right, neg_neg]
    rcases lt_or_gt_of_ne a with a | a <;> rcases lt_or_gt_of_ne b with b | b
    · refine ⟨3, ?_, ?_⟩ <;> show 0 < _ <;> simp only [rot, pd_neg_left, e1, e2] <;> linarith
    · refine ⟨0, ?_, ?_⟩ <;> show 0 < _ <;> simp only [rot] <;> linarith
    · refine ⟨2, ?_, ?_⟩ <;> show 0 < _ <;> simp only [rot, pd_neg_left] <;> linarith
    · refine ⟨1, ?_, ?_⟩ <;> show 0 < _ <;> simp only [rot, e1, e2] <;> linarith
  have hd1 : ∀ q i, pd (rot n d) (rot q (C.P i)) ≠ 0 := fun q i => by rw [pd_rot_rot]; exact hd _ _
  set e := rot n d with he
  set A := pd e (J (C.P 0)) with hAd
  set B := -pd e (C.P 0) with hBd
  have eB : pd e (C.P 0) = -B := by rw [hBd, neg_neg]
  have y0 := hn.y_pos 0; have y1 := hn.y_pos 1; have y2 := hn.y_pos 2
  have m1 : C.y 0 * C.y 1 = (C.c 2)⁻¹ := C.y_mul 0
  have m2 : C.y 1 * C.y 2 = (C.c 0)⁻¹ := C.y_mul 1
  have m0 : C.y 2 * C.y 0 = (C.c 1)⁻¹ := C.y_mul 2
  have Y2 : pd (J (C.P 0)) (C.P 1) = C.y 2 := rfl
  have Y1 : pd (J (C.P 2)) (C.P 0) = C.y 1 := rfl
  have H0 := pd_pos (C.P0 0)
  have c0 := C.c_pos 0; have c1 := C.c_pos 1; have c2 := C.c_pos 2
  have s := C.sum_c
  -- products with the other slopes
  have p1 : pd e (C.P 1) * pd (C.P 0) (C.P 0) = A * C.y 2 + B := by
    rw [pd2', eB, C.prod 1 0 (by decide), pd_comm (C.P 1), Y2]; ring
  have p1' : pd e (J (C.P 1)) * pd (C.P 0) (C.P 0) = B * C.y 2 - A := by
    rw [pd2', eB, pd_J_J, C.prod 1 0 (by decide), pd_comm (J (C.P 1)), pd_J_right, Y2]; ring
  have p2 : pd e (C.P 2) * pd (C.P 0) (C.P 0) = B - A * C.y 1 := by
    rw [pd2', eB, C.prod 2 0 (by decide), pd_J_right (C.P 2), Y1]; ring
  have p2' : pd e (J (C.P 2)) * pd (C.P 0) (C.P 0) = -(A + B * C.y 1) := by
    rw [pd2', eB, pd_J_J, C.prod 2 0 (by decide), Y1]; ring
  have a1 := hd1 1 1; have a2 := hd1 0 2
  change pd e (J (C.P 1)) ≠ 0 at a1
  change pd e (C.P 2) ≠ 0 at a2
  rcases lt_trichotomy (C.y 2 * B) A with h | h | h
  · obtain ⟨x, t, hx, hx1, ht, e1⟩ := C.crit (g := 2) y2 hA hB h
    exact ⟨2, x, t, n, hx, hx1, ht, e1⟩
  · exfalso; apply a1
    have : pd e (J (C.P 1)) * pd (C.P 0) (C.P 0) = 0 := by rw [p1']; linarith
    exact (mul_eq_zero.1 this).resolve_right H0.ne'
  have hp1' : 0 < pd e (J (C.P 1)) := pos_of_mul_pos_left (by rw [p1']; linarith) H0.le
  have hp1 : 0 < pd e (C.P 1) := pos_of_mul_pos_left (by rw [p1]; positivity) H0.le
  rcases lt_trichotomy B (A * C.y 1) with h' | h' | h'
  · -- between `P 1` and `-J P 2`
    have rel : C.y 0 * C.c 1 = C.y 1 * C.c 0 := by
      have : C.y 2 * (C.y 0 * C.c 1) = C.y 2 * (C.y 1 * C.c 0) := by
        rw [← mul_assoc, m0, ← mul_assoc, mul_comm (C.y 2) (C.y 1), m2, inv_mul_cancel₀ c1.ne', inv_mul_cancel₀ c0.ne']
      exact mul_left_cancel₀ y2.ne' this
    have rel2 : C.y 2 * C.c 1 = C.y 1 * C.c 2 := by
      have : C.y 0 * (C.y 2 * C.c 1) = C.y 0 * (C.y 1 * C.c 2) := by
        rw [← mul_assoc, mul_comm (C.y 0) (C.y 2), m0, ← mul_assoc, m1, inv_mul_cancel₀ c1.ne', inv_mul_cancel₀ c2.ne']
      exact mul_left_cancel₀ y0.ne' this
    have key : C.y 0 * (B * C.y 2 - A) < A * C.y 2 + B := by
      have e1 : C.y 0 * (B * C.y 2 - A) = B * (C.c 1)⁻¹ - A * C.y 0 := by rw [← m0]; ring
      rw [e1]
      have hc1 := C.hc1 1
      have hmul : C.c 1 * (B * (C.c 1)⁻¹ - A * C.y 0) < C.c 1 * (A * C.y 2 + B) := by
        have e2 : C.c 1 * (B * (C.c 1)⁻¹ - A * C.y 0) = B - A * (C.y 0 * C.c 1) := by field_simp
        have e3 : C.c 1 * (A * C.y 2 + B) = A * (C.y 2 * C.c 1) + C.c 1 * B := by ring
        rw [e2, e3, rel, rel2]
        have : (1 - C.c 1) * B < (1 - C.c 1) * (A * C.y 1) := mul_lt_mul_of_pos_left h' hc1
        have e4 : (1 - C.c 1) = C.c 0 + C.c 2 := by linarith
        rw [e4] at this
        nlinarith
      exact lt_of_mul_lt_mul_left hmul c1.le
    have f1 : pd (J e) (J (C.P 1)) = pd e (C.P 1) := pd_J_J _ _
    have f2 : -pd (J e) (C.P 1) = pd e (J (C.P 1)) := by rw [pd_J_right]
    have key2 : C.y 0 * pd e (J (C.P 1)) < pd e (C.P 1) := by
      refine lt_of_mul_lt_mul_right ?_ H0.le
      rw [mul_assoc, p1', p1]; exact key
    obtain ⟨x, t, hx, hx1, ht, e1⟩ := C.crit (g := 0) (e := J e) y0 (by show 0 < pd (J e) (J (C.P 1)); rw [f1]; exact hp1)
      (by show 0 < -pd (J e) (C.P 1); rw [f2]; exact hp1')
      (by show C.y 0 * -pd (J e) (C.P 1) < pd (J e) (J (C.P 1)); rw [f1, f2]; exact key2)
    exact ⟨0, x, t, n + 1, hx, hx1, ht, by rw [← e1, he, J_rot]⟩
  · exfalso; apply a2
    have : pd e (C.P 2) * pd (C.P 0) (C.P 0) = 0 := by rw [p2]; linarith
    exact (mul_eq_zero.1 this).resolve_right H0.ne'
  · have hp2 : 0 < pd e (C.P 2) := pos_of_mul_pos_left (by rw [p2]; linarith) H0.le
    have hp2' : 0 < -pd e (J (C.P 2)) := by
      refine pos_of_mul_pos_left (b := pd (C.P 0) (C.P 0)) ?_ H0.le
      rw [neg_mul, p2', neg_neg]; positivity
    have key : C.y 1 * pd e (C.P 2) < -pd e (J (C.P 2)) := by
      refine lt_of_mul_lt_mul_right ?_ H0.le
      rw [mul_assoc, p2, neg_mul, p2', neg_neg]
      have : 0 ≤ A * C.y 1 * C.y 1 := by positivity
      nlinarith
    obtain ⟨x, t, hx, hx1, ht, e1⟩ := C.crit (g := 1) (e := -e) y1 (by show 0 < pd (-e) (J (C.P 2)); rw [pd_neg_left]; exact hp2')
      (by show 0 < -pd (-e) (C.P 2); rw [pd_neg_left, neg_neg]; exact hp2)
      (by show C.y 1 * -pd (-e) (C.P 2) < pd (-e) (J (C.P 2)); rw [pd_neg_left, pd_neg_left, neg_neg]; exact key)
    refine ⟨1, x, t, 2 + n, hx, hx1, ht, ?_⟩
    rw [← e1, he, ← rot_rot]; rfl

/-- The extra line makes acute angles with the three active lines. -/
theorem dir_pos {C : Core F} (hn : C.Nice) {g : Fin 3} {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (o : Fin 3) (side : Fin 2)
    {l : Fin 4} (h3 : l ≠ 3) : 0 < pd (C.dir g x) (rot (turns 0 l - shift o g side) (C.P (idx o l))) := by
  have y0 := hn.y_pos g
  have y1 := hn.or g
  have hp := pd_pos (C.P0 (g + 1))
  have c1 := C.c_pos (g + 1)
  have c1' := C.hc1 (g + 1)
  have A0 : 0 < pd (C.dir g x) (-C.P (g + 1)) := by rw [pd_neg_right, v_u0, neg_neg]; positivity
  have A1 : 0 < pd (C.dir g x) (J (C.P (g + 1))) := by rw [v_u1]; positivity
  have A2 : 0 < pd (C.dir g x) (C.P (g + 2)) := by rw [v_w0]; positivity
  have A3 : 0 < pd (C.dir g x) (-J (C.P (g + 2))) := by
    rw [pd_neg_right, v_w1, neg_neg]; exact mul_pos y0 (by linarith)
  have A4 : 0 < pd (C.dir g x) (-C.P g) := by
    rw [pd_neg_right, v_g0]
    have : 1 < (C.c (g + 1))⁻¹ := (one_lt_inv₀ c1).2 (by linarith)
    linarith
  have A5 : 0 < pd (C.dir g x) (-J (C.P g)) := by rw [pd_neg_right, v_g1, neg_neg]; positivity
  have key : ∀ (o g : Fin 3) (side : Fin 2) (l : Fin 4), l ≠ 3 →
      (turns 0 l - shift o g side = 2 ∧ idx o l = g + 1) ∨ (turns 0 l - shift o g side = 1 ∧ idx o l = g + 1) ∨
      (turns 0 l - shift o g side = 0 ∧ idx o l = g + 2) ∨ (turns 0 l - shift o g side = 3 ∧ idx o l = g + 2) ∨
      (turns 0 l - shift o g side = 2 ∧ idx o l = g) ∨ (turns 0 l - shift o g side = 3 ∧ idx o l = g) := by decide
  rcases key o g side l h3 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  exacts [A0, A1, A2, A3, A4, A5]

end Core
end FiveUntouched
