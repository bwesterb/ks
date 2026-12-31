import FiveOnAPlane.StatementSeven

/-! # The forced coordinates (math-model 053c, sections 2 to 4)

25 vectors on different lines with the right angles of the table are one of the two placements. -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive ThreeOnAPlane

namespace FiveOnAPlane

theorem inner_tv (x y p q r p' q' r' : ℝ) :
    ⟪tv x y p q r, tv x y p' q' r'⟫_ℝ = p * p' + y ^ 2 * (q * q') + x ^ 2 * y ^ 2 * (r * r') := by
  rw [tv, tv, inner_vec]; ring

theorem tv_ne {x y p q r : ℝ} (hx : 0 < x) (hy : 0 < y) (h : p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) : tv x y p q r ≠ 0 := by
  apply vec_ne
  rcases h with h | h | h
  exacts [Or.inl h, Or.inr (Or.inr (mul_ne_zero hy.ne' h)), Or.inr (Or.inl (mul_ne_zero (mul_pos hx hy).ne' h))]

theorem disc7_pos : 0 < qa ∧ 0 < qc ∧ qb < 0 ∧ 0 < disc7 := by
  have a := X7_gt
  have b := X7_lt
  obtain ⟨c, d⟩ := Y7_bounds
  have a0 := X7_pos
  have c0 : 0 < Y7 := by linarith
  have m1 : 1.45 < X7 * Y7 := by nlinarith
  have m2 : X7 * Y7 < 1.46 := by nlinarith
  have m3 : X7 ^ 2 < 1.19 := by nlinarith
  have ha : 0 < qa := by unfold qa; positivity
  have ha' : qa < 5.3 := by
    unfold qa
    calc (1 + X7 + X7 * Y7) * (X7 * Y7) ≤ 3.55 * 1.46 := mul_le_mul (by linarith) m2.le (by positivity) (by norm_num)
      _ < 5.3 := by norm_num
  have hc : 0 < qc := by unfold qc; linarith
  have hc' : qc < 1.3 := by unfold qc; nlinarith
  have hb : qb < -5.9 := by unfold qb; nlinarith
  refine ⟨ha, hc, by linarith, ?_⟩
  have : qa * qc < 5.3 * 1.3 := mul_lt_mul'' ha' hc' ha.le hc.le
  have : 5.9 * 5.9 < qb ^ 2 := by nlinarith
  unfold disc7; linarith

/-- The two roots, and no others. -/
theorem w7_iff {w : ℝ} : qa * w ^ 2 + qb * w + qc = 0 ↔ w = w7 true ∨ w = w7 false := by
  obtain ⟨ha, -, -, hd⟩ := disc7_pos
  have hs := Real.sq_sqrt hd.le
  have e : 4 * qa * (qa * w ^ 2 + qb * w + qc) =
      (2 * qa * w - (-qb + Real.sqrt disc7)) * (2 * qa * w - (-qb - Real.sqrt disc7)) := by
    unfold disc7 at hs ⊢; linear_combination hs
  have h1 : (w = w7 true ↔ 2 * qa * w - (-qb + Real.sqrt disc7) = 0) := by
    simp only [w7, ite_true, one_mul]; rw [eq_div_iff (by positivity), sub_eq_zero, mul_comm]
  have h2 : (w = w7 false ↔ 2 * qa * w - (-qb - Real.sqrt disc7) = 0) := by
    simp only [w7]; rw [eq_div_iff (by positivity), sub_eq_zero, mul_comm]; simp [sub_eq_add_neg]
  rw [h1, h2, ← mul_eq_zero, ← e]
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.1 h).resolve_left (by positivity)

theorem w7_lt : w7 false < w7 true := by
  obtain ⟨ha, -, -, hd⟩ := disc7_pos
  have := Real.sqrt_pos.2 hd
  simp only [w7]
  apply div_lt_div_of_pos_right _ (by positivity)
  simp; linarith

variable {z : ℕ → E}

/-- **The forced coordinates** (section 2).  In the frame of the rays 0, 17, 1 all 25 rays are those of `vec7`, and the two
equations and the quadratic equation hold. -/
theorem forced7 (hz : Fits rows7 25 z) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : Dir (z 0) (vec 1 0 0))
    (h17 : Dir (z 17) (vec 0 1 0)) (h1 : Dir (z 1) (vec 0 0 1)) (h2 : Dir (z 2) (tv x y 0 1 1))
    (h24 : Dir (z 24) (tv x y 1 1 0)) :
    eqP (x ^ 2) (y ^ 2) = 0 ∧ eqQ (x ^ 2) (y ^ 2) = 0 ∧ ∃ w : ℝ,
      (1 + x ^ 2 + x ^ 2 * y ^ 2) * (x ^ 2 * y ^ 2) * w ^ 2 + -(x ^ 2 * (x ^ 2 * y ^ 2 + 2 * x ^ 2 + 2)) * w +
        (1 - (x ^ 2) ^ 2 + x ^ 2 * y ^ 2) = 0 ∧ ∀ i < 25, Dir (z i) (vec7 x y w i) := by
  have st : ∀ {i j k : ℕ} {m1 m2 m : E}, (Nat.blt i 25 && Nat.blt j 25 && Nat.blt k 25 && !Nat.beq i j &&
      bit rows7 k i && bit rows7 k j) = true → Dir (z i) m1 → Dir (z j) m2 → m ≠ 0 → ⟪m, m1⟫_ℝ = 0 → ⟪m, m2⟫_ℝ = 0 →
      Dir (z k) m := by
    intro i j k m1 m2 m h g1 g2 hm e1 e2
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨li, lj⟩, lk⟩, ij⟩, b1⟩, b2⟩ := h
    have ij : i ≠ j := fun e => by rw [e] at ij; simp at ij
    exact stepv g1 g2 (hz.ne_zero i li) (hz.not_parallel i li j lj ij) (hz.ne_zero _ lk) (hz.orth _ lk i li b1)
      (hz.orth _ lk j lj b2) hm e1 e2
  have eq : ∀ {i j : ℕ} {a b c a' b' c' : ℝ}, (Nat.blt i 25 && Nat.blt j 25 && bit rows7 i j) = true →
      Dir (z i) (tv x y a b c) → Dir (z j) (tv x y a' b' c') →
      a * a' + y ^ 2 * (b * b') + x ^ 2 * y ^ 2 * (c * c') = 0 := by
    intro i j a b c a' b' c' h g1 g2
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    rw [← inner_tv, ← g1.inner g2]; exact hz.orth i h.1.1 j h.1.2 h.2
  have d0 : Dir (z 0) (tv x y 1 0 0) := by simpa [tv] using h0
  have d1 : Dir (z 1) (tv x y 0 1 0) := h1.trans ⟨y⁻¹, inv_ne_zero hy.ne', by rw [tv, smul_vec]; simp [hy.ne']⟩
  have d17 : Dir (z 17) (tv x y 0 0 1) := h17.trans ⟨(x * y)⁻¹, inv_ne_zero (mul_pos hx hy).ne', by
    rw [tv, smul_vec, mul_one, inv_mul_cancel₀ (mul_pos hx hy).ne']; simp⟩
  have pX : 0 < x ^ 2 := by positivity
  have pY : 0 < y ^ 2 := by positivity
  simp only [eqP, eqQ, vec7]
  generalize hA : (1 + x ^ 2) ^ 3 = A
  generalize hB : x ^ 2 * y ^ 2 + 2 * x ^ 2 + 2 = B
  have pA : 0 < A := by rw [← hA]; positivity
  have pB : 0 < B := by rw [← hB]; positivity
  generalize hC : A ^ 2 + x ^ 2 * y ^ 2 * B ^ 2 = C
  have pC : 0 < C := by rw [← hC]; positivity
  have d4 : Dir (z 4) (tv x y 0 (-x ^ 2) 1) := st (i := 0) (j := 2) (by decide +kernel) d0 h2 (tv_ne hx hy (by simp))
    (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
  have d18 : Dir (z 18) (tv x y (x ^ 2 * y ^ 2) (-x ^ 2) 1) := st (i := 2) (j := 24) (by decide +kernel) h2 h24
    (tv_ne hx hy (by simp)) (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
  have d3 : Dir (z 3) (tv x y (1 + x ^ 2) (x ^ 2) (-1)) := st (i := 2) (j := 18) (by decide +kernel) h2 d18
    (tv_ne hx hy (by simp)) (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
  have d19 : Dir (z 19) (tv x y (y ^ 2) (-1) (-1)) := st (i := 4) (j := 24) (by decide +kernel) d4 h24
    (tv_ne hx hy (by simp)) (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
  have d5 : Dir (z 5) (tv x y (1 + x ^ 2) 1 1) := st (i := 4) (j := 19) (by decide +kernel) d4 d19
    (tv_ne hx hy (by simp)) (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
  have d14 : Dir (z 14) (tv x y (x ^ 2 * y ^ 2) (-(2 * x ^ 2)) (1 - x ^ 2)) := st (i := 3) (j := 5) (by decide +kernel)
    d3 d5 (tv_ne hx hy (Or.inl (by positivity))) (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
  have d10 : Dir (z 10) (tv x y (x ^ 2 * (1 + x ^ 2) * y ^ 2) (1 - (x ^ 2) ^ 2 + x ^ 2 * y ^ 2) B) :=
    st (i := 3) (j := 14) (by decide +kernel) d3 d14 (tv_ne hx hy (Or.inl (by positivity)))
      (by rw [inner_tv, ← hB]; ring) (by rw [inner_tv, ← hB]; ring)
  have d15 : Dir (z 15) (tv x y (-y ^ 2 * (1 + x ^ 2)) (1 - (x ^ 2) ^ 2 - x ^ 2 * y ^ 2) (2 * x ^ 2 + y ^ 2 + 2)) :=
    st (i := 5) (j := 14) (by decide +kernel) d5 d14 (tv_ne hx hy (Or.inr (Or.inr (by positivity))))
      (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
  have d22 : Dir (z 22) (tv x y (x ^ 2 * y ^ 2 * B) (-(x ^ 2 * B))
      (1 - (x ^ 2) ^ 2 + x ^ 2 * y ^ 2 - x ^ 2 * (1 + x ^ 2) * y ^ 2)) := st (i := 10) (j := 24) (by decide +kernel) d10 h24
    (tv_ne hx hy (Or.inl (by positivity))) (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
  have d11 : Dir (z 11) (tv x y (-A) (-(x ^ 2 * ((x ^ 2) ^ 2 + x ^ 2 * y ^ 2 + 4 * x ^ 2 + 3))) B) :=
    st (i := 10) (j := 22) (by decide +kernel) d10 d22 (tv_ne hx hy (Or.inl (by linarith)))
      (by rw [inner_tv, ← hB, ← hA]; ring) (by rw [inner_tv, ← hB, ← hA]; ring)
  have d8 : Dir (z 8) (tv x y (x ^ 2 * y ^ 2 * B) 0 A) := st (i := 1) (j := 11) (by decide +kernel) d1 d11
    (tv_ne hx hy (Or.inr (Or.inr pA.ne'))) (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
  have d6 : Dir (z 6) (tv x y A 0 (-B)) := st (i := 1) (j := 8) (by decide +kernel) d1 d8
    (tv_ne hx hy (Or.inl pA.ne')) (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
  have d20 : Dir (z 20) (tv x y (-(x ^ 2 * y ^ 2 * B)) (x ^ 2 * B) (-A)) := st (i := 6) (j := 24) (by decide +kernel) d6 h24
    (tv_ne hx hy (Or.inr (Or.inr (by linarith)))) (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
  have d7 : Dir (z 7) (tv x y (x ^ 2 * y ^ 2 * B ^ 2) C (A * B)) := st (i := 6) (j := 20) (by decide +kernel) d6 d20
    (tv_ne hx hy (Or.inr (Or.inl pC.ne'))) (by rw [inner_tv]; ring) (by rw [inner_tv, ← hC]; ring)
  have d21 : Dir (z 21) (tv x y (y ^ 2 * A) (-A) (-(y ^ 2 * B))) := st (i := 8) (j := 24) (by decide +kernel) d8 h24
    (tv_ne hx hy (Or.inl (by positivity))) (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
  have d9 : Dir (z 9) (tv x y (A ^ 2) C (-(A * B))) := st (i := 8) (j := 21) (by decide +kernel) d8 d21
    (tv_ne hx hy (Or.inr (Or.inl pC.ne'))) (by rw [inner_tv]; ring) (by rw [inner_tv, ← hC]; ring)
  -- the first equation
  have e1 := eq (i := 7) (j := 15) (by decide +kernel) d7 d15
  have e1' : x ^ 2 * B ^ 2 * (-y ^ 2 * (1 + x ^ 2)) + C * (1 - (x ^ 2) ^ 2 - x ^ 2 * y ^ 2) +
      x ^ 2 * A * B * (2 * x ^ 2 + y ^ 2 + 2) = 0 := by
    apply mul_left_cancel₀ pY.ne'; rw [mul_zero]; linear_combination e1
  have hu : -y ^ 2 * (1 + x ^ 2) < 0 := by nlinarith
  have ht : 0 < 2 * x ^ 2 + y ^ 2 + 2 := by positivity
  generalize hU : -y ^ 2 * (1 + x ^ 2) = u at *
  generalize hS : 1 - (x ^ 2) ^ 2 - x ^ 2 * y ^ 2 = s at *
  generalize hT : 2 * x ^ 2 + y ^ 2 + 2 = t at *
  have d16 : Dir (z 16) (tv x y (x ^ 2 * y ^ 2 * (C * t - A * B * s)) (x ^ 2 * (A * B * u - x ^ 2 * y ^ 2 * B ^ 2 * t))
      (x ^ 2 * y ^ 2 * B ^ 2 * s - C * u)) := by
    refine st (i := 7) (j := 15) (by decide +kernel) d7 d15 (tv_ne hx hy (Or.inr (Or.inl (ne_of_lt ?_))))
      (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
    have k1 : A * B * u < 0 := mul_neg_of_pos_of_neg (by positivity) hu
    have k2 : 0 < x ^ 2 * y ^ 2 * B ^ 2 * t := by positivity
    exact mul_neg_of_pos_of_neg pX (by linarith)
  have e2 := eq (i := 9) (j := 16) (by decide +kernel) d9 d16
  have e2' : A * B * (s - 2 * u) + (x ^ 2 * y ^ 2 * B ^ 2 - A ^ 2) * t = 0 := by
    apply mul_left_cancel₀ (show x ^ 2 * y ^ 2 * C ≠ 0 by positivity)
    rw [mul_zero, ← hC] at *
    linear_combination -e2
  refine ⟨e1', e2', ?_⟩
  -- the ray 12
  have f12 : z 12 2 = 0 := by
    have := hz.orth 12 (by norm_num) 1 (by norm_num) (by decide +kernel)
    rw [(Dir.refl _).inner h1, eq_vec (z 12), inner_vec] at this
    simpa using this
  have g12 : z 12 0 ≠ 0 := by
    intro h
    obtain ⟨r, hr, e⟩ := h17
    refine hz.not_parallel 17 (by norm_num) 12 (by norm_num) (by norm_num) (z 12 1 / r) ?_
    rw [e, smul_smul, div_mul_cancel₀ _ hr, smul_vec]
    conv_lhs => rw [eq_vec (z 12), h, f12]
    simp
  let w := z 12 1 / z 12 0 / (x * y)
  have d12 : Dir (z 12) (tv x y 1 0 w) := by
    refine ⟨z 12 0, g12, ?_⟩
    conv_lhs => rw [eq_vec (z 12), f12]
    rw [tv, smul_vec]
    congr 1
    · ring
    · simp only [w]; field_simp
    · ring
  have d23 : Dir (z 23) (tv x y (x ^ 2 * y ^ 2 * w) (-(x ^ 2 * w)) (-1)) := st (i := 12) (j := 24) (by decide +kernel)
    d12 h24 (tv_ne hx hy (by simp)) (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
  have d13 : Dir (z 13) (tv x y (x ^ 2 * y ^ 2 * w ^ 2) (1 + x ^ 2 * y ^ 2 * w ^ 2) (-w)) :=
    st (i := 12) (j := 23) (by decide +kernel) d12 d23 (tv_ne hx hy (Or.inr (Or.inl (by positivity))))
      (by rw [inner_tv]; ring) (by rw [inner_tv]; ring)
  have e3 := eq (i := 10) (j := 13) (by decide +kernel) d10 d13
  refine ⟨w, ?_, ?_⟩
  · apply mul_left_cancel₀ pY.ne'; rw [mul_zero]; linear_combination e3
  · intro i hi
    interval_cases i
    exacts [d0, d1, h2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23,
      h24]

/-- **Two placements at most** (sections 2 to 4): 25 vectors on different lines with the right angles of the table are one
of the two placements `ex7`, up to an orthogonal map and lengths. -/
theorem rigid7 (hz : Fits rows7 25 z) : ∃ e : Bool, ∃ L : E ≃ₗᵢ[ℝ] E, ∀ i < 25, Dir (z i) (L (ex7 e i)) := by
  have o : ∀ {i j}, (Nat.blt i 25 && Nat.blt j 25 && bit rows7 i j) = true → ⟪z i, z j⟫_ℝ = 0 := by
    intro i j h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    exact hz.orth i h.1.1 j h.1.2 h.2
  obtain ⟨L, h0, h1, h2, s2, s4⟩ := exists_frame (u := z 2) (v := z 24) (hz.ne_zero 0 (by norm_num))
    (hz.ne_zero 17 (by norm_num)) (hz.ne_zero 1 (by norm_num)) (o (by decide +kernel)) (o (by decide +kernel))
    (o (by decide +kernel))
  rw [inner_frame, inner_frame, eq_vec (L.symm _), inner_vec, inner_vec] at s2 s4
  have hy := hz.map L.symm
  have h0 := to_frame h0
  have h1 := to_frame h1
  have h2 := to_frame h2
  have f2 := axis_facts hy (i0 := 0) (i1 := 17) (i2 := 1) (by norm_num) (by norm_num) (by norm_num) h0 h1 h2 (k := 2)
    (by norm_num)
  have f4 := axis_facts hy (i0 := 0) (i1 := 17) (i2 := 1) (by norm_num) (by norm_num) (by norm_num) h0 h1 h2 (k := 24)
    (by norm_num)
  have z2 := f2.1 (hy.orth 2 (by norm_num) 0 (by norm_num) (by decide +kernel))
  have z4 := f4.2.1 (hy.orth 24 (by norm_num) 17 (by norm_num) (by decide +kernel))
  obtain ⟨b, hb, d2⟩ := dir0 z2 (fun h => f2.2.2.2.2.2 (by norm_num) ⟨z2, h⟩) (fun h => f2.2.2.2.2.1 (by norm_num) ⟨z2, h⟩)
    (by simpa using s2)
  obtain ⟨a, ha, d4⟩ := dir1 z4 (fun h => f4.2.2.2.2.2 (by norm_num) ⟨h, z4⟩) (fun h => f4.2.2.2.1 (by norm_num) ⟨z4, h⟩)
    (by simpa using s4)
  -- `b = x`, `a = 1/y`
  have d2 : Dir (L.symm (z 2)) (tv b a⁻¹ 0 1 1) := d2.trans ⟨a, ha.ne', by
    rw [tv, smul_vec]; simp [ha.ne']; field_simp⟩
  have d4 : Dir (L.symm (z 24)) (tv b a⁻¹ 1 1 0) := d4.trans ⟨a, ha.ne', by rw [tv, smul_vec]; simp [ha.ne']⟩
  have ha' : 0 < a⁻¹ := inv_pos.2 ha
  obtain ⟨e1, e2, w, e3, hd⟩ := forced7 hy hb ha' h0 h1 h2 d2 d4
  obtain ⟨eX, eY⟩ := two_equations (by positivity) e1 e2
  rw [eX, eY] at e3
  have hx : b = Real.sqrt X7 := by rw [← eX, Real.sqrt_sq hb.le]
  have hy' : a⁻¹ = Real.sqrt Y7 := by rw [← eY, Real.sqrt_sq ha'.le]
  rcases (w7_iff (w := w)).1 (by unfold qa qb qc; exact e3) with rfl | rfl
  · exact ⟨true, L, fun i hi => from_frame (by rw [ex7, ← hx, ← hy']; exact hd i hi)⟩
  · exact ⟨false, L, fun i hi => from_frame (by rw [ex7, ← hx, ← hy']; exact hd i hi)⟩

end FiveOnAPlane
