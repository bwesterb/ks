import TightFrame.Conf

/-! # The split orientation (section 4)

`A i = i`, `B i = i + 3`; `u i = A i · A (i+1)`, `v i = B i · B (i-1)`, `b i = A i · B (i-1)`, `c i = A i · B (i+1)`, `d i = A i · B i`. -/

namespace TightFrame

/-- Signs within a triple: all three products get the same sign. -/
theorem signs3 {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) : ∃ s t : ℝ, s * s = 1 ∧ t * t = 1 ∧
    ((0 < s * x ∧ 0 < s * t * y ∧ 0 < t * z) ∨ (s * x < 0 ∧ s * t * y < 0 ∧ t * z < 0)) := by
  rcases lt_or_gt_of_ne hx with a | a <;> rcases lt_or_gt_of_ne hy with b | b <;> rcases lt_or_gt_of_ne hz with c | c
  · exact ⟨1, 1, by norm_num, by norm_num, Or.inr ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨-1, 1, by norm_num, by norm_num, Or.inl ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨-1, -1, by norm_num, by norm_num, Or.inl ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨1, -1, by norm_num, by norm_num, Or.inr ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨1, -1, by norm_num, by norm_num, Or.inl ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨-1, -1, by norm_num, by norm_num, Or.inr ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨-1, 1, by norm_num, by norm_num, Or.inr ⟨by linarith, by linarith, by linarith⟩⟩
  · exact ⟨1, 1, by norm_num, by norm_num, Or.inl ⟨by linarith, by linarith, by linarith⟩⟩

/-- The `b i` are equal: `u i (b (i+1) - b i) = u (i-1) u (i+1) (b (i-1) - b i)` with all `u i` of one sign. -/
theorem all_equal {u0 u1 u2 b0 b1 b2 : ℝ} (hu : (0 < u0 ∧ 0 < u1 ∧ 0 < u2) ∨ (u0 < 0 ∧ u1 < 0 ∧ u2 < 0))
    (e0 : u0 * (b1 - b0) = u2 * u1 * (b2 - b0)) (e1 : u1 * (b2 - b1) = u0 * u2 * (b0 - b1))
    (e2 : u2 * (b0 - b2) = u1 * u0 * (b1 - b2)) : b0 = b1 ∧ b1 = b2 := by
  have pos : ∀ {u w x y : ℝ}, 0 < u → 0 < w → u * x = w * y → (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
    intro u w x y hu hw e
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact pos_of_mul_pos_right (by rw [← e]; exact mul_pos hu h) hw.le
    · exact pos_of_mul_pos_right (by rw [e]; exact mul_pos hw h) hu.le
    · by_contra k; push Not at k; nlinarith [mul_neg_of_pos_of_neg hu h, mul_nonneg hw.le k]
    · by_contra k; push Not at k; nlinarith [mul_neg_of_pos_of_neg hw h, mul_nonneg hu.le k]
  rcases hu with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · obtain ⟨a1, a2⟩ := pos h0 (mul_pos h2 h1) e0
    obtain ⟨b1', b2'⟩ := pos h1 (mul_pos h0 h2) e1
    obtain ⟨c1, c2⟩ := pos h2 (mul_pos h1 h0) e2
    simp only [sub_pos, sub_neg] at a1 a2 b1' b2' c1 c2
    rcases lt_trichotomy b0 b1 with p | p | p <;> rcases lt_trichotomy b1 b2 with q | q | q
    · have := b1'.1 q; linarith
    · have := b2'.2 p; linarith
    · have := a1.1 p; have := b2'.1 q; have := c1.2 q; linarith
    · have := b1'.1 q; linarith
    · exact ⟨p, q⟩
    · have := b2'.1 q; linarith
    · have := a2.1 p; have := c2.2 q; linarith
    · have := b1'.2 p; linarith
    · have := b2'.1 q; linarith
  · obtain ⟨a1, a2⟩ := pos (u := -u0) (by linarith) (mul_pos_of_neg_of_neg h2 h1) (x := b0 - b1) (y := b2 - b0) (by linarith)
    obtain ⟨b1', b2'⟩ := pos (u := -u1) (by linarith) (mul_pos_of_neg_of_neg h0 h2) (x := b1 - b2) (y := b0 - b1) (by linarith)
    obtain ⟨c1, c2⟩ := pos (u := -u2) (by linarith) (mul_pos_of_neg_of_neg h1 h0) (x := b2 - b0) (y := b1 - b2) (by linarith)
    simp only [sub_pos, sub_neg] at a1 a2 b1' b2' c1 c2
    rcases lt_trichotomy b0 b1 with p | p | p
    · have x1 := a2.1 p; have x2 := b2'.2 p; linarith
    · rcases lt_trichotomy b1 b2 with q | q | q
      · have := b2'.1 q; linarith
      · exact ⟨p, q⟩
      · have := b1'.1 q; linarith
    · have x1 := a1.1 p; have x2 := b1'.2 p; linarith

/-- The last equations of section 4. -/
theorem final {w b : ℝ} (hw : w ≠ 0) (hb : b ^ 2 < 1) (h1 : 2 * w ^ 2 + b ^ 2 * (1 + w ^ 2 + w ^ 4) = 1)
    (h2 : w * w - b ^ 2 * w ^ 2 + b ^ 2 * w ^ 3 - b ^ 2 * w = 0)
    (h3 : w * (1 + b ^ 2 - 2 * b ^ 2 * w ^ 2) = 0 ∨ w * (-1 + (2 + w) * b ^ 2) = 0) : False := by
  have b0 := sq_nonneg b
  have w0 : 0 < w ^ 2 := by positivity
  have w1 : 2 * w ^ 2 ≤ 1 := by nlinarith [mul_nonneg b0 (by positivity : (0 : ℝ) ≤ 1 + w ^ 2 + w ^ 4)]
  have h2' : w = b ^ 2 * (1 + w - w ^ 2) := by
    apply mul_left_cancel₀ hw; linear_combination h2
  have wp : 0 < w := by
    by_contra hh
    push Not at hh
    -- `w (1 - b²) = b² (1 - w²)`
    have e : w * (1 - b ^ 2) = b ^ 2 * (1 - w ^ 2) := by linear_combination h2'
    have l : w * (1 - b ^ 2) < 0 := mul_neg_of_neg_of_pos (lt_of_le_of_ne hh hw) (by linarith)
    have r : 0 ≤ b ^ 2 * (1 - w ^ 2) := mul_nonneg b0 (by linarith)
    linarith
  rcases h3 with h | h
  · have := (mul_eq_zero.1 h).resolve_left hw
    nlinarith [mul_nonneg b0 (by linarith : (0 : ℝ) ≤ 1 - 2 * w ^ 2)]
  · have k := (mul_eq_zero.1 h).resolve_left hw
    have e : (2 * w - 1) * (w + 1) = 0 := by
      linear_combination (2 + w) * h2' + (1 + w - w ^ 2) * k
    have hw2 : w = 1 / 2 := by
      rcases mul_eq_zero.1 e with h | h <;> linarith
    rw [hw2] at k h1
    have : b ^ 2 = 2 / 5 := by linarith
    rw [this] at h1; norm_num at h1

theorem spl_false {D : Fin 6 → Fin 6 → ℝ} {q : Fin 4 → Fin 3 → Pr} (h : Conf spl D q) : False := by
  have N := fun x y k => h.ne x y k
  obtain ⟨s1, s2, a1, a2, hs⟩ := signs3 (x := D 0 1) (y := D 1 2) (z := D 2 0) (N _ _ (by decide)) (N _ _ (by decide))
    (N _ _ (by decide))
  obtain ⟨s4, s5, a4, a5, hs'⟩ := signs3 (x := D 4 3) (y := D 5 4) (z := D 3 5) (N _ _ (by decide)) (N _ _ (by decide))
    (N _ _ (by decide))
  have h' := h.flip (s := ![1, s1, s2, 1, s4, s5]) (by intro x; fin_cases x <;> simp [a1, a2, a4, a5])
  generalize hD : (fun x y => ![1, s1, s2, 1, s4, s5] x * ![1, s1, s2, 1, s4, s5] y * D x y) = D' at h'
  have f0 : s1 * D 0 1 = D' 0 1 := by rw [← hD]; simp
  have f1 : s1 * s2 * D 1 2 = D' 1 2 := by rw [← hD]; simp
  have f2 : s2 * D 2 0 = D' 2 0 := by rw [← hD]; simp
  have f3 : s4 * D 4 3 = D' 4 3 := by rw [← hD]; simp
  have f4 : s4 * s5 * D 5 4 = D' 5 4 := by rw [← hD]; simp [mul_comm]
  have f5 : s5 * D 3 5 = D' 3 5 := by rw [← hD]; simp
  rw [f0, f1, f2] at hs
  rw [f3, f4, f5] at hs'
  clear f0 f1 f2 f3 f4 f5 hD a1 a2 a4 a5 N h
  have h := h'; clear h'
  have N := fun x y k => h.ne x y k
  -- names
  obtain ⟨u0, U0⟩ : ∃ u, u = D' 0 1 := ⟨_, rfl⟩
  obtain ⟨u1, U1⟩ : ∃ u, u = D' 1 2 := ⟨_, rfl⟩
  obtain ⟨u2, U2⟩ : ∃ u, u = D' 2 0 := ⟨_, rfl⟩
  obtain ⟨v0, V0⟩ : ∃ u, u = D' 3 5 := ⟨_, rfl⟩
  obtain ⟨v1, V1⟩ : ∃ u, u = D' 4 3 := ⟨_, rfl⟩
  obtain ⟨v2, V2⟩ : ∃ u, u = D' 5 4 := ⟨_, rfl⟩
  obtain ⟨b0, B0⟩ : ∃ u, u = D' 5 0 := ⟨_, rfl⟩
  obtain ⟨b1, B1⟩ : ∃ u, u = D' 3 1 := ⟨_, rfl⟩
  obtain ⟨b2, B2⟩ : ∃ u, u = D' 4 2 := ⟨_, rfl⟩
  obtain ⟨c0, C0⟩ : ∃ u, u = D' 0 4 := ⟨_, rfl⟩
  obtain ⟨c1, C1⟩ : ∃ u, u = D' 1 5 := ⟨_, rfl⟩
  obtain ⟨c2, C2⟩ : ∃ u, u = D' 2 3 := ⟨_, rfl⟩
  obtain ⟨d0, D0⟩ : ∃ u, u = D' 0 3 := ⟨_, rfl⟩
  obtain ⟨d1, D1⟩ : ∃ u, u = D' 1 4 := ⟨_, rfl⟩
  obtain ⟨d2, D2⟩ : ∃ u, u = D' 2 5 := ⟨_, rfl⟩
  rw [← U0, ← U1, ← U2] at hs
  rw [← V1, ← V2, ← V0] at hs'
  have U0' : D' 1 0 = u0 := by rw [h.symm, U0]
  have U1' : D' 2 1 = u1 := by rw [h.symm, U1]
  have U2' : D' 0 2 = u2 := by rw [h.symm, U2]
  have V0' : D' 5 3 = v0 := by rw [h.symm, V0]
  have V1' : D' 3 4 = v1 := by rw [h.symm, V1]
  have V2' : D' 4 5 = v2 := by rw [h.symm, V2]
  have B0' : D' 0 5 = b0 := by rw [h.symm, B0]
  have B1' : D' 1 3 = b1 := by rw [h.symm, B1]
  have B2' : D' 2 4 = b2 := by rw [h.symm, B2]
  have C0' : D' 4 0 = c0 := by rw [h.symm, C0]
  have C1' : D' 5 1 = c1 := by rw [h.symm, C1]
  have C2' : D' 3 2 = c2 := by rw [h.symm, C2]
  have D0' : D' 3 0 = d0 := by rw [h.symm, D0]
  have D1' : D' 4 1 = d1 := by rw [h.symm, D1]
  have D2' : D' 5 2 = d2 := by rw [h.symm, D2]
  have nb0 : b0 ≠ 0 := by rw [B0]; exact N _ _ (by decide)
  have nb1 : b1 ≠ 0 := by rw [B1]; exact N _ _ (by decide)
  have nb2 : b2 ≠ 0 := by rw [B2]; exact N _ _ (by decide)
  have nc0 : c0 ≠ 0 := by rw [C0]; exact N _ _ (by decide)
  have nc1 : c1 ≠ 0 := by rw [C1]; exact N _ _ (by decide)
  have nc2 : c2 ≠ 0 := by rw [C2]; exact N _ _ (by decide)
  have lb : b0 ^ 2 < 1 := by rw [B0]; exact h.lt _ _ (by decide)
  have T := fun x y z a b c => h.tri x y z a b c
  -- (6)
  have d1e := T 0 1 4 (by decide) (by decide) (by decide)
  have d2e := T 1 2 5 (by decide) (by decide) (by decide)
  have d0e := T 2 0 3 (by decide) (by decide) (by decide)
  have c1e := T 3 1 5 (by decide) (by decide) (by decide)
  have c2e := T 4 2 3 (by decide) (by decide) (by decide)
  have c0e := T 5 0 4 (by decide) (by decide) (by decide)
  -- (2)
  have K := fun e he => h.comp e he
  have kA := K ![0, 1, 2, 3, 5, 4] (by decide)
  have kb1 := K ![3, 1, 5, 2, 0, 4] (by decide)
  have kb2 := K ![4, 2, 3, 0, 1, 5] (by decide)
  have kb0 := K ![5, 0, 4, 1, 2, 3] (by decide)
  have ka0 := K ![0, 1, 4, 2, 3, 5] (by decide)
  have ka1 := K ![1, 2, 5, 0, 4, 3] (by decide)
  have ka2 := K ![2, 0, 3, 1, 5, 4] (by decide)
  have S := fun x y => h.sq x y
  simp only [Fin.sum_univ_six] at S
  have s03 := S 0 3; have s14 := S 1 4; have s25 := S 2 5; have s01 := S 0 1; have s00 := S 0 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at kA kb0 kb1 kb2 ka0 ka1 ka2
  simp only [h.diag, U0', U1', U2', V0', V1', V2', B0', B1', B2', C0', C1', C2', D0', D1', D2', ← U0, ← U1, ← U2, ← V0, ← V1, ← V2, ← B0, ← B1, ← B2, ← C0, ← C1, ← C2, ← D0, ← D1, ← D2] at d0e d1e d2e c0e c1e c2e kA kb0 kb1 kb2 ka0 ka1 ka2 s03 s14 s25 s01 s00
  -- `u i ² = v i ²`
  have sqv : ∀ {u v c d' c' d : ℝ}, c ≠ 0 → d' = u * c → d' * d' = c * c * (v * v) → u ^ 2 = v ^ 2 := by
    intro u v c d' c' d hc e e'
    apply mul_left_cancel₀ (mul_ne_zero hc hc)
    rw [e] at e'; linear_combination e'
  have x0 : u0 ^ 2 = v0 ^ 2 := sqv (c := c0) (d' := d1) (c' := 0) (d := 0) nc0 d1e (by
    linear_combination d1 * d1e + ka0 - c2 * v0 * d2e - c2 * v0 * u1 * c1e - v0 ^ 2 * kb0 - v0 ^ 2 * c0 * c0e)
  have x1 : u1 ^ 2 = v1 ^ 2 := sqv (c := c1) (d' := d2) (c' := 0) (d := 0) nc1 d2e (by
    linear_combination d2 * d2e + ka1 - c0 * v1 * d0e - c0 * v1 * u2 * c2e - v1 ^ 2 * kb1 - v1 ^ 2 * c1 * c1e)
  have x2 : u2 ^ 2 = v2 ^ 2 := sqv (c := c2) (d' := d0) (c' := 0) (d := 0) nc2 d0e (by
    linear_combination d0 * d0e + ka2 - c1 * v2 * d1e - c1 * v2 * u0 * c0e - v2 ^ 2 * kb2 - v2 ^ 2 * c2 * c2e)
  -- opposite signs
  have neg : v0 = -u0 ∧ v1 = -u1 ∧ v2 = -u2 := by
    rcases hs with ⟨p0, p1, p2⟩ | ⟨p0, p1, p2⟩ <;> rcases hs' with ⟨q1, q2, q0⟩ | ⟨q1, q2, q0⟩
    · have := mul_pos (mul_pos p0 p1) p2; have := mul_pos (mul_pos q0 q2) q1; linarith
    · refine ⟨?_, ?_, ?_⟩
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 x0 with e | e <;> linarith
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 x1 with e | e <;> linarith
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 x2 with e | e <;> linarith
    · refine ⟨?_, ?_, ?_⟩
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 x0 with e | e <;> linarith
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 x1 with e | e <;> linarith
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 x2 with e | e <;> linarith
    · have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg p0 p1) p2
      have := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg q0 q2) q1; linarith
  obtain ⟨n0, n1, n2⟩ := neg
  subst n0 n1 n2
  -- the `b i` are equal, then the `u i`
  obtain ⟨y0, y1⟩ := all_equal (u0 := u0) (u1 := u1) (u2 := u2) (b0 := b0) (b1 := b1) (b2 := b2) hs
    (by linear_combination s03 - u2 * c2e + u1 * c0e) (by linear_combination s14 - u0 * c0e + u2 * c1e)
    (by linear_combination s25 - u1 * c1e + u0 * c2e)
  subst y0; subst y1
  have z1 : u2 ^ 2 = u1 ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero nb0 nb0)
    linear_combination kb0 + b0 * u2 * c0e - u1 * b0 * c2e
  have z2 : u0 ^ 2 = u2 ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero nb0 nb0)
    linear_combination kb1 + b0 * u0 * c1e - u2 * b0 * c0e
  have w : u1 = u0 ∧ u2 = u0 := by
    rcases hs with ⟨p0, p1, p2⟩ | ⟨p0, p1, p2⟩ <;> refine ⟨?_, ?_⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (z1.symm.trans z2.symm) with e | e <;> linarith
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 z2 with e | e <;> linarith
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (z1.symm.trans z2.symm) with e | e <;> linarith
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 z2 with e | e <;> linarith
  obtain ⟨w1, w2⟩ := w
  have nu : u0 ≠ 0 := by rcases hs with ⟨p, -, -⟩ | ⟨p, -, -⟩; exacts [p.ne', p.ne]
  rw [w1] at d2e c2e U1 s01
  rw [w2] at d0e c0e U2 s01 s00
  rw [c0e] at d1e s01 s00; rw [c1e] at d2e s01; rw [c2e] at d0e
  rw [d0e] at s01 s00; rw [d1e] at s01
  -- a constant matching
  have codes : ∀ k, ∃ w, ∀ d, arc spl d = true → edge w d = (d = q k 0 || d = q k 1 || d = q k 2) := fun k =>
    spl_matching _ (h.arcs k 0) _ (by rw [h.arcs, h.disj k 0 1 (by decide)]; rfl) _
      (by rw [h.arcs, h.disj k 0 2 (by decide), h.disj k 1 2 (by decide)]; rfl)
  choose w hw using codes
  have inn : ∀ k a, arc spl a = true → edge (w k) a = true → ∃ i, q k i = a := by
    intro k a ha he
    rw [hw k a ha] at he
    simp only [Bool.or_eq_true, decide_eq_true_eq] at he
    rcases he with (e | e) | e
    exacts [⟨0, e.symm⟩, ⟨1, e.symm⟩, ⟨2, e.symm⟩]
  have cov := constant (w 0) (w 1) (w 2) (w 3) (fun a ha => by
    obtain ⟨k, j, e⟩ := h.cover a ha
    have : edge (w k) a = true := by
      rw [hw k a ha, ← e]; fin_cases j <;> simp
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at this <;> simp [this])
  have cov' : ∃ k, w k = 0 ∨ w k = 7 := by
    rcases cov with e | e | e | e
    exacts [⟨0, e⟩, ⟨1, e⟩, ⟨2, e⟩, ⟨3, e⟩]
  obtain ⟨k, hk⟩ := cov'
  have o : ∀ a b, arc spl a = true → arc spl b = true → a ≠ b → edge (w k) a = true → edge (w k) b = true →
      D' a.1 b.1 - D' a.1 a.2 * D' a.2 b.1 - D' b.1 b.2 * D' a.1 b.2 + D' a.1 a.2 * D' b.1 b.2 * D' a.2 b.2 = 0 := by
    intro a b ha hb ab ea eb
    obtain ⟨i, hi⟩ := inn k a ha ea
    obtain ⟨j, hj⟩ := inn k b hb eb
    have := h.orth k i j (fun e => ab (by rw [← hi, ← hj, e]))
    rw [hi, hj] at this; exact this
  refine final (w := u0) (b := b0) nu lb (by linear_combination s00) (by linear_combination s01) ?_
  rcases hk with hk | hk
  · left
    have := o (0, 4) (1, 5) (by decide) (by decide) (by decide) (by rw [hk]; exact code0.1) (by rw [hk]; exact code0.2)
    dsimp only at this
    rw [← U0, ← C0, D1', ← C1, B0', V2', c0e, d1e, c1e, w2] at this
    linear_combination this
  · right
    have := o (3, 1) (4, 2) (by decide) (by decide) (by decide) (by rw [hk]; exact code7.1) (by rw [hk]; exact code7.2)
    dsimp only at this
    rw [V1', ← B1, ← D1, ← B2, C2', ← U1, d1e, c2e, w1] at this
    linear_combination this

end TightFrame
