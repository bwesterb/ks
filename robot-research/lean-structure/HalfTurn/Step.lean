import HalfTurn.Slope

/-! # One turn about the first axis: the condition `Within` is kept, with the bound growing by the angle of the turn -/

open Real Filter Topology

namespace HalfTurn

variable {w x y z T : ℝ}

/-- The first part, for one choice of signs: `G` is the value, `K` twice the speed. -/
theorem low_slope {G K T ρ : ℝ} (hG : cos (T / 2) - sin (T / 2) ≤ G)
    (hK : G = cos (T / 2) - sin (T / 2) → K < ρ * (cos (T / 2) + sin (T / 2))) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), cos ((T + ρ * h) / 2) - sin ((T + ρ * h) / 2) ≤ G * cos (h / 2) - K * sin (h / 2) := by
  rcases hG.lt_or_eq with h | h
  · have c1 : ContinuousAt (fun h : ℝ => cos ((T + ρ * h) / 2) - sin ((T + ρ * h) / 2)) 0 := by fun_prop
    have c2 : ContinuousAt (fun h : ℝ => G * cos (h / 2) - K * sin (h / 2)) 0 := by fun_prop
    exact ((c1.eventually_lt c2 (by simpa using h)).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  · have hd : HasDerivAt (fun h => G * cos (h / 2) - K * sin (h / 2) - (cos ((T + ρ * h) / 2) - sin ((T + ρ * h) / 2)))
        ((ρ * (cos (T / 2) + sin (T / 2)) - K) / 2) 0 := by
      have a1 : HasDerivAt (fun h : ℝ => h / 2) (1 / 2) 0 := (hasDerivAt_id (0 : ℝ)).div_const 2
      have a2 : HasDerivAt (fun h : ℝ => (T + ρ * h) / 2) (ρ / 2) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul ρ).const_add T).div_const 2
      have a3 := ((a1.cos.const_mul G).sub (a1.sin.const_mul K)).sub (a2.cos.sub a2.sin)
      convert a3 using 1
      simp; ring
    filter_upwards [eventually_pos_of_deriv hd (by simp [h]) (by linarith [hK h.symm])] with h h1
    linarith

/-- One pair, for entries that change continuously. -/
theorem pair_next {fw fa fb fc : ℝ → ℝ} (cw : Continuous fw) (ca : Continuous fa) (cb : Continuous fb) (cc : Continuous fc)
    {ρ : ℝ} (h : |fa 0 * fb 0| < |fw 0 * fc 0| ∨ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      arccos (fw h ^ 2 + fa h ^ 2 - fb h ^ 2 - fc h ^ 2) + arccos (fw h ^ 2 + fb h ^ 2 - fa h ^ 2 - fc h ^ 2) ≤ T + ρ * h) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Pair (fw h) (fa h) (fb h) (fc h) (T + ρ * h) := by
  rcases h with h | h
  · have := (ContinuousAt.eventually_lt (ca.mul cb).abs.continuousAt (cw.mul cc).abs.continuousAt h).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact this.mono fun _ h => Or.inl (le_of_lt h)
  · exact h.mono fun _ h => Or.inr h

theorem at_zero (w x y z : ℝ) : tw w x 0 = w ∧ tx w x 0 = x ∧ ty y z 0 = y ∧ tz y z 0 = z := by
  simp [tw, tx, ty, tz]

@[fun_prop] theorem cont_tw (w x : ℝ) : Continuous (tw w x) := by unfold tw; fun_prop
@[fun_prop] theorem cont_tx (w x : ℝ) : Continuous (tx w x) := by unfold tx; fun_prop
@[fun_prop] theorem cont_ty (w x : ℝ) : Continuous (ty w x) := by unfold ty; fun_prop
@[fun_prop] theorem cont_tz (w x : ℝ) : Continuous (tz w x) := by unfold tz; fun_prop

/-- **What has to be checked at one moment** for a turn about the first axis with speed `ρ` of the bound. -/
theorem next {ρ : ℝ} (hW : Within w x y z T)
    (hK : ∀ e₁ e₂ e₃ : ℝ, (e₁ = 1 ∨ e₁ = -1) → (e₂ = 1 ∨ e₂ = -1) → (e₃ = 1 ∨ e₃ = -1) →
      e₁ * x = |x| → e₂ * y = |y| → e₃ * z = |z| → w - |x| - |y| - |z| = cos (T / 2) - sin (T / 2) →
      x + e₁ * w + e₂ * z - e₃ * y < ρ * (cos (T / 2) + sin (T / 2)))
    (hxy : |x * y| < |w * z| ∨ ∀ᶠ h in 𝓝[>] (0 : ℝ), arccos (w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) +
      arccos ((w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2) * cos h + 2 * (y * z - w * x) * sin h) ≤ T + ρ * h)
    (hyz : |y * z| < |w * x| ∨ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      arccos ((w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2) * cos h + 2 * (y * z - w * x) * sin h) +
      arccos ((w ^ 2 + z ^ 2 - x ^ 2 - y ^ 2) * cos h + -(2 * (y * z + w * x)) * sin h) ≤ T + ρ * h)
    (hzx : |z * x| < |w * y| ∨ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      arccos ((w ^ 2 + z ^ 2 - x ^ 2 - y ^ 2) * cos h + -(2 * (y * z + w * x)) * sin h) +
      arccos (w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) ≤ T + ρ * h) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), At w x y z h (T + ρ * h) := by
  obtain ⟨z1, z2, z3, z4⟩ := at_zero w x y z
  have low : ∀ e₁ e₂ e₃ : ℝ, (e₁ = 1 ∨ e₁ = -1) → (e₂ = 1 ∨ e₂ = -1) → (e₃ = 1 ∨ e₃ = -1) →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), cos ((T + ρ * h) / 2) - sin ((T + ρ * h) / 2) ≤
        tw w x h - e₁ * tx w x h - e₂ * ty y z h - e₃ * tz y z h := by
    intro e₁ e₂ e₃ h1 h2 h3
    have a1 := sign_le (x := x) h1
    have a2 := sign_le (x := y) h2
    have a3 := sign_le (x := z) h3
    have := low_slope (G := w - e₁ * x - e₂ * y - e₃ * z) (K := x + e₁ * w + e₂ * z - e₃ * y) (T := T) (ρ := ρ)
      (by linarith [hW.low]) fun h => hK _ _ _ h1 h2 h3 (by linarith [hW.low]) (by linarith [hW.low])
        (by linarith [hW.low]) (by linarith [hW.low])
    refine this.mono fun h h4 => h4.trans (le_of_eq ?_)
    unfold tw tx ty tz; ring
  have l : ∀ᶠ h in 𝓝[>] (0 : ℝ), cos ((T + ρ * h) / 2) - sin ((T + ρ * h) / 2) ≤
      tw w x h - |tx w x h| - |ty y z h| - |tz y z h| := by
    have o : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
    have m : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
    filter_upwards [low 1 1 1 o o o, low 1 1 (-1) o o m, low 1 (-1) 1 o m o, low 1 (-1) (-1) o m m, low (-1) 1 1 m o o,
      low (-1) 1 (-1) m o m, low (-1) (-1) 1 m m o, low (-1) (-1) (-1) m m m] with h h1 h2 h3 h4 h5 h6 h7 h8
    refine abs3 ?_
    rintro e₁ e₂ e₃ (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> assumption
  have p1 := pair_next (T := T) (ρ := ρ) (cont_tw w x) (cont_tx w x) (cont_ty y z) (cont_tz y z) (by
    simp only [diag1, diag2]
    rw [z1, z2, z3, z4]; exact hxy)
  have p2 := pair_next (T := T) (ρ := ρ) (cont_tw w x) (cont_ty y z) (cont_tz y z) (cont_tx w x) (by
    have e2 : ∀ h, tw w x h ^ 2 + ty y z h ^ 2 - tz y z h ^ 2 - tx w x h ^ 2 = _ := fun h =>
      (sub_right_comm _ _ _).trans (diag2 w x y z h)
    have e3 : ∀ h, tw w x h ^ 2 + tz y z h ^ 2 - ty y z h ^ 2 - tx w x h ^ 2 = _ := fun h =>
      (sub_right_comm _ _ _).trans (diag3 w x y z h)
    simp only [e2, e3]
    rw [z1, z2, z3, z4]; exact hyz)
  have p3 := pair_next (T := T) (ρ := ρ) (cont_tw w x) (cont_tz y z) (cont_tx w x) (cont_ty y z) (by
    have e2 : ∀ h, tw w x h ^ 2 + tx w x h ^ 2 - tz y z h ^ 2 - ty y z h ^ 2 = _ := fun h =>
      (sub_right_comm _ _ _).trans (diag1 w x y z h)
    simp only [diag3, e2]
    rw [z1, z2, z3, z4]; exact hzx)
  filter_upwards [l, p1, p2, p3] with h h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem sign_eq {e x : ℝ} (h : e = 1 ∨ e = -1) (hx : e * x = |x|) : x = e * |x| := by
  rw [← hx]; rcases h with rfl | rfl <;> ring

/-- The speed of the first part. -/
theorem speed_sq {a b c e₁ e₂ e₃ : ℝ} (s1 : e₁ = 1 ∨ e₁ = -1) (s2 : e₂ = 1 ∨ e₂ = -1) (s3 : e₃ = 1 ∨ e₃ = -1)
    (h1 : w ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 = 1) (i1 : a * b ≤ w * c) (i3 : c * a ≤ w * b) :
    (e₁ * a + e₁ * w + e₂ * (e₃ * c) - e₃ * (e₂ * b)) ^ 2 + (w - a - b - c) ^ 2 ≤ 2 := by
  rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl <;> rcases s3 with rfl | rfl <;> linarith

/-- **Speed one**: at every moment before 90 degrees the condition continues a little, at any speed `r > 1`. -/
theorem next_one {r : ℝ} (hr : 1 < r) (h1 : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) (T0 : 0 ≤ T) (T1 : T < π / 2)
    (hW : Within w x y z T) : ∀ᶠ h in 𝓝[>] (0 : ℝ), At w x y z h (T + r * h) := by
  have hpi := pi_pos
  have wn := wall_nonneg T0 T1.le
  have w0 := w_pos h1 (wn.trans hW.low)
  have hxy := pair_cases h1 w0.le T0 T1.le hW.low hW.xy
  have hyz := pair_cases (a := y) (b := z) (c := x) (by linarith) w0.le T0 T1.le (by linarith [hW.low]) hW.yz
  have hzx := pair_cases (a := z) (b := x) (c := y) (by linarith) w0.le T0 T1.le (by linarith [hW.low]) hW.zx
  have E2 := entry2 h1
  have E3 := entry3 h1
  have R2 : -1 < w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2 := by nlinarith [sq_nonneg y]
  have R3 : -1 < w ^ 2 + z ^ 2 - x ^ 2 - y ^ 2 := by nlinarith [sq_nonneg z]
  have R2' : w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2 ≤ 1 := by nlinarith only [sq_nonneg x, sq_nonneg z, h1]
  have R3' : w ^ 2 + z ^ 2 - x ^ 2 - y ^ 2 ≤ 1 := by nlinarith only [sq_nonneg x, sq_nonneg y, h1]
  have A2 : ∀ h : ℝ, 0 ≤ h → arccos ((w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2) * cos h + 2 * (y * z - w * x) * sin h) ≤
      arccos (w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2) + h := fun h h0 =>
    angle_le R2.le R2' (by nlinarith [sq_nonneg (2 * (x * y + w * z))]) h0
  have A3 : ∀ h : ℝ, 0 ≤ h → arccos ((w ^ 2 + z ^ 2 - x ^ 2 - y ^ 2) * cos h + -(2 * (y * z + w * x)) * sin h) ≤
      arccos (w ^ 2 + z ^ 2 - x ^ 2 - y ^ 2) + h := fun h h0 =>
    angle_le R3.le R3' (by nlinarith [sq_nonneg (2 * (x * z - w * y))]) h0
  by_cases h0 : x = 0 ∧ y = 0 ∧ z = 0
  · -- the start: turn directly
    obtain ⟨rfl, rfl, rfl⟩ := h0
    have hw : w = 1 := by nlinarith
    subst hw
    have c : ContinuousAt (fun h : ℝ => T + r * h) 0 := by fun_prop
    have e1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), T + r * h < π / 2 :=
      (c.eventually (gt_mem_nhds (by simpa using T1))).filter_mono nhdsWithin_le_nhds
    filter_upwards [e1, self_mem_nhdsWithin] with h h2 h3
    have h3 : 0 < h := h3
    have h4 : h ≤ T + r * h := by nlinarith
    have s0 : 0 ≤ sin (h / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have e : tw 1 0 h = cos (h / 2) ∧ tx 1 0 h = sin (h / 2) ∧ ty 0 0 h = 0 ∧ tz 0 0 h = 0 := by simp [tw, tx, ty, tz]
    unfold At
    rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
    refine ⟨?_, Or.inl (by rw [mul_zero, mul_zero]), Or.inl (by rw [mul_zero, abs_zero]; exact abs_nonneg _),
      Or.inl (by rw [zero_mul, mul_zero])⟩
    rw [abs_of_nonneg s0, abs_zero, sub_zero, sub_zero]
    exact wall_anti h3.le h4 h2.le
  · refine next hW ?_ ?_ ?_ ?_
    · -- the first part
      intro e₁ e₂ e₃ s1 s2 s3 a1 a2 a3 heq
      have i1 := inside_of_eq h1 w0.le T0 T1.le heq.symm hW.xy
      have i2 := inside_of_eq (a := y) (b := z) (c := x) (by linarith) w0.le T0 T1.le (by linarith) hW.yz
      have i3 := inside_of_eq (a := z) (b := x) (c := y) (by linarith) w0.le T0 T1.le (by linarith) hW.zx
      have hR : 0 < cos (T / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hU : 0 ≤ sin (T / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have h2 := cos_sq_add_sin_sq (T / 2)
      have k1 : (x + e₁ * w + e₂ * z - e₃ * y) ^ 2 ≤ (cos (T / 2) + sin (T / 2)) ^ 2 := by
        have : (x + e₁ * w + e₂ * z - e₃ * y) ^ 2 + (w - |x| - |y| - |z|) ^ 2 ≤ 2 := by
          have := speed_sq s1 s2 s3 (w := w) (a := |x|) (b := |y|) (c := |z|) (by simpa only [sq_abs] using h1) i1 i3
          rwa [← sign_eq s1 a1, ← sign_eq s2 a2, ← sign_eq s3 a3] at this
        rw [heq] at this
        linarith
      have k2 := (abs_le.1 (abs_le_of_sq_le_sq k1 (by linarith))).2
      have k3 := mul_lt_mul_of_pos_right hr (by linarith : 0 < cos (T / 2) + sin (T / 2))
      linarith
    · rcases hxy with h | ⟨-, h⟩
      · exact Or.inl h
      · right
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht : 0 < t := ht
        have := A2 t ht.le
        have := mul_lt_mul_of_pos_right hr ht
        linarith
    · rcases hyz with h | ⟨h', h⟩
      · exact Or.inl h
      · right
        rw [sub_right_comm (w ^ 2 + y ^ 2), sub_right_comm (w ^ 2 + z ^ 2)] at h
        have neg : 2 * (y * z - w * x) * -(2 * (y * z + w * x)) ≤ 0 := by
          have := sq_le_sq.2 h'
          linarith
        have slope : ∀ c m : ℝ, -1 < c → c < 1 → 0 ≤ m → ∀ᶠ h in 𝓝[>] (0 : ℝ),
            arccos (c * cos h + m * sin h) ≤ arccos c + (r - 1) * h := fun c m c1 c2 m0 =>
          angle_slope c1 c2 (by linarith) (by
            have : 0 < √(1 - c ^ 2) := sqrt_pos.2 (by nlinarith only [c1, c2])
            linarith [mul_pos (sub_pos.2 hr) this])
        have case2 : w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2 < 1 → 0 ≤ 2 * (y * z - w * x) → ∀ᶠ h in 𝓝[>] (0 : ℝ),
            arccos ((w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2) * cos h + 2 * (y * z - w * x) * sin h) +
            arccos ((w ^ 2 + z ^ 2 - x ^ 2 - y ^ 2) * cos h + -(2 * (y * z + w * x)) * sin h) ≤ T + r * h := by
          intro c2 m0
          filter_upwards [slope _ _ R2 c2 m0, self_mem_nhdsWithin] with t h2 ht
          have := A3 t (le_of_lt ht)
          linarith
        have case3 : w ^ 2 + z ^ 2 - x ^ 2 - y ^ 2 < 1 → 0 ≤ -(2 * (y * z + w * x)) → ∀ᶠ h in 𝓝[>] (0 : ℝ),
            arccos ((w ^ 2 + y ^ 2 - x ^ 2 - z ^ 2) * cos h + 2 * (y * z - w * x) * sin h) +
            arccos ((w ^ 2 + z ^ 2 - x ^ 2 - y ^ 2) * cos h + -(2 * (y * z + w * x)) * sin h) ≤ T + r * h := by
          intro c2 m0
          filter_upwards [slope _ _ R3 c2 m0, self_mem_nhdsWithin] with t h2 ht
          have := A2 t (le_of_lt ht)
          linarith
        rcases R2'.lt_or_eq with c2 | c2
        · by_cases m2 : 0 ≤ 2 * (y * z - w * x)
          · exact case2 c2 m2
          · rcases R3'.lt_or_eq with c3 | c3
            · refine case3 c3 ?_
              by_contra hn
              push Not at m2 hn
              linarith [mul_pos_of_neg_of_neg m2 hn]
            · exfalso
              have hx : x = 0 := by nlinarith only [sq_nonneg x, sq_nonneg y, c3, h1]
              have hy : y = 0 := by nlinarith only [sq_nonneg x, sq_nonneg y, c3, h1]
              rw [hx, hy] at m2; simp at m2
        · have hx : x = 0 := by nlinarith only [sq_nonneg x, sq_nonneg z, c2, h1]
          have hz : z = 0 := by nlinarith only [sq_nonneg x, sq_nonneg z, c2, h1]
          refine case3 ?_ (by rw [hx, hz]; simp)
          refine lt_of_le_of_ne R3' fun c3 => h0 ⟨hx, ?_, hz⟩
          nlinarith only [sq_nonneg x, sq_nonneg y, c3, h1]
    · rcases hzx with h | ⟨-, h⟩
      · exact Or.inl h
      · right
        rw [sub_right_comm (w ^ 2 + x ^ 2)] at h
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht : 0 < t := ht
        have := A3 t ht.le
        have := mul_lt_mul_of_pos_right hr ht
        linarith

/-- Turns about one axis add up. -/
theorem at_add (w x y z s t T' : ℝ) : At (tw w x s) (tx w x s) (ty y z s) (tz y z s) t T' ↔ At w x y z (s + t) T' := by
  have e1 : tw (tw w x s) (tx w x s) t = tw w x (s + t) := by
    unfold tw tx; rw [show (s + t) / 2 = s / 2 + t / 2 by ring, cos_add, sin_add]; ring
  have e2 : tx (tw w x s) (tx w x s) t = tx w x (s + t) := by
    unfold tw tx; rw [show (s + t) / 2 = s / 2 + t / 2 by ring, cos_add, sin_add]; ring
  have e3 : ty (ty y z s) (tz y z s) t = ty y z (s + t) := by
    unfold ty tz; rw [show (s + t) / 2 = s / 2 + t / 2 by ring, cos_add, sin_add]; ring
  have e4 : tz (ty y z s) (tz y z s) t = tz y z (s + t) := by
    unfold ty tz; rw [show (s + t) / 2 = s / 2 + t / 2 by ring, cos_add, sin_add]; ring
  unfold At; rw [e1, e2, e3, e4]

theorem at_zero' (w x y z T' : ℝ) : At w x y z 0 T' ↔ Within w x y z T' := by
  obtain ⟨z1, z2, z3, z4⟩ := at_zero w x y z
  unfold At; rw [z1, z2, z3, z4]

theorem closed_at (w x y z : ℝ) {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    IsClosed {h | At w x y z (a h) (b h)} := by
  have p : ∀ {fw fa fb fc : ℝ → ℝ}, Continuous fw → Continuous fa → Continuous fb → Continuous fc →
      IsClosed {h | Pair (fw (a h)) (fa (a h)) (fb (a h)) (fc (a h)) (b h)} := by
    intro fw fa fb fc c1 c2 c3 c4
    have := continuous_arccos
    have d1 : IsClosed {h | |fa (a h) * fb (a h)| ≤ |fw (a h) * fc (a h)|} := isClosed_le (by fun_prop) (by fun_prop)
    have d2 : IsClosed {h | arccos (fw (a h) ^ 2 + fa (a h) ^ 2 - fb (a h) ^ 2 - fc (a h) ^ 2) +
        arccos (fw (a h) ^ 2 + fb (a h) ^ 2 - fa (a h) ^ 2 - fc (a h) ^ 2) ≤ b h} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact d1.union d2
  have l : IsClosed {h | cos (b h / 2) - sin (b h / 2) ≤ tw w x (a h) - |tx w x (a h)| - |ty y z (a h)| - |tz y z (a h)|} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have e : {h | At w x y z (a h) (b h)} = _ ∩ (_ ∩ (_ ∩ _)) := Set.ext fun h =>
    ⟨fun k => ⟨k.low, k.xy, k.yz, k.zx⟩, fun k => ⟨k.1, k.2.1, k.2.2.1, k.2.2.2⟩⟩
  rw [e]
  exact l.inter ((p (cont_tw w x) (cont_tx w x) (cont_ty y z) (cont_tz y z)).inter
    ((p (cont_tw w x) (cont_ty y z) (cont_tz y z) (cont_tx w x)).inter
      (p (cont_tw w x) (cont_tz y z) (cont_tx w x) (cont_ty y z))))

theorem run {r H : ℝ} (hr : 1 < r) (h1 : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) (T0 : 0 ≤ T) (H0 : 0 ≤ H)
    (T1 : T + r * H ≤ π / 2) (hW : Within w x y z T) : At w x y z H (T + r * H) := by
  have := IsClosed.Icc_subset_of_forall_exists_gt (a := 0) (b := H) (s := {h | At w x y z h (T + r * h)})
    ((closed_at w x y z continuous_id (by fun_prop)).inter isClosed_Icc)
    (by show At w x y z 0 (T + r * 0); rw [mul_zero, add_zero, at_zero']; exact hW) (by
      rintro h ⟨h2, h3, h4⟩ t ht
      have h2 : Within _ _ _ _ _ := h2
      have n := next_one hr (unit_at h1 h) (by nlinarith) (by nlinarith) h2
      have n2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ t - h :=
        ((ge_mem_nhds (sub_pos.2 ht)) : ∀ᶠ s in 𝓝 (0 : ℝ), s ≤ t - h).filter_mono nhdsWithin_le_nhds
      obtain ⟨s, h5, h6, h7⟩ := (n.and (n2.and self_mem_nhdsWithin)).exists
      have h7 : 0 < s := h7
      refine ⟨h + s, ?_, by linarith, by linarith⟩
      have := (at_add _ _ _ _ _ _ _).1 h5
      show At w x y z (h + s) (T + r * (h + s))
      rwa [mul_add, ← add_assoc])
  exact this ⟨H0, le_rfl⟩

/-- **A turn by `H ≥ 0` about the first axis**: the bound grows by `H`, up to 90 degrees. -/
theorem step_x {H : ℝ} (h1 : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) (T0 : 0 ≤ T) (H0 : 0 ≤ H) (T1 : T + H ≤ π / 2)
    (hW : Within w x y z T) : At w x y z H (T + H) := by
  rcases H0.eq_or_lt with rfl | H0
  · rw [add_zero, at_zero']; exact hW
  · have c := closed_at w x y z continuous_id (continuous_const (y := T + H))
    have : Set.Ioo 0 H ⊆ {h | At w x y z h (T + H)} := by
      rintro h ⟨h2, h3⟩
      have := run (r := H / h) (H := h) ((one_lt_div h2).2 h3) h1 T0 h2.le (by rwa [div_mul_cancel₀ _ h2.ne']) hW
      rwa [div_mul_cancel₀ _ h2.ne'] at this
    have := c.closure_subset_iff.2 this
    rw [closure_Ioo H0.ne] at this
    exact this ⟨H0.le, le_rfl⟩

end HalfTurn
