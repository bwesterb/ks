import RotatingSectors.Curve

/-! # The normalising constant (math-model 107zk, section 3)

The integral is bounded by a left Riemann sum with 400 steps in `a = θ/(π-θ)`; the integrand decreases.  (The text uses convexity and sixteen steps.) -/

open Real MeasureTheory intervalIntegral Set

namespace RotatingSectors

/-- The rational bound for `2 g` at `a = k/400`. -/
def tay (y : ℚ) : ℚ := 1 + y * (1 + y / 2 * (1 + y / 3 * (1 + y / 4 * (1 + y / 5 * (1 + y / 6 * (1 + y / 7))))))
def AA (k : ℕ) : ℚ := 157 / 50 * 400 / (400 + k)
def XX (k : ℕ) : ℚ := 157 / 50 * k / (400 + k)
def CC (k : ℕ) : ℚ := 1 - XX k ^ 2 / 2 + XX k ^ 4 / 24
def YY (k : ℕ) : ℚ := AA k * (XX k - XX k ^ 3 / 6) / CC k
def hh (k : ℕ) : ℚ := 2 * CC k / (CC k + tay (YY k))
def up (k : ℕ) : ℕ := ⌈hh k * 1000000⌉₊

theorem good : ∀ k < 400, 0 < CC k ∧ 0 ≤ YY k ∧ hh k * 1000000 ≤ up k := by
  have h : ∀ k < 400, 0 < CC k ∧ 0 ≤ YY k := by decide +kernel
  exact fun k hk => ⟨(h k hk).1, (h k hk).2, Nat.le_ceil _⟩

theorem up_sum : (∑ k ∈ Finset.range 400, up k) * 64 ≤ 1063 * 40000 * 100 := by decide +kernel

/-- The partition. -/
noncomputable def th (k : ℕ) : ℝ := π * k / (400 + k)

theorem th_facts (k : ℕ) (h : k < 400) : 0 ≤ th k ∧ th k < π / 2 ∧ π - th k = π * 400 / (400 + k) := by
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have k1 : (k : ℝ) < 400 := by exact_mod_cast h
  have p := pi_pos
  refine ⟨by unfold th; positivity, ?_, by unfold th; field_simp; ring⟩
  unfold th; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith

theorem tay_le {y : ℝ} (h : 0 ≤ y) : 1 + y * (1 + y / 2 * (1 + y / 3 * (1 + y / 4 * (1 + y / 5 * (1 + y / 6 * (1 + y / 7)))))) ≤ exp y := by
  refine le_trans (le_of_eq ?_) (sum_le_exp_of_nonneg h 8)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring

/-- `2 g(sig (th k)) ≤ hh k`. -/
theorem two_g (k : ℕ) (h : k < 400) : 2 * g (sig (th k)) ≤ (hh k : ℝ) := by
  obtain ⟨t0, t1, t2⟩ := th_facts k h
  obtain ⟨c0, y0, -⟩ := good k h
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have cc := cos_pos' t0 t1
  have p1 : (157 : ℝ) / 50 ≤ π := by have := pi_gt_d2; linarith
  have p2 : π < 3.15 := pi_lt_d2
  have k1 : (k : ℝ) < 400 := by exact_mod_cast h
  have xe : ((XX k : ℚ) : ℝ) = 157 / 50 * k / (400 + k) := by unfold XX; push_cast; ring
  have ae : ((AA k : ℚ) : ℝ) = 157 / 50 * 400 / (400 + k) := by unfold AA; push_cast; ring
  set X : ℝ := ((XX k : ℚ) : ℝ) with hX
  have x0 : 0 ≤ X := by rw [xe]; positivity
  have xt : X ≤ th k := by rw [xe]; unfold th; gcongr
  have at' : ((AA k : ℚ) : ℝ) ≤ π - th k := by rw [ae, t2]; gcongr
  have a0 : (0 : ℝ) ≤ ((AA k : ℚ) : ℝ) := by rw [ae]; positivity
  have ce : ((CC k : ℚ) : ℝ) = 1 - X ^ 2 / 2 + X ^ 4 / 24 := by unfold CC; push_cast; ring
  have c0' : (0 : ℝ) < ((CC k : ℚ) : ℝ) := by exact_mod_cast c0
  have cosX : cos X ≤ ((CC k : ℚ) : ℝ) := by 
    rw [ce]
    have a := sin_ge_sub_cube (show 0 ≤ X / 2 by linarith)
    have b : 0 ≤ X / 2 - (X / 2) ^ 3 / 6 := by nlinarith [mul_nonneg x0 x0, show X < 2 by linarith]
    have c : cos X = 1 - 2 * sin (X / 2) ^ 2 := by rw [← cos_two_mul_eq_one_sub]; ring_nf
    have d := mul_self_le_mul_self b a
    rw [c]; nlinarith [sq_nonneg (X ^ 3)]
  have ct : cos (th k) ≤ ((CC k : ℚ) : ℝ) := (cos_le_cos_of_nonneg_of_le_pi x0 (by linarith [pi_pos]) xt).trans cosX
  have Xh : X < π / 2 := lt_of_le_of_lt xt t1
  have cX := cos_pos' x0 Xh
  have x2 : X < 1.58 := by linarith
  have sn : 0 ≤ X - X ^ 3 / 6 := by nlinarith [mul_nonneg x0 x0]
  have tX : (X - X ^ 3 / 6) / ((CC k : ℚ) : ℝ) ≤ tan (th k) := by
    have a : (X - X ^ 3 / 6) / ((CC k : ℚ) : ℝ) ≤ tan X := by
      rw [tan_eq_sin_div_cos]; exact div_le_div₀ (sin_nonneg_of_nonneg_of_le_pi x0 (by linarith)) (sin_ge_sub_cube x0) cX cosX
    refine a.trans ?_
    rcases xt.eq_or_lt with e | l
    · rw [e]
    · exact (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) t1 l).le
  have ye : ((YY k : ℚ) : ℝ) ≤ (π - th k) * tan (th k) := by
    have : ((YY k : ℚ) : ℝ) = ((AA k : ℚ) : ℝ) * ((X - X ^ 3 / 6) / ((CC k : ℚ) : ℝ)) := by unfold YY; push_cast; ring
    rw [this]; exact mul_le_mul at' tX (div_nonneg sn c0'.le) (a0.trans at')
  have y0' : (0 : ℝ) ≤ ((YY k : ℚ) : ℝ) := by exact_mod_cast y0
  have E : exp (2 * sig (th k)) = exp ((π - th k) * tan (th k)) / cos (th k) := by
    unfold sig; rw [show 2 * (((π - th k) * tan (th k) - log (cos (th k))) / 2) = (π - th k) * tan (th k) - log (cos (th k)) by ring, exp_sub, exp_log cc]
  have tt : ((tay (YY k) : ℚ) : ℝ) ≤ exp ((π - th k) * tan (th k)) := by
    refine le_trans ?_ (exp_le_exp.2 ye)
    have := tay_le y0'; unfold tay; push_cast; exact this
  have t0' : (0 : ℝ) < ((tay (YY k) : ℚ) : ℝ) := by
    have : 0 < tay (YY k) := by unfold tay; positivity
    exact_mod_cast this
  have low : ((tay (YY k) : ℚ) : ℝ) / ((CC k : ℚ) : ℝ) ≤ exp (2 * sig (th k)) := by
    rw [E]; exact div_le_div₀ (exp_pos _).le tt cc ct
  have : ((hh k : ℚ) : ℝ) = 2 * (1 / (1 + ((tay (YY k) : ℚ) : ℝ) / ((CC k : ℚ) : ℝ))) := by unfold hh; push_cast; field_simp
  rw [this]; unfold g
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by linarith)) (by norm_num)

theorem jj_step {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) (h1 : b < π / 2) : ∫ θ in a..b, jj θ ≤ 2 * g (sig a) * (π / (π - b) - π / (π - a)) := by
  have sub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left h0
  have q : ∀ y ∈ Icc a b, 0 < π - y := fun y hy => by linarith [hy.2, pi_pos]
  have c : ContinuousOn (fun θ => π / (π - θ) ^ 2) (Icc a b) := ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => pow_ne_zero 2 (q y hy).ne'
  have e : ∫ θ in a..b, π / (π - θ) ^ 2 = π / (π - b) - π / (π - a) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun θ => π / (π - θ)) (fun θ hθ => ?_) (by rw [← uIcc_of_le h] at c; exact c.intervalIntegrable)
    rw [uIcc_of_le h] at hθ
    have d : HasDerivAt (fun θ => π / (π - θ)) _ θ := (hasDerivAt_const θ π).div ((hasDerivAt_id θ).const_sub π) (q θ hθ).ne'
    exact d.congr_deriv (by ring)
  rw [← e, ← intervalIntegral.integral_const_mul]
  refine integral_mono_on h (by have := (jj_cont h1).mono sub; rw [← uIcc_of_le h] at this; exact this.intervalIntegrable) (by have := c.const_smul (2 * g (sig a)); rw [← uIcc_of_le h] at this; exact this.intervalIntegrable) fun θ hθ => ?_
  have := g_anti (sig_mono h0 (lt_of_le_of_lt hθ.2 h1) hθ.1)
  unfold jj; exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg pi_pos.le (by positivity))

theorem jj_sum {Θ : ℝ} (h0 : 0 ≤ Θ) (h1 : Θ < π / 2) : ∀ m ≤ 400, ∫ θ in (0 : ℝ)..min Θ (th m), jj θ ≤ ∑ k ∈ Finset.range m, (up k : ℝ) / 400000000 := by
  intro m
  induction m with
  | zero => intro _; simp [th, h0]
  | succ m ih =>
    intro hm
    have ih := ih (by omega)
    obtain ⟨t0, t1, t2⟩ := th_facts m (by omega)
    have hk := (good m (by omega)).2.2
    have hk' : ((hh m : ℚ) : ℝ) * 1000000 ≤ up m := by exact_mod_cast hk
    have tg := two_g m (by omega)
    have gp := g_pos (sig (th m))
    rw [Finset.sum_range_succ]
    have p := pi_pos
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have mono : th m ≤ th (m + 1) := by
      unfold th; rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith
    rcases le_total Θ (th m) with l | l
    · rw [min_eq_left (l.trans mono)]; rw [min_eq_left l] at ih
      have : (0 : ℝ) ≤ (up m : ℝ) / 400000000 := by positivity
      linarith
    · rw [min_eq_right l] at ih
      set b := min Θ (th (m + 1)) with hb
      have ab : th m ≤ b := le_min l mono
      have b1 : b < π / 2 := lt_of_le_of_lt (min_le_left _ _) h1
      have ii : ∀ u v, 0 ≤ u → u ≤ v → v < π / 2 → IntervalIntegrable jj volume u v := fun u v a1 a2 a3 => by
        have := (jj_cont a3).mono (Icc_subset_Icc_left a1); rw [← uIcc_of_le a2] at this; exact this.intervalIntegrable
      rw [← integral_add_adjacent_intervals (ii 0 (th m) le_rfl t0 t1) (ii (th m) b t0 ab b1)]
      have st := jj_step t0 ab b1
      have d : π / (π - b) - π / (π - th m) ≤ 1 / 400 := by
        have b2 : b ≤ th (m + 1) := min_le_right _ _
        have e1 : π / (π - th m) = (400 + m) / 400 := by rw [t2]; field_simp
        have e2 : π * 400 / (400 + (m + 1)) ≤ π - b := by
          have : π - th (m + 1) = π * 400 / (400 + (m + 1)) := by unfold th; push_cast; field_simp; ring
          linarith
        have e3 : π / (π - b) ≤ (400 + (m + 1)) / 400 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          rw [div_le_iff₀ (by positivity)] at e2; linarith
        rw [e1]; linarith
      have d0 : 2 * g (sig (th m)) * (π / (π - b) - π / (π - th m)) ≤ 2 * g (sig (th m)) * (1 / 400) := mul_le_mul_of_nonneg_left d (by linarith)
      have : 2 * g (sig (th m)) * (1 / 400) ≤ (up m : ℝ) / 400000000 := by linarith
      linarith

/-- **The bound of section 3.** -/
theorem mass_le {Θ : ℝ} (h0 : 0 ≤ Θ) (h1 : Θ < π / 2) : ∫ θ in (0 : ℝ)..Θ, pp θ * mm θ ≤ 7463 / 6400 := by
  have a := total h0 h1
  have b := jj_sum h0 h1 400 le_rfl
  have c : th 400 = π / 2 := by unfold th; push_cast; ring
  rw [c, min_eq_left h1.le, ← Finset.sum_div] at b
  have d : ((∑ k ∈ Finset.range 400, up k : ℕ) : ℝ) * 64 ≤ 1063 * 40000 * 100 := by exact_mod_cast up_sum
  push_cast at d
  have : (∑ k ∈ Finset.range 400, (up k : ℝ)) / 400000000 ≤ 1063 / 6400 := by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
  linarith

end RotatingSectors
