import SharedWinner.Average

/-!
# The integrals over the height

`F' = eta`; at the heights `z = 2t/(1+2t^2)`, `t` rational, `F` and `eta` are arctangents of rational
numbers.  Generated numbers: `num_*`.
-/

open MeasureTheory Set

namespace SharedWinner

/-- An antiderivative of `eta`. -/
noncomputable def F (z : ℝ) : ℝ := z * eta z - Real.arctan √(1 - 2 * z ^ 2)

lemma hasDerivAt_F {z : ℝ} (h0 : 0 < z) (h1 : 2 * z ^ 2 < 1) : HasDerivAt F (eta z) z := by
  have p : (0:ℝ) < 1 - 2 * z ^ 2 := by linarith
  have hs : HasDerivAt (fun z : ℝ => √(1 - 2 * z ^ 2)) (-(2 * z) / √(1 - 2 * z ^ 2)) z := by
    have h : HasDerivAt (fun z : ℝ => 1 - 2 * z ^ 2) (-(4 * z)) z := by
      have := ((hasDerivAt_pow 2 z).const_mul 2).const_sub 1
      convert this using 1; push_cast; ring
    convert h.sqrt p.ne' using 1; field_simp; ring
  have hq := (hs.div (hasDerivAt_id z) h0.ne').arctan
  have hF := ((hasDerivAt_id z).mul hq).sub hs.arctan
  have sp := Real.sqrt_pos.2 p
  have sq := Real.sq_sqrt p.le
  refine hF.congr_deriv ?_
  set s := √(1 - 2 * z ^ 2) with hs'
  have e1 : (1 + s ^ 2) = 2 * (1 - z ^ 2) := by rw [sq]; ring
  have e2 : (0:ℝ) < 1 - z ^ 2 := by nlinarith
  have e3 : z ^ 2 + s ^ 2 = 1 - z ^ 2 := by rw [sq]; ring
  have e4 : 1 / (1 + (s / z) ^ 2) = z ^ 2 / (1 - z ^ 2) := by
    rw [← e3]; field_simp
  have e5 : -(2 * z) / s * z - s = -1 / s := by
    field_simp; linarith
  simp only [id, Pi.div_apply]
  rw [e1, e4, mul_one, e5]
  unfold eta
  rw [← hs']
  field_simp
  ring

lemma continuousOn_eta {l r : ℝ} (h0 : 0 < l) : ContinuousOn eta (Icc l r) := by
  unfold eta
  refine Real.continuous_arctan.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  intro z hz; exact (h0.trans_le hz.1).ne'

lemma integral_eta {l r : ℝ} (h0 : 0 < l) (h1 : l ≤ r) (h2 : 2 * r ^ 2 ≤ 1) (A B : ℝ) :
    ∫ z in l..r, (A + B * eta z) = A * (r - l) + B * (F r - F l) := by
  have c := continuousOn_eta (r := r) h0
  have cF : ContinuousOn F (Icc l r) := by
    unfold F
    exact (continuousOn_id.mul c).sub (Real.continuous_arctan.comp_continuousOn (by fun_prop))
  have i : IntervalIntegrable eta volume l r :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le h1])
  rw [intervalIntegral.integral_add (by simp) (i.const_mul B), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1 cF (fun z hz => hasDerivAt_F
      (h0.trans hz.1) (by nlinarith [hz.1, hz.2])) i, smul_eq_mul]
  ring

lemma eta_anti {z w : ℝ} (h0 : 0 < z) (h : z ≤ w) : eta w ≤ eta z := by
  unfold eta
  refine Real.arctan_strictMono.monotone ?_
  have : √(1 - 2 * w ^ 2) ≤ √(1 - 2 * z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  exact div_le_div₀ (Real.sqrt_nonneg _) this h0 h

/-! ### The two ends -/

/-- The least height at which a base can be won: `1/√3`. -/
noncomputable def z1 : ℝ := (√3)⁻¹

/-- The largest height at which a ray can be beaten: `1/√2`. -/
noncomputable def z2 : ℝ := (√2)⁻¹

lemma z1_pos : 0 < z1 := by unfold z1; positivity
lemma z1_sq : z1 ^ 2 = 1 / 3 := by unfold z1; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
lemma z2_pos : 0 < z2 := by unfold z2; positivity
lemma z2_sq : z2 ^ 2 = 1 / 2 := by unfold z2; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma F_z2 : F z2 = 0 := by unfold F eta; rw [z2_sq]; norm_num

lemma F_z1 : F z1 = z1 * (Real.pi / 4) - Real.pi / 6 := by
  have e : √(1 - 2 * z1 ^ 2) = z1 := by
    rw [z1_sq, show (1 - 2 * (1 / 3) : ℝ) = z1 ^ 2 by rw [z1_sq]; norm_num, Real.sqrt_sq z1_pos.le]
  unfold F eta
  rw [e, div_self z1_pos.ne', Real.arctan_one]
  congr 1
  rw [← Real.arctan_tan (x := Real.pi / 6) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    Real.tan_pi_div_six]
  unfold z1; rw [one_div]

/-! ### Arctangents of rational numbers -/

noncomputable def atanSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1)

lemma hasDerivAt_atanSum (n : ℕ) (x : ℝ) :
    HasDerivAt (atanSum n) ((1 - (-x ^ 2) ^ n) / (1 + x ^ 2)) x := by
  have h : HasDerivAt (atanSum n) (∑ i ∈ Finset.range n, (-x ^ 2) ^ i) x := by
    unfold atanSum
    refine HasDerivAt.fun_sum fun i _ => ?_
    have := ((hasDerivAt_pow (2 * i + 1) x).const_mul ((-1) ^ i)).div_const (2 * i + 1 : ℝ)
    refine this.congr_deriv ?_
    have : (2 * i + 1 : ℝ) ≠ 0 := by positivity
    rw [neg_pow (x ^ 2) i, ← pow_mul]; push_cast; field_simp
  refine h.congr_deriv ?_
  have : (1 + x ^ 2) ≠ 0 := by positivity
  rw [eq_div_iff this, ← geom_sum_mul_neg]; ring

lemma atan_series {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    atanSum (2 * n) x ≤ Real.arctan x ∧ Real.arctan x ≤ atanSum (2 * n + 1) x := by
  have z : ∀ n, atanSum n 0 = 0 := fun n => by simp [atanSum]
  have d : ∀ m y, HasDerivAt (fun y => Real.arctan y - atanSum m y)
      ((-y ^ 2) ^ m / (1 + y ^ 2)) y := fun m y => by
    refine ((Real.hasDerivAt_arctan y).sub (hasDerivAt_atanSum m y)).congr_deriv ?_
    ring
  constructor
  · have m : MonotoneOn (fun y => Real.arctan y - atanSum (2 * n) y) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (d _ y).continuousAt.continuousWithinAt)
        (fun y _ => (d _ y).differentiableAt.differentiableWithinAt) fun y _ => ?_
      rw [(d _ y).deriv, pow_mul]; positivity
    have := m (self_mem_Ici) hx hx
    simp only [z, Real.arctan_zero, sub_zero] at this; linarith
  · have m : AntitoneOn (fun y => Real.arctan y - atanSum (2 * n + 1) y) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun y _ => (d _ y).continuousAt.continuousWithinAt)
        (fun y _ => (d _ y).differentiableAt.differentiableWithinAt) fun y _ => ?_
      rw [(d _ y).deriv, pow_succ, pow_mul]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      nlinarith [mul_nonneg (pow_nonneg (sq_nonneg (-y ^ 2)) n) (sq_nonneg y)]
    have := m (self_mem_Ici) hx hx
    simp only [z, Real.arctan_zero, sub_zero] at this; linarith

lemma atan_bounds {x l r A B : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ x) (h2 : x ≤ r)
    (hA : A < atanSum 16 l) (hB : atanSum 17 r < B) : A < Real.arctan x ∧ Real.arctan x < B :=
  ⟨hA.trans_le ((atan_series h0 8).1.trans (Real.arctan_strictMono.monotone h1)),
    ((Real.arctan_strictMono.monotone h2).trans (atan_series (h0.trans (h1.trans h2)) 8).2).trans_lt hB⟩

lemma eta_rat {z s : ℝ} (h1 : 0 ≤ s) (h : s ^ 2 + 2 * z ^ 2 = 1) :
    eta z = Real.arctan (s / z) ∧ F z = z * eta z - Real.arctan s := by
  have e : √(1 - 2 * z ^ 2) = s := by rw [← h, add_sub_cancel_right, Real.sqrt_sq h1]
  unfold F eta; rw [e]; exact ⟨rfl, rfl⟩

lemma num_q : ((46364760840 / 10 ^ 11 : ℝ) < eta (2/3) ∧ eta (2/3) < 46364760961 / 10 ^ 11) ∧
    (-1265215040 / 10 ^ 11 : ℝ) < F (2/3) ∧ F (2/3) < -1265214639 / 10 ^ 11 := by
  have h1 : (46364760840 / 10 ^ 11 : ℝ) < Real.arctan (1/2) ∧ Real.arctan (1/2) < 46364760961 / 10 ^ 11 :=
    atan_bounds (l := 50000000000 / 10 ^ 11) (r := 50000000000 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  have h2 : (32175055379 / 10 ^ 11 : ℝ) < Real.arctan (1/3) ∧ Real.arctan (1/3) < 32175055500 / 10 ^ 11 :=
    atan_bounds (l := 33333333333 / 10 ^ 11) (r := 33333333334 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  obtain ⟨e1, e2⟩ := eta_rat (z := 2/3) (s := 1/3) (by norm_num) (by norm_num)
  rw [show (1/3 / (2/3) : ℝ) = 1/2 by norm_num] at e1
  rw [e2, e1]
  refine ⟨h1, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma num_h : ((39271356098 / 10 ^ 11 : ℝ) < eta (52970000/78058209) ∧ eta (52970000/78058209) < 39271356219 / 10 ^ 11) ∧
    (-753012140 / 10 ^ 11 : ℝ) < F (52970000/78058209) ∧ F (52970000/78058209) < -753011739 / 10 ^ 11 := by
  have h1 : (39271356098 / 10 ^ 11 : ℝ) < Real.arctan (21941791/52970000) ∧ Real.arctan (21941791/52970000) < 39271356219 / 10 ^ 11 :=
    atan_bounds (l := 41423052671 / 10 ^ 11) (r := 41423052672 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  have h2 : (27402402921 / 10 ^ 11 : ℝ) < Real.arctan (21941791/78058209) ∧ Real.arctan (21941791/78058209) < 27402403042 / 10 ^ 11 :=
    atan_bounds (l := 28109524009 / 10 ^ 11) (r := 28109524010 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  obtain ⟨e1, e2⟩ := eta_rat (z := 52970000/78058209) (s := 21941791/78058209) (by norm_num) (by norm_num)
  rw [show (21941791/78058209 / (52970000/78058209) : ℝ) = 21941791/52970000 by norm_num] at e1
  rw [e2, e1]
  refine ⟨h1, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma num_a : ((37944714936 / 10 ^ 11 : ℝ) < eta (15470/22731) ∧ eta (15470/22731) < 37944715057 / 10 ^ 11) ∧
    (-676859156 / 10 ^ 11 : ℝ) < F (15470/22731) ∧ F (15470/22731) < -676858755 / 10 ^ 11 := by
  have h1 : (37944714936 / 10 ^ 11 : ℝ) < Real.arctan (6169/15470) ∧ Real.arctan (6169/15470) < 37944715057 / 10 ^ 11 :=
    atan_bounds (l := 39877181641 / 10 ^ 11) (r := 39877181642 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  have h2 : (26500832367 / 10 ^ 11 : ℝ) < Real.arctan (6169/22731) ∧ Real.arctan (6169/22731) < 26500832488 / 10 ^ 11 :=
    atan_bounds (l := 27139149179 / 10 ^ 11) (r := 27139149180 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  obtain ⟨e1, e2⟩ := eta_rat (z := 15470/22731) (s := 6169/22731) (by norm_num) (by norm_num)
  rw [show (6169/22731 / (15470/22731) : ℝ) = 6169/15470 by norm_num] at e1
  rw [e2, e1]
  refine ⟨h1, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma num_b : ((43385104706 / 10 ^ 11 : ℝ) < eta (41406/61619) ∧ eta (41406/61619) < 43385104827 / 10 ^ 11) ∧
    (-1027208451 / 10 ^ 11 : ℝ) < F (41406/61619) ∧ F (41406/61619) < -1027208050 / 10 ^ 11 := by
  have h1 : (43385104706 / 10 ^ 11 : ℝ) < Real.arctan (19183/41406) ∧ Real.arctan (19183/41406) < 43385104827 / 10 ^ 11 :=
    atan_bounds (l := 46329034439 / 10 ^ 11) (r := 46329034440 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  have h2 : (30180612951 / 10 ^ 11 : ℝ) < Real.arctan (19183/61619) ∧ Real.arctan (19183/61619) < 30180613072 / 10 ^ 11 :=
    atan_bounds (l := 31131631477 / 10 ^ 11) (r := 31131631478 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  obtain ⟨e1, e2⟩ := eta_rat (z := 41406/61619) (s := 19183/61619) (by norm_num) (by norm_num)
  rw [show (19183/61619 / (41406/61619) : ℝ) = 19183/41406 by norm_num] at e1
  rw [e2, e1]
  refine ⟨h1, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma num_c : ((48105479110 / 10 ^ 11 : ℝ) < eta (4692/7073) ∧ eta (4692/7073) < 48105479231 / 10 ^ 11) ∧
    (-1421062355 / 10 ^ 11 : ℝ) < F (4692/7073) ∧ F (4692/7073) < -1421061954 / 10 ^ 11 := by
  have h1 : (48105479110 / 10 ^ 11 : ℝ) < Real.arctan (2449/4692) ∧ Real.arctan (2449/4692) < 48105479231 / 10 ^ 11 :=
    atan_bounds (l := 52195225916 / 10 ^ 11) (r := 52195225917 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  have h2 : (33332684922 / 10 ^ 11 : ℝ) < Real.arctan (2449/7073) ∧ Real.arctan (2449/7073) < 33332685043 / 10 ^ 11 :=
    atan_bounds (l := 34624628870 / 10 ^ 11) (r := 34624628871 / 10 ^ 11) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [atanSum, Finset.sum_range_succ]) (by norm_num [atanSum, Finset.sum_range_succ])
  obtain ⟨e1, e2⟩ := eta_rat (z := 4692/7073) (s := 2449/7073) (by norm_num) (by norm_num)
  rw [show (2449/7073 / (4692/7073) : ℝ) = 2449/4692 by norm_num] at e1
  rw [e2, e1]
  refine ⟨h1, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

end SharedWinner
