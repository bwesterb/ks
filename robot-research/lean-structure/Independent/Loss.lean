import Independent.Azimuth
import Independent.Series

/-!
# The loss at one ray with two neighbours (note 001, "The exact one-incidence problem")

`th t = arcsin(sin(t/2)/√2)`, `ft = (2/π) th`.  Two mates cut the half-turn at 0 and π/2, two further lines at an
angle whose `cos²` is `x` cut it further: `loss_ge` says that the sum of `ft` over the four gaps is at most
`4 ft(π/4) - 0.015 x + 0.000437`.  The text has the constant 0.000430 and proves the bound by convexity in `x`; here the
sums of two values of `th` are computed in closed form (`cos_pair`).
-/

namespace Independent

/-! ### 1. Sums of two values -/

lemma th_facts {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi) :
    0 ≤ th t ∧ th t ≤ Real.pi / 4 ∧ Real.sin (th t) = Real.sin (t / 2) / √2 ∧
      Real.cos (th t) = √(1 - Real.sin (t / 2) ^ 2 / 2) := by
  have hπ := Real.pi_pos
  have r0 : 0 < √2 := by positivity
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s0 : 0 ≤ Real.sin (t / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s1 := Real.sin_le_one (t / 2)
  have u : Real.sin (t / 2) / √2 ≤ √2 / 2 := by
    rw [div_le_div_iff₀ r0 two_pos]; nlinarith
  have q0 : 0 ≤ Real.sin (t / 2) / √2 := by positivity
  have r1 : √2 / 2 ≤ 1 := by nlinarith
  refine ⟨Real.arcsin_nonneg.2 q0, ?_, Real.sin_arcsin (by linarith) (by linarith), ?_⟩
  · unfold th
    rw [← Real.arcsin_sin (x := Real.pi / 4) (by linarith) (by linarith), Real.sin_pi_div_four]
    exact Real.monotone_arcsin u
  · unfold th; rw [Real.cos_arcsin, div_pow, r2]

/-- `cos (th s + th t)`, with `C = cos((s-t)/2)`, `k = cos((s+t)/2)`. -/
lemma cos_pair {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ Real.pi) (t0 : 0 ≤ t) (t1 : t ≤ Real.pi) :
    Real.cos (th s + th t) = (√(Real.cos ((s - t) / 2) ^ 2 + 6 * Real.cos ((s + t) / 2) * Real.cos ((s - t) / 2) +
      Real.cos ((s + t) / 2) ^ 2 + 8) - Real.cos ((s - t) / 2) + Real.cos ((s + t) / 2)) / 4 := by
  obtain ⟨-, -, a1, a2⟩ := th_facts s0 s1
  obtain ⟨-, -, b1, b2⟩ := th_facts t0 t1
  have r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  have e1 : (s - t) / 2 = s / 2 - t / 2 := by ring
  have e2 : (s + t) / 2 = s / 2 + t / 2 := by ring
  have ps := Real.sin_sq_add_cos_sq (s / 2)
  have pt := Real.sin_sq_add_cos_sq (t / 2)
  have ks : 0 ≤ 1 - Real.sin (s / 2) ^ 2 / 2 := by nlinarith [sq_nonneg (Real.cos (s / 2))]
  rw [Real.cos_add, a1, a2, b1, b2, ← Real.sqrt_mul ks, e1, e2, Real.cos_sub, Real.cos_add]
  set S := Real.sin (s / 2)
  set T := Real.sin (t / 2)
  set c := Real.cos (s / 2)
  set d := Real.cos (t / 2)
  have : (c * d + S * T) ^ 2 + 6 * (c * d - S * T) * (c * d + S * T) + (c * d - S * T) ^ 2 + 8 =
      4 ^ 2 * ((1 - S ^ 2 / 2) * (1 - T ^ 2 / 2)) := by
    linear_combination (8 * d ^ 2) * ps + (8 * (1 - S ^ 2)) * pt
  rw [this, Real.sqrt_mul (show (0:ℝ) ≤ 4 ^ 2 by norm_num), Real.sqrt_sq (show (0:ℝ) ≤ 4 by norm_num)]
  have h : S / √2 * (T / √2) = S * T / 2 := by rw [div_mul_div_comm, r2]
  rw [h]; ring

lemma cos_double {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ Real.pi) : Real.cos (2 * th t) = (1 + Real.cos t) / 2 := by
  obtain ⟨-, -, a1, -⟩ := th_facts t0 t1
  have h := Real.cos_sq' (th t)
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 := Real.cos_sq' (t / 2)
  have h3 := Real.cos_two_mul (t / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h3
  rw [Real.cos_two_mul, h, a1, div_pow, r2]; linarith

/-- **Concavity at the midpoint.** -/
lemma th_mid {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ Real.pi) (t0 : 0 ≤ t) (t1 : t ≤ Real.pi) :
    th s + th t ≤ 2 * th ((s + t) / 2) := by
  have hπ := Real.pi_pos
  obtain ⟨a0, a1, -⟩ := th_facts s0 s1
  obtain ⟨b0, b1, -⟩ := th_facts t0 t1
  obtain ⟨c0, c1, -⟩ := th_facts (t := (s + t) / 2) (by linarith) (by linarith)
  refine (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).1 ?_
  rw [cos_double (by linarith) (by linarith), cos_pair s0 s1 t0 t1]
  set k := Real.cos ((s + t) / 2)
  set C := Real.cos ((s - t) / 2)
  have hk := Real.cos_le_one ((s + t) / 2)
  have hC := Real.cos_le_one ((s - t) / 2)
  have : C + k + 2 ≤ √(C ^ 2 + 6 * k * C + k ^ 2 + 8) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 hC)]
  linarith

/-! ### 2. The two lines in different quarters -/

lemma c_bounds : (0.70710678:ℝ) < √2 / 2 ∧ √2 / 2 < (0.70710679:ℝ) := by
  constructor
  · rw [lt_div_iff₀ two_pos, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [div_lt_iff₀ two_pos, Real.sqrt_lt' (by norm_num)]; norm_num

lemma quarter_poly {y e : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 0.2929)
    (he : e = 0.04712389 * (y * (2 - y) * (1 - y) ^ 2) - 0.00034321) :
    0.5210054 * e - 0.4267765 * e ^ 2 + 0.000000005 ≤ 0.03950425 * y + 0.0098 * y ^ 2 := by
  have t : 2 * 0.002828 * e - 0.002828 ^ 2 ≤ e ^ 2 := by nlinarith [sq_nonneg (e - 0.002828)]
  have p3 : 0 ≤ y ^ 3 := by positivity
  have p4 : 0 ≤ y ^ 4 := by positivity
  have e' : e = 0.04712389 * (2 * y - 5 * y ^ 2 + 4 * y ^ 3 - y ^ 4) - 0.00034321 := by rw [he]; ring
  have m := mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (y - 0.03696))
  nlinarith [sq_nonneg (y - 0.03696)]

lemma sqrt_ge {c y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 0.2929) (c1 : 0.70710678 < c) (c2 : c < 0.70710679) :
    3 + c - 0.841983 * y + 0.0392 * y ^ 2 ≤ √((1 - y) ^ 2 + 6 * c * (1 - y) + c ^ 2 + 8) := by
  refine Real.le_sqrt_of_sq_le ?_
  have t1 : 0 ≤ (0.841983 * (3 + c) - (1 + 3 * c)) * y := mul_nonneg (by linarith) y0
  have t2 : 0 ≤ (1 - 0.841983 ^ 2 - 0.0784 * (3 + c)) * y ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have t3 : 0 ≤ y ^ 3 * (1 - y) := mul_nonneg (by positivity) (by linarith)
  have t4 : 0 ≤ y ^ 3 := by positivity
  linarith

lemma upper {c η S : ℝ} (c1 : 0.70710678 < c) (c2 : c < 0.70710679) (s2 : 0.521 ≤ S) (s1 : S ≤ 0.5210054)
    (η2 : -0.00035 ≤ η) (η3 : η ≤ 0.0118) :
    (1 + c) / 2 * Real.cos η + S * Real.sin η ≤ (1 + c) / 2 + 0.5210054 * η - 0.4267765 * η ^ 2 + 0.000000005 := by
  have ab : |η| ≤ 0.0118 := abs_le.2 ⟨by linarith, η3⟩
  have ab4 : |η| ^ 4 ≤ 0.0118 ^ 4 := pow_le_pow_left₀ (abs_nonneg _) ab 4
  have ab5 : |η| ^ 5 ≤ 0.0118 ^ 5 := pow_le_pow_left₀ (abs_nonneg _) ab 5
  have k1 := (abs_le.1 (Real.cos_bound (x := η) (by linarith))).2
  have k2 := (abs_le.1 (Real.sin_bound (x := η) (by linarith))).2
  have k3 : -(η ^ 3) ≤ 0.00000000006 := by
    have : (-η) ^ 3 ≤ 0.00035 ^ 3 := by
      rcases le_total 0 (-η) with h | h
      · exact pow_le_pow_left₀ h (by linarith) 3
      · have : (-η) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) h
        linarith [show (0:ℝ) ≤ 0.00035 ^ 3 by positivity]
    rw [Odd.neg_pow (by decide)] at this
    norm_num at this ⊢; linarith
  have q1 : Real.cos η ≤ 1 - η ^ 2 / 2 + 0.0000000011 := by norm_num at ab4 k1 ⊢; linarith
  have q2 : Real.sin η ≤ η + 0.0000000011 := by norm_num at ab5 k2 k3 ⊢; linarith
  have l1 := mul_le_mul_of_nonneg_left q1 (by linarith : 0 ≤ (1 + c) / 2)
  have l2 := mul_le_mul_of_nonneg_left q2 (by linarith : 0 ≤ S)
  have l3 : 0 ≤ (0.5210054 - S) * (η + 0.00035) := mul_nonneg (by linarith) (by linarith)
  have l4 : 0 ≤ (1 + c - 2 * 0.8535530) * η ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

lemma replace_le {η e : ℝ} (h : η ≤ e) (he : e ≤ 0.0118) :
    0.5210054 * η - 0.4267765 * η ^ 2 ≤ 0.5210054 * e - 0.4267765 * e ^ 2 := by
  have : 0 ≤ (e - η) * (0.5210054 - 0.4267765 * (e + η)) := mul_nonneg (by linarith) (by linarith)
  linarith

set_option maxHeartbeats 1000000 in
/-- `2 ft(π/4 - D/2) + 2 ft(π/4 + D/2) ≤ 4 ft(π/4) - 0.015 sin² D + 0.000437`, multiplied by `π/4`. -/
lemma diff_quarters {D : ℝ} (h : |D| ≤ Real.pi / 2) :
    th (Real.pi / 4 - D / 2) + th (Real.pi / 4 + D / 2) + Real.pi / 4 * (0.015 * Real.sin D ^ 2) ≤
      2 * th (Real.pi / 4) + Real.pi / 4 * 0.000437 := by
  have hπ := Real.pi_pos
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  obtain ⟨d1, d2⟩ := abs_le.1 h
  obtain ⟨c1, c2⟩ := c_bounds
  obtain ⟨a0, a1, -⟩ := th_facts (t := Real.pi / 4 - D / 2) (by linarith) (by linarith)
  obtain ⟨b0, b1, -⟩ := th_facts (t := Real.pi / 4 + D / 2) (by linarith) (by linarith)
  obtain ⟨f0, f1, -⟩ := th_facts (t := Real.pi / 4) (by linarith) (by linarith)
  have hd := cos_double (t := Real.pi / 4) (by linarith) (by linarith)
  have hp := cos_pair (s := Real.pi / 4 - D / 2) (t := Real.pi / 4 + D / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show (Real.pi / 4 - D / 2 - (Real.pi / 4 + D / 2)) / 2 = -(D / 2) by ring, Real.cos_neg,
    show (Real.pi / 4 - D / 2 + (Real.pi / 4 + D / 2)) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four] at hp
  rw [Real.cos_pi_div_four] at hd
  -- `y = 1 - cos (D/2)`
  set y := 1 - Real.cos (D / 2) with hy
  have y0 : 0 ≤ y := by linarith [Real.cos_le_one (D / 2)]
  have y1 : y ≤ 0.2929 := by
    have : Real.cos (Real.pi / 4) ≤ Real.cos (D / 2) := by
      rw [← Real.cos_abs (D / 2)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      rw [abs_div, abs_two]; linarith
    rw [Real.cos_pi_div_four] at this; linarith
  have sD : Real.sin D ^ 2 = 4 * (y * (2 - y) * (1 - y) ^ 2) := by
    have h1 := Real.sin_two_mul (D / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h1
    have h2 := Real.sin_sq (D / 2)
    rw [h1, mul_pow, mul_pow, h2, hy]; ring
  set X := y * (2 - y) * (1 - y) ^ 2 with hX
  have X0 : 0 ≤ X := by have : 0 ≤ 2 - y := by linarith
                        positivity
  have X1 : X ≤ 1 / 4 := by
    have := Real.sin_sq_le_one D
    rw [sD] at this; linarith
  set Φ := 2 * th (Real.pi / 4) with hΦ
  set η := Real.pi / 4 * (0.015 * (4 * X)) - Real.pi / 4 * 0.000437 with hη
  have η1 : η ≤ 0.04712389 * X - 0.00034321 := by nlinarith
  have η2 : -0.00035 ≤ η := by nlinarith
  have η3 : η ≤ 0.0118 := by linarith
  -- `sin Φ`
  have Φ0 : 0 ≤ Φ := by linarith
  have Φ1 : 0.5 ≤ Φ := by
    by_contra hn
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi Φ0 (by linarith) (not_le.1 hn)
    have h2 := (abs_le.1 (Real.cos_bound (x := 0.5) (by norm_num [abs_of_pos]))).1
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.5)] at h2
    rw [hd] at h1; norm_num at h2 h1; linarith
  have sΦ := Real.sin_sq Φ
  have sp : 0 ≤ Real.sin Φ := Real.sin_nonneg_of_nonneg_of_le_pi Φ0 (by linarith)
  have r2 : √2 / 2 * (√2 / 2) = 1 / 2 := by
    have := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num); linarith
  have s1 : Real.sin Φ ≤ 0.5210054 := by
    rw [← sq_le_sq₀ sp (by norm_num), sΦ, hd]; nlinarith
  have s2 : 0.521 ≤ Real.sin Φ := by
    rw [← sq_le_sq₀ (by norm_num) sp, sΦ, hd]; nlinarith
  rw [sD]
  refine le_of_sub_nonneg ?_
  have goal : th (Real.pi / 4 - D / 2) + th (Real.pi / 4 + D / 2) ≤ Φ - η := by
    refine (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).1 ?_
    have hC : Real.cos (D / 2) = 1 - y := by rw [hy]; ring
    rw [hp, hC, Real.cos_sub, hd]
    set c := √2 / 2
    have q := sqrt_ge y0 y1 c1 c2
    have r := upper c1 c2 s2 s1 η2 η3
    have l5 := replace_le η1 (by linarith : 0.04712389 * X - 0.00034321 ≤ 0.0118)
    have fin := quarter_poly y0 y1 rfl
    linarith
  linarith

end Independent
