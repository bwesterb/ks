import NoFourfold.Circle
import Polygon.Exact

/-!
# The numbers

A ray in one base loses at most `A = 0.015567` per ray that may beat it, and from the second on at
most `B = 0.002628` (`private_bound`).  For a ray in `k` bases two affine bounds are enough, at the
parameters `π/10` and `π/5` (`loss_ten`, `loss_five`).
-/

namespace NoFourfold

open Real

lemma cos_a : 0.2185090324806557 - 1 / 10 ^ 9 < Real.cos 1.35051 := by
  have h0 : 0.9999999456442218 ≤ Real.cos (1350510 / 1000000 / 2 ^ 12) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos; norm_num
  have h1 := Polygon.le_dbl (d := 0.9999997825768931) h0 (by norm_num) (by norm_num)
  have h2 := Polygon.le_dbl (d := 0.9999991303076669) h1 (by norm_num) (by norm_num)
  have h3 := Polygon.le_dbl (d := 0.9999965212321803) h2 (by norm_num) (by norm_num)
  have h4 := Polygon.le_dbl (d := 0.9999860849529248) h3 (by norm_num) (by norm_num)
  have h5 := Polygon.le_dbl (d := 0.9999443401989562) h4 (by norm_num) (by norm_num)
  have h6 := Polygon.le_dbl (d := 0.9997773669918517) h5 (by norm_num) (by norm_num)
  have h7 := Polygon.le_dbl (d := 0.9991095670983194) h6 (by norm_num) (by norm_num)
  have h8 := Polygon.le_dbl (d := 0.9964398541347823) h7 (by norm_num) (by norm_num)
  have h9 := Polygon.le_dbl (d := 0.9857847658162924) h8 (by norm_num) (by norm_num)
  have h10 := Polygon.le_dbl (d := 0.9435432090309648) h9 (by norm_num) (by norm_num)
  have h11 := Polygon.le_dbl (d := 0.7805475746169018) h10 (by norm_num) (by norm_num)
  have h12 := Polygon.le_dbl (d := 0.2185090324806557) h11 (by norm_num) (by norm_num)
  norm_num at h12 ⊢; linarith

lemma cos_b : 0.4156272401135668 - 1 / 10 ^ 9 < Real.cos 1.142164 := by
  have h0 : 0.9999999611217199 ≤ Real.cos (1142164 / 1000000 / 2 ^ 12) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos; norm_num
  have h1 := Polygon.le_dbl (d := 0.9999998444868826) h0 (by norm_num) (by norm_num)
  have h2 := Polygon.le_dbl (d := 0.9999993779475787) h1 (by norm_num) (by norm_num)
  have h3 := Polygon.le_dbl (d := 0.9999975117910886) h2 (by norm_num) (by norm_num)
  have h4 := Polygon.le_dbl (d := 0.9999900471767367) h3 (by norm_num) (by norm_num)
  have h5 := Polygon.le_dbl (d := 0.9999601889050641) h4 (by norm_num) (by norm_num)
  have h6 := Polygon.le_dbl (d := 0.9998407587901029) h5 (by norm_num) (by norm_num)
  have h7 := Polygon.le_dbl (d := 0.9993630858759374) h6 (by norm_num) (by norm_num)
  have h8 := Polygon.le_dbl (d := 0.9974531548229524) h7 (by norm_num) (by norm_num)
  have h9 := Polygon.le_dbl (d := 0.9898255921325213) h8 (by norm_num) (by norm_num)
  have h10 := Polygon.le_dbl (d := 0.9595094056809928) h9 (by norm_num) (by norm_num)
  have h11 := Polygon.le_dbl (d := 0.8413165991805840) h10 (by norm_num) (by norm_num)
  have h12 := Polygon.le_dbl (d := 0.4156272401135668) h11 (by norm_num) (by norm_num)
  norm_num at h12 ⊢; linarith

lemma cos_c : 0.1830127790770573 - 1 / 10 ^ 9 < Real.cos 1.3867462 := by
  have h0 : 0.9999999426881962 ≤ Real.cos (13867462 / 10000000 / 2 ^ 12) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos; norm_num
  have h1 := Polygon.le_dbl (d := 0.9999997707527913) h0 (by norm_num) (by norm_num)
  have h2 := Polygon.le_dbl (d := 0.9999990830112703) h1 (by norm_num) (by norm_num)
  have h3 := Polygon.le_dbl (d := 0.9999963320467629) h2 (by norm_num) (by norm_num)
  have h4 := Polygon.le_dbl (d := 0.9999853282139593) h3 (by norm_num) (by norm_num)
  have h5 := Polygon.le_dbl (d := 0.9999413132863598) h4 (by norm_num) (by norm_num)
  have h6 := Polygon.le_dbl (d := 0.9997652600336999) h5 (by norm_num) (by norm_num)
  have h7 := Polygon.le_dbl (d := 0.9990611503405031) h6 (by norm_num) (by norm_num)
  have h8 := Polygon.le_dbl (d := 0.9962463642393786) h7 (by norm_num) (by norm_num)
  have h9 := Polygon.le_dbl (d := 0.9850136365203612) h8 (by norm_num) (by norm_num)
  have h10 := Polygon.le_dbl (d := 0.9405037282621325) h9 (by norm_num) (by norm_num)
  have h11 := Polygon.le_dbl (d := 0.7690945257499423) h10 (by norm_num) (by norm_num)
  have h12 := Polygon.le_dbl (d := 0.1830127790770573) h11 (by norm_num) (by norm_num)
  norm_num at h12 ⊢; linarith

lemma arccos_ge {s θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) {q : ℝ} (q0 : 0 ≤ q) (hs : s ^ 2 ≤ 2 * q ^ 2)
    (hq : q ≤ cos θ) : θ ≤ arccos (s / √2) := by
  rw [← arccos_cos h0 h1]
  refine arccos_le_arccos (le_trans ?_ hq)
  have p2 : (0:ℝ) < √2 := by positivity
  rw [div_le_iff₀ p2]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt (by norm_num)]; linarith

lemma sqrt_five : (2.2360679:ℝ) < √5 ∧ √5 < 2.2360680 :=
  ⟨by rw [lt_sqrt (by norm_num)]; norm_num, by rw [sqrt_lt' (by norm_num)]; norm_num⟩

lemma f_ge {w θ : ℝ} (h : θ ≤ arccos (sin w / √2)) :
    2 * w / π - 1 + 2 / π * θ ≤ Mates.f (2 * w) := by
  unfold Mates.f
  rw [show 2 * w / 2 = w by ring]
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / π)
  linarith

/-- The two losses at `w = π/10`. -/
theorem loss_ten : lossBase (π / 10) ≤ 0.02731 ∧ lossBeater (π / 10) ≤ 0.00241 := by
  have hπ := pi_pos
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  obtain ⟨f1, f2⟩ := sqrt_five
  have c5 := cos_pi_div_five
  have c2 : cos (π / 10) ^ 2 = (5 + √5) / 8 := by
    have := cos_two_mul (π / 10)
    rw [show 2 * (π / 10) = π / 5 by ring, c5] at this; linarith
  have s2 : sin (π / 10) ^ 2 = (3 - √5) / 8 := by rw [sin_sq, c2]; ring
  have t := f_ge (w := π / 10) (θ := 1.35051) (arccos_ge (by norm_num) (by linarith)
    (q := 0.2185089) (by norm_num) (by rw [s2]; norm_num; linarith) (by linarith [cos_a]))
  rw [show 2 * (π / 10) / π = 1 / 5 by field_simp; norm_num] at t
  have u : (0.8597612:ℝ) ≤ 2 / π * 1.35051 := by rw [div_mul_eq_mul_div, le_div_iff₀ hπ]; linarith
  have cap1 : cap (π / 10) ≤ 0.3108483 := by
    unfold cap
    have : (0.6891517:ℝ) ≤ √(cos (π / 10) ^ 2 / (1 + cos (π / 10) ^ 2)) := by
      rw [c2]; apply le_sqrt_of_sq_le
      rw [le_div_iff₀ (by positivity)]; norm_num; linarith
    linarith
  have cap2 : 0.3108481 ≤ cap (π / 10) := by
    unfold cap
    have : √(cos (π / 10) ^ 2 / (1 + cos (π / 10) ^ 2)) ≤ (0.6891519:ℝ) := by
      rw [c2]; apply sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ (by positivity)]; norm_num; linarith
    linarith
  have b : lossBeater (π / 10) ≤ 0.0024094 := by
    unfold lossBeater
    rw [show 2 * (π / 10) / π = 1 / 5 by field_simp; norm_num]
    linarith
  exact ⟨by unfold lossBase; linarith, by linarith⟩

/-- The two losses at `w = π/5`. -/
theorem loss_five : lossBase (π / 5) ≤ 0.00488 ∧ lossBeater (π / 5) ≤ 0.0213 := by
  have hπ := pi_pos
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  obtain ⟨f1, f2⟩ := sqrt_five
  have c5 := cos_pi_div_five
  have r5 : √5 * √5 = (5:ℝ) := mul_self_sqrt (by norm_num)
  have c2 : cos (π / 5) ^ 2 = (3 + √5) / 8 := by rw [c5]; nlinarith
  have s2 : sin (π / 5) ^ 2 = (5 - √5) / 8 := by rw [sin_sq, c2]; ring
  have t := f_ge (w := π / 5) (θ := 1.142164) (arccos_ge (by norm_num) (by linarith)
    (q := 0.4156272) (by norm_num) (by rw [s2]; norm_num; linarith) (by linarith [cos_b]))
  rw [show 2 * (π / 5) / π = 2 / 5 by field_simp] at t
  have u : (0.7271240:ℝ) ≤ 2 / π * 1.142164 := by rw [div_mul_eq_mul_div, le_div_iff₀ hπ]; linarith
  have cap1 : cap (π / 5) ≤ 0.3710399 := by
    unfold cap
    have : (0.6289601:ℝ) ≤ √(cos (π / 5) ^ 2 / (1 + cos (π / 5) ^ 2)) := by
      rw [c2]; apply le_sqrt_of_sq_le
      rw [le_div_iff₀ (by positivity)]; norm_num; linarith
    linarith
  have cap2 : 0.3710397 ≤ cap (π / 5) := by
    unfold cap
    have : √(cos (π / 5) ^ 2 / (1 + cos (π / 5) ^ 2)) ≤ (0.6289603:ℝ) := by
      rw [c2]; apply sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ (by positivity)]; norm_num; linarith
    linarith
  have b : lossBeater (π / 5) ≤ 0.021292 := by
    unfold lossBeater
    rw [show 2 * (π / 5) / π = 2 / 5 by field_simp]
    linarith
  exact ⟨by unfold lossBase; linarith, by linarith⟩

lemma s_two_ge : 0.1484896 ≤ Mates.s 2 := by
  have hπ := pi_pos
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have r1 : (1.7320508:ℝ) < √3 := by rw [lt_sqrt (by norm_num)]; norm_num
  have s2 : sin (π / 12) ^ 2 = (2 - √3) / 4 := by
    have := cos_two_mul (π / 12)
    rw [show 2 * (π / 12) = π / 6 by ring, cos_pi_div_six] at this
    rw [sin_sq]; linarith
  have t := f_ge (w := π / 12) (θ := 1.3867462) (arccos_ge (by norm_num) (by linarith)
    (q := 0.18301275) (by norm_num) (by rw [s2]; norm_num; linarith) (by linarith [cos_c]))
  rw [show 2 * (π / 12) / π = 1 / 6 by field_simp; norm_num] at t
  have u : (0.8828299:ℝ) ≤ 2 / π * 1.3867462 := by rw [div_mul_eq_mul_div, le_div_iff₀ hπ]; linarith
  unfold Mates.s
  rw [show π / (2 * (((2:ℕ):ℝ) + 1)) = 2 * (π / 12) by push_cast; ring]
  push_cast
  linarith

/-- `s a ≥ s 1 - B (a - 1)` with the slope `B = s 1 - s 2`. -/
lemma s_line (a : ℕ) : Mates.s 1 - (Mates.s 1 - Mates.s 2) * ((a:ℝ) - 1) ≤ Mates.s a := by
  have step : ∀ a : ℕ, Mates.s 2 - Mates.s 1 ≤ Mates.s (a + 2) - Mates.s (a + 1) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih => exact ih.trans (Mates.s_diff (a + 1))
  have up : ∀ a : ℕ, Mates.s 1 - (Mates.s 1 - Mates.s 2) * (a:ℝ) ≤ Mates.s (a + 1) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih => have := step a; push_cast; linarith
  rcases a with _ | a
  · have := Mates.s_diff 0
    simp only [zero_add] at this
    push_cast; linarith
  · have := up a; push_cast; linarith

/-- **A ray in one base** that `d` rays may beat. -/
theorem private_bound (d : ℕ) : P d ≤ 0.015567 * d ∧ P d ≤ 0.02588 + 0.002628 * d := by
  have n1 := Polygon.number.1
  have n2 := Polygon.number.2
  have h1 := Mates.Qstar_ge (m := Polygon.best / 6) (by linarith) le_rfl d
  have d0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  constructor
  · unfold P; nlinarith
  · have s1 := Mates.s_one
    have s2 := s_two_ge
    have h2 : 2 * Mates.s 1 - (Mates.s 1 - Mates.s 2) * ((d:ℝ) - 2) ≤ Mates.Qstar d := by
      rw [Mates.Qstar_eq]
      have a1 := s_line (d / 2)
      have a2 := s_line (d - d / 2)
      have : ((d / 2 : ℕ) : ℝ) + ((d - d / 2 : ℕ) : ℝ) = d := by
        rw [← Nat.cast_add]; congr 1; omega
      nlinarith
    -- decreasing in the slope only for `d ≥ 2`; for `d ≤ 1` the first bound is better
    rcases Nat.lt_or_ge d 2 with hd | hd
    · have : P d ≤ 0.015567 * d := by unfold P; nlinarith
      have : (d:ℝ) ≤ 1 := by exact_mod_cast (by omega : d ≤ 1)
      linarith
    · have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
      unfold P; nlinarith

end NoFourfold
