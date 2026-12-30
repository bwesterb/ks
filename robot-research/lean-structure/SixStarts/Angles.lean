import SevenStarts.Charge
import FlatBudget.Main

/-!
# Two more parameters for the loss of a ray

A ray in `k` bases that `q` rays may beat loses at most `k · lossBase w + q · lossBeater w`, for every `w`
(`NoFourfold.bounds`).  `w = π/6` is in `SevenStarts`; here `w = π/8` and the `w` with `cos w = 9/10`
(about `π/7`).
-/

namespace SixStarts

open Real NoFourfold

lemma cos_w : 0.9 ≤ Real.cos 0.451026 := by
  have h0 : 0.9999999939374787 ≤ Real.cos (451026 / 1000000 / 2 ^ 12) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos; norm_num
  have h1 := Polygon.le_dbl (d := 0.9999999757499147) h0 (by norm_num) (by norm_num)
  have h2 := Polygon.le_dbl (d := 0.9999999029996598) h1 (by norm_num) (by norm_num)
  have h3 := Polygon.le_dbl (d := 0.9999996119986579) h2 (by norm_num) (by norm_num)
  have h4 := Polygon.le_dbl (d := 0.9999984479949325) h3 (by norm_num) (by norm_num)
  have h5 := Polygon.le_dbl (d := 0.9999937919845473) h4 (by norm_num) (by norm_num)
  have h6 := Polygon.le_dbl (d := 0.9999751680152680) h5 (by norm_num) (by norm_num)
  have h7 := Polygon.le_dbl (d := 0.9999006732943268) h6 (by norm_num) (by norm_num)
  have h8 := Polygon.le_dbl (d := 0.9996027129088960) h7 (by norm_num) (by norm_num)
  have h9 := Polygon.le_dbl (d := 0.9984111673096494) h8 (by norm_num) (by norm_num)
  have h10 := Polygon.le_dbl (d := 0.9936497180172333) h9 (by norm_num) (by norm_num)
  have h11 := Polygon.le_dbl (d := 0.9746795242314544) h10 (by norm_num) (by norm_num)
  have h12 := Polygon.le_dbl (d := 0.9000003499121085) h11 (by norm_num) (by norm_num)
  norm_num at h12 ⊢; linarith

lemma cos_w_theta : 0.3082208 ≤ Real.cos 1.257473 := by
  have h0 : 0.9999999528754249 ≤ Real.cos (1257473 / 1000000 / 2 ^ 12) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos; norm_num
  have h1 := Polygon.le_dbl (d := 0.9999998115017039) h0 (by norm_num) (by norm_num)
  have h2 := Polygon.le_dbl (d := 0.9999992460068865) h1 (by norm_num) (by norm_num)
  have h3 := Polygon.le_dbl (d := 0.9999969840286829) h2 (by norm_num) (by norm_num)
  have h4 := Polygon.le_dbl (d := 0.9999879361329236) h3 (by norm_num) (by norm_num)
  have h5 := Polygon.le_dbl (d := 0.9999517448227680) h4 (by norm_num) (by norm_num)
  have h6 := Polygon.le_dbl (d := 0.9998069839481961) h5 (by norm_num) (by norm_num)
  have h7 := Polygon.le_dbl (d := 0.9992280103031768) h6 (by norm_num) (by norm_num)
  have h8 := Polygon.le_dbl (d := 0.9969132331488911) h7 (by norm_num) (by norm_num)
  have h9 := Polygon.le_dbl (d := 0.9876719888547505) h8 (by norm_num) (by norm_num)
  have h10 := Polygon.le_dbl (d := 0.9509919151365966) h9 (by norm_num) (by norm_num)
  have h11 := Polygon.le_dbl (d := 0.8087712453103433) h10 (by norm_num) (by norm_num)
  have h12 := Polygon.le_dbl (d := 0.3082218544816868) h11 (by norm_num) (by norm_num)
  norm_num at h12 ⊢; linarith

lemma cos_eight_theta : 0.2705981 ≤ Real.cos 1.296781 := by
  have h0 : 0.9999999498831938 ≤ Real.cos (1296781 / 1000000 / 2 ^ 12) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos; norm_num
  have h1 := Polygon.le_dbl (d := 0.9999997995327801) h0 (by norm_num) (by norm_num)
  have h2 := Polygon.le_dbl (d := 0.9999991981312006) h1 (by norm_num) (by norm_num)
  have h3 := Polygon.le_dbl (d := 0.9999967925260882) h2 (by norm_num) (by norm_num)
  have h4 := Polygon.le_dbl (d := 0.9999871701249284) h3 (by norm_num) (by norm_num)
  have h5 := Polygon.le_dbl (d := 0.9999486808289248) h4 (by norm_num) (by norm_num)
  have h6 := Polygon.le_dbl (d := 0.9997947285830137) h5 (by norm_num) (by norm_num)
  have h7 := Polygon.le_dbl (d := 0.9991789986047639) h6 (by norm_num) (by norm_num)
  have h8 := Polygon.le_dbl (d := 0.9967173425056374) h7 (by norm_num) (by norm_num)
  have h9 := Polygon.le_dbl (d := 0.9868909217030000) h8 (by norm_num) (by norm_num)
  have h10 := Polygon.le_dbl (d := 0.9479073826795936) h9 (by norm_num) (by norm_num)
  have h11 := Polygon.le_dbl (d := 0.7970568122769549) h10 (by norm_num) (by norm_num)
  have h12 := Polygon.le_dbl (d := 0.2705991239942017) h11 (by norm_num) (by norm_num)
  norm_num at h12 ⊢; linarith


/-- The parameter `arccos (9/10)`. -/
noncomputable def w9 : ℝ := arccos (9 / 10)

lemma cos_w9 : cos w9 = 9 / 10 := cos_arccos (by norm_num) (by norm_num)

lemma w9_ge : 0.451026 ≤ w9 := by
  have h : arccos (cos 0.451026) = 0.451026 := arccos_cos (by norm_num) (by linarith [pi_gt_three])
  rw [← h]; exact arccos_le_arccos (by linarith [cos_w])

lemma w9_pos : 0 < w9 := lt_of_lt_of_le (by norm_num) w9_ge

lemma w9_lt : w9 < π / 2 := by unfold w9; rw [arccos_lt_pi_div_two]; norm_num

/-- Two bases and three rays that may beat the winner. -/
theorem loss_two_three : 2 * lossBase w9 + 3 * lossBeater w9 ≤ 0.05631 := by
  have hπ := pi_pos
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have s2 : sin w9 ^ 2 = 19 / 100 := by rw [sin_sq, cos_w9]; norm_num
  have t := f_ge (w := w9) (θ := 1.257473) (arccos_ge (by norm_num) (by linarith)
    (q := 0.3082208) (by norm_num) (by rw [s2]; norm_num) cos_w_theta)
  have u : (0.800532:ℝ) ≤ 2 / π * 1.257473 := by rw [div_mul_eq_mul_div, le_div_iff₀ hπ]; linarith
  have r : (0.2871320:ℝ) ≤ 2 * w9 / π := by rw [le_div_iff₀ hπ]; linarith [w9_ge]
  have c : cos w9 ^ 2 / (1 + cos w9 ^ 2) = 81 / 181 := by rw [cos_w9]; norm_num
  have cap1 : cap w9 ≤ 0.3310354 := by
    unfold cap; rw [c]
    have : (0.6689646:ℝ) ≤ √(81 / 181) := by apply le_sqrt_of_sq_le; norm_num
    linarith
  have cap2 : 0.3310352 ≤ cap w9 := by
    unfold cap; rw [c]
    have : √(81 / 181) ≤ (0.6689648:ℝ) := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have m : 2 * w9 / π * cap w9 ≤ 2 * w9 / π * 0.3310354 :=
    mul_le_mul_of_nonneg_left cap1 (by linarith)
  have b : lossBeater w9 ≤ 0.0073872 := by unfold lossBeater; linarith
  have b' : lossBase w9 ≤ 1 / 3 - 0.3310352 + 2 * 0.0073872 := by unfold lossBase; linarith
  linarith

/-- The two losses at `w = π/8`. -/
theorem loss_eight : lossBase (π / 8) ≤ 0.021521 ∧ lossBeater (π / 8) ≤ 0.0047943 := by
  have hπ := pi_pos
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have r1 : (1.4142135:ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have r2 : √2 < (1.4142136:ℝ) := by rw [sqrt_lt' (by norm_num)]; norm_num
  have c2 : cos (π / 8) ^ 2 = (2 + √2) / 4 := by
    have := cos_two_mul (π / 8)
    rw [show 2 * (π / 8) = π / 4 by ring, cos_pi_div_four] at this; linarith
  have s2 : sin (π / 8) ^ 2 = (2 - √2) / 4 := by rw [sin_sq, c2]; ring
  have t := f_ge (w := π / 8) (θ := 1.296781) (arccos_ge (by norm_num) (by linarith)
    (q := 0.2705981) (by norm_num) (by rw [s2]; norm_num; linarith) cos_eight_theta)
  rw [show 2 * (π / 8) / π = 1 / 4 by field_simp; norm_num] at t
  have u : (0.8255562:ℝ) ≤ 2 / π * 1.296781 := by rw [div_mul_eq_mul_div, le_div_iff₀ hπ]; linarith
  have cap1 : cap (π / 8) ≤ 0.3214018 := by
    unfold cap
    have : (0.6785982:ℝ) ≤ √(cos (π / 8) ^ 2 / (1 + cos (π / 8) ^ 2)) := by
      rw [c2]; apply le_sqrt_of_sq_le
      rw [le_div_iff₀ (by positivity)]; norm_num; linarith
    linarith
  have cap2 : 0.3214015 ≤ cap (π / 8) := by
    unfold cap
    have : √(cos (π / 8) ^ 2 / (1 + cos (π / 8) ^ 2)) ≤ (0.6785985:ℝ) := by
      rw [c2]; apply sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ (by positivity)]; norm_num; linarith
    linarith
  have b : lossBeater (π / 8) ≤ 0.0047943 := by
    unfold lossBeater
    rw [show 2 * (π / 8) / π = 1 / 4 by field_simp; norm_num]
    linarith
  exact ⟨by unfold lossBase; linarith, b⟩

end SixStarts
