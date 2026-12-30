import OddCycleMean.Grid
import OddCycleMean.Cert
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The integer moments are close to the true ones

`cell_near`: on every cell the true value, times `N = 4·10⁸·648·2²⁰`, differs from the integer quadratic form by at most `10¹⁰`.
-/

namespace OddCycleMean

/-- The quadratic form of a symmetric matrix. -/
def qf (t : Sym) (v : Vec) : ℝ :=
  t.xx * v.x ^ 2 + t.yy * v.y ^ 2 + t.zz * v.z ^ 2 + 2 * (t.xy * (v.x * v.y) + t.xz * (v.x * v.z) + t.yz * (v.y * v.z))

lemma near_sqrt {S x : ℝ} {t : ℝ} (hS : 0 ≤ S) (hx : 0 ≤ x) (ht : 1 ≤ t) (h1 : (t - 1) ^ 2 ≤ S ^ 2 * x ^ 2) (h2 : S ^ 2 * x ^ 2 ≤ (t + 1) ^ 2) : |S * x - t| ≤ 1 := by
  have p : 0 ≤ S * x := mul_nonneg hS hx
  rw [← mul_pow] at h1 h2
  have := (pow_le_pow_iff_left₀ (by linarith) p two_ne_zero).1 h1
  have := (pow_le_pow_iff_left₀ p (by linarith) two_ne_zero).1 h2
  rw [abs_le]; constructor <;> linarith

lemma sin_tab : ∀ k : ℕ, k < 12 → |100000000 * Real.sin (k * (Real.pi / 12)) -
    (([0, 25881905, 50000000, 70710678, 86602540, 96592583, 100000000, 96592583, 86602540, 70710678, 50000000, 25881905] : List ℤ).getD k 0 : ℤ)| ≤ 1 := by
  have hπ := Real.pi_pos
  have r3 : 1.7320508075 < √3 ∧ √3 < 1.7320508076 := ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have q2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have q3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have c6 : Real.cos (2 * (Real.pi / 12)) = √3 / 2 := by rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six]
  have a1 : |100000000 * Real.sin (Real.pi / 12) - 25881905| ≤ 1 := by
    have s0 := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi / 12) (by linarith) (by linarith)
    have : Real.sin (Real.pi / 12) ^ 2 = (1 - √3 / 2) / 2 := by
      have := Real.cos_two_mul (Real.pi / 12); have := Real.sin_sq_add_cos_sq (Real.pi / 12); linarith
    refine near_sqrt (by norm_num) s0 (by norm_num) ?_ ?_ <;> rw [this] <;> norm_num <;> linarith
  have a5 : |100000000 * Real.cos (Real.pi / 12) - 96592583| ≤ 1 := by
    have s0 := Real.cos_nonneg_of_mem_Icc (x := Real.pi / 12) ⟨by linarith, by linarith⟩
    have : Real.cos (Real.pi / 12) ^ 2 = (1 + √3 / 2) / 2 := by have := Real.cos_two_mul (Real.pi / 12); linarith
    refine near_sqrt (by norm_num) s0 (by norm_num) ?_ ?_ <;> rw [this] <;> norm_num <;> linarith
  have a3 : |100000000 * (√2 / 2) - 70710678| ≤ 1 := by
    refine near_sqrt (by norm_num) (by positivity) (by norm_num) ?_ ?_ <;> rw [div_pow, q2] <;> norm_num
  have a4 : |100000000 * (√3 / 2) - 86602540| ≤ 1 := by
    refine near_sqrt (by norm_num) (by positivity) (by norm_num) ?_ ?_ <;> rw [div_pow, q3] <;> norm_num
  have refl' : ∀ j : ℝ, Real.sin ((12 - j) * (Real.pi / 12)) = Real.sin (j * (Real.pi / 12)) := fun j => by
    rw [show (12 - j) * (Real.pi / 12) = Real.pi - j * (Real.pi / 12) by ring, Real.sin_pi_sub]
  have v1 : Real.sin (1 * (Real.pi / 12)) = Real.sin (Real.pi / 12) := by rw [one_mul]
  have v2 : Real.sin (2 * (Real.pi / 12)) = 1 / 2 := by rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.sin_pi_div_six]
  have v3 : Real.sin (3 * (Real.pi / 12)) = √2 / 2 := by rw [show 3 * (Real.pi / 12) = Real.pi / 4 by ring, Real.sin_pi_div_four]
  have v4 : Real.sin (4 * (Real.pi / 12)) = √3 / 2 := by rw [show 4 * (Real.pi / 12) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  have v5 : Real.sin (5 * (Real.pi / 12)) = Real.cos (Real.pi / 12) := by rw [show 5 * (Real.pi / 12) = Real.pi / 2 - Real.pi / 12 by ring, Real.sin_pi_div_two_sub]
  have v6 : Real.sin (6 * (Real.pi / 12)) = 1 := by rw [show 6 * (Real.pi / 12) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have w7 := refl' 5
  have w8 := refl' 4
  have w9 := refl' 3
  have w10 := refl' 2
  have w11 := refl' 1
  norm_num at w7 w8 w9 w10 w11
  intro k hk
  interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> push_cast
  · simp
  · rw [v1]; exact a1
  · rw [v2]; norm_num
  · rw [v3]; exact a3
  · rw [v4]; exact a4
  · rw [v5]; exact a5
  · rw [v6]; norm_num
  · rw [w7, v5]; exact a5
  · rw [w8, v4]; exact a4
  · rw [w9, v3]; exact a3
  · rw [w10, v2]; norm_num
  · rw [w11]; exact a1

lemma sn_near (k : ℕ) : |100000000 * Real.sin (k * (Real.pi / 12)) - sn k| ≤ 1 := by
  have h := sin_tab (k % 12) (Nat.mod_lt _ (by norm_num))
  have e : (k : ℝ) * (Real.pi / 12) = (k % 12 : ℕ) * (Real.pi / 12) + (k / 12 : ℕ) * Real.pi := by
    have : (k : ℝ) = (k % 12 : ℕ) + 12 * (k / 12 : ℕ) := by exact_mod_cast (Nat.mod_add_div k 12).symm
    rw [this]; ring
  rw [e, Real.sin_add_nat_mul_pi]
  unfold sn
  rcases Nat.mod_two_eq_zero_or_one (k / 12) with p | p
  · rw [(Nat.even_iff.2 p).neg_one_pow, ite_eq_left p, one_mul, one_mul]; exact h
  · rw [(Nat.odd_iff.2 p).neg_one_pow, ite_eq_right (by omega)]
    rw [← abs_neg]; push_cast at h ⊢
    convert h using 2; ring

lemma dl_near : |100000000 * (Real.pi / 12) - dl| ≤ 1 := by
  have := Real.pi_gt_d20
  have := Real.pi_lt_d20
  unfold dl; rw [abs_le]; push_cast; constructor <;> linarith

lemma ro_near : ∀ j ≤ 6, |1048576 * (216 * √(1 - (hg j) ^ 2) ^ 3) - ro j| ≤ 1 := by
  intro j hj
  have hj' : (j:ℝ) ≤ 6 := by exact_mod_cast hj
  have p : (0:ℝ) ≤ 1 - hg j ^ 2 := by unfold hg; have : (0:ℝ) ≤ j := Nat.cast_nonneg j; nlinarith
  have e : (216 * √(1 - (hg j) ^ 2) ^ 3) ^ 2 = 216 ^ 2 * (1 - hg j ^ 2) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt p]
  have s : 0 ≤ 216 * √(1 - (hg j) ^ 2) ^ 3 := by positivity
  rcases hj.eq_or_lt with rfl | hj
  · simp [hg, ro]
  · refine near_sqrt (by norm_num) s ?_ ?_ ?_
    · interval_cases j <;> norm_num [ro]
    all_goals rw [e]; interval_cases j <;> norm_num [ro, hg]

lemma bd {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- The common denominator `4 · 10⁸ · 648 · 2²⁰`. -/
def NN : ℝ := 271790899200000000

lemma trig (i : ℕ) : Real.sin (ph i) = -Real.sin (i * (Real.pi / 12)) ∧ Real.cos (ph i) = -Real.sin ((i + 6 : ℕ) * (Real.pi / 12)) ∧
    Real.sin (2 * ph i) = Real.sin ((2 * i : ℕ) * (Real.pi / 12)) ∧ Real.cos (2 * ph i) = Real.sin ((2 * i + 6 : ℕ) * (Real.pi / 12)) := by
  unfold ph
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [neg_add_eq_sub, Real.sin_sub_pi]
  · rw [neg_add_eq_sub, Real.cos_sub_pi, ← Real.sin_add_pi_div_two]; push_cast; congr 2; ring
  · rw [← Real.sin_add_two_pi]; push_cast; congr 1; ring
  · rw [← Real.cos_add_two_pi, ← Real.sin_add_pi_div_two]; push_cast; congr 1; ring

set_option maxHeartbeats 1600000 in
theorem cell_near (i : ℕ) {j : ℕ} (hj : j < 6) {v : Vec} (hv : v.x ^ 2 + v.y ^ 2 + v.z ^ 2 = 1) :
    |NN * (cell v (ph i) (ph (i + 1)) (hg j) (hg (j + 1)) - Real.pi / 12 / 18) - qf (mo i j) v| ≤ 20000000000 := by
  obtain ⟨a1, a2, a3, a4⟩ := trig i
  obtain ⟨b1, b2, b3, b4⟩ := trig (i + 1)
  have hx : |v.x ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg v.y, sq_nonneg v.z]
  have hy : |v.y ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg v.x, sq_nonneg v.z]
  have hz : |v.z ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg v.y, sq_nonneg v.x]
  have hxy : |v.x * v.y| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v.x + v.y), sq_nonneg (v.x - v.y), sq_nonneg v.z]
  have hxz : |v.x * v.z| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v.x + v.z), sq_nonneg (v.x - v.z), sq_nonneg v.y]
  have hyz : |v.y * v.z| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v.z + v.y), sq_nonneg (v.z - v.y), sq_nonneg v.x]
  have two : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |x - y| ≤ 2 := fun h h' => (abs_sub _ _).trans (by linarith)
  have hs := two (sn_near (2 * i + 2)) (sn_near (2 * i))
  have hc := two (sn_near (2 * i + 8)) (sn_near (2 * i + 6))
  have ha := two (sn_near (i + 1)) (sn_near i)
  have hb := two (sn_near (i + 7)) (sn_near (i + 6))
  have hr := two (ro_near j (by omega)) (ro_near (j + 1) (by omega))
  have hd := dl_near
  have hj0 : |(j0 j : ℝ)| ≤ 55 := by interval_cases j <;> norm_num [j0]
  have hj1 : |(j1 j : ℝ)| ≤ 107 := by interval_cases j <;> norm_num [j1]
  have hR : |1048576 * (216 * √(1 - (hg j) ^ 2) ^ 3) - 1048576 * (216 * √(1 - (hg (j + 1)) ^ 2) ^ 3)| ≤ 226492418 := by
    have h1 := abs_le.1 (ro_near j (by omega))
    have h2 := abs_le.1 (ro_near (j + 1) (by omega))
    have : ((ro j - ro (j + 1) : ℤ) : ℝ) ≤ 226492416 ∧ 0 ≤ ((ro j - ro (j + 1) : ℤ) : ℝ) := by interval_cases j <;> norm_num [ro]
    push_cast at this
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, this.1, this.2]
  have sb : ∀ k l : ℕ, |((sn k - sn l : ℤ) : ℝ)| ≤ 200000002 := by
    intro k l
    have h1 := abs_le.1 (sn_near k)
    have h2 := abs_le.1 (sn_near l)
    have g1 := Real.neg_one_le_sin (k * (Real.pi / 12)); have g2 := Real.sin_le_one (k * (Real.pi / 12))
    have g3 := Real.neg_one_le_sin (l * (Real.pi / 12)); have g4 := Real.sin_le_one (l * (Real.pi / 12))
    push_cast
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have t1 := bd hx (bd hj0 hd)
  have t2 := bd hx (bd hj1 hs)
  have t3 := bd hy (bd hj0 hd)
  have t4 := bd hy (bd hj1 hs)
  have t5 := bd hz (bd hj0 hd)
  have t6 := bd hxy (bd hj1 hc)
  have t7 := bd hxz (bd hR ha)
  have t8 := bd hxz (bd hr (sb (i + 1) i))
  have t9 := bd hyz (bd hR hb)
  have t10 := bd hyz (bd hr (sb (i + 7) (i + 6)))
  rw [show 2 * (i + 1) = 2 * i + 2 by ring] at b3 b4
  rw [show i + 1 + 6 = i + 7 by ring] at b2
  rw [show 2 * i + 2 + 6 = 2 * i + 8 by ring] at b4
  have key : NN * (cell v (ph i) (ph (i + 1)) (hg j) (hg (j + 1)) - Real.pi / 12 / 18) - qf (mo i j) v =
      1048576 * (-2 * (v.x ^ 2 * (j0 j * (100000000 * (Real.pi / 12) - dl))) + v.x ^ 2 * (j1 j * (100000000 * Real.sin ((2 * i + 2 : ℕ) * (Real.pi / 12)) - sn (2 * i + 2) - (100000000 * Real.sin ((2 * i : ℕ) * (Real.pi / 12)) - sn (2 * i))))
        - 2 * (v.y ^ 2 * (j0 j * (100000000 * (Real.pi / 12) - dl))) - v.y ^ 2 * (j1 j * (100000000 * Real.sin ((2 * i + 2 : ℕ) * (Real.pi / 12)) - sn (2 * i + 2) - (100000000 * Real.sin ((2 * i : ℕ) * (Real.pi / 12)) - sn (2 * i))))
        + 4 * (v.z ^ 2 * (j0 j * (100000000 * (Real.pi / 12) - dl)))
        - 2 * (v.x * v.y * (j1 j * (100000000 * Real.sin ((2 * i + 8 : ℕ) * (Real.pi / 12)) - sn (2 * i + 8) - (100000000 * Real.sin ((2 * i + 6 : ℕ) * (Real.pi / 12)) - sn (2 * i + 6))))))
      - 8 * (v.x * v.z * ((1048576 * (216 * √(1 - (hg j) ^ 2) ^ 3) - 1048576 * (216 * √(1 - (hg (j + 1)) ^ 2) ^ 3)) * (100000000 * Real.sin ((i + 1 : ℕ) * (Real.pi / 12)) - sn (i + 1) - (100000000 * Real.sin (i * (Real.pi / 12)) - sn i))))
      - 8 * (v.x * v.z * ((1048576 * (216 * √(1 - (hg j) ^ 2) ^ 3) - ro j - (1048576 * (216 * √(1 - (hg (j + 1)) ^ 2) ^ 3) - ro (j + 1))) * ((sn (i + 1) - sn i : ℤ) : ℝ)))
      + 8 * (v.y * v.z * ((1048576 * (216 * √(1 - (hg j) ^ 2) ^ 3) - 1048576 * (216 * √(1 - (hg (j + 1)) ^ 2) ^ 3)) * (100000000 * Real.sin ((i + 7 : ℕ) * (Real.pi / 12)) - sn (i + 7) - (100000000 * Real.sin ((i + 6 : ℕ) * (Real.pi / 12)) - sn (i + 6)))))
      + 8 * (v.y * v.z * ((1048576 * (216 * √(1 - (hg j) ^ 2) ^ 3) - ro j - (1048576 * (216 * √(1 - (hg (j + 1)) ^ 2) ^ 3) - ro (j + 1))) * ((sn (i + 7) - sn (i + 6) : ℤ) : ℝ))) := by
    have hδ : ph (i + 1) - ph i = Real.pi / 12 := by unfold ph; push_cast; ring
    have hz' : v.z ^ 2 = 1 - v.x ^ 2 - v.y ^ 2 := by linarith
    unfold cell
    rw [hδ, a1, a2, a3, a4, b1, b2, b3, b4]
    generalize Real.sin ((2 * i + 2 : ℕ) * (Real.pi / 12)) = s1
    generalize Real.sin ((2 * i : ℕ) * (Real.pi / 12)) = s2
    generalize Real.sin ((2 * i + 8 : ℕ) * (Real.pi / 12)) = s3
    generalize Real.sin ((2 * i + 6 : ℕ) * (Real.pi / 12)) = s4
    generalize Real.sin ((i + 1 : ℕ) * (Real.pi / 12)) = s5
    generalize Real.sin (i * (Real.pi / 12)) = s6
    generalize Real.sin ((i + 7 : ℕ) * (Real.pi / 12)) = s7
    generalize Real.sin ((i + 6 : ℕ) * (Real.pi / 12)) = s8
    generalize √(1 - hg j ^ 2) = q1
    generalize √(1 - hg (j + 1) ^ 2) = q2
    simp only [qf, mo, j0, j1, hg, NN]
    push_cast
    linear_combination (271790899200000000 * (Real.pi / 12 / 18)) * hv
  replace t1 := abs_le.1 t1
  replace t2 := abs_le.1 t2
  replace t3 := abs_le.1 t3
  replace t4 := abs_le.1 t4
  replace t5 := abs_le.1 t5
  replace t6 := abs_le.1 t6
  replace t7 := abs_le.1 t7
  replace t8 := abs_le.1 t8
  replace t9 := abs_le.1 t9
  replace t10 := abs_le.1 t10
  rw [key, abs_le]
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2, t8.1, t8.2, t9.1, t9.2, t10.1, t10.2]

end OddCycleMean
