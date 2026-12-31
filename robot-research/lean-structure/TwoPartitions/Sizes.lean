import TwoPartitions.Shifts

/-!
# The table of shifts for every size (057zzat, sections 1 and 2)

READ THIS.  `allSizes`: for `m = 9` and every `m ≥ 11` one rotation gives `3m` rays with everything in `Exact`.  Nothing is assumed.
In units of `ε = π/(2m)` the third angle is `π/2 - (m - 2s) ε`, and minus a negative cosine of the regular `m`-gon is `sin (n ε)` with `0 < n ≤ m` and `n + m` divisible by 4 (`cosines`).
-/

open Real

namespace TwoPartitions

/-- The negative cosines of the regular `m`-gon. -/
theorem cosines {m k : ℕ} (k0 : 0 < k) (km : k < m) : 0 ≤ cos (k * (2 * π / m)) ∨ ∃ n : ℕ, 0 < n ∧ n ≤ m ∧ 4 ∣ n + m ∧ cos (k * (2 * π / m)) = -sin (n * (π / (2 * m))) := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast k0.trans km
  have pp := pi_pos
  have e0 : 0 < π / (2 * m) := by positivity
  have em : (m : ℝ) * (π / (2 * m)) = π / 2 := by field_simp
  have ek : (k : ℝ) * (2 * π / m) = (4 * k : ℕ) * (π / (2 * m)) := by push_cast; field_simp; ring
  have mono : ∀ {a b : ℕ}, a ≤ b → (a : ℝ) * (π / (2 * m)) ≤ b * (π / (2 * m)) := fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) e0.le
  rw [ek]
  by_cases h1 : 4 * k ≤ m
  · exact Or.inl (cos_nonneg_of_mem_Icc ⟨by have := mono (Nat.zero_le (4 * k)); rw [Nat.cast_zero, zero_mul] at this; linarith, by have := mono h1; linarith⟩)
  by_cases h2 : 3 * m ≤ 4 * k
  · left
    have a := mono h2; have b := mono (show 4 * k ≤ 4 * m by omega)
    rw [Nat.cast_mul 3 m, mul_assoc, em] at a; rw [Nat.cast_mul 4 m, mul_assoc, em] at b
    push_cast at a b ⊢
    rw [← cos_sub_two_pi]; exact cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  right
  by_cases h3 : 2 * k ≤ m
  · refine ⟨4 * k - m, by omega, by omega, by omega, ?_⟩
    rw [Nat.cast_sub (by omega), sub_mul, em, sin_sub_pi_div_two, neg_neg]
  · refine ⟨3 * m - 4 * k, by omega, by omega, by omega, ?_⟩
    rw [Nat.cast_sub (by omega), sub_mul, Nat.cast_mul 3 m, mul_assoc, em, show ((3 : ℕ) : ℝ) * (π / 2) - (4 * k : ℕ) * (π / (2 * m)) = π / 2 - (4 * k : ℕ) * (π / (2 * m)) + π by push_cast; ring,
      sin_add_pi, sin_pi_div_two_sub, neg_neg]

/-- **The gap condition** from a condition on whole numbers: `e = m - 2s`, and `n = e` or `n ≥ e'`. -/
theorem gap_of {m p q s e e' : ℕ} (m0 : 0 < m) (he : 2 * s + e = m) (hn : ∀ n, 0 < n → n ≤ m → 4 ∣ n + m → n = e ∨ e' ≤ n)
    (hL : cos (p * (π / m)) * cos (s * (π / m)) < sin (e' * (π / (2 * m))) * cos (q * (π / m))) :
    ∃ L : ℝ, cos (p * (π / m)) * cos (s * (π / m)) < L * cos (q * (π / m)) ∧
      ∀ k : ℕ, 0 < k → k < m → 0 ≤ cos (k * (2 * π / m)) ∨ cos (k * (2 * π / m)) = -cos (s * (π / m)) ∨ cos (k * (2 * π / m)) ≤ -L := by
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have pp := pi_pos
  have e0 : 0 < π / (2 * m) := by positivity
  have em : (m : ℝ) * (π / (2 * m)) = π / 2 := by field_simp
  refine ⟨_, hL, fun k k0 km => (cosines k0 km).imp_right fun ⟨n, n0, nm, n4, c⟩ => ?_⟩
  rcases hn n n0 nm n4 with rfl | h
  · left
    rw [c, ← sin_pi_div_two_sub]; congr 2
    have : (2 * s + n : ℝ) = m := by exact_mod_cast he
    field_simp; linear_combination this
  · right
    rw [c]
    have a : (e' : ℝ) * (π / (2 * m)) ≤ n * (π / (2 * m)) := mul_le_mul_of_nonneg_right (by exact_mod_cast h) e0.le
    have b : (n : ℝ) * (π / (2 * m)) ≤ m * (π / (2 * m)) := mul_le_mul_of_nonneg_right (by exact_mod_cast nm) e0.le
    exact neg_le_neg (sin_le_sin_of_le_of_le_pi_div_two (by have : 0 ≤ (e' : ℝ) * (π / (2 * m)) := by positivity
                                                            linarith) (by linarith) a)

/-- **Sizes not divisible by four**: enough are bounds for the cosines, with `δ = (m - 2s) π/(2m)`. -/
theorem good_of {m p q s : ℕ} (sum : p + q + s = m) (p0 : 0 < p) (pq : p < q) (qs : q < s) (half : 2 * s < m) (bez : ∃ a b c : ℤ, a * p + b * q + c * m = 1)
    (h4 : m % 4 = 1 ∧ 2 * s + 1 = m ∨ m % 4 = 2 ∧ 2 * s + 2 = m ∨ m % 4 = 3 ∧ 2 * s + 1 = m) {A B D : ℝ} (hA : A ≤ cos (p * (π / m))) (hA' : cos (p * (π / m)) ≤ 1) (hB : B ≤ cos (q * (π / m)))
    (B0 : 0 < B) (A0 : 0 < A) (hD : ((m - 2 * s : ℕ) : ℝ) * (π / (2 * m)) ≤ D) (h1 : D < A * B) {A' : ℝ} (hA2 : cos (p * (π / m)) ≤ A') (h2 : A' < (3 - 4 * D ^ 2) * B) : Good m p q s := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have pp := pi_pos
  obtain ⟨e, he⟩ : ∃ e, e = m - 2 * s := ⟨_, rfl⟩
  have e1 : 2 * s + e = m := by omega
  have e2 : (2 * s + e : ℝ) = m := by exact_mod_cast e1
  have ce : cos (s * (π / m)) = sin (e * (π / (2 * m))) := by
    rw [← sin_pi_div_two_sub]; congr 1; field_simp; linear_combination -e2
  rw [← he] at hD
  have d0 : 0 < (e : ℝ) * (π / (2 * m)) := by have : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
                                              positivity
  have sD : sin (e * (π / (2 * m))) < D := (sin_lt d0).trans_le hD
  have s0 : 0 < sin (e * (π / (2 * m))) := by
    refine sin_pos_of_pos_of_lt_pi d0 ?_
    have : (e : ℝ) * (π / (2 * m)) ≤ m * (π / (2 * m)) := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : e ≤ m)) (by positivity)
    have em : (m : ℝ) * (π / (2 * m)) = π / 2 := by field_simp
    linarith
  refine ⟨sum, p0, pq, qs, half, bez, ?_, gap_of (e := e) (e' := 3 * e) (by omega) e1 (fun n h1 h2 h3 => by omega) ?_⟩
  · rw [ce]; exact sD.trans (h1.trans_le (mul_le_mul hA hB B0.le (A0.le.trans hA)))
  · rw [ce, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, sin_three_mul]
    generalize sin (e * (π / (2 * m))) = d at *
    have q1 : d ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ s0.le sD.le 2
    have q2 : (3 - 4 * D ^ 2) * B ≤ (3 - 4 * d ^ 2) * B := mul_le_mul_of_nonneg_right (by linarith) B0.le
    have q0 : 0 < 3 - 4 * d ^ 2 := by
      by_contra k; push Not at k
      linarith [mul_nonneg (neg_nonneg.2 k) B0.le, mul_pos A0 B0]
    have q3 := mul_le_mul_of_nonneg_left hB q0.le
    calc _ ≤ A' * d := mul_le_mul_of_nonneg_right hA2 s0.le
      _ < (3 - 4 * d ^ 2) * cos (q * (π / m)) * d := mul_lt_mul_of_pos_right (by linarith) s0
      _ = _ := by ring

theorem cos_quarter : 2 / 3 < cos (π / 4) := by
  rw [cos_pi_div_four]; have : (4 / 3 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  linarith
theorem cos_eighths : 3 / 8 < cos (3 * π / 8) := by
  rw [show 3 * π / 8 = π / 2 - π / 8 by ring, cos_pi_div_two_sub, sin_pi_div_eight]
  have h : √2 < 23 / 16 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have : (3 / 4 : ℝ) < √(2 - √2) := lt_sqrt_of_sq_lt (by linarith)
  linarith

/-- The usual bounds: `α ≤ π/4`, `β ≤ 3π/8`, `δ ≤ π/14`. -/
theorem good_usual {m p q s : ℕ} (sum : p + q + s = m) (p0 : 0 < p) (pq : p < q) (qs : q < s) (half : 2 * s < m) (bez : ∃ a b c : ℤ, a * p + b * q + c * m = 1)
    (h4 : m % 4 = 1 ∧ 2 * s + 1 = m ∨ m % 4 = 2 ∧ 2 * s + 2 = m ∨ m % 4 = 3 ∧ 2 * s + 1 = m) (a : 4 * p ≤ m) (b : 8 * q ≤ 3 * m) (c : 14 * (m - 2 * s) ≤ 2 * m) : Good m p q s := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have pp := pi_pos
  have p3 := pi_lt_d2
  have a' : (4 * p : ℝ) ≤ m := by exact_mod_cast a
  have b' : (8 * q : ℝ) ≤ 3 * m := by exact_mod_cast b
  have c' : (14 * (m - 2 * s : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast c
  refine good_of sum p0 pq qs half bez h4 (A := 2 / 3) (B := 3 / 8) (D := 0.225) (A' := 1) ?_ (cos_le_one _) ?_ (by norm_num) (by norm_num) ?_ (by norm_num) (cos_le_one _) (by norm_num)
  · refine cos_quarter.le.trans (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_)
    rw [← mul_div_assoc, div_le_div_iff₀ m0 (by norm_num)]; linarith [mul_le_mul_of_nonneg_right a' pp.le]
  · refine cos_eighths.le.trans (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_)
    rw [← mul_div_assoc, div_le_div_iff₀ m0 (by norm_num)]; linarith [mul_le_mul_of_nonneg_right b' pp.le]
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right c' pp.le
    have := mul_lt_mul_of_pos_left p3 m0
    linarith

/-- **Sizes divisible by four**: `α = π/4`. -/
theorem good_four {r : ℕ} (r3 : 3 ≤ r) : Good (4 * r) r (r + 1) (2 * r - 1) := by
  have r0 : (3 : ℝ) ≤ r := by exact_mod_cast r3
  have pp := pi_pos
  have p3 := pi_lt_d2
  have m0 : (0 : ℝ) < (4 * r : ℕ) := by exact_mod_cast (by omega : 0 < 4 * r)
  have dl : π / (4 * r : ℕ) ≤ π / 12 := div_le_div_of_nonneg_left pp.le (by norm_num) (by push_cast; linarith)
  have d0 : 0 < π / (4 * r : ℕ) := by positivity
  have eA : (r : ℝ) * (π / (4 * r : ℕ)) = π / 4 := by push_cast; field_simp
  have eB : ((r + 1 : ℕ) : ℝ) * (π / (4 * r : ℕ)) = π / 4 + π / (4 * r : ℕ) := by rw [Nat.cast_add, Nat.cast_one, add_mul, eA, one_mul]
  have eC : ((2 * r - 1 : ℕ) : ℝ) * (π / (4 * r : ℕ)) = π / 2 - π / (4 * r : ℕ) := by
    rw [Nat.cast_sub (by omega), sub_mul, Nat.cast_mul, mul_assoc, eA]; push_cast; ring
  have eL : ((4 : ℕ) : ℝ) * (π / (2 * (4 * r : ℕ))) = 2 * (π / (4 * r : ℕ)) := by field_simp; norm_num
  have cB : 1 / 2 ≤ cos (((r + 1 : ℕ) : ℝ) * (π / (4 * r : ℕ))) := by
    rw [eB, ← cos_pi_div_three]; exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have cD : cos (π / 4) < cos (π / (4 * r : ℕ)) := cos_lt_cos_of_nonneg_of_le_pi d0.le (by linarith) (by linarith)
  have sD : 0 < sin (π / (4 * r : ℕ)) := sin_pos_of_pos_of_lt_pi d0 (by linarith)
  have q := cos_quarter
  refine ⟨by omega, by omega, by omega, by omega, by omega, ⟨-1, 1, 0, by push_cast; ring⟩, ?_, gap_of (e := 2) (e' := 4) (by omega) (by omega) (fun n h1 h2 h3 => by omega) ?_⟩
  · rw [eA, eC, cos_pi_div_two_sub]
    have := sin_lt d0
    have := mul_le_mul q.le cB (by norm_num) (by linarith)
    linarith
  · rw [eA, eC, cos_pi_div_two_sub, eL, sin_two_mul]
    have := mul_le_mul_of_nonneg_left cB (by linarith : 0 ≤ 2 * cos (π / (4 * r : ℕ)))
    have := mul_lt_mul_of_pos_left (show cos (π / 4) < 2 * cos (π / (4 * r : ℕ)) * cos (((r + 1 : ℕ) : ℝ) * (π / (4 * r : ℕ))) by linarith) sD
    linarith

/-- **The size 18**: 30, 70 and 80 degrees. -/
theorem good_eighteen : Good 18 3 7 8 := by
  have pp := pi_pos
  have p3 := pi_lt_d2
  have p4 := pi_gt_d2
  have r3 : √3 < 1.7322 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have r3' : 1.732 < √3 := lt_sqrt_of_sq_lt (by norm_num)
  have eA : cos ((3 : ℕ) * (π / (18 : ℕ))) = √3 / 2 := by rw [← cos_pi_div_six]; congr 1; push_cast; ring
  have cB : 1 / 3 ≤ cos ((7 : ℕ) * (π / (18 : ℕ))) := by
    rw [show ((7 : ℕ) : ℝ) * (π / (18 : ℕ)) = π / 2 - π / 9 by push_cast; ring, cos_pi_div_two_sub]
    have mono : sin 0.348 ≤ sin (π / 9) := sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have := sin_gt_sub_cube (x := 0.348) (by norm_num)
    norm_num at this mono ⊢; linarith
  exact good_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨-2, 1, 0, by norm_num⟩ (by norm_num) (A := 0.866) (B := 1 / 3) (D := 0.175) (A' := 0.8661)
    (by rw [eA]; linarith) (cos_le_one _) cB (by norm_num) (by norm_num) (by push_cast; norm_num; linarith) (by norm_num) (by rw [eA]; linarith) (by norm_num)

/-- **The table of 057zzat.** -/
theorem table (m : ℕ) (h : m = 9 ∨ 11 ≤ m) : ∃ p q s, Good m p q s := by
  obtain ⟨r, hr⟩ : ∃ r, r = m / 4 := ⟨_, rfl⟩
  have k : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases k with k | k | k | k
  · obtain rfl : m = 4 * r := by omega
    exact ⟨_, _, _, good_four (by omega)⟩
  · refine ⟨r, r + 1, 2 * r, good_usual (by omega) (by omega) (by omega) (by omega) (by omega) ⟨-1, 1, 0, by push_cast; ring⟩ (by omega) (by omega) (by omega) (by omega)⟩
  · by_cases m18 : m = 18
    · subst m18; exact ⟨_, _, _, good_eighteen⟩
    rcases Nat.even_or_odd' r with ⟨t, rfl | rfl⟩
    · refine ⟨2 * t - 1, 2 * t + 3, 2 * (2 * t), good_usual (by omega) (by omega) (by omega) (by omega) (by omega) ⟨1 - (t - 1 : ℤ) * (2 * t), (t - 1 : ℤ) * (2 * t), -(t - 1 : ℤ), ?_⟩ (by omega) (by omega) (by omega) (by omega)⟩
      rw [show m = 8 * t + 2 by omega]; push_cast [Nat.cast_sub (show 1 ≤ 2 * t by omega)]; ring
    · refine ⟨2 * t + 1, 2 * t + 3, 2 * (2 * t + 1), good_usual (by omega) (by omega) (by omega) (by omega) (by omega) ⟨1 + t, -t, 0, by push_cast; ring⟩ (by omega) (by omega) (by omega) (by omega)⟩
  · refine ⟨r, r + 2, 2 * r + 1, good_usual (by omega) (by omega) (by omega) (by omega) (by omega) ⟨2 * r + 1, -(2 * r + 1), 1, ?_⟩ (by omega) (by omega) (by omega) (by omega)⟩
    have : (m : ℤ) = 4 * r + 3 := by omega
    rw [this]; push_cast; ring

/-- **057zzat**, all sizes but ten. -/
theorem allSizes : AllSizes := fun m h => by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨p, q, s, g⟩ := table m h
  obtain ⟨x, k⟩ := exact_shift g
  exact ⟨_, inferInstance, inferInstance, x, _, _, k⟩

end TwoPartitions
