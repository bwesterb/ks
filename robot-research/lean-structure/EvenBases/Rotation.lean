import EvenBases.Statement

/-!
# Twenty-seven rays from one rotation (057zzan, section 1)

READ THIS.  `rotationExample`: the three axes turned by the multiples of `2π/9` about `z = (√(xu), √(xy), √(yu))`, `x = cot (2π/9)`, `y = cot (4π/9)`, `u = cot (3π/9)`, are 27 different lines whose
right angles are exactly those of the 18 triples.  The three angles have sum `π`, which gives `|z| = 1` and the three shifts 2, 4, 3 (`off_*`): each dot between different orbits is a positive number
times `sin (kπ/9) sin ((k - s)π/9)`.
-/

open scoped InnerProductSpace
open TriangleRules Real

namespace EvenBases

/-- The axis `a` turned about `z` by an angle with cosine `c` and sine `s`. -/
noncomputable def turned (z1 z2 z3 c s : ℝ) (a : Fin 3) : E :=
  ![!₂[c + (1 - c) * z1 * z1, (1 - c) * z1 * z2 + s * z3, (1 - c) * z1 * z3 - s * z2],
    !₂[(1 - c) * z2 * z1 - s * z3, c + (1 - c) * z2 * z2, (1 - c) * z2 * z3 + s * z1],
    !₂[(1 - c) * z3 * z1 + s * z2, (1 - c) * z3 * z2 - s * z1, c + (1 - c) * z3 * z3]] a

theorem dot3 (a b c d e f : ℝ) : ⟪(!₂[a, b, c] : E), !₂[d, e, f]⟫_ℝ = a * d + b * e + c * f := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

section
variable {z1 z2 z3 : ℝ} (n : z1 ^ 2 + z2 ^ 2 + z3 ^ 2 = 1) (c s c' s' : ℝ)
include n

theorem same_0 : ⟪turned z1 z2 z3 c s 0, turned z1 z2 z3 c' s' 0⟫_ℝ = (c * c' + s * s') * (1 - z1 ^ 2) + z1 ^ 2 := by
  refine (dot3 _ _ _ _ _ _).trans ?_
  linear_combination ((1 - c) * (1 - c') * z1 ^ 2 + s * s') * n
theorem same_1 : ⟪turned z1 z2 z3 c s 1, turned z1 z2 z3 c' s' 1⟫_ℝ = (c * c' + s * s') * (1 - z2 ^ 2) + z2 ^ 2 := by
  refine (dot3 _ _ _ _ _ _).trans ?_
  linear_combination ((1 - c) * (1 - c') * z2 ^ 2 + s * s') * n
theorem same_2 : ⟪turned z1 z2 z3 c s 2, turned z1 z2 z3 c' s' 2⟫_ℝ = (c * c' + s * s') * (1 - z3 ^ 2) + z3 ^ 2 := by
  refine (dot3 _ _ _ _ _ _).trans ?_
  linear_combination ((1 - c) * (1 - c') * z3 ^ 2 + s * s') * n
theorem off_01 : ⟪turned z1 z2 z3 c s 0, turned z1 z2 z3 c' s' 1⟫_ℝ = (1 - (c' * c + s' * s)) * (z1 * z2) - (s' * c - c' * s) * z3 := by
  refine (dot3 _ _ _ _ _ _).trans ?_
  linear_combination ((1 - c) * (1 - c') * z1 * z2) * n
theorem off_12 : ⟪turned z1 z2 z3 c s 1, turned z1 z2 z3 c' s' 2⟫_ℝ = (1 - (c' * c + s' * s)) * (z2 * z3) - (s' * c - c' * s) * z1 := by
  refine (dot3 _ _ _ _ _ _).trans ?_
  linear_combination ((1 - c) * (1 - c') * z2 * z3) * n
theorem off_20 : ⟪turned z1 z2 z3 c s 2, turned z1 z2 z3 c' s' 0⟫_ℝ = (1 - (c' * c + s' * s)) * (z3 * z1) - (s' * c - c' * s) * z2 := by
  refine (dot3 _ _ _ _ _ _).trans ?_
  linear_combination ((1 - c) * (1 - c') * z3 * z1) * n
end

theorem sin_zero (m : ℤ) : sin (m * (π / 9)) = 0 ↔ (9 : ℤ) ∣ m := by
  rw [sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : ((m : ℝ) - 9 * k) * π = 0 := by linear_combination -9 * hk
    have := (mul_eq_zero.1 this).resolve_right pi_ne_zero
    exact_mod_cast (by linarith : (m : ℝ) = 9 * k)
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩

/-- **One shift**: if `p = cot (sπ/9) r`, then the dot vanishes exactly for the shifts 0 and `s`. -/
theorem shift {p r : ℝ} (r0 : r ≠ 0) (s : ℤ) (hs : ¬ (9 : ℤ) ∣ s) (e : p * sin (s * (π / 9)) = cos (s * (π / 9)) * r) (i j : Fin 9) :
    (1 - (cos (j.val * (2 * π / 9)) * cos (i.val * (2 * π / 9)) + sin (j.val * (2 * π / 9)) * sin (i.val * (2 * π / 9)))) * p -
      (sin (j.val * (2 * π / 9)) * cos (i.val * (2 * π / 9)) - cos (j.val * (2 * π / 9)) * sin (i.val * (2 * π / 9))) * r = 0 ↔ (9 : ℤ) ∣ (j.val - i.val : ℤ) ∨ (9 : ℤ) ∣ (j.val - i.val : ℤ) - s := by
  rw [← cos_sub, ← sin_sub]
  have a : (j.val : ℝ) * (2 * π / 9) - i.val * (2 * π / 9) = 2 * (((j.val - i.val : ℤ) : ℝ) * (π / 9)) := by push_cast; ring
  rw [a, ← sin_zero, ← sin_zero]
  generalize (j.val - i.val : ℤ) = m
  have s0 : sin (s * (π / 9)) ≠ 0 := fun k => hs ((sin_zero s).1 k)
  have b : (((m - s : ℤ) : ℝ)) * (π / 9) = m * (π / 9) - s * (π / 9) := by push_cast; ring
  rw [b, sin_sub, cos_two_mul, sin_two_mul]
  generalize (m : ℝ) * (π / 9) = φ at *
  have sc := sin_sq_add_cos_sq φ
  rw [← mul_right_inj' s0, mul_zero]
  have : sin (s * (π / 9)) * ((1 - (2 * cos φ ^ 2 - 1)) * p - 2 * sin φ * cos φ * r) = 2 * r * (sin φ * (sin φ * cos (s * (π / 9)) - cos φ * sin (s * (π / 9)))) := by
    linear_combination (-2 * sin (s * (π / 9)) * p) * sc + (2 * sin φ ^ 2) * e
  rw [this]; simp [r0]

/-- The cosines of the nine angles are never strictly between `-1/2` and 0. -/
theorem gap (i j : Fin 9) (ij : i ≠ j) : 0 ≤ cos (i.val * (2 * π / 9)) * cos (j.val * (2 * π / 9)) + sin (i.val * (2 * π / 9)) * sin (j.val * (2 * π / 9)) ∨
    cos (i.val * (2 * π / 9)) * cos (j.val * (2 * π / 9)) + sin (i.val * (2 * π / 9)) * sin (j.val * (2 * π / 9)) ≤ -1 / 2 := by
  have pp := pi_pos
  have third : cos (2 * π / 3) = -1 / 2 := by rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num
  have small : ∀ n : ℕ, 1 ≤ n → n ≤ 4 → 0 ≤ cos (n * (2 * π / 9)) ∨ cos (n * (2 * π / 9)) ≤ -1 / 2 := fun n h1 h4 => by
    have r1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    have r4 : (n : ℝ) ≤ 4 := by exact_mod_cast h4
    rcases Nat.lt_or_ge n 3 with h | h
    · have r : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
      exact Or.inl (cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩)
    · have r : (3 : ℝ) ≤ n := by exact_mod_cast h
      exact Or.inr (third ▸ cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith))
  have all : ∀ n : ℕ, 1 ≤ n → n ≤ 8 → 0 ≤ cos (n * (2 * π / 9)) ∨ cos (n * (2 * π / 9)) ≤ -1 / 2 := fun n h1 h8 => by
    rcases Nat.lt_or_ge n 5 with h | h
    · exact small n h1 (by omega)
    · have := small (9 - n) (by omega) (by omega)
      rwa [Nat.cast_sub (by omega), show ((9 : ℕ) - n : ℝ) * (2 * π / 9) = 2 * π - n * (2 * π / 9) by push_cast; ring, cos_two_pi_sub] at this
  rw [← cos_sub]
  rcases Nat.lt_or_gt_of_ne (fun e => ij (Fin.ext e) : i.val ≠ j.val) with h | h
  · have := all (j.val - i.val) (by omega) (by omega)
    rw [Nat.cast_sub h.le] at this
    rwa [← cos_neg, show -(i.val * (2 * π / 9) - j.val * (2 * π / 9)) = ((j.val : ℝ) - i.val) * (2 * π / 9) by ring]
  · have := all (i.val - j.val) (by omega) (by omega)
    rw [Nat.cast_sub h.le] at this
    rwa [show i.val * (2 * π / 9) - j.val * (2 * π / 9) = ((i.val : ℝ) - j.val) * (2 * π / 9) by ring]

set_option maxHeartbeats 1000000 in
/-- The coordinates of the axis of rotation. -/
theorem axis : ∃ z1 z2 z3 : ℝ, 0 < z1 ∧ 0 < z2 ∧ 0 < z3 ∧ z1 ^ 2 + z2 ^ 2 + z3 ^ 2 = 1 ∧ 1 / 2 < z1 ^ 2 ∧ z2 ^ 2 < 1 / 3 ∧ z3 ^ 2 < 1 / 3 ∧
    z1 * z2 * sin (2 * (π / 9)) = cos (2 * (π / 9)) * z3 ∧ z2 * z3 * sin (4 * (π / 9)) = cos (4 * (π / 9)) * z1 ∧ z3 * z1 * sin (3 * (π / 9)) = cos (3 * (π / 9)) * z2 := by
  have pp := pi_pos
  have sA : 0 < sin (2 * (π / 9)) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have sB : 0 < sin (4 * (π / 9)) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have sC : 0 < sin (3 * (π / 9)) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have cA : 0 < cos (2 * (π / 9)) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cB : 0 < cos (4 * (π / 9)) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cC : cos (3 * (π / 9)) = 1 / 2 := by rw [show 3 * (π / 9) = π / 3 by ring, cos_pi_div_three]
  have B1 : cos (4 * (π / 9)) = 2 * cos (2 * (π / 9)) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
  have B2 : sin (4 * (π / 9)) = 2 * sin (2 * (π / 9)) * cos (2 * (π / 9)) := by rw [← sin_two_mul]; congr 1; ring
  have C1 : cos (3 * (π / 9)) = -(cos (2 * (π / 9)) * cos (4 * (π / 9)) - sin (2 * (π / 9)) * sin (4 * (π / 9))) := by rw [← cos_add, ← cos_pi_sub]; congr 1; ring
  have C2 : sin (3 * (π / 9)) = sin (2 * (π / 9)) * cos (4 * (π / 9)) + cos (2 * (π / 9)) * sin (4 * (π / 9)) := by rw [← sin_add, ← sin_pi_sub]; congr 1; ring
  have q3 : 4 * cos (4 * (π / 9)) ^ 3 - 3 * cos (4 * (π / 9)) = -1 / 2 := by
    rw [← cos_three_mul, show 3 * (4 * (π / 9)) = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]; norm_num
  have q2 : cos (4 * (π / 9)) < 1 / 2 := by
    rw [← cos_pi_div_three]; exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have pA := sin_sq_add_cos_sq (2 * (π / 9)); have pB := sin_sq_add_cos_sq (4 * (π / 9)); have pC := sin_sq_add_cos_sq (3 * (π / 9))
  generalize sin (2 * (π / 9)) = a at *; generalize cos (2 * (π / 9)) = a' at *; generalize sin (4 * (π / 9)) = b at *; generalize cos (4 * (π / 9)) = q at *
  generalize sin (3 * (π / 9)) = c at *; generalize cos (3 * (π / 9)) = c' at *
  have q4 : q < 1 / 4 := by
    by_contra k; push Not at k
    nlinarith [mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 q2.le), mul_nonneg (mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 q2.le)) cB.le]
  have c0 : 0 < c' := by rw [cC]; norm_num
  have a2 : a ^ 2 = (1 - q) / 2 := by linarith
  have a2' : a' ^ 2 = (1 + q) / 2 := by linarith
  have b2 : b ^ 2 = 1 - q ^ 2 := by linarith
  have c2 : c ^ 2 = 3 / 4 := by rw [cC] at pC; linarith
  have x0 : 0 < a' / a := by positivity
  have y0 : 0 < q / b := by positivity
  have u0 : 0 < c' / c := by positivity
  have xx : (a' / a) * a = a' := div_mul_cancel₀ _ sA.ne'
  have yy : (q / b) * b = q := div_mul_cancel₀ _ sB.ne'
  have uu : (c' / c) * c = c' := div_mul_cancel₀ _ sC.ne'
  have sum : a' / a * (c' / c) + a' / a * (q / b) + q / b * (c' / c) = 1 := by
    field_simp
    have : a' * c' * b + a' * q * c + q * c' * a = a * b * c := by
      rw [C1, C2]; linear_combination (a * b) * pA * 0 + (a * a' * 0) * pB + 0 * pC + (a' * (a * b * b) - a' * (a * b * b)) * pA
    linarith
  have x2 : (a' / a) ^ 2 * (1 - q) = 1 + q := by rw [div_pow, a2, a2']; field_simp [(by linarith : 1 - q ≠ 0)]
  have y2 : (q / b) ^ 2 * (1 - q ^ 2) = q ^ 2 := by rw [← b2, ← mul_pow, yy]
  have u2 : (c' / c) ^ 2 = 1 / 3 := by rw [div_pow, c2, cC]; norm_num
  have xy : a' / a * (q / b) * (1 - q) = q := by
    rw [B2]; have : 1 - q = 2 * a ^ 2 := by linarith
    rw [this]; field_simp
  generalize a' / a = x at *; generalize q / b = y at *; generalize c' / c = u at *
  have h1 : √(x * u) ^ 2 = x * u := sq_sqrt (by positivity)
  have h2 : √(x * y) ^ 2 = x * y := sq_sqrt (by positivity)
  have h3 : √(y * u) ^ 2 = y * u := sq_sqrt (by positivity)
  have p1 : √(x * u) * √(x * y) = x * √(y * u) := by
    rw [← sqrt_mul (by positivity), show x * u * (x * y) = x ^ 2 * (y * u) by ring, sqrt_mul (by positivity), sqrt_sq x0.le]
  have p2 : √(x * y) * √(y * u) = y * √(x * u) := by
    rw [← sqrt_mul (by positivity), show x * y * (y * u) = y ^ 2 * (x * u) by ring, sqrt_mul (by positivity), sqrt_sq y0.le]
  have p3 : √(y * u) * √(x * u) = u * √(x * y) := by
    rw [← sqrt_mul (by positivity), show y * u * (x * u) = u ^ 2 * (x * y) by ring, sqrt_mul (by positivity), sqrt_sq u0.le]
  refine ⟨√(x * u), √(x * y), √(y * u), sqrt_pos.2 (by positivity), sqrt_pos.2 (by positivity), sqrt_pos.2 (by positivity), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, h2, h3]; linarith
  · rw [h1]
    have : 1 < x ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [mul_pow, u2]; linarith)
  · rw [h2]; by_contra k; push Not at k
    have := mul_nonneg (sub_nonneg.2 k) (by linarith : 0 ≤ 1 - q)
    linarith
  · rw [h3]
    have : y ^ 2 < 1 / 3 := by 
      have q2' : q ^ 2 < 1 / 16 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 q2'.le)]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by rw [mul_pow, u2]; linarith)
  · rw [p1]; linear_combination √(y * u) * xx
  · rw [p2]; linear_combination √(x * u) * yy
  · rw [p3]; linear_combination √(x * y) * uu

theorem next : ∀ i : Fin 9, i + 1 ≠ i := by decide
theorem joined_same : ∀ (a : Fin 3) (i j : Fin 9), ¬ Joined (i, a) (j, a) := by decide +kernel
theorem joined_01 : ∀ i j : Fin 9, ((9 : ℤ) ∣ (j.val - i.val : ℤ) ∨ (9 : ℤ) ∣ (j.val - i.val : ℤ) - 2) ↔ Joined (i, 0) (j, 1) := by decide +kernel
theorem joined_12 : ∀ i j : Fin 9, ((9 : ℤ) ∣ (j.val - i.val : ℤ) ∨ (9 : ℤ) ∣ (j.val - i.val : ℤ) - 4) ↔ Joined (i, 1) (j, 2) := by decide +kernel
theorem joined_20 : ∀ i j : Fin 9, ((9 : ℤ) ∣ (j.val - i.val : ℤ) ∨ (9 : ℤ) ∣ (j.val - i.val : ℤ) - 3) ↔ Joined (i, 2) (j, 0) := by decide +kernel
theorem joined_symm : ∀ p q : Label, Joined p q → Joined q p := by decide +kernel
/-- Two rays have different sets of right angles. -/
theorem separated : ∀ p q : Label, p ≠ q → ∃ r, Joined p r ∧ q ≠ r ∧ ¬ Joined q r := by decide +kernel

/-- **057zzan, section 1.** -/
theorem rotationExample : RotationExample := by
  obtain ⟨z1, z2, z3, h1, h2, h3, n, b1, b2, b3, e1, e2, e3⟩ := axis
  let x : Label → E := fun p => turned z1 z2 z3 (cos (p.1.val * (2 * π / 9))) (sin (p.1.val * (2 * π / 9))) p.2
  have low : ∀ {w c : ℝ}, 0 < w → w < 1 / 3 → (0 ≤ c ∨ c ≤ -1 / 2) → c * (1 - w) + w ≠ 0 := fun {w c} w0 w1 hc k => by
    rcases hc with hc | hc <;> nlinarith
  have key : ∀ p q : Label, p ≠ q → (⟪x p, x q⟫_ℝ = 0 ↔ Joined p q) := by
    have o1 : ∀ i j : Fin 9, ⟪x (i, 0), x (j, 1)⟫_ℝ = 0 ↔ Joined (i, 0) (j, 1) := fun i j =>
      (by rw [show ⟪x (i, 0), x (j, 1)⟫_ℝ = _ from off_01 n _ _ _ _]; exact shift h3.ne' 2 (by decide) (by push_cast; exact e1) i j : _ ↔ _).trans (joined_01 i j)
    have o2 : ∀ i j : Fin 9, ⟪x (i, 1), x (j, 2)⟫_ℝ = 0 ↔ Joined (i, 1) (j, 2) := fun i j =>
      (by rw [show ⟪x (i, 1), x (j, 2)⟫_ℝ = _ from off_12 n _ _ _ _]; exact shift h1.ne' 4 (by decide) (by push_cast; exact e2) i j : _ ↔ _).trans (joined_12 i j)
    have o3 : ∀ i j : Fin 9, ⟪x (i, 2), x (j, 0)⟫_ℝ = 0 ↔ Joined (i, 2) (j, 0) := fun i j =>
      (by rw [show ⟪x (i, 2), x (j, 0)⟫_ℝ = _ from off_20 n _ _ _ _]; exact shift h2.ne' 3 (by decide) (by push_cast; exact e3) i j : _ ↔ _).trans (joined_20 i j)
    have sy : ∀ p q, (⟪x q, x p⟫_ℝ = 0 ↔ Joined q p) → (⟪x p, x q⟫_ℝ = 0 ↔ Joined p q) := fun p q h => by
      rw [real_inner_comm]; exact h.trans ⟨joined_symm _ _, joined_symm _ _⟩
    rintro ⟨i, a⟩ ⟨j, b⟩ pq
    have ij : a = b → i ≠ j := fun e k => pq (by rw [e, k])
    fin_cases a <;> fin_cases b
    · refine iff_of_false (fun k => ?_) (joined_same 0 i j)
      have k' := (same_0 n _ _ _ _).symm.trans k
      have c1 : -1 ≤ cos (i.val * (2 * π / 9)) * cos (j.val * (2 * π / 9)) + sin (i.val * (2 * π / 9)) * sin (j.val * (2 * π / 9)) := by rw [← cos_sub]; exact neg_one_le_cos _
      have : z1 ^ 2 < 1 := by nlinarith
      nlinarith
    · exact o1 i j
    · exact sy _ _ (o3 j i)
    · exact sy _ _ (o1 j i)
    · exact iff_of_false (fun k => low (by positivity) b2 (gap i j (ij rfl)) ((same_1 n _ _ _ _).symm.trans k)) (joined_same 1 i j)
    · exact o2 i j
    · exact o3 i j
    · exact sy _ _ (o2 j i)
    · exact iff_of_false (fun k => low (by positivity) b3 (gap i j (ij rfl)) ((same_2 n _ _ _ _).symm.trans k)) (joined_same 2 i j)
  have ne : ∀ p q : Label, p ≠ q → ∀ r : ℝ, x q ≠ r • x p := fun p q pq r e => by
    obtain ⟨s, h1, h2, h3⟩ := separated p q pq
    refine h3 ((key q s h2).1 ?_)
    rw [e, real_inner_smul_left, (key p s h1.1).2 h1, mul_zero]
  refine ⟨x, ⟨fun p e => ?_, ne⟩, fun p q => ⟨fun h => (key p q h.1).1 h.2, fun h => ⟨h.1, (key p q h.1).2 h⟩⟩⟩
  exact ne (p.1 + 1, p.2) p (fun k => next p.1 (congrArg Prod.fst k)) 0 (by rw [zero_smul]; exact e)

end EvenBases
