import FourAngles.Statement
import Mathlib.Tactic

/-! # The number `μ`, and sections 2 and 3 of 057zzq as statements about six real numbers -/

namespace FourAngles

/-! ### The cubic -/

theorem cubic_mono {a b : ℝ} (a0 : 0 ≤ a) (h : a < b) : 27 * a ^ 3 + 63 * a ^ 2 + a - 27 < 27 * b ^ 3 + 63 * b ^ 2 + b - 27 := by
  have h2 : a ^ 2 < b ^ 2 := by nlinarith
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ h a0 (by norm_num)
  linarith

theorem IsMu.lt_of {m c : ℝ} (h : IsMu m) (hc : 0 ≤ c) (h' : 27 * c ^ 3 + 63 * c ^ 2 + c - 27 < 0) : c < m := by
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with e | e
  · linarith [cubic_mono h.1.le e, h.2]
  · rw [← e, h.2] at h'; exact lt_irrefl _ h'

theorem IsMu.gt_of {m c : ℝ} (h : IsMu m) (hc : 0 ≤ c) (h' : 0 < 27 * c ^ 3 + 63 * c ^ 2 + c - 27) : m < c := by
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with e | e
  · linarith [cubic_mono hc e, h.2]
  · rw [e, h.2] at h'; exact lt_irrefl _ h'

/-- There is exactly one such number, `0.5795929846…`. -/
theorem exists_mu : (∃! m, IsMu m) ∧ ∀ m, IsMu m → 0.5795929846 < m ∧ m < 0.5795929847 := by
  refine ⟨?_, fun m h => ⟨h.lt_of (by norm_num) (by norm_num), h.gt_of (by norm_num) (by norm_num)⟩⟩
  obtain ⟨m, hm, h⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (f := fun m : ℝ => 27 * m ^ 3 + 63 * m ^ 2 + m - 27) (by fun_prop) (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
  have m0 : m ≠ 0 := by rintro rfl; norm_num at h
  have hm' : IsMu m := ⟨lt_of_le_of_ne hm.1 m0.symm, h⟩
  refine ⟨m, hm', fun n hn => ?_⟩
  rcases lt_trichotomy n m with e | e | e
  · linarith [cubic_mono hn.1.le e, hn.2, h]
  · exact e
  · linarith [cubic_mono hm'.1.le e, hn.2, h]

theorem IsMu.bounds {m : ℝ} (h : IsMu m) : 0.579 < m ∧ m < 0.580 :=
  ⟨h.lt_of (by norm_num) (by norm_num), h.gt_of (by norm_num) (by norm_num)⟩

/-- The numbers `λ` and `r` of section 3, with the two identities. -/
theorem exists_lambda {m : ℝ} (h : IsMu m) : ∃ l r : ℝ, 0.625 < l ∧ l < 0.630 ∧ 0.75 < r ∧ r < 0.78 ∧ r = 3 * (2 * l - 1) ∧
    12 * m * l ^ 2 = 3 * m + 1 ∧ (1 + 2 * l) * m * r = 1 ∧ r ^ 2 * (1 - l * m) = 1 - l ∧ 8 * l ^ 3 * m ^ 2 = 1 - m ^ 2 := by
  obtain ⟨b1, b2⟩ := h.bounds
  have m0 := h.1
  have hc := h.2
  obtain ⟨l, l0, hl⟩ : ∃ l : ℝ, 0 ≤ l ∧ 12 * m * l ^ 2 = 3 * m + 1 :=
    ⟨√((3 * m + 1) / (12 * m)), Real.sqrt_nonneg _, by rw [Real.sq_sqrt (by positivity)]; field_simp⟩
  have l1 : 0.625 < l := by
    by_contra hn
    have : l ^ 2 ≤ 0.625 ^ 2 := pow_le_pow_left₀ l0 (not_lt.1 hn) 2
    nlinarith
  have l2 : l < 0.630 := by
    by_contra hn
    have : 0.630 ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) (not_lt.1 hn) 2
    nlinarith
  have k3 : 8 * l ^ 3 * m ^ 2 = 1 - m ^ 2 := by
    have p1 : 0 ≤ 8 * l ^ 3 * m ^ 2 := by positivity
    have p2 : 0 ≤ 1 - m ^ 2 := by nlinarith
    refine (pow_left_inj₀ p1 p2 two_ne_zero).1 ?_
    have : l ^ 2 = (3 * m + 1) / (12 * m) := by field_simp; linarith
    have e : (8 * l ^ 3 * m ^ 2) ^ 2 = 64 * (l ^ 2) ^ 3 * m ^ 4 := by ring
    rw [e, this]; field_simp
    linear_combination 64 * hc
  have k1 : (1 + 2 * l) * m * (3 * (2 * l - 1)) = 1 := by linear_combination hl
  refine ⟨l, 3 * (2 * l - 1), l1, l2, by linarith, by linarith, rfl, hl, k1, ?_, k3⟩
  -- `1 - λ m = (1-λ)(1+2λ)² m²`
  have k4 : 1 - l * m = (1 - l) * ((1 + 2 * l) * m) ^ 2 := by
    have : 2 * l * m * (3 * m + 1) = 3 * (1 - m ^ 2) := by linear_combination -2 * l * m * hl + 3 * k3
    linear_combination (-1 / 2) * this + (1 / 2) * k3
  rw [k4]
  linear_combination (1 - l) * ((1 + 2 * l) * m * (3 * (2 * l - 1)) + 1) * k1

/-! ### Six numbers -/

/-- What is known of the six overlaps if all of them are at least `m`: order `pq, st, ps, pt, qs, qt`. -/
structure Six (m A B X₁ X₂ X₃ X₄ : ℝ) : Prop where
  lo : m ≤ A ∧ m ≤ B ∧ m ≤ X₁ ∧ m ≤ X₂ ∧ m ≤ X₃ ∧ m ≤ X₄
  hi : A < 1 ∧ B < 1 ∧ X₁ < 1 ∧ X₂ < 1 ∧ X₃ < 1 ∧ X₄ < 1
  fam : ∀ l : ℝ, 0 ≤ l → l ≤ 1 → ∀ a b c d : ℝ, 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2 * (1 - 2 * l ^ 2) * (a * b * A + c * d * B)
    - 2 * l * (a * c * X₁ + a * d * X₂ + b * c * X₃ + b * d * X₄)
  ker : ∃ a b c d : ℝ, 0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 2 * (a * b * A + c * d * B + a * c * X₁ + a * d * X₂ + b * c * X₃ + b * d * X₄) = 0

variable {m A B X₁ X₂ X₃ X₄ : ℝ}

theorem Six.swap₁ (h : Six m A B X₁ X₂ X₃ X₄) : Six m A B X₃ X₄ X₁ X₂ := by
  obtain ⟨lo, hi, fam, a, b, c, d, h1, h2⟩ := h
  exact ⟨by tauto, by tauto, fun l l0 l1 a b c d => by have := fam l l0 l1 b a c d; linarith, b, a, c, d, by linarith, by linarith⟩

theorem Six.swap₂ (h : Six m A B X₁ X₂ X₃ X₄) : Six m A B X₂ X₁ X₄ X₃ := by
  obtain ⟨lo, hi, fam, a, b, c, d, h1, h2⟩ := h
  exact ⟨by tauto, by tauto, fun l l0 l1 a b c d => by have := fam l l0 l1 a b d c; linarith, a, b, d, c, by linarith, by linarith⟩

theorem Six.swap₃ (h : Six m A B X₁ X₂ X₃ X₄) : Six m B A X₁ X₃ X₂ X₄ := by
  obtain ⟨lo, hi, fam, a, b, c, d, h1, h2⟩ := h
  exact ⟨by tauto, by tauto, fun l l0 l1 a b c d => by have := fam l l0 l1 c d a b; linarith, c, d, a, b, by linarith, by linarith⟩

/-- The sum of the excesses. -/
theorem Six.sum (h : Six m A B X₁ X₂ X₃ X₄) : A + B + X₁ + X₂ + X₃ + X₄ ≤ 4 := by
  have := h.fam (1 / 2) (by norm_num) (by norm_num) 1 1 1 1; linarith

theorem sig_sq (a b : ℝ) : (|a| * |b| - a * b) ^ 2 = 2 * (a ^ 2 * b ^ 2) - 2 * ((a * |a|) * (b * |b|)) := by
  linear_combination b ^ 2 * sq_abs a + |a| ^ 2 * sq_abs b

/-- The sum of the squares of the excesses is at least `(1 - m)²`. -/
theorem Six.squares (h : Six m A B X₁ X₂ X₃ X₄) (m0 : 0 ≤ m) (m1 : m ≤ 1) : (1 - m) ^ 2 ≤
    (A - m) ^ 2 + (B - m) ^ 2 + (X₁ - m) ^ 2 + (X₂ - m) ^ 2 + (X₃ - m) ^ 2 + (X₄ - m) ^ 2 := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -, -, a, b, c, d, n0, hz⟩ := h
  rw [← sub_nonneg] at h1 h2 h3 h4 h5 h6
  obtain ⟨A, rfl⟩ : ∃ A', A = A' + m := ⟨A - m, by ring⟩
  obtain ⟨B, rfl⟩ : ∃ A', B = A' + m := ⟨B - m, by ring⟩
  obtain ⟨X₁, rfl⟩ : ∃ A', X₁ = A' + m := ⟨X₁ - m, by ring⟩
  obtain ⟨X₂, rfl⟩ : ∃ A', X₂ = A' + m := ⟨X₂ - m, by ring⟩
  obtain ⟨X₃, rfl⟩ : ∃ A', X₃ = A' + m := ⟨X₃ - m, by ring⟩
  obtain ⟨X₄, rfl⟩ : ∃ A', X₄ = A' + m := ⟨X₄ - m, by ring⟩
  simp only [add_sub_cancel_right] at *
  obtain ⟨e, rfl⟩ : ∃ e, m = 1 - e := ⟨1 - m, by ring⟩
  have e0 : 0 ≤ e := by linarith
  simp only [sub_sub_cancel]
  set n := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 with hn
  -- `zᵀ E z ≤ - e |z|²`
  have q1 : 2 * (a * b * A + c * d * B + a * c * X₁ + a * d * X₂ + b * c * X₃ + b * d * X₄) ≤ -(e * n) := by
    have := mul_nonneg m0 (sq_nonneg (a + b + c + d))
    have k : (1 - e) * (a + b + c + d) ^ 2 + e * n
      + 2 * (a * b * A + c * d * B + a * c * X₁ + a * d * X₂ + b * c * X₃ + b * d * X₄) = 0 := by rw [hn] at hz ⊢; linear_combination hz
    linarith
  -- the same with absolute values
  have up : ∀ u v X : ℝ, 0 ≤ X → -(u * v * X) ≤ |u| * |v| * X := fun u v X hX => by
    rw [← abs_mul, ← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) hX
  have q2 := up a b A h1; have q3 := up c d B h2; have q4 := up a c X₁ h3
  have q5 := up a d X₂ h4; have q6 := up b c X₃ h5; have q7 := up b d X₄ h6
  have q8 : e * n ≤ (|a| * |b| - a * b) * A + (|c| * |d| - c * d) * B + (|a| * |c| - a * c) * X₁ + (|a| * |d| - a * d) * X₂
      + (|b| * |c| - b * c) * X₃ + (|b| * |d| - b * d) * X₄ := by linarith
  have q9 : (|a| * |b| - a * b) ^ 2 + (|c| * |d| - c * d) ^ 2 + (|a| * |c| - a * c) ^ 2 + (|a| * |d| - a * d) ^ 2
      + (|b| * |c| - b * c) ^ 2 + (|b| * |d| - b * d) ^ 2 ≤ n ^ 2 := by
    have := sq_nonneg (a * |a| + b * |b| + c * |c| + d * |d|)
    have k : ∀ u : ℝ, (u * |u|) ^ 2 = u ^ 4 := fun u => by linear_combination u ^ 2 * sq_abs u
    simp only [sig_sq]
    have := k a; have := k b; have := k c; have := k d
    rw [hn]; nlinarith
  generalize |a| * |b| - a * b = s1 at *
  generalize |c| * |d| - c * d = s2 at *
  generalize |a| * |c| - a * c = s3 at *
  generalize |a| * |d| - a * d = s4 at *
  generalize |b| * |c| - b * c = s5 at *
  generalize |b| * |d| - b * d = s6 at *
  clear_value n
  have sos : 0 ≤ (n * A - e * s1) ^ 2 + (n * B - e * s2) ^ 2 + (n * X₁ - e * s3) ^ 2 + (n * X₂ - e * s4) ^ 2 + (n * X₃ - e * s5) ^ 2
      + (n * X₄ - e * s6) ^ 2 := by positivity
  have t1 := mul_le_mul_of_nonneg_left q8 (mul_nonneg e0 n0.le)
  have t2 := mul_le_mul_of_nonneg_left q9 (sq_nonneg e)
  have : n ^ 2 * e ^ 2 ≤ n ^ 2 * (A ^ 2 + B ^ 2 + X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2 + X₄ ^ 2) := by
    linear_combination sos + 2 * t1 + t2
  exact le_of_mul_le_mul_left this (by positivity)

/-- The largest excess is `(1-d) e` with `d ≤ 1/20`. -/
theorem d_small {e M R : ℝ} (e0 : 0 < e) (M0 : 0 ≤ M) (M1 : M < e) (R0 : 0 ≤ R) (hS : M + R < 5 / 4 * e)
    (h1 : e ^ 2 ≤ M * (M + R)) (h2 : e ^ 2 ≤ M ^ 2 + R ^ 2) : e - M ≤ e / 20 := by
  have k1 : 4 / 5 * e < M := by
    by_contra hn
    have := mul_le_mul_of_nonneg_left hS.le M0
    nlinarith [mul_pos e0 e0]
  by_contra hn
  have k2 := mul_pos (show 0 < e - M - e / 20 by linarith) (show 0 < M - 4 / 5 * e by linarith)
  have k3 : R ^ 2 ≤ (5 / 4 * e - M) ^ 2 := pow_le_pow_left₀ R0 (by linarith) 2
  nlinarith

/-- Six nonnegative numbers, one of them the largest. -/
theorem two_bounds {M a b c d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (a1 : a ≤ M) (b1 : b ≤ M)
    (c1 : c ≤ M) (d1 : d ≤ M) (e1 : e ≤ M) : M ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 ≤ M * (M + (a + b + c + d + e)) ∧
    M ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 ≤ M ^ 2 + (a + b + c + d + e) ^ 2 := by
  constructor
  · nlinarith [mul_nonneg ha (sub_nonneg.2 a1), mul_nonneg hb (sub_nonneg.2 b1), mul_nonneg hc (sub_nonneg.2 c1),
      mul_nonneg hd (sub_nonneg.2 d1), mul_nonneg he (sub_nonneg.2 e1)]
  · have : 0 ≤ a * b + a * c + a * d + a * e + b * c + b * d + b * e + c * d + c * e + d * e := by positivity
    nlinarith

/-- **The nearly coincident pair is not inside one base** (end of section 2). -/
theorem Six.pair (hm : IsMu m) (h : Six m A B X₁ X₂ X₃ X₄) (hB : B ≤ A) (h1 : X₁ ≤ A) (h2 : X₂ ≤ A) (h3 : X₃ ≤ A) (h4 : X₄ ≤ A) :
    False := by
  obtain ⟨b1, b2⟩ := hm.bounds
  have S := h.sum
  have Q := h.squares (by linarith) (by linarith)
  obtain ⟨⟨l1, l2, l3, l4, l5, l6⟩, ⟨u1, -⟩, fam, -⟩ := h
  obtain ⟨t1, t2⟩ := two_bounds (M := A - m) (sub_nonneg.2 l2) (sub_nonneg.2 l3) (sub_nonneg.2 l4) (sub_nonneg.2 l5) (sub_nonneg.2 l6)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have := d_small (e := 1 - m) (M := A - m) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (Q.trans t1) (Q.trans t2)
  have := fam (1 / 4) (by norm_num) (by norm_num) 13 13 7 7
  linarith

/-- **Nor is it across the two bases** (section 3). -/
theorem Six.cross (hm : IsMu m) (h : Six m A B X₁ X₂ X₃ X₄) (hA : A ≤ X₁) (hB : B ≤ X₁) (h2 : X₂ ≤ X₁) (h3 : X₃ ≤ X₁) (h4 : X₄ ≤ X₁) :
    False := by
  obtain ⟨b1, b2⟩ := hm.bounds
  have S := h.sum
  have Q := h.squares (by linarith) (by linarith)
  obtain ⟨⟨l1, l2, l3, l4, l5, l6⟩, ⟨-, -, u1, -⟩, fam, -⟩ := h
  obtain ⟨t1, t2⟩ := two_bounds (M := X₁ - m) (sub_nonneg.2 l1) (sub_nonneg.2 l2) (sub_nonneg.2 l4) (sub_nonneg.2 l5) (sub_nonneg.2 l6)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have Q : (1 - m) ^ 2 ≤ (X₁ - m) ^ 2 + (A - m) ^ 2 + (B - m) ^ 2 + (X₂ - m) ^ 2 + (X₃ - m) ^ 2 + (X₄ - m) ^ 2 := by linarith
  have D := d_small (e := 1 - m) (M := X₁ - m) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (Q.trans t1) (Q.trans t2)
  obtain ⟨l, r, la, lb, ra, rb, -, -, k1, k2, -⟩ := exists_lambda hm
  have F := fam l (by linarith) (by linarith) 1 r 1 r
  -- the comparison matrix has this vector in its kernel
  have K : 1 + r ^ 2 - 2 * (1 - 2 * l ^ 2) * r * m - l * (1 + 2 * r * m + r ^ 2 * m) = 0 := by linear_combination k2 - 2 * (1 - l) * k1
  have F' : (1 - 2 * l ^ 2) * r * ((A - m) + (B - m)) + l * r * ((X₂ - m) + (X₃ - m)) + l * r ^ 2 * (X₄ - m) ≤ l * (1 - X₁) := by
    linear_combination (1 / 2) * F + K
  have l0 : 0 < l := by linarith
  have c1 : l / 5 ≤ (1 - 2 * l ^ 2) * r := by
    have h1 : l ^ 2 ≤ 0.630 ^ 2 := pow_le_pow_left₀ l0.le lb.le 2
    have h2 : 0.206 * 0.75 ≤ (1 - 2 * l ^ 2) * r := mul_le_mul (by linarith) ra.le (by norm_num) (by linarith)
    linarith
  have c2 : l / 5 ≤ l * r := by
    have := mul_le_mul_of_nonneg_left (show 1 / 5 ≤ r by linarith) l0.le; linarith
  have c3 : l / 5 ≤ l * r ^ 2 := by
    have h1 : 0.75 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) ra.le 2
    have := mul_le_mul_of_nonneg_left (show 1 / 5 ≤ r ^ 2 by linarith) l0.le; linarith
  have z1 := mul_le_mul_of_nonneg_right c1 (show 0 ≤ (A - m) + (B - m) by linarith)
  have z2 := mul_le_mul_of_nonneg_right c2 (show 0 ≤ (X₂ - m) + (X₃ - m) by linarith)
  have z3 := mul_le_mul_of_nonneg_right c3 (show 0 ≤ X₄ - m by linarith)
  have R : (A - m) + (B - m) + (X₂ - m) + (X₃ - m) + (X₄ - m) ≤ 5 * (1 - X₁) := by
    refine le_of_mul_le_mul_left (?_ : l * _ ≤ l * _) (show 0 < l by linarith)
    linarith
  have R2 := pow_le_pow_left₀ (show 0 ≤ (A - m) + (B - m) + (X₂ - m) + (X₃ - m) + (X₄ - m) by linarith) R 2
  have fin : (1 - m) ^ 2 ≤ (X₁ - m) ^ 2 + (5 * (1 - X₁)) ^ 2 := by linarith [Q.trans t2]
  have := mul_pos (show 0 < 1 - X₁ by linarith) (show 0 < 2 * (1 - m) - 26 * (1 - X₁) by linarith)
  linarith

/-- **Sections 2 and 3**: not all six overlaps are at least `μ`. -/
theorem Six.false (hm : IsMu m) (h : Six m A B X₁ X₂ X₃ X₄) : False := by
  obtain ⟨i, hi⟩ := Finite.exists_max ![A, B, X₁, X₂, X₃, X₄]
  have g0 : A ≤ _ := hi 0
  have g1 : B ≤ _ := hi 1
  have g2 : X₁ ≤ _ := hi 2
  have g3 : X₂ ≤ _ := hi 3
  have g4 : X₃ ≤ _ := hi 4
  have g5 : X₄ ≤ _ := hi 5
  clear hi
  fin_cases i
  · exact h.pair hm g1 g2 g3 g4 g5
  · exact h.swap₃.pair hm g0 g2 g4 g3 g5
  · exact h.cross hm g0 g1 g3 g4 g5
  · exact h.swap₂.cross hm g0 g1 g2 g5 g4
  · exact h.swap₁.cross hm g0 g1 g5 g2 g3
  · exact h.swap₁.swap₂.cross hm g0 g1 g4 g3 g2

end FourAngles
