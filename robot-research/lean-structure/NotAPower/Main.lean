import Mathlib

/-!
# A norm that is no proper power (math-model 110g, section 2 and the impossibility (2) of section 3)

`V = 3 ^ (2m-1) = u² + 2w²`, `2N = 3V + u² = 9 ^ m + u²`.
-/

namespace NotAPower
open GaussianInt

/-! ### Powers of `r + s i` at three -/

/-- The first terms of a power. -/
theorem shape (r s : ℤ) (n : ℕ) : ∃ A B : ℤ, (⟨r, s⟩ : GaussianInt) ^ n = ⟨r ^ n + s * A, s * (n * r ^ (n - 1) + s * B)⟩ := by
  induction n with
  | zero => exact ⟨0, 0, by ext <;> simp⟩
  | succ n ih =>
    obtain ⟨A, B, e⟩ := ih
    refine ⟨r * A - s * (n * r ^ (n - 1) + s * B), A + r * B, ?_⟩
    have p : (n : ℤ) * r ^ (n - 1) * r = n * r ^ n := by
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
    rw [pow_succ, e]
    ext
    · simp only [Zsqrtd.re_mul]; ring
    · simp only [Zsqrtd.im_mul, Nat.add_sub_cancel]; push_cast; linear_combination s * p

/-- Modulo three the eighth power of a unit is one. -/
theorem eighth (r s : ℤ) (h : ¬(3 : ℤ) ∣ r ^ 2 + s ^ 2) : ∃ y : GaussianInt, (⟨r, s⟩ : GaussianInt) ^ 8 = 1 + 3 * y := by
  have e : (⟨r, s⟩ : GaussianInt) ^ 8 = ⟨((r ^ 2 - s ^ 2) ^ 2 - (2 * r * s) ^ 2) ^ 2 - (2 * (r ^ 2 - s ^ 2) * (2 * r * s)) ^ 2, 2 * ((r ^ 2 - s ^ 2) ^ 2 - (2 * r * s) ^ 2) * (2 * (r ^ 2 - s ^ 2) * (2 * r * s))⟩ := by
    have : (⟨r, s⟩ : GaussianInt) ^ 2 = ⟨r ^ 2 - s ^ 2, 2 * r * s⟩ := by rw [sq]; ext <;> simp <;> ring
    rw [show 8 = 2 * 2 * 2 by norm_num, pow_mul, pow_mul, this]
    simp only [sq]; ext <;> simp <;> ring
  have key : ∀ r s : ZMod 3, r ^ 2 + s ^ 2 ≠ 0 → ((r ^ 2 - s ^ 2) ^ 2 - (2 * r * s) ^ 2) ^ 2 - (2 * (r ^ 2 - s ^ 2) * (2 * r * s)) ^ 2 - 1 = 0 ∧ 2 * ((r ^ 2 - s ^ 2) ^ 2 - (2 * r * s) ^ 2) * (2 * (r ^ 2 - s ^ 2) * (2 * r * s)) = 0 := by decide
  obtain ⟨k1, k2⟩ := key r s fun k => h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by push_cast; exact k))
  obtain ⟨y1, h1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by push_cast; exact k1 : ((((r ^ 2 - s ^ 2) ^ 2 - (2 * r * s) ^ 2) ^ 2 - (2 * (r ^ 2 - s ^ 2) * (2 * r * s)) ^ 2 - 1 : ℤ) : ZMod 3) = 0)
  obtain ⟨y2, h2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by push_cast; exact k2 : ((2 * ((r ^ 2 - s ^ 2) ^ 2 - (2 * r * s) ^ 2) * (2 * (r ^ 2 - s ^ 2) * (2 * r * s)) : ℤ) : ZMod 3) = 0)
  refine ⟨⟨y1, y2⟩, ?_⟩
  rw [e]
  ext
  · simp; push_cast at h1; linarith
  · simp; push_cast at h2; linarith

theorem im_dvd {z : GaussianInt} (h : (3 : ℤ) ∣ z.im) (n : ℕ) : (3 : ℤ) ∣ (z ^ n).im := by
  obtain ⟨A, B, e⟩ := shape z.re z.im n
  have : z = ⟨z.re, z.im⟩ := rfl
  rw [this, e]; exact Dvd.dvd.mul_right h _

/-- **If an odd power is real modulo three, so is the number** (the residue field has nine elements). -/
theorem real_mod {r s : ℤ} (h : ¬(3 : ℤ) ∣ r ^ 2 + s ^ 2) {k : ℕ} (odd : Odd k) (d : (3 : ℤ) ∣ ((⟨r, s⟩ : GaussianInt) ^ k).im) : (3 : ℤ) ∣ s := by
  obtain ⟨y, hy⟩ := eighth r s h
  obtain ⟨q, hq⟩ : ∃ q, k * k = 8 * q + 1 := by
    obtain ⟨j, rfl⟩ := odd
    obtain ⟨i, hi⟩ := Nat.even_mul_succ_self j
    exact ⟨i, by have hi : j * (j + 1) = i + i := hi; nlinarith⟩
  have a := im_dvd d k
  rw [← pow_mul, hq, pow_succ, pow_mul, hy] at a
  obtain ⟨t, ht⟩ : (3 : GaussianInt) ∣ (1 + 3 * y) ^ q - 1 := by
    have := sub_dvd_pow_sub_pow (1 + 3 * y) 1 q
    rw [one_pow] at this
    exact (Dvd.intro y (by ring)).trans this
  rw [show (1 + 3 * y) ^ q = 1 + 3 * t by linear_combination ht] at a
  have e : ((1 + 3 * t) * (⟨r, s⟩ : GaussianInt)).im = s + 3 * (t.re * s + t.im * r) := by simp; ring
  rw [e] at a
  exact (Int.dvd_add_left (Dvd.intro _ rfl)).1 a

/-- **The order at three of a power**, as a divisibility. -/
theorem lift (m : ℕ) : ∀ (k : ℕ), 1 ≤ k → ∀ r s : ℤ, (3 : ℤ) ∣ s → ¬(3 : ℤ) ∣ r → (3 : ℤ) ^ m ∣ ((⟨r, s⟩ : GaussianInt) ^ k).im → (3 : ℤ) ^ m ∣ k * s := by
  have p3 : Prime (3 : ℤ) := Int.prime_three
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro k1 r s s3 r3 d
    by_cases h : 3 ∣ k
    · obtain ⟨j, rfl⟩ := h
      obtain ⟨s₀, rfl⟩ := s3
      have cube : (⟨r, 3 * s₀⟩ : GaussianInt) ^ 3 = ⟨r * (r ^ 2 - 27 * s₀ ^ 2), 9 * s₀ * (r ^ 2 - 3 * s₀ ^ 2)⟩ := by
        rw [show 3 = 2 + 1 by norm_num, pow_succ, sq]; ext <;> simp <;> ring
      have un : ¬(3 : ℤ) ∣ r ^ 2 - 3 * s₀ ^ 2 := fun k => by
        have := dvd_add k (Dvd.intro (s₀ ^ 2) rfl : (3 : ℤ) ∣ 3 * s₀ ^ 2)
        rw [sub_add_cancel] at this; exact r3 (p3.dvd_of_dvd_pow this)
      have un' : ¬(3 : ℤ) ∣ r * (r ^ 2 - 27 * s₀ ^ 2) := fun k => by
        rcases p3.dvd_or_dvd k with k | k
        · exact r3 k
        · have := dvd_add k (Dvd.intro (9 * s₀ ^ 2) (by ring) : (3 : ℤ) ∣ 27 * s₀ ^ 2)
          rw [sub_add_cancel] at this; exact r3 (p3.dvd_of_dvd_pow this)
      rw [pow_mul, cube] at d
      have := ih j (by omega) (by omega) _ _ (Dvd.intro (3 * s₀ * (r ^ 2 - 3 * s₀ ^ 2)) (by ring)) un' d
      rw [show (j : ℤ) * (9 * s₀ * (r ^ 2 - 3 * s₀ ^ 2)) = (((3 * j : ℕ) : ℤ) * (3 * s₀)) * (r ^ 2 - 3 * s₀ ^ 2) by push_cast; ring] at this
      exact (IsCoprime.pow_left ((Prime.coprime_iff_not_dvd p3).2 un)).dvd_of_dvd_mul_right this
    · obtain ⟨A, B, e⟩ := shape r s k
      rw [e] at d
      have un : ¬(3 : ℤ) ∣ k * r ^ (k - 1) + s * B := fun q => by
        have := (Int.dvd_add_left (s3.mul_right B)).1 q
        rcases p3.dvd_or_dvd this with q | q
        · exact h (by exact_mod_cast q)
        · exact r3 (p3.dvd_of_dvd_pow q)
      exact ((IsCoprime.pow_left ((Prime.coprime_iff_not_dvd p3).2 un)).dvd_of_dvd_mul_right d).mul_left _

/-! ### The root of the Gaussian integer -/

theorem unit_four {e : GaussianInt} (h : IsUnit e) : e ^ 4 = 1 := by
  have n := Zsqrtd.norm_eq_one_iff.2 h
  have n : e.re * e.re + e.im * e.im = 1 := by
    have z := Zsqrtd.norm_nonneg (by norm_num : (-1 : ℤ) ≤ 0) e
    rw [Zsqrtd.norm_def] at n z; zify at n; rw [abs_of_nonneg z] at n; linarith
  have a : e.re ≤ 1 := by nlinarith [mul_self_nonneg e.im, mul_self_nonneg (e.re - 1)]
  have b : -1 ≤ e.re := by nlinarith [mul_self_nonneg e.im, mul_self_nonneg (e.re + 1)]
  have c : e.im ≤ 1 := by nlinarith [mul_self_nonneg e.re, mul_self_nonneg (e.im - 1)]
  have d : -1 ≤ e.im := by nlinarith [mul_self_nonneg e.re, mul_self_nonneg (e.im + 1)]
  obtain ⟨p, q⟩ := e
  simp only at *
  interval_cases p <;> interval_cases q <;> first | omega | decide

theorem norm_pow' (z : GaussianInt) (n : ℕ) : (z ^ n).norm = z.norm ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]

theorem odd_sq {k : ℕ} (odd : Odd k) : ∃ q, k * k = 4 * q + 1 := by
  obtain ⟨j, rfl⟩ := odd; exact ⟨j * j + j, by ring⟩

/-- A unit is an odd power of a unit. -/
theorem unit_root {e : GaussianInt} (h : e ^ 4 = 1) {k : ℕ} (odd : Odd k) : (e ^ k) ^ k = e := by
  obtain ⟨q, hq⟩ := odd_sq odd
  rw [← pow_mul, hq, pow_succ, pow_mul, h, one_pow, one_mul]

/-- `r + s i` with `(r + s i) ^ k = 2 ^ j (u + 3 ^ m i)` and `r² + s² = 2 L`. -/
theorem root {u L : ℤ} {m k : ℕ} (uo : Odd u) (u3 : ¬(3 : ℤ) ∣ u) (L0 : 0 ≤ L) (odd : Odd k) (h : 2 * L ^ k = 9 ^ m + u ^ 2) :
    ∃ r s : ℤ, ∃ j : ℕ, r ^ 2 + s ^ 2 = 2 * L ∧ (⟨r, s⟩ : GaussianInt) ^ k = ⟨2 ^ j * u, 2 ^ j * 3 ^ m⟩ := by
  have o3 : Odd ((3 : ℤ) ^ m) := Odd.pow (by decide)
  obtain ⟨c, hc⟩ := o3.add_odd uo
  obtain ⟨d, hd⟩ := o3.sub_odd uo
  have c9 : (9 : ℤ) ^ m = (3 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have t3 : (3 : ℤ) ^ m = c + d := by linarith
  have tu : u = c - d := by linarith
  have nN : L ^ k = c ^ 2 + d ^ 2 := by rw [c9, t3, tu] at h; linarith
  -- coprimality
  have cop1 : IsCoprime (c + d) (c - d) := by
    rw [← t3, ← tu]; exact IsCoprime.pow_left ((Prime.coprime_iff_not_dvd Int.prime_three).2 u3)
  have cop2 : IsCoprime (2 : ℤ) (c - d) := by rw [← tu]; exact Int.isCoprime_iff_gcd_eq_one.2 (by obtain ⟨t, rfl⟩ := uo; simp [Int.gcd_comm])
  obtain ⟨a1, b1, e1⟩ := cop1
  obtain ⟨a2, b2, e2⟩ := cop2
  have ccd : IsCoprime c d := ⟨a1 + b1, a1 - b1, by linear_combination e1⟩
  have cN : IsCoprime (c ^ 2 + d ^ 2) c := by
    have : IsCoprime (d ^ 2) c := ccd.symm.pow_left
    have k := IsCoprime.add_mul_right_left this c
    rwa [show d ^ 2 + c * c = c ^ 2 + d ^ 2 by ring] at k
  have tN : IsCoprime (c ^ 2 + d ^ 2) 2 := by
    have : IsCoprime ((c - d) ^ 2) 2 := (IsCoprime.pow_left ⟨b2, a2, by linear_combination e2⟩)
    have k := IsCoprime.add_mul_right_left this (c * d)
    rwa [show (c - d) ^ 2 + c * d * 2 = c ^ 2 + d ^ 2 by ring] at k
  obtain ⟨a, b, e⟩ := tN.mul_right cN
  let g : GaussianInt := ⟨c, d⟩
  let g' : GaussianInt := ⟨c, -d⟩
  have gg : g * g' = (L : GaussianInt) ^ k := by
    rw [← Int.cast_pow, nN]
    generalize hQ : c ^ 2 + d ^ 2 = Q
    ext
    · simp [g, g']; linarith
    · simp [g, g']; ring
  have cop : IsCoprime g g' := ⟨(a : GaussianInt) * g' + b, b, by
    have : (a : GaussianInt) * g' * g + b * (g + g') = 1 := by
      ext
      · simp [g, g']; linear_combination e
      · simp [g, g']; ring
    linear_combination this⟩
  obtain ⟨γ, η, hγ⟩ := exists_associated_pow_of_mul_eq_pow' cop gg
  let γ' : GaussianInt := γ * (η : GaussianInt) ^ k
  have hγ' : γ' ^ k = g := by rw [mul_pow, unit_root (unit_four η.isUnit) odd, hγ]
  obtain ⟨j, hj⟩ := id odd
  let I : GaussianInt := ⟨0, 1⟩
  have I4 : I ^ 4 = 1 := by decide
  let δ : GaussianInt := (I ^ (3 * j)) ^ k * (1 + I) * γ'
  have one : (1 + I) ^ k = 2 ^ j * I ^ j * (1 + I) := by
    rw [hj, pow_succ, pow_mul, show (1 + I) ^ 2 = 2 * I by decide, mul_pow]
  have big : δ ^ k = 2 ^ j * ((1 + I) * g) := by
    have q : (((I ^ (3 * j)) ^ k) ^ k) = I ^ (3 * j) := unit_root (by rw [← pow_mul, mul_comm, pow_mul, I4, one_pow]) odd
    have q' : I ^ (3 * j) * I ^ j = 1 := by rw [← pow_add, show 3 * j + j = 4 * j by ring, pow_mul, I4, one_pow]
    simp only [δ]
    rw [mul_pow, mul_pow, q, one, hγ']
    linear_combination 2 ^ j * (1 + I) * g * q'
  refine ⟨δ.re, δ.im, j, ?_, ?_⟩
  · have n1 : δ.norm ^ k = (2 * L) ^ k := by
      have := congrArg Zsqrtd.norm big
      rw [norm_pow'] at this
      rw [this, Zsqrtd.norm_mul, Zsqrtd.norm_mul]
      have n2 : (2 ^ j : GaussianInt).norm = 2 ^ (2 * j) := by
        rw [norm_pow', pow_mul]; rfl
      have n3 : (1 + I).norm = 2 := by decide
      have n4 : g.norm = L ^ k := by rw [nN, Zsqrtd.norm_def]; simp only [g]; ring
      rw [n2, n3, n4, mul_pow, hj]; ring
    have n2 := (pow_left_inj₀ (Zsqrtd.norm_nonneg (by norm_num) δ) (by linarith) (by omega)).1 n1
    rw [Zsqrtd.norm_def] at n2; linarith
  · change δ ^ k = _
    rw [big]
    have : (2 ^ j : GaussianInt) = ((2 ^ j : ℤ) : GaussianInt) := by push_cast; rfl
    rw [this, t3, tu]
    generalize (2 : ℤ) ^ j = P
    ext
    · simp only [I, g, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_one, Zsqrtd.im_one, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
    · simp only [I, g, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_one, Zsqrtd.im_one, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring

/-! ### The theorem -/

/-- **Section 2 of 110g.**  `2 N = 9 ^ m + u²` with `u` odd, prime to three, and `3 u² < 9 ^ m` (that is `u² < V = 3 ^ (2m-1)`).  Then `N` is not a proper power. -/
theorem not_power {u N : ℤ} {m : ℕ} (uo : Odd u) (u3 : ¬(3 : ℤ) ∣ u) (hN : 2 * N = 9 ^ m + u ^ 2) (small : 3 * u ^ 2 < 9 ^ m) {L : ℤ} {k : ℕ} (k2 : 2 ≤ k) : N ≠ L ^ k := by
  intro e
  have m1 : m ≠ 0 := by
    rintro rfl
    have u0 : u ≠ 0 := by rintro rfl; simp at u3
    have : 0 < u ^ 2 := by positivity
    rw [pow_zero] at small; linarith
  have c9 : (9 : ℤ) ^ m = (3 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have p3 := Int.prime_three
  have no : ∀ y : ℤ, N ≠ y ^ 2 := fun y hy => by
    have d9 : (3 : ℤ) ∣ 9 ^ m := (by norm_num : (3 : ℤ) ∣ 9).trans (dvd_pow_self 9 m1)
    obtain ⟨q, hq⟩ := d9
    have hu : u % 3 = 1 ∨ u % 3 = 2 := by omega
    have hu2 : u ^ 2 % 3 = 1 := by rcases hu with h | h <;> simp [pow_two, Int.mul_emod, h]
    have hy2 : y ^ 2 % 3 = 0 ∨ y ^ 2 % 3 = 1 := by
      have : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
      rcases this with h | h | h <;> simp [pow_two, Int.mul_emod, h]
    omega
  have odd : Odd k := by
    by_contra ev
    obtain ⟨j, rfl⟩ := Nat.not_odd_iff_even.1 ev
    exact no (L ^ j) (by rw [e, ← pow_mul]; congr 1; ring)
  have k3 : 3 ≤ k := by obtain ⟨j, rfl⟩ := odd; omega
  have Npos : 0 < N := by have : (0 : ℤ) < 9 ^ m := by positivity
                          nlinarith [sq_nonneg u]
  have L0 : 0 < L := by rw [e] at Npos; exact odd.pow_pos_iff.1 Npos
  obtain ⟨r, s, j, n, z⟩ := root uo u3 L0.le odd (by rw [← e]; exact hN)
  have N3 : ¬(3 : ℤ) ∣ L := fun d => by
    have a : (3 : ℤ) ∣ N := by rw [e]; exact dvd_pow d (by omega)
    have b : (3 : ℤ) ∣ 9 ^ m := (by norm_num : (3 : ℤ) ∣ 9).trans (dvd_pow_self 9 m1)
    exact u3 (p3.dvd_of_dvd_pow ((Int.dvd_add_right b).1 (by rw [← hN]; exact a.mul_left 2)))
  have N2 : ¬(2 : ℤ) ∣ L := fun d => by
    have a : (2 : ℤ) ∣ N := by rw [e]; exact dvd_pow d (by omega)
    obtain ⟨a, ha⟩ := a
    obtain ⟨t, rfl⟩ := uo
    obtain ⟨b, hb⟩ : ∃ b : ℤ, (9 : ℤ) ^ m = 4 * b + 1 := by
      have := sub_dvd_pow_sub_pow (9 : ℤ) 1 m
      rw [one_pow] at this
      obtain ⟨b, hb⟩ := this
      exact ⟨2 * b, by linarith⟩
    rw [ha, hb] at hN
    have : 4 * a = 4 * (b + t ^ 2 + t) + 2 := by linear_combination hN
    omega
  have L5 : 5 ≤ L := by
    by_contra q
    have : L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 := by omega
    rcases this with h | h | h | h
    · rw [h, one_pow] at e
      have : (9 : ℤ) ≤ 9 ^ m := by calc (9 : ℤ) = 9 ^ 1 := by norm_num
          _ ≤ 9 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith [sq_nonneg u]
    · exact N2 (by rw [h])
    · exact N3 (by rw [h])
    · exact N2 (by rw [h]; norm_num)
  have n3 : ¬(3 : ℤ) ∣ r ^ 2 + s ^ 2 := fun d => by
    rw [n] at d
    rcases p3.dvd_or_dvd d with q | q
    · norm_num at q
    · exact N3 q
  have im : ((⟨r, s⟩ : GaussianInt) ^ k).im = 2 ^ j * 3 ^ m := by rw [z]
  have s3 : (3 : ℤ) ∣ s := real_mod n3 odd (by rw [im]; exact (dvd_pow_self 3 m1).mul_left _)
  have r3 : ¬(3 : ℤ) ∣ r := fun d => n3 (dvd_add (dvd_pow d (by norm_num)) (dvd_pow s3 (by norm_num)))
  have dv := lift m k (by omega) r s s3 r3 (by rw [im]; exact Dvd.intro_left _ rfl)
  have s0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨A, B, h⟩ := shape r 0 k
    rw [h] at im; simp at im
  have r0 : r ≠ 0 := by rintro rfl; simp at r3
  have kpos : (0 : ℤ) < k := by exact_mod_cast (by omega : 0 < k)
  have b1 : (3 : ℤ) ^ m ≤ |k * s| := Int.le_of_dvd (abs_pos.2 (mul_ne_zero kpos.ne' s0)) ((dvd_abs _ _).2 dv)
  have b2 : (9 : ℤ) ^ m ≤ k ^ 2 * s ^ 2 := by
    rw [c9, ← mul_pow, ← sq_abs ((k : ℤ) * s)]
    exact pow_le_pow_left₀ (by positivity) b1 2
  have b3 : s ^ 2 < 2 * L := by have : 0 < r ^ 2 := by positivity
                                linarith
  have b4 : 3 * L ^ k < 4 * (k : ℤ) ^ 2 * L := by
    have : (k : ℤ) ^ 2 * s ^ 2 ≤ k ^ 2 * (2 * L) := mul_le_mul_of_nonneg_left b3.le (by positivity)
    rw [← e]; linarith
  -- growth
  have gr : ∀ i : ℕ, 4 * ((i : ℤ) + 3) ^ 2 * L ≤ 3 * L ^ (i + 3) := fun i => by
    induction i with
    | zero => have : 25 * L ≤ L ^ 3 := by nlinarith [mul_self_nonneg (L - 5)]
              norm_num; linarith
    | succ i ih =>
      have h1 : 5 * L ^ (i + 3) ≤ L ^ (i + 1 + 3) := by
        have p : 0 < L ^ (i + 3) := by positivity
        rw [show L ^ (i + 1 + 3) = L ^ (i + 3) * L by ring]; nlinarith
      have h2 : 4 * (((i + 1 : ℕ) : ℤ) + 3) ^ 2 * L ≤ 5 * (4 * ((i : ℤ) + 3) ^ 2 * L) := by
        have : (((i + 1 : ℕ) : ℤ) + 3) ^ 2 ≤ 5 * ((i : ℤ) + 3) ^ 2 := by push_cast; nlinarith [Int.natCast_nonneg i]
        nlinarith
      linarith
  have := gr (k - 3)
  rw [show k - 3 + 3 = k by omega, show ((k - 3 : ℕ) : ℤ) + 3 = k by push_cast [Nat.cast_sub k3]; ring] at this
  linarith

/-- **(2) of 110g, section 3**: `V = 3 ^ h = u² + 2w²`, `w` prime to three, `V ≥ 27`: `V + w²` is not a square. -/
theorem not_square {u w c : ℤ} {h : ℕ} (h3 : 3 ≤ h) (w3 : ¬(3 : ℤ) ∣ w) (hV : (3 : ℤ) ^ h = u ^ 2 + 2 * w ^ 2) : (3 : ℤ) ^ h + w ^ 2 ≠ c ^ 2 := by
  intro e
  wlog c0 : 0 ≤ c generalizing c
  · exact this (c := -c) (by rw [neg_sq]; exact e) (by omega)
  wlog w0 : 0 ≤ w generalizing w
  · exact this (w := -w) (by rwa [dvd_neg]) (by rw [neg_sq]; exact hV) (by rw [neg_sq]; exact e) (by omega)
  have V27 : (27 : ℤ) ≤ 3 ^ h := by calc (27 : ℤ) = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ h := pow_le_pow_right₀ (by norm_num) h3
  have f : (c - w) * (c + w) = 3 ^ h := by linear_combination -e
  have cw : 0 < c - w := by by_contra q; nlinarith
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (show (c - w).toNat ∣ 3 ^ h by
    have : ((c - w).toNat : ℤ) ∣ ((3 ^ h : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg cw.le]; push_cast; exact ⟨_, f.symm⟩
    exact_mod_cast this)
  have hi : c - w = 3 ^ i := by have := congrArg (Nat.cast : ℕ → ℤ) hi; rw [Int.toNat_of_nonneg cw.le] at this; exact_mod_cast this
  rcases Nat.eq_zero_or_pos i with i0 | i0
  · rw [i0, pow_zero] at hi
    rw [hi, one_mul] at f
    nlinarith [sq_nonneg u]
  · have d1 : (3 : ℤ) ∣ c - w := by rw [hi]; exact dvd_pow_self 3 (by omega)
    have le : (3 : ℤ) ^ i ≤ c + w := by rw [← hi]; linarith
    obtain ⟨i', -, hi'⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (show (c + w).toNat ∣ 3 ^ h by
      have : ((c + w).toNat : ℤ) ∣ ((3 ^ h : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg (by linarith)]; push_cast; exact ⟨_, by rw [mul_comm]; exact f.symm⟩
      exact_mod_cast this)
    have hi' : c + w = 3 ^ i' := by have := congrArg (Nat.cast : ℕ → ℤ) hi'; rw [Int.toNat_of_nonneg (by linarith)] at this; exact_mod_cast this
    have i'0 : i' ≠ 0 := by
      rintro rfl
      have : (3 : ℤ) ≤ 3 ^ i := by calc (3 : ℤ) = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ i := pow_le_pow_right₀ (by norm_num) i0
      rw [pow_zero] at hi'; linarith
    have d2 : (3 : ℤ) ∣ c + w := by rw [hi']; exact dvd_pow_self 3 i'0
    exact w3 (by omega)
end NotAPower
