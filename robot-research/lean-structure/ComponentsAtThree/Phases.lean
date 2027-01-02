import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Analysis.Complex.Basic
import PrimeClearing.Rational

/-!
# The phases with denominator a power of three in `ℚ(√-2)` (081j, last paragraph of section 2)
-/

open PrimeClearing

namespace ComponentsAtThree

/-- Solutions of `m² + 2 n² = 3 ^ k`, not both divisible by 3: a power of `1 + √-2` or of `1 - √-2`, up to sign. -/
theorem power_of_prime : ∀ (k : ℕ) (m n : ℤ), m * m + 2 * (n * n) = 3 ^ k → ¬(3 ∣ m ∧ 3 ∣ n) → ∃ e f : ℤ, (e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧ (⟨m, n⟩ : ℤ√(-2)) = e * (⟨1, f⟩ : ℤ√(-2)) ^ k := by
  intro k
  induction k with
  | zero =>
    intro m n h _
    have n0 : n = 0 := by nlinarith [mul_self_nonneg m, mul_self_nonneg n, sq_nonneg (n - 1), sq_nonneg (n + 1)]
    subst n0
    have : (m - 1) * (m + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with e | e
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by ext <;> simp; omega⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by ext <;> simp; omega⟩
  | succ k ih =>
    intro m n h nd
    have h3 : (3 : ℤ) ∣ (m - n) * (m + n) := ⟨3 ^ k - n * n, by rw [pow_succ] at h; linear_combination h⟩
    obtain ⟨f, hf, d⟩ : ∃ f : ℤ, (f = 1 ∨ f = -1) ∧ 3 ∣ n - f * m := by
      rcases Int.prime_three.dvd_or_dvd h3 with d | d
      · exact ⟨1, Or.inl rfl, by omega⟩
      · exact ⟨-1, Or.inr rfl, by omega⟩
    have ff : f * f = 1 := by rcases hf with rfl | rfl <;> norm_num
    obtain ⟨n', hn'⟩ := d
    obtain ⟨m', hm'⟩ : (3 : ℤ) ∣ m + 2 * f * n := ⟨2 * f * n' + m, by linear_combination 2 * f * hn' + 2 * m * ff⟩
    have em : m = m' - 2 * f * n' := by linear_combination (1 / 3 : ℚ) * 0 + (by
      have : 3 * m = 3 * (m' - 2 * f * n') := by linear_combination hm' - 2 * f * hn' - 2 * m * ff
      omega : m = m' - 2 * f * n')
    have en : n = f * m' + n' := by
      have : 3 * n = 3 * (f * m' + n') := by linear_combination f * hm' + hn' - 2 * n * ff
      omega
    have nn : m' * m' + 2 * (n' * n') = 3 ^ k := by
      have : 3 * (m' * m' + 2 * (n' * n')) = 3 * 3 ^ k := by
        rw [← pow_succ', ← h, em, en]; linear_combination (-(2 * m' * m' + 4 * n' * n')) * ff
      omega
    have nd' : ¬(3 ∣ m' ∧ 3 ∣ n') := fun h => nd ⟨by rw [em]; exact dvd_sub h.1 (Dvd.dvd.mul_left h.2 _), by rw [en]; exact dvd_add (Dvd.dvd.mul_left h.1 _) h.2⟩
    obtain ⟨e, f', he, hf', E⟩ := ih m' n' nn nd'
    have E2 : (⟨m, n⟩ : ℤ√(-2)) = ⟨1, f⟩ * ⟨m', n'⟩ := by ext <;> simp [em, en] <;> ring
    cases k with
    | zero => exact ⟨e, f, he, hf, by rw [E2, E]; simp [mul_comm]⟩
    | succ k =>
      by_cases s : f' = f
      · subst s; exact ⟨e, f', he, hf, by rw [E2, E]; ring⟩
      · exfalso
        have : f' = -f := by rcases hf with rfl | rfl <;> rcases hf' with rfl | rfl <;> simp at s ⊢
        have three : (⟨1, f⟩ : ℤ√(-2)) * ⟨1, f'⟩ = 3 := by
          rw [this]; ext
          · simp; linear_combination 2 * ff
          · simp
        have E3 : (⟨m, n⟩ : ℤ√(-2)) = 3 * (e * ⟨1, f'⟩ ^ k) := by rw [E2, E, pow_succ]; linear_combination (e * (⟨1, f'⟩ : ℤ√(-2)) ^ k) * three
        refine nd ⟨⟨_, by have := congrArg Zsqrtd.re E3; simpa using this⟩, ⟨_, by have := congrArg Zsqrtd.im E3; simpa using this⟩⟩

/-- The real part of the square. -/
theorem double_re {k : ℕ} {m n : ℤ} (h : m * m + 2 * (n * n) = 3 ^ k) (nd : ¬(3 ∣ m ∧ 3 ∣ n)) : m * m - 2 * (n * n) = (-1) ^ k * ((⟨1, 2⟩ : ℤ√(-2)) ^ k).re := by
  obtain ⟨e, f, he, hf, E⟩ := power_of_prime k m n h nd
  have ee : (e : ℤ√(-2)) * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have s : (⟨m, n⟩ : ℤ√(-2)) * ⟨m, n⟩ = (((-1) ^ k : ℤ) : ℤ√(-2)) * ⟨1, -(2 * f)⟩ ^ k := by
    rw [E]
    have : (⟨1, f⟩ : ℤ√(-2)) * ⟨1, f⟩ = ((-1 : ℤ) : ℤ√(-2)) * ⟨1, -(2 * f)⟩ := by rcases hf with rfl | rfl <;> ext <;> simp
    rw [show (e : ℤ√(-2)) * ⟨1, f⟩ ^ k * (e * ⟨1, f⟩ ^ k) = (e * e) * (⟨1, f⟩ * ⟨1, f⟩) ^ k by rw [mul_pow]; ring, ee, one_mul, this, mul_pow]; push_cast; rfl
  have r := congrArg Zsqrtd.re s
  have cj : ((⟨1, -(2 * f)⟩ : ℤ√(-2)) ^ k).re = ((⟨1, 2⟩ : ℤ√(-2)) ^ k).re := by
    rcases hf with rfl | rfl
    · rw [show (⟨1, -(2 * 1)⟩ : ℤ√(-2)) = star ⟨1, 2⟩ by ext <;> simp, ← star_pow, Zsqrtd.re_star]
    · norm_num
  rw [Zsqrtd.re_smul, cj, Zsqrtd.re_mul] at r
  simp only at r
  linear_combination r

/-- **The phases**: a squared cosine `t = 1 / (1 + 2 r²)` whose quadruple has no denominator at primes other than three, and is not integral at three. -/
theorem phase_power {t r : ℚ} (h : t * (1 + 2 * r ^ 2) = 1) (away : ∀ p : ℕ, p.Prime → p ≠ 3 → At p (4 * t)) (three : ¬At 3 t) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 * t - 2).den = 3 ^ k ∧ ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (2 * t - 1) * 3 ^ k = e * (((⟨1, 2⟩ : ℤ√(-2)) ^ k).re : ℤ) := by
  obtain ⟨n, m, m0, cop, hr⟩ : ∃ n m : ℤ, m ≠ 0 ∧ IsCoprime m n ∧ r = n / m := ⟨r.num, r.den, by exact_mod_cast r.den_ne_zero, by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact r.reduced, by exact_mod_cast (Rat.num_div_den r).symm⟩
  have mQ : (m : ℚ) ≠ 0 := by exact_mod_cast m0
  set N : ℤ := m * m + 2 * (n * n) with hN
  have tN : t * N = m * m := by
    rw [hr] at h; field_simp at h; rw [hN]; push_cast; linear_combination h
  have Npos : 0 < N := by nlinarith [mul_self_pos.2 m0, mul_self_nonneg n]
  have pdvd : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ N → p = 2 ∨ p = 3 := fun p pp d => by
    by_contra k; push Not at k
    have pz := Nat.prime_iff_prime_int.1 pp
    obtain ⟨c, hc⟩ := d
    have a := away p pp k.2
    have := dvd_of_at pp (n := 1) (z := 4 * (m * m)) (at_mul pp a (at_int pp c)) (by push_cast; rw [← tN, hc]; push_cast; ring)
    rw [pow_one] at this
    rcases pz.dvd_or_dvd this with h | h
    · rcases pz.dvd_or_dvd (show (p : ℤ) ∣ 2 * 2 from h) with h | h <;> exact k.1 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (by exact_mod_cast h))
    · have hm : (p : ℤ) ∣ m := (pz.dvd_or_dvd h).elim id id
      have h2 : (p : ℤ) ∣ 2 * (n * n) := by rw [show 2 * (n * n) = N - m * m by rw [hN]; ring]; exact dvd_sub ⟨c, hc⟩ (Dvd.dvd.mul_left hm _)
      rcases pz.dvd_or_dvd h2 with h | h
      · exact k.1 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (by exact_mod_cast h))
      · have hn : (p : ℤ) ∣ n := (pz.dvd_or_dvd h).elim id id
        exact pz.not_unit (cop.isUnit_of_dvd' hm hn)
  have nd3 : ∀ {u v : ℤ}, IsCoprime u v → ¬(3 ∣ u ∧ 3 ∣ v) := fun c h => Int.prime_three.not_unit (c.isUnit_of_dvd' h.1 h.2)
  -- an odd number with the prime factor three only
  have pw : ∀ M : ℤ, 0 < M → M % 2 = 1 → M ∣ N → ∃ k : ℕ, M = 3 ^ k := fun M M0 M2 MN => by
    obtain ⟨M', rfl⟩ := Int.eq_ofNat_of_zero_le M0.le
    have : M' ≠ 0 := by rintro rfl; simp at M0
    refine ⟨M'.primeFactorsList.length, ?_⟩
    have := Nat.eq_prime_pow_of_unique_prime_dvd this (p := 3) fun {d} dp dd => by
      rcases pdvd d dp ((Int.natCast_dvd_natCast.2 dd).trans MN) with e | e
      · subst e; omega
      · exact e
    exact_mod_cast this
  -- the denominator is what it seems to be
  have dens : ∀ (k : ℕ) (s : ℤ), (2 * t - 1) * 3 ^ k = s → ¬3 ∣ s → (4 * t - 2).den = 3 ^ k := fun k s h ns => by
    have e : 4 * t - 2 = ((2 * s : ℤ) : ℚ) / ((3 ^ k : ℕ) : ℚ) := by rw [eq_div_iff (by positivity)]; push_cast; linear_combination 2 * h
    rw [e]
    have c : Nat.Coprime (2 * s).natAbs (3 ^ k) := by
      refine Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 fun d => ?_).symm
      have d : (3 : ℤ) ∣ 2 * s := by exact_mod_cast Int.natCast_dvd.2 d
      omega
    have := Rat.den_div_eq_of_coprime (a := 2 * s) (b := ((3 ^ k : ℕ) : ℤ)) (by positivity) (by simpa using c)
    exact_mod_cast this
  have pos : ∀ k : ℕ, (4 * t - 2).den = 3 ^ k → 1 ≤ k := fun k h => by
    by_contra k0
    have : k = 0 := by omega
    subst this
    have a : At 3 (4 * t - 2) := by unfold At; rw [h]; decide
    have b := at_add Nat.prime_three a (at_int (q := 3) Nat.prime_three 2)
    exact three (at_cancel Nat.prime_three (n := 4) (by decide) (by push_cast at b ⊢; rwa [sub_add_cancel] at b))
  have nd3' : ∀ {u v : ℤ}, IsCoprime u v → ¬3 ∣ u * u - 2 * (v * v) := fun {u v} c d => by
    have sq3 : ∀ w : ℤ, w * w % 3 = 1 ∨ (w * w % 3 = 0 ∧ 3 ∣ w) := fun w => by
      by_cases h : 3 ∣ w
      · right; exact ⟨Int.emod_eq_zero_of_dvd (Dvd.dvd.mul_left h _), h⟩
      · left; have : w % 3 = 1 ∨ w % 3 = 2 := by omega
        rcases this with e | e <;> rw [Int.mul_emod, e] <;> rfl
    have := nd3 c
    rcases sq3 u with a | a <;> rcases sq3 v with b | b
    · omega
    · omega
    · omega
    · exact this ⟨a.2, b.2⟩
  have sgn : ∀ k : ℕ, ((-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1) := fun k => neg_one_pow_eq_or ℤ k
  have sq2 : ∀ w : ℤ, w % 2 = 1 → w * w % 2 = 1 := fun w h => by rw [Int.mul_emod, h]; rfl
  rcases Int.emod_two_eq_zero_or_one m with e | e
  · obtain ⟨u, rfl⟩ : ∃ u, m = 2 * u := ⟨m / 2, by omega⟩
    have n2 : n % 2 = 1 := by
      by_contra k
      exact Int.prime_two.not_unit (cop.isUnit_of_dvd' (Dvd.intro _ rfl) (by omega))
    have c : IsCoprime n u := (IsCoprime.of_mul_left_right cop).symm
    have eN : N = 2 * (n * n + 2 * (u * u)) := by rw [hN]; ring
    have := sq2 n n2
    obtain ⟨k, hk⟩ := pw (n * n + 2 * (u * u)) (by omega) (by omega) ⟨2, by rw [eN]; ring⟩
    have v : (2 * t - 1) * 3 ^ k = ((-(n * n - 2 * (u * u)) : ℤ) : ℚ) := by
      have q : ((n * n + 2 * (u * u) : ℤ) : ℚ) = 3 ^ k := by exact_mod_cast hk
      rw [eN] at tN; rw [← q]; push_cast at tN ⊢; linear_combination tN
    have d := dens k _ v (by rw [dvd_neg]; exact nd3' c)
    refine ⟨k, pos k d, d, -(-1) ^ k, by rcases sgn k with h | h <;> rw [h] <;> simp, ?_⟩
    rw [v, double_re hk (nd3 c)]; push_cast; ring
  · have := sq2 m e
    obtain ⟨k, hk⟩ := pw N Npos (by omega) dvd_rfl
    have v : (2 * t - 1) * 3 ^ k = ((m * m - 2 * (n * n) : ℤ) : ℚ) := by
      have q : (N : ℚ) = 3 ^ k := by exact_mod_cast hk
      rw [← q, sub_mul, mul_assoc, tN, hN]; push_cast; ring
    have d := dens k _ v (nd3' cop)
    refine ⟨k, pos k d, d, (-1) ^ k, sgn k, ?_⟩
    rw [v, double_re hk (nd3 cop)]; push_cast; ring

end ComponentsAtThree
