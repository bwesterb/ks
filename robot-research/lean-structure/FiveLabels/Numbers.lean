import FiveLabels.Residue
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # The fifth label (081d, section 4): the arithmetic -/

namespace FiveLabels

open FiveClasses

/-! ### Rational representations -/

/-- Rational reflection: a rational vector may be moved to any other of the same length. -/
theorem reflect {x y : Q3} (h : B 1 1 x x = B 1 1 y y) {w : Q3} (hw : B 1 1 x w = 0) : ∃ w', B 1 1 y w' = 0 ∧ B 1 1 w' w' = B 1 1 w w := by
  by_cases e : x = y
  · exact ⟨w, e ▸ hw, rfl⟩
  have hD := (B_pos one_pos one_pos (sub_ne_zero.2 e)).ne'
  set k := 2 * B 1 1 (x - y) w / B 1 1 (x - y) (x - y) with hk
  have kD : k * B 1 1 (x - y) (x - y) = 2 * B 1 1 (x - y) w := by rw [hk]; field_simp
  clear_value k
  clear hD hk
  refine ⟨w - k • (x - y), ?_, ?_⟩
  · simp only [B, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul] at *
    linear_combination (1 / 2 : ℚ) * kD - (1 / 2 : ℚ) * k * h + hw
  · simp only [B, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul] at *
    linear_combination k * kD

/-- In the plane at a right angle to a vector of squared length `a = s² + t²` the squared lengths are `u² + a v²`. -/
theorem plane_a {a : ℚ} {s t : ℚ} (a0 : a ≠ 0) (ha : a = s ^ 2 + t ^ 2) {x w : Q3} (hx : B 1 1 x x = a) (h : B 1 1 x w = 0) :
    ∃ u v : ℚ, B 1 1 w w = u ^ 2 + a * v ^ 2 := by
  obtain ⟨w', h1, h2⟩ := reflect (x := x) (y := ![s, t, 0]) (by rw [hx, ha]; simp [B]; ring) h
  simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul] at h1
  refine ⟨w' 2, (s * w' 1 - t * w' 0) / a, ?_⟩
  rw [← h2]
  simp only [B, one_mul]
  field_simp
  rw [ha]
  linear_combination (s * w' 0 + t * w' 1) * h1

/-- In the plane at a right angle to a vector of squared length 3 the squared lengths are `2 u² + 6 v²`. -/
theorem plane_3 {x w : Q3} (hx : B 1 1 x x = 3) (h : B 1 1 x w = 0) : ∃ u v : ℚ, B 1 1 w w = 2 * u ^ 2 + 6 * v ^ 2 := by
  obtain ⟨w', h1, h2⟩ := reflect (x := x) (y := ![1, 1, 1]) (by rw [hx]; norm_num [B, Matrix.cons_val]) h
  simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul] at h1
  refine ⟨(w' 0 - w' 1) / 2, (w' 0 + w' 1) / 2, ?_⟩
  rw [← h2]
  simp only [B, one_mul]
  have : w' 2 = -(w' 0 + w' 1) := by linarith
  rw [this]; ring

/-! ### Whole numbers -/

/-- Common denominators, without a common prime factor. -/
theorem clear_den {n a b x y : ℚ} (h : n = a * x ^ 2 + b * y ^ 2) : ∃ X Y K : ℤ, n * K ^ 2 = a * X ^ 2 + b * Y ^ 2 ∧
    ∀ p : ℕ, p.Prime → ¬((p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ K) := by
  have dx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have dy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  have ex : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have ey : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
  obtain ⟨X, Y, K, K0, e⟩ : ∃ X Y K : ℤ, K ≠ 0 ∧ n * K ^ 2 = a * X ^ 2 + b * Y ^ 2 :=
    ⟨x.num * y.den, y.num * x.den, x.den * y.den, mul_ne_zero (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero), by
      push_cast; rw [ex, ey, h]; ring⟩
  clear ex ey dx dy h
  obtain ⟨N, hN⟩ : ∃ N, K.natAbs = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing X Y K with
  | _ N ih =>
    by_cases hp : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ X ∧ (p : ℤ) ∣ Y ∧ (p : ℤ) ∣ K
    · obtain ⟨p, pp, ⟨X, rfl⟩, ⟨Y, rfl⟩, ⟨K, rfl⟩⟩ := hp
      have k0 : K ≠ 0 := right_ne_zero_of_mul K0
      have p0 : (p : ℚ) ≠ 0 := by exact_mod_cast pp.ne_zero
      refine ih K.natAbs ?_ X Y K k0 ?_ rfl
      · rw [← hN, Int.natAbs_mul, Int.natAbs_natCast]
        have := pp.two_le; have := Int.natAbs_pos.2 k0
        nlinarith
      · have : (p : ℚ) ^ 2 * (n * K ^ 2) = p ^ 2 * (a * X ^ 2 + b * Y ^ 2) := by push_cast at e; linear_combination e
        exact mul_left_cancel₀ (pow_ne_zero 2 p0) this
    · push Not at hp
      exact ⟨X, Y, K, e, fun p pp ⟨h1, h2, h3⟩ => hp p pp h1 h2 h3⟩

theorem sq3' (x : ℤ) : (x % 3 = 0 ∧ x ^ 2 % 3 = 0) ∨ (x % 3 ≠ 0 ∧ x ^ 2 % 3 = 1) := by
  have h := Int.emod_emod_of_dvd x (dvd_refl 3)
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h | h | h
  · exact Or.inl ⟨h, by rw [sq, Int.mul_emod, h]; rfl⟩
  · exact Or.inr ⟨by omega, by rw [sq, Int.mul_emod, h]; rfl⟩
  · exact Or.inr ⟨by omega, by rw [sq, Int.mul_emod, h]; rfl⟩

/-- A prime whose square divides `a K²`, with `a` squarefree, divides `K`. -/
theorem dvd_of_sq {a : ℕ} (ha : Squarefree a) {p : ℕ} (pp : p.Prime) {K : ℤ} (h : (p : ℤ) ^ 2 ∣ a * K ^ 2) : (p : ℤ) ∣ K := by
  have ip : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 pp
  by_contra hk
  have h1 : (p : ℤ) ^ 2 ∣ a := by
    have : IsCoprime ((p : ℤ) ^ 2) (K ^ 2) := ((Prime.coprime_iff_not_dvd ip).2 hk).pow
    exact this.dvd_of_dvd_mul_right h
  have h2 : p * p ∣ a := by rw [← sq]; exact_mod_cast h1
  have := Nat.isUnit_iff.1 (ha p h2)
  exact pp.one_lt.ne' this

theorem not_three_dvd {a : ℕ} (ha : Squarefree a) {s t : ℚ} (h : (a : ℚ) = s ^ 2 + t ^ 2) : a % 3 ≠ 0 := by
  intro h3
  obtain ⟨X, Y, K, e, hp⟩ := clear_den (n := a) (a := 1) (b := 1) (x := s) (y := t) (by rw [h]; ring)
  have e : (a : ℤ) * K ^ 2 = X ^ 2 + Y ^ 2 := by have : ((a * K ^ 2 : ℤ) : ℚ) = (X ^ 2 + Y ^ 2 : ℤ) := by push_cast; linarith
                                                 exact_mod_cast this
  have m : (a : ℤ) * K ^ 2 % 3 = 0 := by rw [Int.mul_emod, show (a : ℤ) % 3 = 0 by omega]; simp
  have hx := sq3' X; have hy := sq3' Y
  have x0 : X % 3 = 0 := by omega
  have y0 : Y % 3 = 0 := by omega
  have k0 := dvd_of_sq ha Nat.prime_three (K := K) (by
    rw [e]; obtain ⟨X, rfl⟩ := Int.dvd_of_emod_eq_zero x0; obtain ⟨Y, rfl⟩ := Int.dvd_of_emod_eq_zero y0
    exact ⟨X ^ 2 + Y ^ 2, by push_cast; ring⟩)
  exact hp 3 Nat.prime_three ⟨Int.dvd_of_emod_eq_zero x0, Int.dvd_of_emod_eq_zero y0, k0⟩

/-- (1) of 081d, section 4, forces `a ≡ 2` modulo 3. -/
theorem two_mod_three {a : ℕ} (h3 : a % 3 ≠ 0) {x y : ℚ} (h : (6 : ℚ) = x ^ 2 + a * y ^ 2) : a % 3 = 2 := by
  by_contra h2
  obtain ⟨X, Y, K, e, hp⟩ := clear_den (n := 6) (a := 1) (b := a) (x := x) (y := y) (by rw [h]; ring)
  have e : 6 * K ^ 2 = X ^ 2 + a * Y ^ 2 := by have : ((6 * K ^ 2 : ℤ) : ℚ) = (X ^ 2 + a * Y ^ 2 : ℤ) := by push_cast; linarith
                                               exact_mod_cast this
  have m : (a : ℤ) * Y ^ 2 % 3 = Y ^ 2 % 3 := by rw [Int.mul_emod, show (a : ℤ) % 3 = 1 by omega]; simp
  have hx := sq3' X; have hy := sq3' Y
  have x0 : X % 3 = 0 := by omega
  have y0 : Y % 3 = 0 := by omega
  have k0 : K % 3 = 0 := by
    have hk := sq3' K
    obtain ⟨X, rfl⟩ := Int.dvd_of_emod_eq_zero x0; obtain ⟨Y, rfl⟩ := Int.dvd_of_emod_eq_zero y0
    have : 2 * K ^ 2 = 3 * (X ^ 2 + a * Y ^ 2) := by linarith
    omega
  exact hp 3 Nat.prime_three ⟨Int.dvd_of_emod_eq_zero x0, Int.dvd_of_emod_eq_zero y0, Int.dvd_of_emod_eq_zero k0⟩

/-- `a = u² + 3 v²` is impossible for `a ≡ 2` modulo 3. -/
theorem not_one_three {a : ℕ} (h2 : a % 3 = 2) {u v : ℚ} (h : (a : ℚ) = u ^ 2 + 3 * v ^ 2) : False := by
  obtain ⟨X, Y, K, e, hp⟩ := clear_den (n := a) (a := 1) (b := 3) (x := u) (y := v) (by rw [h]; ring)
  have e : (a : ℤ) * K ^ 2 = X ^ 2 + 3 * Y ^ 2 := by
    have : ((a * K ^ 2 : ℤ) : ℚ) = (X ^ 2 + 3 * Y ^ 2 : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have m : (a : ℤ) * K ^ 2 % 3 = 2 * (K ^ 2 % 3) % 3 := by rw [Int.mul_emod, show (a : ℤ) % 3 = 2 by omega]
  have hx := sq3' X; have hk := sq3' K
  have x0 : X % 3 = 0 := by omega
  have k0 : K % 3 = 0 := by omega
  have y0 : Y % 3 = 0 := by
    have hy := sq3' Y
    obtain ⟨X, rfl⟩ := Int.dvd_of_emod_eq_zero x0; obtain ⟨K, rfl⟩ := Int.dvd_of_emod_eq_zero k0
    have : Y ^ 2 = 3 * (a * K ^ 2 - X ^ 2) := by linarith
    omega
  exact hp 3 Nat.prime_three ⟨Int.dvd_of_emod_eq_zero x0, Int.dvd_of_emod_eq_zero y0, Int.dvd_of_emod_eq_zero k0⟩

theorem sq_zmod3 : ∀ z : ZMod 3, IsSquare z → z.val = 0 ∨ z.val = 1 := by
  have : ∀ r : ZMod 3, (r * r).val = 0 ∨ (r * r).val = 1 := by decide
  rintro z ⟨r, rfl⟩; exact this r

/-- **The prime factors of `a`**. -/
theorem prime_factor {a : ℕ} (ha : Squarefree a) (a2 : a % 2 = 1) (a3 : a % 3 ≠ 0) {s t x y : ℚ} (h : (a : ℚ) = s ^ 2 + t ^ 2)
    (h' : (6 : ℚ) = x ^ 2 + a * y ^ 2) {p : ℕ} (pp : p.Prime) (hp : p ∣ a) : p % 24 = 1 ∨ p % 24 = 5 := by
  have p2 : p ≠ 2 := by rintro rfl; omega
  have p3 : p ≠ 3 := by rintro rfl; omega
  have : Fact p.Prime := ⟨pp⟩
  have a0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).2 hp
  have dv : ∀ z : ℤ, (z : ZMod p) = 0 → (p : ℤ) ∣ z := fun z hz => (ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 hz
  -- -1 is a square
  have neg : IsSquare (-1 : ZMod p) := by
    obtain ⟨X, Y, K, e, hq⟩ := clear_den (n := a) (a := 1) (b := 1) (x := s) (y := t) (by rw [h]; ring)
    have e : (a : ℤ) * K ^ 2 = X ^ 2 + Y ^ 2 := by
      have : ((a * K ^ 2 : ℤ) : ℚ) = (X ^ 2 + Y ^ 2 : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have m : (X : ZMod p) ^ 2 + (Y : ZMod p) ^ 2 = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod p) e
      push_cast at this; rw [← this, a0, zero_mul]
    have y0 : (Y : ZMod p) ≠ 0 := by
      intro y0
      have x0 : (X : ZMod p) = 0 := by rw [y0] at m; simpa using m
      have hx := dv _ x0; have hy := dv _ y0
      refine hq p pp ⟨hx, hy, dvd_of_sq ha pp ?_⟩
      rw [e]; exact dvd_add (pow_dvd_pow_of_dvd hx 2) (pow_dvd_pow_of_dvd hy 2)
    exact ⟨X / Y, by field_simp; linear_combination -m⟩
  have p4 : p % 4 = 1 := by
    have := ZMod.exists_sq_eq_neg_one_iff.1 neg
    have := pp.eq_two_or_odd; omega
  -- 6 is a square
  have six : IsSquare (6 : ZMod p) := by
    obtain ⟨X, Y, K, e, hq⟩ := clear_den (n := 6) (a := 1) (b := a) (x := x) (y := y) (by rw [h']; ring)
    have e : 6 * K ^ 2 = X ^ 2 + a * Y ^ 2 := by
      have : ((6 * K ^ 2 : ℤ) : ℚ) = (X ^ 2 + a * Y ^ 2 : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have m : 6 * (K : ZMod p) ^ 2 = (X : ZMod p) ^ 2 := by
      have := congrArg (Int.cast : ℤ → ZMod p) e
      push_cast at this; rw [this, a0, zero_mul, add_zero]
    have k0 : (K : ZMod p) ≠ 0 := by
      intro k0
      have x0 : (X : ZMod p) = 0 := by rw [k0] at m; simpa using m.symm
      have hx := dv _ x0; have hk := dv _ k0
      refine hq p pp ⟨hx, dvd_of_sq ha pp ?_, hk⟩
      rw [show (a : ℤ) * Y ^ 2 = 6 * K ^ 2 - X ^ 2 by linarith]
      exact dvd_sub (Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hk 2) 6) (pow_dvd_pow_of_dvd hx 2)
    exact ⟨X / K, by field_simp; linear_combination m⟩
  have c : ∀ q : ℕ, q.Prime → q ≠ p → (q : ZMod p) ≠ 0 := fun q hq h k => by
    have := (Nat.prime_dvd_prime_iff_eq pp hq).1 ((ZMod.natCast_eq_zero_iff q p).1 k)
    exact h this.symm
  have t0 : (2 : ZMod p) ≠ 0 := by exact_mod_cast c 2 Nat.prime_two p2.symm
  have s0 : (3 : ZMod p) ≠ 0 := by exact_mod_cast c 3 Nat.prime_three p3.symm
  have both : IsSquare (2 : ZMod p) ↔ IsSquare (3 : ZMod p) := by
    constructor
    · intro k; have := six.div k; rwa [show (6 : ZMod p) / 2 = 3 by field_simp; norm_num] at this
    · intro k; have := six.div k; rwa [show (6 : ZMod p) / 3 = 2 by field_simp; norm_num] at this
  have r2 := ZMod.exists_sq_eq_two_iff p2
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have r3 : IsSquare (3 : ZMod p) ↔ IsSquare ((p : ℕ) : ZMod 3) := by
    exact_mod_cast ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) p4 (by decide)
  have q3 : IsSquare ((p : ℕ) : ZMod 3) ↔ p % 3 = 1 := by
    have n3 : p % 3 ≠ 0 := fun k => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).1 (Nat.dvd_of_mod_eq_zero k)).symm
    constructor
    · intro k; have := sq_zmod3 _ k; rw [ZMod.val_natCast] at this; omega
    · intro k
      refine ⟨1, ?_⟩
      rw [mul_one, show p = 3 * (p / 3) + 1 by omega]; push_cast
      rw [show (3 : ZMod 3) = 0 from rfl]; ring
  have n3 : p % 3 ≠ 0 := fun k => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).1 (Nat.dvd_of_mod_eq_zero k)).symm
  rw [r2, r3, q3] at both
  omega

end FiveLabels
