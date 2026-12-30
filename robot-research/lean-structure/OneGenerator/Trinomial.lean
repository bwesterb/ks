import Mathlib.RingTheory.Polynomial.Selmer

/-! # `X^b - X^d - 1` is irreducible for odd `d` (049, section 2)

`Mathlib` has the case `d = 1` (Selmer); the same criterion for unit trinomials works. -/

namespace OneGenerator

open Polynomial

theorem no_common_root {b d : ℕ} (hd : d % 2 = 1) (z : ℂ) (h1 : z ^ b = z ^ d + 1)
    (h2 : z ^ (2 * d) = -z ^ b) : False := by
  have h3 : (z ^ d) ^ 3 = 1 := by
    have : (z ^ d) ^ 2 = -(z ^ d + 1) := by rw [← pow_mul, mul_comm d 2, h2, h1]
    linear_combination (z ^ d - 1) * this
  have h4 : z ^ b = -(z ^ d) ^ 2 := by rw [← pow_mul, mul_comm d 2, h2, neg_neg]
  have o : Odd (3 * d) := by rw [Nat.odd_iff]; omega
  have h5 : (z ^ b) ^ (3 * d) = 1 := by
    rw [← pow_mul, show b * (3 * d) = d * 3 * b by ring, pow_mul, pow_mul, h3, one_pow]
  have h6 : (-(z ^ d) ^ 2) ^ (3 * d) = -1 := by
    rw [o.neg_pow, ← pow_mul, show 2 * (3 * d) = 3 * (2 * d) by ring, pow_mul, h3, one_pow]
  rw [h4, h6] at h5
  norm_num at h5

theorem irreducible_int {b d : ℕ} (h0 : 0 < d) (hd : d % 2 = 1) (hb : d < b) :
    Irreducible (X ^ b - X ^ d - 1 : ℤ[X]) := by
  have hp : (X ^ b - X ^ d - 1 : ℤ[X]) = trinomial 0 d b (-1) (-1) 1 := by
    simp only [trinomial, C_neg, C_1]; ring
  rw [hp]
  apply IsUnitTrinomial.irreducible_of_coprime' ⟨0, d, b, h0, hb, -1, -1, 1, rfl⟩
  rintro z ⟨h1, h2⟩
  rw [trinomial_mirror h0 hb (-1 : ℤˣ).ne_zero (1 : ℤˣ).ne_zero] at h2
  simp_rw [trinomial, aeval_add, aeval_mul, aeval_X_pow, aeval_C,
    Units.val_neg, Units.val_one, map_neg, map_one] at h1 h2
  replace h1 : z ^ b = z ^ d + 1 := by linear_combination h1
  have e : z ^ (b - d + 0) * z ^ d = z ^ b := by rw [← pow_add]; congr 1; omega
  refine no_common_root hd z h1 ?_
  rw [two_mul, pow_add]
  linear_combination -(z ^ d) * h2 - e - z ^ d * h1

theorem irreducible_rat {b d : ℕ} (h0 : 0 < d) (hd : d % 2 = 1) (hb : d < b) :
    Irreducible (X ^ b - X ^ d - 1 : ℚ[X]) := by
  have hp : (X ^ b - X ^ d - 1 : ℤ[X]) = trinomial 0 d b (-1) (-1) 1 := by
    simp only [trinomial, C_neg, C_1]; ring
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (hp.symm ▸ (trinomial_monic h0 hb).isPrimitive)).mp (irreducible_int h0 hd hb)
  simpa using h

theorem monic_rat {b d : ℕ} (hb : d < b) : (X ^ b - X ^ d - 1 : ℚ[X]).Monic := by
  rw [sub_sub]
  apply monic_X_pow_sub
  refine (degree_add_le _ _).trans_lt ?_
  rw [degree_X_pow, degree_one, max_lt_iff]
  exact ⟨by exact_mod_cast hb, by exact_mod_cast (by omega : 0 < b)⟩

theorem natDegree_rat {b d : ℕ} (hb : d < b) : (X ^ b - X ^ d - 1 : ℚ[X]).natDegree = b := by
  rw [sub_sub, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  refine (natDegree_add_le _ _).trans_lt ?_
  rw [natDegree_X_pow, natDegree_one]; omega

/-- **At most one pair**: if every solution of `t^a + t^b = 1`, `0 < a < b`, has `b - a` odd (it is
enough that the two given ones have), then `t` has at most one solution. -/
theorem pair_unique {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {a b a' b' : ℕ} (ha : 0 < a) (hab : a < b)
    (ha' : 0 < a') (hab' : a' < b') (h : t ^ a + t ^ b = 1) (h' : t ^ a' + t ^ b' = 1)
    (o : (a + b) % 2 = 1) (o' : (a' + b') % 2 = 1) : a = a' ∧ b = b' := by
  have mp : ∀ {a b : ℕ}, 0 < a → a < b → t ^ a + t ^ b = 1 → (a + b) % 2 = 1 →
      (X ^ b - X ^ (b - a) - 1 : ℚ[X]) = minpoly ℚ t⁻¹ := by
    intro a b ha hab h o
    refine minpoly.eq_of_irreducible_of_monic (irreducible_rat (by omega) (by omega) (by omega)) ?_
      (monic_rat (by omega))
    have e : t ^ b = t ^ (b - a) * t ^ a := by rw [← pow_add]; congr 1; omega
    simp only [map_sub, map_pow, aeval_X, map_one, inv_pow]
    have n1 := pow_pos h0 a
    have n2 := pow_pos h0 (b - a)
    rw [e] at h ⊢
    field_simp
    linear_combination -h
  have hb : b = b' := by
    rw [← natDegree_rat (b := b) (d := b - a) (by omega), mp ha hab h o, ← mp ha' hab' h' o',
      natDegree_rat (by omega)]
  subst hb
  exact ⟨(pow_right_strictAnti₀ h0 h1).injective (by linarith), rfl⟩

end OneGenerator
