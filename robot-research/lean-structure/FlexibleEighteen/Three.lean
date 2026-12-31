import FlexibleEighteen.Tools

/-! # Section 4, degree three: a point where `z` is a fraction `n/4^N` with `n ≡ 1 (mod 3)` -/

open Polynomial IntermediateField

namespace FlexibleEighteen

/-- **Equation (1) as a cubic in `t = 1/x`**: `t³ + (z² - 1)t² + (z - z² - 1)t + (z² + 1) = 0`. -/
theorem cubic_of_good {t : ℝ} (h : Good t) : t ^ 3 + (zOf t ^ 2 - 1) * t ^ 2 + (zOf t - zOf t ^ 2 - 1) * t + (zOf t ^ 2 + 1) = 0 := by
  have ht := h.1
  have key : t ^ 3 + (zOf t ^ 2 - 1) * t ^ 2 + (zOf t - zOf t ^ 2 - 1) * t + (zOf t ^ 2 + 1) =
      ((xOf t - 1) ^ 2 + yOf t * (xOf t ^ 2 - xOf t + 1) * zOf t ^ 2 + xOf t * yOf t * zOf t) * (t ^ 2 * (1 + t)) := by
    unfold xOf yOf; field_simp; ring
  rw [key, rel2 ht h.2.1.le, zero_mul]

/-- The cubic for `z = n/4^N`, in `s = 16^N t`, with integer coefficients. -/
noncomputable def mZ (N : ℕ) (n : ℤ) : ℤ[X] :=
  X ^ 3 + (C (n ^ 2 - (4 ^ N) ^ 2) * X ^ 2 + C ((4 ^ N) ^ 2 * (n * 4 ^ N - n ^ 2 - (4 ^ N) ^ 2)) * X + C ((4 ^ N) ^ 4 * (n ^ 2 + (4 ^ N) ^ 2)))

theorem mZ_monic (N : ℕ) (n : ℤ) : (mZ N n).Monic := monic_X_pow_add (lt_of_le_of_lt degree_quadratic_le (by norm_num))

theorem mZ_deg (N : ℕ) (n : ℤ) : (mZ N n).natDegree = 3 := by
  rw [mZ, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact lt_of_le_of_lt degree_quadratic_le (by norm_num)), natDegree_X_pow]

theorem z3_four : (4 : ZMod 3) = 1 := by decide
theorem z3_two : (1 + 1 : ZMod 3) = 2 := by decide
theorem z3_dec : ∀ x : ZMod 3, x ^ 3 + (0 * x ^ 2 + -1 * x + 2) ≠ 0 := by decide

/-- **It is irreducible**: modulo 3 it is `s³ - s + 2`, without a root. -/
theorem mZ_irr (N : ℕ) {n : ℤ} (hn : n % 3 = 1) : Irreducible ((mZ N n).map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have mon := mZ_monic N n
  have n1 : ((n : ℤ) : ZMod 3) = 1 := by
    have := ZMod.intCast_mod n 3
    rw [show n % ((3 : ℕ) : ℤ) = 1 by exact_mod_cast hn] at this; simpa using this.symm
  have h4 := z3_four
  have dec := z3_dec
  have hmap : (mZ N n).map (Int.castRingHom (ZMod 3)) = X ^ 3 + (C 0 * X ^ 2 + C (-1) * X + C 2) := by
    simp only [mZ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    congr 3 <;> simp [n1, h4]
    · exact z3_two
  refine (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).1 (Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ mon ?_)
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
  · rw [mon.natDegree_map, mZ_deg]; decide
  · rw [IsRoot, hmap] at hx
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hx
    exact dec x hx

/-- **A point of degree three**: there `z` is rational, so `√f(t)` lies in `ℚ(t)`. -/
theorem three_point {ε : ℝ} (hε : 0 < ε) (hg : ∀ t : ℝ, |t - 5 / 4| < ε → Good t) : ∃ t : ℝ, |t - 5 / 4| < ε ∧ Module.finrank ℚ ℚ⟮t⟯ = 3 ∧ √(f t) ∈ ℚ⟮t⟯ := by
  -- `z` is not constant near 5/4
  have Q0 : (X ^ 3 + (C (zOf (5 / 4) ^ 2 - 1) * X ^ 2 + C (zOf (5 / 4) - zOf (5 / 4) ^ 2 - 1) * X + C (zOf (5 / 4) ^ 2 + 1)) : ℝ[X]) ≠ 0 :=
    (monic_X_pow_add (lt_of_le_of_lt degree_quadratic_le (by norm_num))).ne_zero
  obtain ⟨t1, l1, l2, ne⟩ := exists_ne_near Q0 (5 / 4) hε
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at ne
  have near : ∀ t ∈ Set.uIcc (5 / 4 : ℝ) t1, |t - 5 / 4| < ε := fun t ht => by
    rw [Set.uIcc_of_le l1.le] at ht
    rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  have zne : zOf (5 / 4) ≠ zOf t1 := fun e => ne (by
    have := cubic_of_good (hg t1 (near t1 Set.right_mem_uIcc))
    rw [← e] at this; linear_combination this)
  obtain ⟨t, ht, N, n, hn, e⟩ := attain (continuous_iff_continuousAt.2 cont_z).continuousOn zne (fun c => ∃ (N : ℕ) (n : ℤ), n % 3 = 1 ∧ c = n / (4 ^ N : ℝ)) (fun u w h => by
      obtain ⟨N, n, h1, h2, h3⟩ := dense_frac 3 1 4 (by norm_num) (by norm_num) (by norm_num) h
      exact ⟨_, ⟨N, n, h1, by simp⟩, h2, h3⟩)
  have good := hg t (near t ht)
  have cub := cubic_of_good good
  rw [e] at cub
  have q0 : (4 : ℝ) ^ N ≠ 0 := by positivity
  have s16 : (16 : ℝ) ^ N = (4 ^ N) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have root : aeval ((16 : ℝ) ^ N * t) ((mZ N n).map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap, mZ]
    simp only [aeval_def, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simp only [algebraMap_int_eq, eq_intCast]
    push_cast
    rw [s16]
    have : ((4 : ℝ) ^ N) ^ 6 * (t ^ 3 + ((n / (4 : ℝ) ^ N) ^ 2 - 1) * t ^ 2 + (n / (4 : ℝ) ^ N - (n / (4 : ℝ) ^ N) ^ 2 - 1) * t + ((n / (4 : ℝ) ^ N) ^ 2 + 1)) =
        ((4 ^ N) ^ 2 * t) ^ 3 + ((n ^ 2 - (4 ^ N) ^ 2) * ((4 ^ N) ^ 2 * t) ^ 2 + (4 ^ N) ^ 2 * (n * 4 ^ N - n ^ 2 - (4 ^ N) ^ 2) * ((4 ^ N) ^ 2 * t) + (4 ^ N) ^ 4 * (n ^ 2 + (4 ^ N) ^ 2)) := by
      field_simp; ring
    rw [← this, cub, mul_zero]
  have irr := mZ_irr N hn
  rw [← algebraMap_int_eq] at irr
  have mon : ((mZ N n).map (algebraMap ℤ ℚ)).Monic := (mZ_monic N n).map _
  have int : IsIntegral ℚ ((16 : ℝ) ^ N * t) := ⟨_, mon, root⟩
  have fe : ℚ⟮t⟯ = ℚ⟮(16 : ℝ) ^ N * t⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 (mul_mem (pow_mem (by simp) N) (mem_adjoin_simple_self ℚ t)))
    have key : ∀ K : IntermediateField ℚ ℝ, (16 : ℝ) ^ N * t ∈ K → t ∈ K := fun K h => by
      have e : t = (16 : ℝ) ^ N * t / 16 ^ N := by field_simp
      rw [e]; exact div_mem h (pow_mem (by simp) N)
    exact key _ (mem_adjoin_simple_self ℚ _)
  refine ⟨t, near t ht, ?_, ?_⟩
  · rw [fe, adjoin.finrank int, ← minpoly.eq_of_irreducible_of_monic irr root mon, natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, mZ_deg]
  · rw [v_eq, e]
    have m := mem_adjoin_simple_self ℚ t
    have := rat_mem ℚ⟮t⟯ (n / 4 ^ N)
    push_cast at this
    exact add_mem (mul_mem (mul_mem (two_mem _) (add_mem (sub_mem (one_mem _) m) (pow_mem m 2))) this) m

end FlexibleEighteen
