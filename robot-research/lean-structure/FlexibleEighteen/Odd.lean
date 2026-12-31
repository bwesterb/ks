import FlexibleEighteen.Tools

/-! # Section 4, odd degree `2k + 5`: a point where `t^k √f(t)` is a fraction `a/(3·2^N)` with `a ≡ 1 (mod 6)` -/

open Polynomial IntermediateField

namespace FlexibleEighteen

/-- The quintic `f` with integer coefficients. -/
noncomputable def fZ : ℤ[X] := X ^ 2 - 4 * (1 + X ^ 3) * (1 - X) ^ 2

theorem fZ_eq : fZ = C (-4) * X ^ 5 + (8 * X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 + 8 * X - 4) := by
  rw [show (C (-4) : ℤ[X]) = -4 by simp]; unfold fZ; ring

theorem fZ_low : (8 * X ^ 4 - 4 * X ^ 3 - 3 * X ^ 2 + 8 * X - 4 : ℤ[X]).degree < (C (-4 : ℤ) * X ^ 5).degree := by
  rw [degree_C_mul_X_pow 5 (by norm_num)]
  refine lt_of_le_of_lt (degree_le_of_natDegree_le (n := 4) (by compute_degree)) (by norm_num)

theorem fZ_deg : fZ.natDegree = 5 := by
  rw [fZ_eq, natDegree_add_eq_left_of_degree_lt fZ_low, natDegree_C_mul_X_pow 5 (-4) (by norm_num)]

theorem fZ_lead : fZ.leadingCoeff = -4 := by
  rw [fZ_eq, leadingCoeff_add_of_degree_lt' fZ_low, leadingCoeff_C_mul_X_pow]

theorem fZ_ne : fZ ≠ 0 := fun e => by have := fZ_deg; rw [e, natDegree_zero] at this; omega

theorem fZ_aeval (t : ℝ) : aeval t fZ = f t := by
  have : (aeval t) (4 : ℤ[X]) = 4 := by rw [show (4 : ℤ[X]) = C 4 by simp, aeval_C]; simp
  simp [fZ, f, this]

theorem fZ_zero : fZ.eval 0 = -4 := by simp [fZ]

/-- `X^(2k) f`. -/
noncomputable def gZ (k : ℕ) : ℤ[X] := X ^ (2 * k) * fZ

theorem gZ_deg (k : ℕ) : (gZ k).natDegree = 2 * k + 5 := by
  rw [gZ, natDegree_mul (pow_ne_zero _ X_ne_zero) fZ_ne, natDegree_X_pow, fZ_deg]

theorem gZ_lead (k : ℕ) : (gZ k).leadingCoeff = -4 := by
  rw [gZ, leadingCoeff_mul, leadingCoeff_X_pow, one_mul, fZ_lead]

theorem gZ_aeval (k : ℕ) (t : ℝ) : aeval t (gZ k) = t ^ (2 * k) * f t := by rw [gZ, map_mul, fZ_aeval]; simp

/-- **The polynomial `b² t^(2k) f(t) - a²`** of the text, with `b = 3·2^N` in place of a prime. -/
noncomputable def pZ (k N : ℕ) (a : ℤ) : ℤ[X] := C ((3 * 2 ^ N) ^ 2) * gZ k - C (a ^ 2)

theorem pZ_deg (k N : ℕ) (a : ℤ) : (pZ k N a).natDegree = 2 * k + 5 := by
  rw [pZ, natDegree_sub_C, natDegree_C_mul (by positivity), gZ_deg]

theorem pZ_coeff (k N : ℕ) (a : ℤ) (n : ℕ) : (pZ k N a).coeff n = (3 * 2 ^ N) ^ 2 * (gZ k).coeff n - if n = 0 then a ^ 2 else 0 := by
  rw [pZ, coeff_sub, coeff_C_mul, coeff_C]

theorem pZ_lead (k N : ℕ) (a : ℤ) : (pZ k N a).leadingCoeff = (3 * 2 ^ N) ^ 2 * -4 := by
  rw [leadingCoeff, pZ_deg, pZ_coeff, if_neg (by omega), sub_zero, ← gZ_deg k, coeff_natDegree, gZ_lead]

theorem gZ_zero (k : ℕ) : (gZ k).coeff 0 = -4 * 0 ^ (2 * k) := by
  rw [coeff_zero_eq_eval_zero, gZ, eval_mul, fZ_zero]; simp; ring

/-- **It is irreducible** (the argument of the text). -/
theorem pZ_irr (k N : ℕ) {a : ℤ} (ha : a % 6 = 1) : Irreducible ((pZ k N a).map (Int.castRingHom ℚ)) := by
  have three : Prime (3 : ℤ) := Int.prime_three
  have na : ¬(3 : ℤ) ∣ a := by omega
  have prim : (pZ k N a).IsPrimitive := by
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h1 := hr (2 * k + 5)
    rw [← pZ_deg k N a, coeff_natDegree, pZ_lead] at h1
    have h2 := hr 0
    rw [pZ_coeff, if_pos rfl, gZ_zero] at h2
    have h3 : r ∣ a ^ 2 := by
      have : r ∣ (3 * 2 ^ N) ^ 2 * (-4 * 0 ^ (2 * k)) := by
        rw [← mul_assoc]; exact h1.mul_right _
      exact (dvd_sub_right this).1 h2
    have c2 : IsCoprime a 2 := (Int.prime_two.irreducible.coprime_iff_not_dvd.2 (by omega)).symm
    have c3 : IsCoprime a 3 := (three.irreducible.coprime_iff_not_dvd.2 na).symm
    have c : IsCoprime (a ^ 2) ((3 * 2 ^ N) ^ 2 * -4) := by
      refine IsCoprime.pow_left (IsCoprime.mul_right (IsCoprime.pow_right (c3.mul_right c2.pow_right)) ?_)
      rw [show (-4 : ℤ) = -(2 ^ 2) by norm_num]
      exact c2.pow_right.neg_right
    exact c.isUnit_of_dvd' h3 h1
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine (IsPrimitive.Int.irreducible_iff_irreducible_map_cast prim).1 (irreducible_of_slope 3 ⟨k + 2, by rw [pZ_deg]; omega⟩ ?_ ?_ ?_ prim)
  · rw [pZ_coeff, if_pos rfl]
    intro h
    have : (3 : ℤ) ∣ (3 * 2 ^ N) ^ 2 * (gZ k).coeff 0 := Dvd.dvd.mul_right (Dvd.dvd.pow (dvd_mul_right 3 _) (by norm_num)) _
    exact na (three.dvd_of_dvd_pow ((dvd_sub_right this).1 h))
  · intro n hn
    rw [pZ_coeff, if_neg (by omega), sub_zero, mul_pow]
    exact Dvd.dvd.mul_right (dvd_mul_right _ _) _
  · rw [pZ_lead]
    rintro ⟨c, hc⟩
    have h : (3 : ℤ) ∣ (2 ^ N) ^ 2 * -4 := ⟨c, by push_cast at hc; linarith⟩
    rcases three.dvd_or_dvd h with h | h
    · exact absurd (three.dvd_of_dvd_pow (three.dvd_of_dvd_pow h)) (by decide)
    · exact absurd h (by decide)

/-- **A point of odd degree `2k + 5`**: there `√f(t)` lies in `ℚ(t)`. -/
theorem odd_point (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hpos : ∀ t : ℝ, |t - 5 / 4| < ε → 0 < t ∧ 0 < f t) :
    ∃ t : ℝ, |t - 5 / 4| < ε ∧ Module.finrank ℚ ℚ⟮t⟯ = 2 * k + 5 ∧ √(f t) ∈ ℚ⟮t⟯ := by
  -- not constant near 5/4
  have Q0 : (gZ k).map (algebraMap ℤ ℝ) - C ((5 / 4 : ℝ) ^ (2 * k) * f (5 / 4)) ≠ 0 := fun e => by
    have := congrArg natDegree e
    rw [natDegree_sub_C, natDegree_map_eq_of_injective (algebraMap ℤ ℝ).injective_int, gZ_deg, natDegree_zero] at this
    omega
  obtain ⟨t1, l1, l2, ne⟩ := exists_ne_near Q0 (5 / 4) hε
  rw [eval_sub, eval_map_algebraMap, gZ_aeval, eval_C] at ne
  have near : ∀ t ∈ Set.uIcc (5 / 4 : ℝ) t1, |t - 5 / 4| < ε := fun t ht => by
    rw [Set.uIcc_of_le l1.le] at ht
    rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  have gpos : ∀ t ∈ Set.uIcc (5 / 4 : ℝ) t1, 0 < t ^ (2 * k) * f t := fun t ht => by
    obtain ⟨p1, p2⟩ := hpos t (near t ht); positivity
  have cont : ContinuousOn (fun t : ℝ => √(t ^ (2 * k) * f t)) (Set.uIcc (5 / 4) t1) :=
    (Real.continuous_sqrt.comp ((continuous_pow _).mul cont_f)).continuousOn
  obtain ⟨t, ht, N, a, ha, e⟩ := attain cont (fun e => ne (sub_eq_zero.2 (by
      have := (Real.sqrt_inj (gpos _ Set.left_mem_uIcc).le (gpos _ Set.right_mem_uIcc).le).1 e
      linarith))) (fun c => ∃ (N : ℕ) (a : ℤ), a % 6 = 1 ∧ c = a / (3 * 2 ^ N : ℝ)) (fun u w h => by
      obtain ⟨N, a, h1, h2, h3⟩ := dense_frac 6 3 2 (by norm_num) (by norm_num) (by norm_num) h
      exact ⟨_, ⟨N, a, h1, by push_cast; rfl⟩, h2, h3⟩)
  obtain ⟨t0, f0⟩ := hpos t (near t ht)
  have g0 := gpos t ht
  have cpos : (0 : ℝ) < a / (3 * 2 ^ N : ℝ) := by rw [← e]; exact Real.sqrt_pos.2 g0
  have sq : t ^ (2 * k) * f t = (a / (3 * 2 ^ N : ℝ)) ^ 2 := by rw [← e, Real.sq_sqrt g0.le]
  refine ⟨t, near t ht, ?_, ?_⟩
  · have root : aeval t ((pZ k N a).map (algebraMap ℤ ℚ)) = 0 := by
      rw [aeval_map_algebraMap, pZ, map_sub, map_mul, gZ_aeval, sq, aeval_C, aeval_C]
      simp only [algebraMap_int_eq, eq_intCast]
      push_cast
      field_simp
      ring
    have irr := pZ_irr k N ha
    rw [← algebraMap_int_eq] at irr
    have int : IsIntegral ℚ t := isAlgebraic_iff_isIntegral.1 ⟨_, irr.ne_zero, root⟩
    rw [adjoin.finrank int, ← minpoly.eq_of_irreducible irr root, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 irr.ne_zero)),
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, pZ_deg]
  · have e2 : √(f t) = a / (3 * 2 ^ N : ℝ) / t ^ k := by
      have : f t = (a / (3 * 2 ^ N : ℝ) / t ^ k) ^ 2 := by
        rw [div_pow, ← sq, ← pow_mul, mul_comm k 2]; field_simp
      rw [this, Real.sqrt_sq (by positivity)]
    rw [e2]
    refine div_mem ?_ (pow_mem (mem_adjoin_simple_self ℚ t) k)
    have := rat_mem ℚ⟮t⟯ (a / (3 * 2 ^ N))
    push_cast at this; exact this

end FlexibleEighteen
