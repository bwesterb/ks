import FlexibleEighteen.Tools

/-! # Section 4, even degree `2m`: a point `t` of degree `m` where `f(t)` is no square in `ℚ(t)` -/

open Polynomial IntermediateField

namespace FlexibleEighteen

/-- The quintic `f` in any commutative ring. -/
def fR {R : Type} [CommRing R] (t : R) : R := t ^ 2 - 4 * (1 + t ^ 3) * (1 - t) ^ 2

theorem f_eq (t : ℝ) : f t = fR t := rfl

theorem map_fR {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (t : R) : g (fR t) = fR (g t) := by simp [fR, map_ofNat]

/-- **`f` is negative from 2 on.** -/
theorem f_neg {s : ℝ} (hs : 2 ≤ s) : f s < 0 := by
  have h3 : 0 ≤ (1 + s ^ 3) * ((1 - s) ^ 2 - 1) := mul_nonneg (by positivity) (by nlinarith)
  have h4 : 2 * s ^ 2 ≤ s ^ 3 := by nlinarith [sq_nonneg s]
  unfold f; nlinarith [sq_nonneg s]

/-- **`h(s) = s^m - 4s + 2`**, Eisenstein at 2. -/
noncomputable def hZ (m : ℕ) : ℤ[X] := X ^ m + (C (-4) * X + C 2)

theorem hZ_low {m : ℕ} (hm : 2 ≤ m) : (C (-4 : ℤ) * X + C 2).degree < (m : WithBot ℕ) :=
  lt_of_le_of_lt (degree_linear_le) (by exact_mod_cast (show 1 < m by omega))

theorem hZ_monic {m : ℕ} (hm : 2 ≤ m) : (hZ m).Monic := monic_X_pow_add (hZ_low hm)

theorem hZ_deg {m : ℕ} (hm : 2 ≤ m) : (hZ m).natDegree = m := by
  rw [hZ, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hZ_low hm), natDegree_X_pow]

theorem hZ_coeff {m n : ℕ} (h : n < m) : (2 : ℤ) ∣ (hZ m).coeff n := by
  simp only [hZ, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, if_neg h.ne]
  split_ifs <;> norm_num

theorem hZ_irr {m : ℕ} (hm : 2 ≤ m) : Irreducible ((hZ m).map (Int.castRingHom ℚ)) := by
  have mon := hZ_monic hm
  refine (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).1 ?_
  refine irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)}) ((Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two) ?_ ?_ ?_ ?_ mon.isPrimitive
  · rw [mon.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_eq_natDegree mon.ne_zero, hZ_deg hm, Nat.cast_lt] at hn
    exact Ideal.mem_span_singleton.2 (hZ_coeff hn)
  · rw [degree_eq_natDegree mon.ne_zero, hZ_deg hm]; exact_mod_cast (show 0 < m by omega)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have : (hZ m).coeff 0 = 2 := by
      simp only [hZ, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      rw [if_neg (by omega)]; simp
    rw [this]; decide

theorem hZ_aeval (m : ℕ) (s : ℝ) : aeval s (hZ m) = s ^ m - 4 * s + 2 := by
  rw [hZ, map_add, map_add, map_mul, map_pow, aeval_X, aeval_C, aeval_C]; simp; ring

/-- Two real roots, `α ≤ 3/4` and `β ≥ 1`. -/
theorem hZ_roots {m : ℕ} (hm : 2 ≤ m) : ∃ α β : ℝ, α ≤ 3 / 4 ∧ 1 ≤ β ∧ α ^ m - 4 * α + 2 = 0 ∧ β ^ m - 4 * β + 2 = 0 := by
  have cont : Continuous fun s : ℝ => s ^ m - 4 * s + 2 := by fun_prop
  obtain ⟨α, ⟨-, a1⟩, ha⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 3 / 4 by norm_num) cont.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by
    have : (3 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith, by rw [zero_pow (by omega)]; norm_num⟩)
  obtain ⟨β, ⟨b1, -⟩, hb⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 4 by norm_num) cont.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by norm_num, by
    have : (4 : ℝ) ^ 2 ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith⟩)
  exact ⟨α, β, a1, b1, ha, hb⟩

/-- **A point of degree `m` where `f(t)` is not a square in `ℚ(t)`**: `t = 4α + r`; its conjugate `4β + r` is at least 2, where `f` is negative. -/
theorem even_point {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) : ∃ t : ℝ, |t - 5 / 4| < ε ∧ Module.finrank ℚ ℚ⟮t⟯ = m ∧ ∀ b ∈ ℚ⟮t⟯, b ^ 2 ≠ f t := by
  obtain ⟨α, β, a1, b1, ha, hb⟩ := hZ_roots hm
  have irr := hZ_irr hm
  rw [← algebraMap_int_eq] at irr
  have mon : ((hZ m).map (algebraMap ℤ ℚ)).Monic := (hZ_monic hm).map _
  have rootα : aeval α ((hZ m).map (algebraMap ℤ ℚ)) = 0 := by rw [aeval_map_algebraMap, hZ_aeval, ha]
  have rootβ : aeval β ((hZ m).map (algebraMap ℤ ℚ)) = 0 := by rw [aeval_map_algebraMap, hZ_aeval, hb]
  have mp : (hZ m).map (algebraMap ℤ ℚ) = minpoly ℚ α := minpoly.eq_of_irreducible_of_monic irr rootα mon
  have int : IsIntegral ℚ α := ⟨_, mon, rootα⟩
  have degα : Module.finrank ℚ ℚ⟮α⟯ = m := by
    rw [adjoin.finrank int, ← mp, natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, hZ_deg hm]
  have δ0 : 0 < min ε (1 / 8) := lt_min hε (by norm_num)
  obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show 5 / 4 - 4 * α - min ε (1 / 8) < 5 / 4 - 4 * α + min ε (1 / 8) by linarith)
  have d1 := min_le_left ε (1 / 8)
  have d2 := min_le_right ε (1 / 8)
  have fe : ℚ⟮4 * α + r⟯ = ℚ⟮α⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 (add_mem (mul_mem (by simp) (mem_adjoin_simple_self ℚ α)) (rat_mem _ r))) (adjoin_simple_le_iff.2 ?_)
    have key : ∀ K : IntermediateField ℚ ℝ, 4 * α + r ∈ K → α ∈ K := fun K h => by
      have e : α = (4 * α + r - r) / 4 := by ring
      rw [e]; exact div_mem (sub_mem h (rat_mem K r)) (by simp)
    exact key _ (mem_adjoin_simple_self ℚ _)
  refine ⟨4 * α + r, by rw [abs_lt]; constructor <;> linarith, by rw [fe, degα], fun b hb e => ?_⟩
  rw [fe] at hb
  let σ : ℚ⟮α⟯ →ₐ[ℚ] ℝ := (algHomAdjoinIntegralEquiv ℚ int).symm ⟨β, by rw [mem_aroots, ← mp]; exact ⟨mon.ne_zero, rootβ⟩⟩
  have σg : σ (AdjoinSimple.gen ℚ α) = β := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ int _
  have eq' : (⟨b, hb⟩ : ℚ⟮α⟯) ^ 2 = fR (4 * AdjoinSimple.gen ℚ α + (r : ℚ⟮α⟯)) := by
    apply (algebraMap ℚ⟮α⟯ ℝ).injective
    rw [map_fR, map_pow, map_add, map_mul, AdjoinSimple.algebraMap_gen, map_ofNat, map_ratCast, ← f_eq]
    exact e
  have := congrArg σ eq'
  rw [map_pow, show σ (fR (4 * AdjoinSimple.gen ℚ α + (r : ℚ⟮α⟯))) = fR (σ (4 * AdjoinSimple.gen ℚ α + (r : ℚ⟮α⟯))) from map_fR σ.toRingHom _, map_add, map_mul, σg, map_ofNat, map_ratCast,
    ← f_eq] at this
  have neg := f_neg (show (2 : ℝ) ≤ 4 * β + r by linarith)
  nlinarith [sq_nonneg (σ ⟨b, hb⟩)]

end FlexibleEighteen
