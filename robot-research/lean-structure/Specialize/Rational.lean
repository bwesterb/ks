import Specialize.Main3
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Rays with coordinates in `F` for the standard form, and rational rays (end of section 3 of 070b)

* `standard_two`: if `e = 1` and the rays have coordinates in `F` for (a multiple of) the standard form, then `D = 2`.
* `rational_two`: a system of rational rays has `D = 2`: the denominators of the squared cosines are divisible by 4 at most, and by 4
  at least once.
-/

open scoped InnerProductSpace WithZero
open TriangleRules CosineField RealEmbeddings WithZero DyadicAngles

namespace Specialize

variable {V : Type} {x : V → E}

/-- The squared norm of a primitive vector has order at most 1 if `e = 1`. -/
theorem primitive_norm {F : Type*} [Field F] {v : Valuation F ℤᵐ⁰} (hv : BinaryPlace v) (h2 : v 2 = exp (-1 : ℤ)) {y : Fin 3 → F}
    (hle : ∀ i, v (y i) ≤ 1) {i₀ : Fin 3} (h1 : v (y i₀) = 1) : exp (-1 : ℤ) ≤ v (y ⬝ᵥ y) := by
  have sq : ∀ i, ∃ n : ℕ, (n = 0 ∨ n = 1) ∧ (v (y i) = 1 → n = 1) ∧ v (y i * y i - n) ≤ exp (-2 : ℤ) := by
    intro i
    by_cases h : v (y i) = 1
    · refine ⟨1, Or.inr rfl, fun _ => rfl, ?_⟩
      rw [← pow_two, Nat.cast_one]
      exact unit_sq hv (by rw [map_pow, h, one_pow])
    · refine ⟨0, Or.inl rfl, fun k => absurd k h, ?_⟩
      have := lt_of_le_of_ne (hle i) h
      rw [← exp_zero, lt_exp] at this
      rw [Nat.cast_zero, sub_zero]; exact mul_le this this
  choose n hn hn1 hs using sq
  have s : v (y ⬝ᵥ y - ((n 0 + n 1 + n 2 : ℕ) : F)) ≤ exp (-2 : ℤ) := by
    rw [dot3, show y 0 * y 0 + y 1 * y 1 + y 2 * y 2 - ((n 0 + n 1 + n 2 : ℕ) : F) =
      (y 0 * y 0 - n 0) + (y 1 * y 1 - n 1) + (y 2 * y 2 - n 2) by push_cast; ring]
    exact v.map_add_le (v.map_add_le (hs 0) (hs 1)) (hs 2)
  have three : v 3 = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num, Valuation.map_add_eq_of_lt_left, map_one]
    rw [map_one]; exact hv.two
  have m : exp (-1 : ℤ) ≤ v ((n 0 + n 1 + n 2 : ℕ) : F) := by
    have pos : 1 ≤ n 0 + n 1 + n 2 := by
      have := hn1 i₀ h1
      fin_cases i₀ <;> simp at this <;> omega
    have le : n 0 + n 1 + n 2 ≤ 3 := by
      rcases hn 0 with a | a <;> rcases hn 1 with b | b <;> rcases hn 2 with c | c <;> omega
    have o : exp (-1 : ℤ) ≤ (1 : ℤᵐ⁰) := by rw [exp_le_one_iff]; omega
    generalize n 0 + n 1 + n 2 = N at pos le ⊢
    interval_cases N
    · simpa using o
    · rw [Nat.cast_ofNat, h2]
    · rw [Nat.cast_ofNat, three]; exact o
  rw [show y ⬝ᵥ y = ((n 0 + n 1 + n 2 : ℕ) : F) + (y ⬝ᵥ y - ((n 0 + n 1 + n 2 : ℕ) : F)) by ring, Valuation.map_add_eq_of_lt_left]
  · exact m
  · exact lt_of_le_of_lt s (lt_of_lt_of_le (by rw [exp_lt_exp]; omega) m)

/-- **Coordinates over `F` for the standard form, `e = 1`: then `D = 2`.** -/
theorem standard_two {v : Valuation (cosField x) ℤᵐ⁰} (hx : IsKS x) (hv : BinaryPlace v) (h2 : v 2 = exp (-1 : ℤ))
    (y : V → Fin 3 → cosField x) (h0 : ∀ a, y a ≠ 0)
    (hy : ∀ a b, cosF x a b = (y a ⬝ᵥ y b) ^ 2 / ((y a ⬝ᵥ y a) * (y b ⬝ᵥ y b))) : MaxPole x v 2 := by
  -- primitive representatives
  have prim : ∀ a, ∃ z : Fin 3 → cosField x, ∃ s : cosField x, s ≠ 0 ∧ (∀ i, y a i = s * z i) ∧ (∀ i, v (z i) ≤ 1) ∧ ∃ i, v (z i) = 1 := by
    intro a
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => v (y a i)
    have n : y a i ≠ 0 := fun h => h0 a (funext fun j => by
      have := hi j; rw [h, map_zero] at this; exact (map_eq_zero v).1 (le_antisymm this zero_le))
    have n' : v (y a i) ≠ 0 := (map_ne_zero v).2 n
    refine ⟨fun j => y a j / y a i, y a i, n, fun j => by field_simp, fun j => ?_, i, by dsimp only; rw [div_self n, map_one]⟩
    rw [map_div₀]; exact div_le_one_of_le₀ (hi j) zero_le
  choose z s s0 e zle z1 using prim
  have up : ∀ a b, v (cosF x a b) ≤ exp (2 : ℤ) := by
    intro a b
    obtain ⟨i, hi⟩ := z1 a
    obtain ⟨j, hj⟩ := z1 b
    have qa := primitive_norm hv h2 (zle a) hi
    have qb := primitive_norm hv h2 (zle b) hj
    have c : cosF x a b = (z a ⬝ᵥ z b) ^ 2 / ((z a ⬝ᵥ z a) * (z b ⬝ᵥ z b)) := by
      have d : ∀ a b, y a ⬝ᵥ y b = s a * s b * (z a ⬝ᵥ z b) := fun a b => by
        rw [dot3, dot3, e, e, e, e, e, e]; ring
      rw [hy, d, d, d, show (s a * s b * (z a ⬝ᵥ z b)) ^ 2 = (s a ^ 2 * s b ^ 2) * (z a ⬝ᵥ z b) ^ 2 by ring,
        show s a * s a * (z a ⬝ᵥ z a) * (s b * s b * (z b ⬝ᵥ z b)) = (s a ^ 2 * s b ^ 2) * ((z a ⬝ᵥ z a) * (z b ⬝ᵥ z b)) by ring,
        mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 (s0 a)) (pow_ne_zero 2 (s0 b)))]
    have num : v ((z a ⬝ᵥ z b) ^ 2) ≤ 1 := by
      have t : ∀ i, v (z a i * z b i) ≤ 1 := fun i => by rw [map_mul]; exact mul_le_one' (zle a i) (zle b i)
      rw [map_pow, dot3]; exact pow_le_one' (v.map_add_le (v.map_add_le (t 0) (t 1)) (t 2)) 2
    have den : exp (-2 : ℤ) ≤ v ((z a ⬝ᵥ z a) * (z b ⬝ᵥ z b)) := by
      rw [map_mul, show (-2 : ℤ) = -1 + -1 by norm_num, exp_add]; exact mul_le_mul' qa qb
    rw [c, map_div₀, div_le_iff₀ (lt_of_lt_of_le exp_pos den)]
    refine num.trans ?_
    calc (1 : ℤᵐ⁰) = exp (2 : ℤ) * exp (-2 : ℤ) := by rw [← exp_add]; norm_num
      _ ≤ _ := mul_le_mul' le_rfl den
  refine ⟨up, ?_⟩
  by_contra hn
  push Not at hn
  have up1 : ∀ a b, v (cosF x a b) ≤ exp (1 : ℤ) := fun a b => by
    have := lt_exp.1 (lt_of_le_of_ne (up a b) (hn a b)); simpa using this
  obtain ⟨a, b, h⟩ := exists_pole hx hv
  have : MaxPole x v 1 := ⟨up1, a, b, le_antisymm (up1 a b) (by
    by_contra k
    have := lt_exp.1 (not_le.1 k)
    rw [sub_self, exp_zero] at this; exact absurd h (not_lt.2 this))⟩
  have := two_le_pole hx hv this
  omega

/-! ### Rational rays -/

theorem padic_binary : BinaryPlace (Rat.padicValuation 2) ∧ Rat.padicValuation 2 2 = exp (-1 : ℤ) := by
  have two : Rat.padicValuation 2 2 = exp (-1 : ℤ) := by exact_mod_cast Rat.padicValuation_self 2
  refine ⟨⟨⟨2, two⟩, by rw [two, exp_lt_one_iff]; omega, fun q hq => ?_⟩, two⟩
  have int : ∀ m : ℤ, Rat.padicValuation 2 (m : ℚ) = 1 ↔ ¬(2 : ℤ) ∣ m := fun m => by
    rw [Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]; norm_num
  have le : ∀ m : ℤ, Rat.padicValuation 2 (m : ℚ) ≤ 1 := fun m => by rw [Rat.padicValuation_cast]; exact Int.padicValuation_le_one 2 m
  have dn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have e : q * ((q.den : ℤ) : ℚ) = (q.num : ℚ) := by push_cast; exact Rat.mul_den_eq_num q
  have ev := congrArg (Rat.padicValuation 2) e
  rw [map_mul, hq, one_mul] at ev
  have hd : ¬(2 : ℤ) ∣ q.den := by
    intro h
    have hn : (2 : ℤ) ∣ q.num := by
      by_contra k; exact ((int _).1 (ev.trans ((int _).2 k))) h
    have h4 : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd (Int.natCast_dvd.1 hn) (by exact_mod_cast h)
    rw [q.reduced] at h4; omega
  have hn : ¬(2 : ℤ) ∣ q.num := (int _).1 (ev.symm.trans ((int _).2 hd))
  have e2 : q - 1 = ((q.num - q.den : ℤ) : ℚ) / ((q.den : ℤ) : ℚ) := by
    push_cast; rw [eq_div_iff dn, sub_mul, Rat.mul_den_eq_num, one_mul]
  rw [e2, map_div₀, (int _).2 hd, div_one]
  refine lt_of_le_of_ne (le _) fun h => (int _).1 h ?_
  omega

/-- `rational_two` together with the place: the 2-adic valuation of the field of squared cosines is a binary place, and `D = 2` there. -/
theorem rational_full (hx : IsKS x) (z : V → Fin 3 → ℚ) (hz : ∀ a, ∃ s : ℝ, x a = s • (WithLp.toLp 2 fun i => (z a i : ℝ))) :
    (∃ v : Valuation (cosField x) ℤᵐ⁰, BinaryPlace v ∧ v 2 = exp (-1 : ℤ) ∧ MaxPole x v 2) ∧
    (∀ a b, ∃ q : ℚ, (q : ℝ) = cosSq (x a) (x b) ∧ (q ≠ 0 → -2 ≤ padicValRat 2 q)) ∧
    ∃ a b, ∃ q : ℚ, (q : ℝ) = cosSq (x a) (x b) ∧ q ≠ 0 ∧ padicValRat 2 q = -2 := by
  choose s hs using hz
  have s0 : ∀ a, s a ≠ 0 := fun a h => hx.ne_zero a (by rw [hs, h, zero_smul])
  have ip : ∀ a b, ⟪x a, x b⟫_ℝ = s a * s b * ((z a ⬝ᵥ z b : ℚ) : ℝ) := fun a b => by
    rw [hs a, hs b, real_inner_smul_left, real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three, dot3]
    simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
  let c : V → V → ℚ := fun a b => (z a ⬝ᵥ z b) ^ 2 / ((z a ⬝ᵥ z a) * (z b ⬝ᵥ z b))
  have hc : ∀ a b, (c a b : ℝ) = cosSq (x a) (x b) := fun a b => by
    rw [cosSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ip, ip, ip]
    simp only [c]; push_cast
    rw [show (s a * s b * ((z a ⬝ᵥ z b : ℚ) : ℝ)) ^ 2 = (s a ^ 2 * s b ^ 2) * ((z a ⬝ᵥ z b : ℚ) : ℝ) ^ 2 by ring,
      show s a * s a * ((z a ⬝ᵥ z a : ℚ) : ℝ) * (s b * s b * ((z b ⬝ᵥ z b : ℚ) : ℝ)) =
        (s a ^ 2 * s b ^ 2) * (((z a ⬝ᵥ z a : ℚ) : ℝ) * ((z b ⬝ᵥ z b : ℚ) : ℝ)) by ring,
      mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 (s0 a)) (pow_ne_zero 2 (s0 b)))]
  have le : cosField x ≤ (Rat.castHom ℝ).fieldRange := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨a, b, rfl⟩; exact ⟨c a b, hc a b⟩
  let e : ℚ ≃+* (Rat.castHom ℝ).fieldRange := RingEquiv.ofBijective (Rat.castHom ℝ).rangeRestrictField
    ⟨(Rat.castHom ℝ).rangeRestrictField.injective, fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
  let ρ : cosField x →+* ℚ := (e.symm : _ →+* ℚ).comp (Subfield.inclusion le)
  have hρ : ∀ (t : cosField x) (q : ℚ), (q : ℝ) = t → ρ t = q := fun t q h => by
    change e.symm (Subfield.inclusion le t) = q
    rw [RingEquiv.symm_apply_eq]; exact Subtype.ext h.symm
  let v : Valuation (cosField x) ℤᵐ⁰ := (Rat.padicValuation 2).comap ρ
  obtain ⟨⟨-, p2, p3⟩, p4⟩ := padic_binary
  have v2 : v 2 = exp (-1 : ℤ) := by change Rat.padicValuation 2 (ρ 2) = _; rw [map_ofNat]; exact p4
  have hv : BinaryPlace v := ⟨⟨2, v2⟩, by rw [v2, exp_lt_one_iff]; omega, fun t ht => by
    change Rat.padicValuation 2 (ρ (t - 1)) < 1
    rw [map_sub, map_one]; exact p3 _ ht⟩
  have D := standard_two hx hv v2 (fun a i => ((z a i : ℚ) : cosField x)) (fun a h => hx.ne_zero a (by
    have : z a = 0 := funext fun i => by have := congrFun h i; simpa using this
    rw [hs, this]; ext i; simp)) (fun a b => Subtype.ext (by
      change cosSq (x a) (x b) = _
      rw [← hc]; simp only [c, dot3]; push_cast; rfl))
  have val : ∀ a b, v (cosF x a b) = Rat.padicValuation 2 (c a b) := fun a b => by
    change Rat.padicValuation 2 (ρ (cosF x a b)) = _; rw [hρ _ (c a b) (hc a b)]
  have pv : ∀ q : ℚ, q ≠ 0 → Rat.padicValuation 2 q = exp (-padicValRat 2 q) := fun q h => by
    change (if q = 0 then 0 else exp (-padicValRat 2 q)) = _; rw [ite_eq_right h]
  refine ⟨⟨v, hv, v2, D⟩, fun a b => ⟨c a b, hc a b, fun h => ?_⟩, ?_⟩
  · have := D.1 a b
    rw [val, pv _ h, exp_le_exp] at this; omega
  · obtain ⟨a, b, h⟩ := D.2
    rw [val] at h
    have h0 : c a b ≠ 0 := fun k => by rw [k, map_zero] at h; exact exp_ne_zero h.symm
    rw [pv _ h0, exp_inj] at h
    exact ⟨a, b, c a b, hc a b, h0, by omega⟩

/-- **Rational rays: `D = 2` exactly.**  For a system of rays through points with rational coordinates every squared cosine is a rational
number `q` with `ν₂(q) ≥ -2`, and `ν₂(q) = -2` occurs. -/
theorem rational_two (hx : IsKS x) (z : V → Fin 3 → ℚ) (hz : ∀ a, ∃ s : ℝ, x a = s • (WithLp.toLp 2 fun i => (z a i : ℝ))) :
    (∀ a b, ∃ q : ℚ, (q : ℝ) = cosSq (x a) (x b) ∧ (q ≠ 0 → -2 ≤ padicValRat 2 q)) ∧
    ∃ a b, ∃ q : ℚ, (q : ℝ) = cosSq (x a) (x b) ∧ q ≠ 0 ∧ padicValRat 2 q = -2 :=
  (rational_full hx z hz).2

end Specialize
