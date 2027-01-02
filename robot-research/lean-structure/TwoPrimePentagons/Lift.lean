import PrimeClearing.Rational
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The order of `1 - t` at the other prime (math-model 110f, section 2)

`T n` is `z ^ n + 1 / z ^ n` as a function of `τ = z + 1 / z`.
-/

open PrimeClearing Polynomial

namespace TwoPrimePentagons

/-- `z ^ n + 1 / z ^ n` from `τ = z + 1 / z`. -/
noncomputable def T (τ : ℚ) (n : ℕ) : ℚ := (Chebyshev.C ℚ (n : ℤ)).eval τ

theorem T_zero (τ : ℚ) : T τ 0 = 2 := by simp [T]
theorem T_one (τ : ℚ) : T τ 1 = τ := by simp [T]
theorem T_add (τ : ℚ) (n : ℕ) : T τ (n + 2) = τ * T τ (n + 1) - T τ n := by
  unfold T; push_cast; rw [Chebyshev.C_add_two]; simp
theorem T_mul (τ : ℚ) (m n : ℕ) : T τ (m * n) = T (T τ n) m := by
  unfold T; push_cast; rw [Chebyshev.C_mul, eval_comp]
theorem T_three (τ : ℚ) : 2 - T τ 3 = (2 - τ) * (3 - (2 - τ)) ^ 2 := by
  rw [T_add, T_add, T_one, T_zero]; ring
theorem T_five (τ : ℚ) : 2 - T τ 5 = (2 - τ) * (5 - 5 * (2 - τ) + (2 - τ) ^ 2) ^ 2 := by
  rw [T_add, T_add, T_add, T_add, T_one, T_zero]; ring

section
variable {q : ℕ} (hq : q.Prime)
include hq

theorem norm_add_lt {a b : ℚ} (h : padicNorm q b < padicNorm q a) : padicNorm q (a + b) = padicNorm q a := by
  haveI := Fact.mk hq
  rw [padicNorm.add_eq_max_of_ne h.ne', max_eq_left h.le]

/-- `2 - T n = D (n ^ 2 - D g)` with `D = 2 - τ`. -/
theorem quad {τ : ℚ} (hτ : At q (2 - τ)) (n : ℕ) : ∃ g, At q g ∧ 2 - T τ n = (2 - τ) * ((n : ℚ) ^ 2 - (2 - τ) * g) := by
  suffices h : (∃ g, At q g ∧ 2 - T τ n = (2 - τ) * ((n : ℚ) ^ 2 - (2 - τ) * g)) ∧ ∃ g, At q g ∧ 2 - T τ (n + 1) = (2 - τ) * (((n + 1 : ℕ) : ℚ) ^ 2 - (2 - τ) * g) from h.1
  have z : At q 0 := by simpa using at_int hq 0
  induction n with
  | zero => exact ⟨⟨0, z, by rw [T_zero]; simp⟩, ⟨0, z, by rw [T_one]; simp⟩⟩
  | succ n ih =>
    obtain ⟨⟨g0, h0, e0⟩, ⟨g1, h1, e1⟩⟩ := ih
    refine ⟨⟨g1, h1, e1⟩, ⟨2 * g1 + ((n + 1 : ℕ) : ℚ) ^ 2 - (2 - τ) * g1 - g0, ?_, ?_⟩⟩
    · exact at_sub hq (at_sub hq (at_add hq (at_mul hq (by simpa using at_int hq 2) h1) (at_pow hq (at_nat hq _) 2)) (at_mul hq hτ h1)) h0
    · rw [T_add]; push_cast at *; linear_combination τ * e1 - e0

theorem norm_nat_le (n : ℕ) : padicNorm q n ≤ 1 := by haveI := Fact.mk hq; exact padicNorm.of_nat n

/-- **The lifting rule**: at `q = 3` or `5`, for a phase that is one modulo `q`. -/
theorem lift {τ : ℚ} (h35 : q = 3 ∨ q = 5) (small : padicNorm q (2 - τ) ≤ (q : ℚ)⁻¹) (h3 : q = 3 → padicNorm q (3 - (2 - τ)) = (q : ℚ)⁻¹) :
    ∀ n : ℕ, 0 < n → padicNorm q (2 - T τ n) = padicNorm q (2 - τ) * padicNorm q n ^ 2 := by
  haveI := Fact.mk hq
  have q2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
  have qi : (q : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have q0 : 0 < (q : ℚ)⁻¹ := by positivity
  have hτ : At q (2 - τ) := (at_iff hq _).2 (small.trans qi.le)
  have self : padicNorm q (q : ℚ) = (q : ℚ)⁻¹ := padicNorm.padicNorm_p_of_prime
  have nn := fun x => padicNorm.nonneg (p := q) x
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro n0
    by_cases d : q ∣ n
    · obtain ⟨m, rfl⟩ := d
      have m0 : 0 < m := Nat.pos_of_mul_pos_left n0 |> fun h => Nat.pos_of_ne_zero fun e => by simp [e] at n0
      have lt : m < q * m := by nlinarith [hq.two_le]
      have hm := ih m lt m0
      have le1 : padicNorm q (2 - T τ m) ≤ (q : ℚ)⁻¹ := by
        rw [hm]; exact (mul_le_of_le_one_right (nn _) (pow_le_one₀ (nn _) (norm_nat_le hq m))).trans small
      have fac : padicNorm q (2 - T τ (q * m)) = padicNorm q (2 - T τ m) * (q : ℚ)⁻¹ ^ 2 := by
        rw [T_mul]
        rcases h35 with e | e
        · -- the boundary case at three
          have third : padicNorm q (3 - (2 - T τ m)) = (q : ℚ)⁻¹ := by
            obtain ⟨g, hg, eg⟩ := quad hq hτ m
            have e1 : 3 - (2 - T τ m) = (3 - (2 - τ)) + ((2 - τ) * ((2 - τ) * g - ((m : ℚ) ^ 2 - 1))) := by rw [eg]; ring
            by_cases k : q ∣ m
            · have small2 : padicNorm q (2 - T τ m) ≤ (q : ℚ)⁻¹ * (q : ℚ)⁻¹ := by
                rw [hm]
                have : padicNorm q (m : ℚ) ≤ (q : ℚ)⁻¹ := by
                  obtain ⟨j, rfl⟩ := k; push_cast; rw [padicNorm.mul, self]; exact mul_le_of_le_one_right q0.le (norm_nat_le hq j)
                have t2 : padicNorm q (m : ℚ) ^ 2 ≤ (q : ℚ)⁻¹ := by
                  calc padicNorm q (m : ℚ) ^ 2 ≤ (q : ℚ)⁻¹ ^ 2 := pow_le_pow_left₀ (nn _) this 2
                    _ ≤ _ := by rw [pow_two]; exact mul_le_of_le_one_right q0.le qi.le
                exact mul_le_mul small t2 (pow_nonneg (nn _) 2) q0.le
              have t3 : padicNorm q (3 : ℚ) = (q : ℚ)⁻¹ := by have := self; rw [e] at this ⊢; exact_mod_cast this
              rw [sub_eq_add_neg, norm_add_lt hq, t3]
              rw [padicNorm.neg, t3]; exact small2.trans_lt (mul_lt_of_lt_one_right q0 qi)
            · have c : padicNorm q ((m : ℚ) ^ 2 - 1) ≤ (q : ℚ)⁻¹ := by
                have dv : ((q ^ 1 : ℕ) : ℤ) ∣ (m : ℤ) ^ 2 - 1 := by
                  subst e
                  have : m % 3 = 1 ∨ m % 3 = 2 := by omega
                  rcases this with h | h
                  · obtain ⟨c, hc⟩ : ∃ c, m = 3 * c + 1 := ⟨m / 3, by omega⟩
                    exact ⟨3 * c ^ 2 + 2 * c, by rw [hc]; push_cast; ring⟩
                  · obtain ⟨c, hc⟩ : ∃ c, m = 3 * c + 2 := ⟨m / 3, by omega⟩
                    exact ⟨3 * c ^ 2 + 4 * c + 1, by rw [hc]; push_cast; ring⟩
                have := (padicNorm.dvd_iff_norm_le (p := q) (n := 1) (z := (m : ℤ) ^ 2 - 1)).1 dv
                push_cast at this; rwa [zpow_neg, zpow_one] at this
              have in2 : padicNorm q ((2 - τ) * g - ((m : ℚ) ^ 2 - 1)) ≤ (q : ℚ)⁻¹ := by
                refine padicNorm.sub.trans (max_le ?_ c)
                rw [padicNorm.mul]; exact (mul_le_of_le_one_right (nn _) ((at_iff hq g).1 hg)).trans small
              rw [e1, norm_add_lt hq, h3 e]
              rw [h3 e, padicNorm.mul]
              exact (mul_le_mul small in2 (nn _) q0.le).trans_lt (mul_lt_of_lt_one_right q0 qi)
          have t : 2 - T (T τ m) q = (2 - T τ m) * (3 - (2 - T τ m)) ^ 2 := by rw [e]; exact T_three _
          rw [t, padicNorm.mul, pow_two, padicNorm.mul, third, ← pow_two]
        · have t : 2 - T (T τ m) q = (2 - T τ m) * (5 - 5 * (2 - T τ m) + (2 - T τ m) ^ 2) ^ 2 := by rw [e]; exact T_five _
          generalize 2 - T τ m = y at *
          have t5 : padicNorm q (5 : ℚ) = (q : ℚ)⁻¹ := by have := self; rw [e] at this ⊢; exact_mod_cast this
          have r : padicNorm q (5 - 5 * y + y ^ 2) = (q : ℚ)⁻¹ := by
            rw [show 5 - 5 * y + y ^ 2 = 5 + y * (y - 5) by ring, norm_add_lt hq, t5]
            rw [t5, padicNorm.mul]
            exact (mul_le_mul le1 (padicNorm.sub.trans (max_le le1 t5.le)) (nn _) q0.le).trans_lt (mul_lt_of_lt_one_right q0 qi)
          rw [t, padicNorm.mul, pow_two, padicNorm.mul, r, ← pow_two]
      rw [fac, hm]; push_cast; rw [padicNorm.mul, self]; ring
    · obtain ⟨g, hg, eg⟩ := quad hq hτ n
      have u : padicNorm q ((n : ℚ) ^ 2) = 1 := by rw [pow_two, padicNorm.mul, (padicNorm.nat_eq_one_iff n).2 d, one_mul]
      rw [eg, padicNorm.mul, sub_eq_add_neg ((n : ℚ) ^ 2), norm_add_lt hq, u, (padicNorm.nat_eq_one_iff n).2 d, one_pow]
      rw [u, padicNorm.neg, padicNorm.mul]
      exact ((mul_le_of_le_one_right (nn _) ((at_iff hq g).1 hg)).trans small).trans_lt qi
end
end TwoPrimePentagons
