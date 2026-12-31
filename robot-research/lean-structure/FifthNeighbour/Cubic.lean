import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! Section 6, the algebra: the failures of `R₃` and of `R₄` exclude each other.  "Reduction modulo two" is the ring homomorphism
`ℤ[X] → ℤ`, `X ↦ 1`, followed by the parity; it is well defined on the values at `U` because `X³ - 2X² - 1` is irreducible and has
an even value at 1. -/

open Polynomial

namespace FifthNeighbour

/-- The cubic. -/
noncomputable def cubicPoly : ℤ[X] := X ^ 3 - C 2 * X ^ 2 - 1

theorem cubicPoly_natDegree : cubicPoly.natDegree = 3 := by
  unfold cubicPoly
  compute_degree!

theorem cubicPoly_monic : cubicPoly.Monic := by
  unfold cubicPoly
  monicity!

/-- No integer root, so irreducible. -/
theorem cubicPoly_irreducible : Irreducible cubicPoly := by
  rw [cubicPoly_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [cubicPoly_natDegree]; norm_num)
    cubicPoly_natDegree.le]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  have h := isRoot_of_mem_roots hr
  have h : r ^ 3 - 2 * r ^ 2 - 1 = 0 := by simpa [cubicPoly, IsRoot] using h
  have d : r ∣ 1 := ⟨r ^ 2 - 2 * r, by linarith⟩
  rcases Int.isUnit_iff.1 (isUnit_of_dvd_one d) with rfl | rfl <;> norm_num at h

/-- **Reduction modulo two.**  An integer polynomial that vanishes at the root `U` of the cubic has an even value at 1. -/
theorem parity {U : ℝ} (hU : U ^ 3 - 2 * U ^ 2 - 1 = 0) {q : ℤ[X]} (h : aeval U q = 0) : (2 : ℤ) ∣ q.eval 1 := by
  have z : aeval U cubicPoly = 0 := by
    simp only [cubicPoly, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one]; norm_num; linarith
  have int : IsIntegral ℤ U := ⟨cubicPoly, cubicPoly_monic, by simpa [aeval_def] using z⟩
  have e : minpoly ℤ U ∣ cubicPoly := minpoly.isIntegrallyClosed_dvd int z
  have a : Associated (minpoly ℤ U) cubicPoly :=
    (cubicPoly_irreducible.dvd_iff.1 e).resolve_left (minpoly.not_isUnit ℤ U) |>.symm
  obtain ⟨r, rfl⟩ := a.symm.dvd.trans (minpoly.isIntegrallyClosed_dvd int h)
  exact ⟨-r.eval 1, by rw [eval_mul]; simp [cubicPoly]⟩

/-- The same as a contradiction: no odd value at 1. -/
theorem no_odd {U : ℝ} (hU : U ^ 3 - 2 * U ^ 2 - 1 = 0) (q : ℤ[X]) (h : aeval U q = 0) (o : Odd (q.eval 1)) : False := by
  obtain ⟨k, hk⟩ := parity hU h
  obtain ⟨l, hl⟩ := o
  omega

section
variable {U W L a : ℝ}

theorem cubic_bounds (hU : U ^ 3 - 2 * U ^ 2 - 1 = 0) : 2.2 < U ∧ U < 2.21 := by
  have h : U ^ 2 * (U - 2) = 1 := by linarith
  have h2 : 2 < U := by
    by_contra! c
    nlinarith [mul_nonneg (sq_nonneg U) (sub_nonneg.2 c)]
  constructor
  · by_contra! c
    nlinarith [mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 c)]
  · by_contra! c
    nlinarith [mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 c)]

/-- (7): if `R₃` fails, `a` is a quotient of two integer polynomials in `U` with odd values at 1. -/
theorem seven (hU : U ^ 3 - 2 * U ^ 2 - 1 = 0) (hW : W = U / (U ^ 2 - U + 1)) (a0 : 0 < a) {m : ℕ}
    (h1 : (U + 1 / a) / (U - 1) * W ^ m = 1 ∨ (U + W / a) / (U - 1) * W ^ m = 1 ∨
      U * (1 + U * a / W) / (U - 1) * W ^ m = 1 ∨ U * (1 + U * a) / (U - 1) * W ^ m = 1) :
    ∃ N M : ℤ[X], a * aeval U M = aeval U N ∧ Odd (N.eval 1) ∧ Odd (M.eval 1) := by
  obtain ⟨b1, b2⟩ := cubic_bounds hU
  have U0 : 0 < U := by linarith
  have V0 : 0 < U ^ 2 - U + 1 := by nlinarith
  have d0 : 0 < U - 1 := by linarith
  have Vm : 0 < (U ^ 2 - U + 1) ^ m := by positivity
  have aV : aeval U (X ^ 2 - X + 1 : ℤ[X]) = U ^ 2 - U + 1 := by simp
  subst hW
  rcases h1 with h | h | h | h <;> rw [div_pow] at h
  · refine ⟨X ^ m, (X - 1) * (X ^ 2 - X + 1) ^ m - X * X ^ m, ?_, by simp, by simp⟩
    simp only [map_mul, map_sub, map_pow, aeval_X, map_one, map_add]
    field_simp at h
    linear_combination -h
  · refine ⟨X ^ (m + 1), (X - 1) * (X ^ 2 - X + 1) ^ (m + 1) - X * X ^ m * (X ^ 2 - X + 1), ?_, by simp, by simp⟩
    simp only [map_mul, map_sub, map_pow, aeval_X, map_one, map_add]
    field_simp at h
    linear_combination -h
  · refine ⟨X * ((X - 1) * (X ^ 2 - X + 1) ^ m - X * X ^ m), X ^ 2 * X ^ m * (X ^ 2 - X + 1), ?_, by simp, by simp⟩
    simp only [map_mul, map_sub, map_pow, aeval_X, map_one, map_add]
    field_simp at h
    linear_combination U * h
  · refine ⟨(X - 1) * (X ^ 2 - X + 1) ^ m - X * X ^ m, X ^ 2 * X ^ m, ?_, by simp, by simp⟩
    simp only [map_mul, map_sub, map_pow, aeval_X, map_one, map_add]
    field_simp at h
    linear_combination h

/-- If both fail then `a = 1/U`. -/
theorem forced_value (hU : U ^ 3 - 2 * U ^ 2 - 1 = 0) (hW : W = U / (U ^ 2 - U + 1)) (hL : L = 1 - W) (a0 : 0 < a)
    {N M : ℤ[X]} (hNM : a * aeval U M = aeval U N) (oN : Odd (N.eval 1)) (oM : Odd (M.eval 1)) {n : ℕ}
    (h2 : 1 / (U * a) * L ^ n = 1 ∨ ((U - 1) ^ 2 + 1 / (U * a)) * L ^ n = 1 ∨ ((U - 1) ^ 2 + L / (U * a)) * L ^ n = 1 ∨
      ((U - 1) / U + U * (U - 1) * a / W) * L ^ n = 1 ∨ ((U - 1) / U + U * (U - 1) * L * a / W) * L ^ n = 1) : U * a = 1 := by
  obtain ⟨b1, b2⟩ := cubic_bounds hU
  have U0 : 0 < U := by linarith
  have V0 : 0 < U ^ 2 - U + 1 := by nlinarith
  have d0 : 0 < U - 1 := by linarith
  replace hL : L = (U - 1) ^ 2 / (U ^ 2 - U + 1) := by rw [hL, hW]; field_simp; ring
  rw [hL, hW] at h2
  rcases h2 with h | h | h | h | h <;> rw [div_pow] at h
  · rcases n with - | n
    · simp only [pow_zero, div_one, mul_one] at h; field_simp at h; linarith
    · exfalso
      refine no_odd hU (X * N * (X ^ 2 - X + 1) ^ (n + 1) - M * ((X - 1) ^ 2) ^ (n + 1)) ?_ ?_
      · simp only [map_mul, map_sub, map_pow, aeval_X, map_one, map_add, ← hNM]
        field_simp at h
        linear_combination -(aeval U M) * h
      · simpa using oN
  · rcases n with - | n
    · exfalso
      simp only [pow_zero, div_one, mul_one] at h
      have : 0 < 1 / (U * a) := by positivity
      nlinarith
    · exfalso
      refine no_odd hU (X * N * (X ^ 2 - X + 1) ^ (n + 1) - ((X - 1) ^ 2 * X * N + M) * ((X - 1) ^ 2) ^ (n + 1)) ?_ ?_
      · simp only [map_mul, map_sub, map_pow, aeval_X, map_one, map_add, ← hNM]
        field_simp at h
        linear_combination -(aeval U M) * h
      · simpa using oN
  · exfalso
    refine no_odd hU (X * N * (X ^ 2 - X + 1) ^ (n + 1) -
      ((X - 1) ^ 2 * X * N * (X ^ 2 - X + 1) + (X - 1) ^ 2 * M) * ((X - 1) ^ 2) ^ n) ?_ ?_
    · simp only [map_mul, map_sub, map_pow, aeval_X, map_one, map_add, ← hNM]
      field_simp at h
      linear_combination -(aeval U M) * h
    · simpa using oN
  · exfalso
    refine no_odd hU (X * M * (X ^ 2 - X + 1) ^ n - (X - 1) * (M + X * (X ^ 2 - X + 1) * N) * ((X - 1) ^ 2) ^ n) ?_ ?_
    · simp only [map_mul, map_sub, map_pow, aeval_X, map_one, map_add, ← hNM]
      field_simp at h
      linear_combination -(aeval U M) * h
    · simpa using oM
  · exfalso
    refine no_odd hU (X * M * (X ^ 2 - X + 1) ^ n - (X - 1) * (M + X * (X - 1) ^ 2 * N) * ((X - 1) ^ 2) ^ n) ?_ ?_
    · simp only [map_mul, map_sub, map_pow, aeval_X, map_one, map_add, ← hNM]
      field_simp at h
      linear_combination -(aeval U M) * h
    · simpa using oM

/-- "No integer power works." -/
theorem no_power (hU : U ^ 3 - 2 * U ^ 2 - 1 = 0) (hW : W = (U - 1) / 2) (k : ℕ) {q : ℝ} (q1 : U * (1 + W) ≤ q)
    (q2 : q ≤ 2 * U) : q * W ^ k ≠ U - 1 := by
  obtain ⟨b1, b2⟩ := cubic_bounds hU
  have w1 : 0.6 < W := by rw [hW]; linarith
  have w2 : W < 0.605 := by rw [hW]; linarith
  have w0 : 0 < W := by linarith
  have q0 : 3.52 ≤ q := by nlinarith
  intro h
  rcases Nat.lt_or_ge k 3 with c | c
  · have : W ^ 2 ≤ W ^ k := pow_le_pow_of_le_one w0.le (by linarith) (by omega)
    have w3 : 0.36 ≤ W ^ 2 := by nlinarith
    nlinarith
  · have : W ^ k ≤ W ^ 3 := pow_le_pow_of_le_one w0.le (by linarith) c
    have w3 : W ^ 3 ≤ 0.222 := by
      have : W ^ 2 ≤ 0.3661 := by nlinarith
      rw [pow_succ]; nlinarith
    have : 0 ≤ W ^ k := by positivity
    nlinarith

/-- **The cubic case.**  `U³ - 2U² - 1 = 0`, `W = U/(U² - U + 1)`, `L = 1 - W`; the two hypotheses are the tables of section 5. -/
theorem cubic (hU : U ^ 3 - 2 * U ^ 2 - 1 = 0) (hW : W = U / (U ^ 2 - U + 1)) (hL : L = 1 - W) (a0 : 0 < a) {m n : ℕ}
    (h1 : (U + 1 / a) / (U - 1) * W ^ m = 1 ∨ (U + W / a) / (U - 1) * W ^ m = 1 ∨
      U * (1 + U * a / W) / (U - 1) * W ^ m = 1 ∨ U * (1 + U * a) / (U - 1) * W ^ m = 1)
    (h2 : 1 / (U * a) * L ^ n = 1 ∨ ((U - 1) ^ 2 + 1 / (U * a)) * L ^ n = 1 ∨ ((U - 1) ^ 2 + L / (U * a)) * L ^ n = 1 ∨
      ((U - 1) / U + U * (U - 1) * a / W) * L ^ n = 1 ∨ ((U - 1) / U + U * (U - 1) * L * a / W) * L ^ n = 1) : False := by
  obtain ⟨N, M, hNM, oN, oM⟩ := seven hU hW a0 h1
  have e := forced_value hU hW hL a0 hNM oN oM h2
  obtain ⟨b1, b2⟩ := cubic_bounds hU
  have U0 : 0 < U := by linarith
  have V0 : 0 < U ^ 2 - U + 1 := by nlinarith
  have hW' : W = (U - 1) / 2 := by rw [hW, div_eq_div_iff V0.ne' (by norm_num)]; linear_combination -hU
  have W0 : 0 < W := by rw [hW']; linarith
  have W1 : W < 1 := by rw [hW']; linarith
  have d0 : 0 < U - 1 := by linarith
  have ea : 1 / a = U := by rw [div_eq_iff a0.ne']; exact e.symm
  have ea' : W / a = U * W := by rw [div_eq_iff a0.ne']; linear_combination -W * e
  have q1 : U * (1 + W) ≤ 2 * U := by nlinarith
  rcases h1 with h | h | h | h
  · rw [ea, div_mul_eq_mul_div, div_eq_iff d0.ne', one_mul] at h
    exact no_power hU hW' m (by linarith) (by linarith : U + U ≤ 2 * U) h
  · rw [ea', div_mul_eq_mul_div, div_eq_iff d0.ne', one_mul] at h
    exact no_power hU hW' m (by linarith) (by linarith : U + U * W ≤ 2 * U) h
  · rw [e, div_mul_eq_mul_div, div_eq_iff d0.ne', one_mul] at h
    rcases m with - | m
    · have : 1 < 1 / W := (one_lt_div W0).2 W1
      rw [pow_zero, mul_one] at h; nlinarith
    · refine no_power hU hW' m le_rfl q1 ?_
      rw [← h, pow_succ]; field_simp; ring
  · rw [e, div_mul_eq_mul_div, div_eq_iff d0.ne', one_mul] at h
    exact no_power hU hW' m (by linarith) (by linarith : U * (1 + 1) ≤ 2 * U) h

end

end FifthNeighbour
