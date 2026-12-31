import NegativeSixth.Integral

/-! # Section 2: the product identity between frames, and inequality (5) -/

open MeasureTheory
open scoped InnerProductSpace
open TriangleRules Classical

namespace NegativeSixth

open Turns hiding mates
open ExceptionalTurn (leg JK JB Mat leg_two ker)

theorem kap_eq (t : ℝ) : kap t = (35 * t ^ 4 - 30 * t ^ 2 + 3) / 8 - 20 / 9 * ((231 * t ^ 6 - 315 * t ^ 4 + 105 * t ^ 2 - 5) / 16) := by
  rw [kap, leg_two, leg_three]

theorem kap_neg (t : ℝ) : kap (-t) = kap t := by simp only [kap_eq]; ring

/-- One row. -/
theorem row_product {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    11 / 12 - (kap a + kap b + kap c) = 385 / 4 * (a ^ 2 * b ^ 2 * c ^ 2) := by
  have e : c ^ 2 = 1 - a ^ 2 - b ^ 2 := by linarith
  simp only [kap_eq]
  rw [show c ^ 6 = (c ^ 2) ^ 3 by ring, show c ^ 4 = (c ^ 2) ^ 2 by ring, e]; ring

/-- **(4)**: only the rows have to be unit vectors. -/
theorem productIdentity : ProductIdentity := by
  intro R h
  unfold JK
  simp only [Fin.sum_univ_three]
  linarith [row_product (h 0), row_product (h 1), row_product (h 2)]

/-- `J ≤ D` for all matrices with unit rows. -/
theorem JK_le (R : Mat) (h : ∀ i, R i 0 ^ 2 + R i 1 ^ 2 + R i 2 ^ 2 = 1) : JK kap R ≤ 11 / 4 := by
  have := productIdentity R h
  have p : 0 ≤ ∑ i, R i 0 ^ 2 * R i 1 ^ 2 * R i 2 ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem rows {R : Mat} (hR : Orth R) (i : Fin 3) : R i 0 ^ 2 + R i 1 ^ 2 + R i 2 ^ 2 = 1 := by
  have := row_sq hR i 0; simpa using this

theorem cols {R : Mat} (hR : Orth R) (j : Fin 3) : R 0 j ^ 2 + R 1 j ^ 2 + R 2 j ^ 2 = 1 := by
  have := col_sq hR 0 j; simpa using this

/-- An orthogonal matrix with a zero in every row has an entry `±1`. -/
theorem entry_one {R : Mat} (hR : Orth R) (h : ∀ i, ∃ j, R i j = 0) : ∃ i j, R i j ^ 2 = 1 := by
  obtain ⟨j0, h0⟩ := h 0
  obtain ⟨j1, h1⟩ := h 1
  obtain ⟨j2, h2⟩ := h 2
  have r := rows hR
  have k := cols hR
  have k0 := k 0; have k1 := k 1; have k2 := k 2
  have r0 := r 0; have r1 := r 1; have r2 := r 2
  have o : ∀ i i', i ≠ i' → R i 0 * R i' 0 + R i 1 * R i' 1 + R i 2 * R i' 2 = 0 := by
    intro i i' ne
    have := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hR) i) i'
    rw [Matrix.one_apply_ne ne] at this
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using this
  have o01 := o 0 1 (by decide); have o02 := o 0 2 (by decide); have o12 := o 1 2 (by decide)
  by_contra hn
  push Not at hn
  have n := hn
  fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 h1 h2 <;>
    simp only [h0, h1, h2, mul_zero, zero_mul, add_zero, zero_add, mul_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at o01 o02 o12 k0 k1 k2 r0 r1 r2 <;>
    first
      | exact zero_ne_one k0
      | exact zero_ne_one k1
      | exact zero_ne_one k2
      | exact n _ _ k0
      | exact n _ _ k1
      | exact n _ _ k2
      | (rcases o01 with q | q <;> simp only [q, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at r0 r1 <;>
          first | exact n _ _ r0 | exact n _ _ r1)

theorem JK_perm_sq {R S : Mat} (h : ∀ i j, S i j ^ 2 = R i j ^ 2) : JK kap S = JK kap R := by
  unfold JK
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h i j) with e | e <;> rw [e]
  exact kap_neg _

theorem equalityCase : EqualityCase := by
  intro R hR
  have p := productIdentity R (rows hR)
  refine ⟨JK_le R (rows hR), fun h => entry_one hR fun i => ?_, ?_⟩
  · rw [h, sub_self] at p
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1
      (by linarith : ∑ i, R i 0 ^ 2 * R i 1 ^ 2 * R i 2 ^ 2 = 0) i (Finset.mem_univ i)
    rcases mul_eq_zero.1 z with z | z
    · rcases mul_eq_zero.1 z with z | z
      · exact ⟨0, pow_eq_zero_iff (by norm_num) |>.1 z⟩
      · exact ⟨1, pow_eq_zero_iff (by norm_num) |>.1 z⟩
    · exact ⟨2, pow_eq_zero_iff (by norm_num) |>.1 z⟩
  · rintro ⟨i, j, h⟩
    have zc : ∀ i', i' ≠ i → R i' j = 0 := by
      intro i' ne
      have := cols hR j
      have s := Finset.add_sum_erase Finset.univ (fun i => R i j ^ 2) (Finset.mem_univ i)
      rw [Fin.sum_univ_three, this, h] at s
      have s : ∑ k ∈ Finset.univ.erase i, R k j ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 s i' (by simp [ne]))
    have zr : ∃ j', R i j' = 0 := by
      refine ⟨j + 1, ?_⟩
      have := row_sq hR i j
      rw [h] at this
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by nlinarith [sq_nonneg (R i (j + 1)), sq_nonneg (R i (j + 2))])
    have z : ∀ i', ∃ j', R i' j' = 0 := fun i' => by
      by_cases e : i' = i
      · rw [e]; exact zr
      · exact ⟨j, zc i' e⟩
    have : ∑ i, R i 0 ^ 2 * R i 1 ^ 2 * R i 2 ^ 2 = 0 := Finset.sum_eq_zero fun i' _ => by
      obtain ⟨j', h'⟩ := z i'
      fin_cases j' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h' <;> rw [h'] <;> ring
    rw [this] at p; linarith

/-- The squares of the lower right block, for a matrix with a zero. -/
theorem contactValue : ContactValue := by
  intro R hR h
  obtain ⟨σ, hσ, hA⟩ := cofactors hR
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have r0 := rows hR 0
  have k0 := cols hR 0
  rw [Matrix.adjugate_fin_three] at hA
  have o11 := congrFun (congrFun hA 1) 1
  have o12 := congrFun (congrFun hA 1) 2
  have o21 := congrFun (congrFun hA 2) 1
  have o22 := congrFun (congrFun hA 2) 2
  simp [Matrix.smul_apply] at o11 o12 o21 o22
  rw [h] at r0 k0 o11 o12 o21 o22
  have q : ∀ {a b : ℝ}, a = σ * b → b ^ 2 = a ^ 2 := by
    intro a b e; rw [e, mul_pow, hσ2, one_mul]
  have e11 : R 1 1 ^ 2 = R 0 2 ^ 2 * R 2 0 ^ 2 := by rw [q o11]; ring
  have e21 : R 2 1 ^ 2 = R 0 2 ^ 2 * R 1 0 ^ 2 := by rw [q o12]; ring
  have e12 : R 1 2 ^ 2 = R 0 1 ^ 2 * R 2 0 ^ 2 := by rw [q o21]; ring
  have e22 : R 2 2 ^ 2 = R 0 1 ^ 2 * R 1 0 ^ 2 := by rw [q o22]; ring
  have f2 : R 0 2 ^ 2 = 1 - R 0 1 ^ 2 := by linarith
  have g2 : R 2 0 ^ 2 = 1 - R 1 0 ^ 2 := by linarith
  have p := productIdentity R (rows hR)
  simp only [Fin.sum_univ_three] at p
  rw [h, e11, e12, e21, e22, f2, g2] at p
  linear_combination -p

/-! ### (5) -/

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

theorem YY_nx (h0 : ∀ v, x v ≠ 0) (v : V) : YY (nx x v) = YY (x v) :=
  YY_smul (inv_ne_zero (norm_ne_zero_iff.2 (h0 v))) _

theorem root_sq : (√(9 / 8))⁻¹ * (√(9 / 8))⁻¹ = 8 / 9 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- The product of two of the vectors `U`. -/
theorem UB_inner (h0 : ∀ v, x v ≠ 0) (A B : Finset V) : ⟪UB x A, UB x B⟫_ℝ = 8 / 9 * JB (leg 3) x A B := by
  unfold UB JB
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, root_sq, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [inner_sum]
  exact Finset.sum_congr rfl fun v _ => YY_inner (h0 u) (h0 v)

/-- `E = (8/9) ∑ J₆`, over all ordered pairs. -/
theorem EE_eq (h0 : ∀ v, x v ≠ 0) : EE x T = 8 / 9 * ∑ A ∈ T, ∑ B ∈ T, JB (leg 3) x A B := by
  unfold EE
  rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => UB_inner h0 A B

theorem JB_kap (A B : Finset V) : JB kap x A B = JB (leg 2) x A B - 20 / 9 * JB (leg 3) x A B := by
  unfold JB kap
  simp only [Finset.sum_sub_distrib, Finset.mul_sum]

/-- The fourth harmonic is positive. -/
theorem four_nonneg (h0 : ∀ v, x v ≠ 0) : 0 ≤ ∑ A ∈ T, ∑ B ∈ T, JB (leg 2) x A B := by
  have h := ExceptionalTurn.ordered_nonneg (T := T) (N := {2}) (a := fun _ => 1) (fun _ _ => zero_le_one) h0
  have e : ker {2} (fun _ => 1) = leg 2 := by ext t; simp [ker]
  rwa [e] at h

theorem JB_diag (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) {B : Finset V} (hB : B ∈ T) : JB kap x B B = 11 / 4 := by
  rw [ExceptionalTurn.JB_self h0 hT hB]
  exact ((equalityCase 1 (one_mem _)).2).2 ⟨0, 0, by simp⟩

/-- **(5) with its exact error**: half the sum of the fourth harmonic. -/
theorem five_exact (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) :
    (∑ q ∈ T.offDiag, (11 / 4 - JB kap x q.1 q.2)) / 2 + (∑ A ∈ T, ∑ B ∈ T, JB (leg 2) x A B) / 2 =
      11 / 4 * (T.card : ℝ) ^ 2 / 2 + 5 * EE x T / 4 := by
  have h3 : (T.offDiag.card : ℝ) = (T.card : ℝ) ^ 2 - T.card := by
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  have e : ∑ B ∈ T, ∑ C ∈ T, JB kap x B C = ∑ B ∈ T, JB kap x B B + ∑ p ∈ T.offDiag, JB kap x p.1 p.2 := by
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
      Finset.sum_diag]
  rw [Finset.sum_congr rfl fun B hB => JB_diag h0 hT hB, Finset.sum_const, nsmul_eq_mul] at e
  simp only [JB_kap, Finset.sum_sub_distrib, ← Finset.mul_sum] at e
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h3, EE_eq h0]
  simp only [JB_kap, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

theorem inequalityFive : InequalityFive := by
  intro V x T h0 hT
  have := five_exact h0 hT
  have := four_nonneg (T := T) h0
  linarith

end NegativeSixth
