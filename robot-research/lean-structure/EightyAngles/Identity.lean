import EightyAngles.Statement

/-! # Identity (2) of 077c, for any number of rays -/

open Matrix
open Classical

namespace EightyAngles

/-! ### Vectors -/

theorem bac (a b c : Fin 3 → ℝ) : a ⨯₃ (b ⨯₃ c) = (a ⬝ᵥ c) • b - (a ⬝ᵥ b) • c := by
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

theorem cross_swap (a b : Fin 3 → ℝ) : a ⨯₃ b = -(b ⨯₃ a) := by
  ext i; fin_cases i <;> simp [cross_apply] <;> ring

theorem eq_zero_of_dot_self {a : Fin 3 → ℝ} (h : a ⬝ᵥ a = 0) : a = 0 := by
  simp only [dotProduct, Fin.sum_univ_three] at h
  have h0 : a 0 = 0 := by nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]
  have h1 : a 1 = 0 := by nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]
  have h2 : a 2 = 0 := by nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]
  ext i; fin_cases i <;> simpa

/-- A vector parallel to two vectors that are not parallel is zero. -/
theorem eq_zero_of_cross {a b q : Fin 3 → ℝ} (h1 : q ⨯₃ a = 0) (h2 : q ⨯₃ b = 0) (hab : a ⨯₃ b ≠ 0) : q = 0 := by
  by_contra hq
  have hqq : q ⬝ᵥ q ≠ 0 := fun h => hq (eq_zero_of_dot_self h)
  have e1 := bac q q a
  have e2 := bac q q b
  have h0 : q ⨯₃ (0 : Fin 3 → ℝ) = 0 := by simp
  rw [h1, h0] at e1
  rw [h2, h0] at e2
  have ea : a = ((q ⬝ᵥ a) / (q ⬝ᵥ q)) • q := by
    have : (q ⬝ᵥ q) • a = (q ⬝ᵥ a) • q := (sub_eq_zero.1 e1.symm).symm
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hqq, one_smul]
  have eb : b = ((q ⬝ᵥ b) / (q ⬝ᵥ q)) • q := by
    have : (q ⬝ᵥ q) • b = (q ⬝ᵥ b) • q := (sub_eq_zero.1 e2.symm).symm
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hqq, one_smul]
  apply hab
  rw [ea, eb]
  simp [cross_self]

variable {V : Type} [Fintype V] {x : V → Fin 3 → ℝ}

/-- **The common perpendicular of two different rays is unique.** -/
theorem common_unique (hd : Distinct x) {y z w w' : V} (hyz : y ≠ z) (h1 : (perp x).Adj w y) (h2 : (perp x).Adj w z)
    (h3 : (perp x).Adj w' y) (h4 : (perp x).Adj w' z) : w = w' := by
  by_contra hne
  refine hd y z hyz (eq_zero_of_cross (a := x w) (b := x w') ?_ ?_ (hd w w' hne))
  · rw [cross_swap, bac, h1.2, h2.2]; simp
  · rw [cross_swap, bac, h3.2, h4.2]; simp

/-! ### The Frobenius inner product -/

theorem frob_add_left (A B C : Matrix (Fin 3) (Fin 3) ℝ) : frob (A + B) C = frob A C + frob B C := by
  simp [frob, add_mul, trace_add]

theorem frob_sub_left (A B C : Matrix (Fin 3) (Fin 3) ℝ) : frob (A - B) C = frob A C - frob B C := by
  simp [frob, sub_mul, trace_sub]

theorem frob_smul_left (c : ℝ) (A C : Matrix (Fin 3) (Fin 3) ℝ) : frob (c • A) C = c * frob A C := by
  simp [frob, trace_smul]

theorem frob_comm (A B : Matrix (Fin 3) (Fin 3) ℝ) : frob A B = frob B A := by
  unfold frob
  rw [← trace_transpose, transpose_mul, transpose_transpose]

theorem frob_sub_right (A B C : Matrix (Fin 3) (Fin 3) ℝ) : frob C (A - B) = frob C A - frob C B := by
  rw [frob_comm, frob_sub_left, frob_comm A, frob_comm B]

theorem frob_smul_right (c : ℝ) (A C : Matrix (Fin 3) (Fin 3) ℝ) : frob C (c • A) = c * frob C A := by
  rw [frob_comm, frob_smul_left, frob_comm]

theorem frob_sum_left {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    frob (∑ i ∈ s, A i) C = ∑ i ∈ s, frob (A i) C := by
  simp [frob, Finset.sum_mul, trace_sum]

theorem frob_sum_right {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    frob C (∑ i ∈ s, A i) = ∑ i ∈ s, frob C (A i) := by
  rw [frob_comm, frob_sum_left]
  exact Finset.sum_congr rfl fun i _ => frob_comm _ _

theorem frob_P_P (a b : Fin 3 → ℝ) : frob (P a) (P b) = (a ⬝ᵥ b) ^ 2 := by
  simp [frob, P, vecMulVec, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, dotProduct]; ring

theorem frob_P_one (a : Fin 3 → ℝ) : frob (P a) 1 = a ⬝ᵥ a := by
  simp [frob, P, vecMulVec, Matrix.trace, Fin.sum_univ_three, dotProduct]

theorem frob_one_one : frob (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 = 3 := by
  simp [frob, Matrix.trace, Fin.sum_univ_three]

theorem frob_self_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frob A A := by
  simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

/-! ### The matrices at one ray -/

theorem frob_Sat_Sat (x : V → Fin 3 → ℝ) (v : V) :
    frob (Sat x v) (Sat x v) = ∑ y ∈ nb x v, ∑ z ∈ nb x v, (x y ⬝ᵥ x z) ^ 2 := by
  unfold Sat
  rw [frob_sum_left]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [frob_sum_right]
  exact Finset.sum_congr rfl fun z _ => frob_P_P _ _

/-- `‖V_v‖² = tr(S_v²) - d_v²/2`. -/
theorem frob_Vat (hu : UnitRays x) (v : V) :
    frob (Vat x v) (Vat x v) = frob (Sat x v) (Sat x v) - (deg x v : ℝ) ^ 2 / 2 := by
  have h1 : frob (Sat x v) (1 - P (x v)) = deg x v := by
    unfold Sat
    rw [frob_sum_left]
    have : ∀ y ∈ nb x v, frob (P (x y)) (1 - P (x v)) = 1 := by
      intro y hy
      have hy' : (perp x).Adj v y := (Finset.mem_filter.1 hy).2
      rw [frob_sub_right, frob_P_one, frob_P_P, hu y, dotProduct_comm, hy'.2]; norm_num
    rw [Finset.sum_congr rfl this]
    simp [deg]
  have h2 : frob (1 - P (x v)) (1 - P (x v)) = 2 := by
    rw [frob_sub_left, frob_sub_right, frob_sub_right, frob_one_one, frob_comm 1 (P (x v)), frob_P_one, frob_P_P,
      hu v]
    norm_num
  unfold Vat
  rw [frob_sub_left, frob_sub_right, frob_sub_right, frob_smul_right, frob_smul_left, frob_smul_left,
    frob_smul_right, frob_comm (1 - P (x v)) (Sat x v), h1, h2]
  ring

/-! ### Counting common perpendiculars -/

/-- The common perpendiculars of `y` and `z`. -/
noncomputable def common (x : V → Fin 3 → ℝ) (y z : V) : Finset V :=
  Finset.univ.filter fun w => (perp x).Adj w y ∧ (perp x).Adj w z

theorem swap_sum (x : V → Fin 3 → ℝ) (g : V → V → ℝ) :
    ∑ v, ∑ y ∈ nb x v, ∑ z ∈ nb x v, g y z = ∑ y, ∑ z, ((common x y z).card : ℝ) * g y z := by
  have e1 : ∀ v, ∑ y ∈ nb x v, ∑ z ∈ nb x v, g y z =
      ∑ y, ∑ z, if (perp x).Adj v y ∧ (perp x).Adj v z then g y z else 0 := by
    intro v
    unfold nb
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_filter]
    by_cases h : (perp x).Adj v y
    · simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem common_self (x : V → Fin 3 → ℝ) (y : V) : (common x y y).card = deg x y := by
  unfold common deg nb
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem common_ne (hd : Distinct x) {y z : V} (hyz : y ≠ z) :
    ((common x y z).card : ℝ) = if Remote x y z then 0 else 1 := by
  by_cases h : ∃ w, (perp x).Adj w y ∧ (perp x).Adj w z
  · have hr : ¬Remote x y z := fun r => r.2 h
    rw [if_neg hr]
    obtain ⟨w, h1, h2⟩ := h
    have : common x y z = {w} := by
      ext w'
      simp only [common, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h' => common_unique hd hyz h'.1 h'.2 h1 h2, fun e => e ▸ ⟨h1, h2⟩⟩
    rw [this]; simp
  · have hr : Remote x y z := ⟨hyz, h⟩
    rw [if_pos hr]
    have : common x y z = ∅ := by
      ext w'
      simp only [common, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun h' => h ⟨w', h'⟩
    rw [this]; simp

/-- The handshake: the degrees add up to twice the number of right angles. -/
theorem sum_deg (x : V → Fin 3 → ℝ) : ∑ v, deg x v = 2 * numPerp x := by
  unfold numPerp
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold deg nb
  congr 1
  ext w
  simp

theorem frob_S_S (x : V → Fin 3 → ℝ) : frob (S x) (S x) = ∑ y, ∑ z, (x y ⬝ᵥ x z) ^ 2 := by
  unfold S
  rw [frob_sum_left]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [frob_sum_right]
  exact Finset.sum_congr rfl fun z _ => frob_P_P _ _

theorem identity_two : IdentityTwo := by
  intro V _ x hu hd
  have hV : ∑ v, frob (Vat x v) (Vat x v) =
      ∑ y, ∑ z, ((common x y z).card : ℝ) * (x y ⬝ᵥ x z) ^ 2 - (1 / 2) * ∑ v, (deg x v : ℝ) ^ 2 := by
    rw [← swap_sum x fun y z => (x y ⬝ᵥ x z) ^ 2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [frob_Vat hu, frob_Sat_Sat]; ring
  have key : ∀ y, ∑ z, (((common x y z).card : ℝ) * (x y ⬝ᵥ x z) ^ 2 +
      if Remote x y z then (x y ⬝ᵥ x z) ^ 2 else 0) = ∑ z, (x y ⬝ᵥ x z) ^ 2 + ((deg x y : ℝ) - 1) := by
    intro y
    have : ∀ z, (((common x y z).card : ℝ) * (x y ⬝ᵥ x z) ^ 2 + if Remote x y z then (x y ⬝ᵥ x z) ^ 2 else 0) =
        (x y ⬝ᵥ x z) ^ 2 + if y = z then ((deg x y : ℝ) - 1) else 0 := by
      intro z
      by_cases hyz : y = z
      · subst hyz
        have hr : ¬Remote x y y := fun r => r.1 rfl
        rw [if_neg hr, if_pos rfl, common_self, hu y]; ring
      · rw [common_ne hd hyz, if_neg hyz]
        by_cases hr : Remote x y z
        · rw [if_pos hr, if_pos hr]; ring
        · rw [if_neg hr, if_neg hr]; ring
    rw [Finset.sum_congr rfl fun z _ => this z, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  have hs : (∑ v, (deg x v : ℝ)) = 2 * (numPerp x : ℝ) := by exact_mod_cast sum_deg x
  have tot : ∑ y, ∑ z, ((common x y z).card : ℝ) * (x y ⬝ᵥ x z) ^ 2 + remoteSum x =
      frob (S x) (S x) + 2 * (numPerp x : ℝ) - Fintype.card V := by
    unfold remoteSum
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun y _ => (Finset.sum_add_distrib).symm,
      Finset.sum_congr rfl fun y _ => key y, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, frob_S_S]
    simp
    ring
  rw [hV]
  linarith

end EightyAngles
