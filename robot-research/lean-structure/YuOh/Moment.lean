import YuOh.Statement
import Mathlib.Algebra.Order.Chebyshev

/-! The moment inequality and dependent unit vectors with small inner products. -/

open scoped InnerProductSpace

namespace YuOh

open TriangleRules Interval

/-- The double sum of squares is the sum of the squares of the entries of `∑ w u uᵀ`. -/
theorem sum_entries {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {κ ι : Type*} [Fintype κ] [Fintype ι] (b : OrthonormalBasis κ ℝ F) (u : ι → F) (w : ι → ℝ) :
    ∑ i, ∑ j, w i * w j * ⟪u i, u j⟫_ℝ ^ 2 =
      ∑ k, ∑ l, (∑ i, w i * (⟪u i, b k⟫_ℝ * ⟪u i, b l⟫_ℝ)) ^ 2 := by
  have h : ∀ i j, w i * w j * ⟪u i, u j⟫_ℝ ^ 2 = ∑ k, ∑ l,
      (w i * (⟪u i, b k⟫_ℝ * ⟪u i, b l⟫_ℝ)) * (w j * (⟪u j, b k⟫_ℝ * ⟪u j, b l⟫_ℝ)) := by
    intro i j
    rw [← b.sum_inner_mul_inner (u i) (u j), sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_comm (u j) (b k), real_inner_comm (u j) (b l)]; ring
  simp_rw [h, sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]

theorem moment : Moment := by
  intro F _ _ _ ι _ x w h0
  let b := stdOrthonormalBasis ℝ F
  simp_rw [csq_hat]
  rw [sum_entries b]
  have ht : ∑ i, w i = ∑ k, ∑ i, w i * (⟪hat (x i), b k⟫_ℝ * ⟪hat (x i), b k⟫_ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := b.sum_inner_mul_inner (hat (x i)) (hat (x i))
    rw [real_inner_self_eq_norm_sq, hat_norm (h0 i)] at this
    rw [← Finset.mul_sum]
    simp_rw [real_inner_comm (hat (x i)) (b _)] at this ⊢
    rw [this]; ring
  rw [ht]
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
  exact Finset.single_le_sum (f := fun l => (∑ i, w i * (⟪hat (x i), b k⟫_ℝ * ⟪hat (x i), b l⟫_ℝ)) ^ 2)
    (fun l _ => sq_nonneg _) (Finset.mem_univ k)

theorem simplex : Simplex := by
  intro F _ _ n t ht hd hg
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hd
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |c i|) ⟨i₀, Finset.mem_univ _⟩
  set m := |c i| with hm
  have hm0 : 0 < m := (abs_pos.2 hi₀).trans_le (hi i₀ (Finset.mem_univ _))
  have hle : ∀ k, |c k| ≤ m := fun k => hi k (Finset.mem_univ _)
  have low : ∀ j k, j ≠ k → -(m * |c k|) ≤ c j * c k * ⟪t j, t k⟫_ℝ * (n - 1) := by
    intro j k hjk
    have h1 : |c j * c k * ⟪t j, t k⟫_ℝ * (n - 1)| ≤ m * |c k| := by
      have hn : (0 : ℝ) ≤ n - 1 := by
        have : 1 ≤ n := by have := i.2; omega
        have : (1 : ℝ) ≤ n := by exact_mod_cast this
        linarith
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hn, mul_assoc]
      calc |c j| * |c k| * (|⟪t j, t k⟫_ℝ| * (n - 1)) ≤ |c j| * |c k| * 1 :=
            mul_le_mul_of_nonneg_left (hg j k hjk) (by positivity)
        _ ≤ m * |c k| := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (hle j) (abs_nonneg _)
    exact (abs_le.1 h1).1
  have key : ∀ j, |c j| = m → ∀ k, k ≠ j →
      c j * c k * ⟪t j, t k⟫_ℝ * (n - 1) = -(m * m) := by
    intro j hj
    have hz : ∑ k ∈ Finset.univ.erase j, (c j * c k * ⟪t j, t k⟫_ℝ * (n - 1) + m * m) = 0 := by
      have h0 : ∑ k, c k * ⟪t j, t k⟫_ℝ = 0 := by
        have := congrArg (fun v => ⟪t j, v⟫_ℝ) hc
        simpa [inner_sum, real_inner_smul_right] using this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), real_inner_self_eq_norm_sq, ht] at h0
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by have := j.2; omega)]
      have h2 : ∑ k ∈ Finset.univ.erase j, c j * c k * ⟪t j, t k⟫_ℝ * (n - 1) =
          c j * (n - 1) * ∑ k ∈ Finset.univ.erase j, c k * ⟪t j, t k⟫_ℝ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      have h3 : ∑ k ∈ Finset.univ.erase j, c k * ⟪t j, t k⟫_ℝ = -c j := by linarith
      have h4 : c j * c j = m * m := by rw [← hj, abs_mul_abs_self]
      rw [h2, h3]; push_cast; linear_combination (-(n - 1) : ℝ) * h4
    intro k hk
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k hk => ?_)).1 hz k
      (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩)
    · linarith
    · have h1 := low j k (Finset.ne_of_mem_erase hk).symm
      nlinarith [mul_le_mul_of_nonneg_left (hle k) hm0.le]
  have all : ∀ k, |c k| = m := by
    intro k
    by_cases hk : k = i
    · rw [hk]
    · have h1 := low i k (Ne.symm hk)
      rw [key i rfl k hk] at h1
      exact le_antisymm (hle k) (le_of_mul_le_mul_left (by linarith) hm0)
  refine ⟨fun k => c k / m, fun k => ?_, fun j k hjk => ?_⟩
  · rcases (abs_eq hm0.le).1 (all k) with h | h
    · left; show c k / m = 1; rw [h, div_self hm0.ne']
    · right; show c k / m = -1; rw [h, neg_div, div_self hm0.ne']
  · rw [real_inner_smul_left, real_inner_smul_right]
    have := key j (all j) k hjk.symm
    field_simp
    linarith

/-- Four nonzero vectors of space with all `cos² ≤ 1/9`. -/
theorem dependent (t : Fin 4 → E) : ¬LinearIndependent ℝ t := fun h => by
  have := h.fintype_card_le_finrank
  simp at this

end YuOh
