import ExceptionalTurn.Contacts

/-!
# The reward of 057v is an admissible summand (4)

The rule: `w(s)` over the sum of `w` over all three exceptional entries, whether they are active or not ("which can only
reduce the reward").
-/

open scoped InnerProductSpace
open Matrix TriangleRules Classical

namespace ExceptionalTurn

open Turns

variable {R : Mat}

/-- The rule. -/
noncomputable def qE (w : ℝ → ℝ) (R : Mat) (i j : Fin 3) : ℝ :=
  if Active R i j then w |R i j| / ∑ π : Equiv.Perm (Fin 3) with Exc R π, ∑ k, w |R k (π k)| else 0

theorem exc_transpose (π : Equiv.Perm (Fin 3)) : Exc Rᵀ π ↔ Exc R π.symm := by
  unfold Exc
  rw [det_transpose, Equiv.Perm.sign_symm, ← Equiv.prod_comp π (fun i => R i (π.symm i))]
  simp

theorem rule_qE {w : ℝ → ℝ} (hw : ∀ s, 0 ≤ w s) : Rule (qE w) where
  nonneg R _ i j := by
    unfold qE; split_ifs
    · exact div_nonneg (hw _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw _)
    · exact le_rfl
  supp R _ i j h := by by_contra h'; exact h (ite_eq_right h')
  sign R _ α β hα hβ i j := by
    have h : ∀ k l, |sgn α β R k l| = |R k l| := abs_sgn hα hβ
    change qE w (sgn α β R) i j = _
    unfold qE; simp only [active_congr h, h, exc_sgn hα hβ]
  perm R _ e f i j := by
    have s : ∑ π : Equiv.Perm (Fin 3) with Exc (R.submatrix e f) π, ∑ k, w |R.submatrix e f k (π k)| =
        ∑ π : Equiv.Perm (Fin 3) with Exc R π, ∑ k, w |R k (π k)| := by
      refine Finset.sum_bij' (fun π _ => e.symm.trans (π.trans f)) (fun π _ => e.trans (π.trans f.symm)) ?_ ?_ ?_ ?_ ?_
      · intro π h; rw [Finset.mem_filter] at h ⊢; exact ⟨Finset.mem_univ _, (exc_perm e f π).1 h.2⟩
      · intro π h; rw [Finset.mem_filter] at h ⊢
        refine ⟨Finset.mem_univ _, (exc_perm e f _).2 ?_⟩
        convert h.2 using 1; ext; simp
      · intro π _; ext; simp
      · intro π _; ext; simp
      · intro π _
        rw [← Equiv.sum_comp e (fun k => w |R k ((e.symm.trans (π.trans f)) k)|)]
        simp
    unfold qE; rw [s]; simp only [active_perm]; rfl
  transpose R _ i j := by
    have s : ∑ π : Equiv.Perm (Fin 3) with Exc Rᵀ π, ∑ k, w |Rᵀ k (π k)| =
        ∑ π : Equiv.Perm (Fin 3) with Exc R π, ∑ k, w |R k (π k)| := by
      refine Finset.sum_bij' (fun π _ => π.symm) (fun π _ => π.symm) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
      · intro π h; rw [Finset.mem_filter] at h ⊢; exact ⟨Finset.mem_univ _, (exc_transpose π).1 h.2⟩
      · intro π h; rw [Finset.mem_filter] at h ⊢; exact ⟨Finset.mem_univ _, (exc_transpose _).2 h.2⟩
      · intro π _
        rw [← Equiv.sum_comp π (fun k => w |R k (π.symm k)|)]
        simp
    unfold qE; rw [s]; simp only [active_transpose]; rfl

theorem sub_qE {w : ℝ → ℝ} (hw : ∀ s, 0 ≤ w s) : Sub (qE w) := by
  intro R hR
  by_cases h : ∃ i j, Active R i j
  · obtain ⟨i, j, h⟩ := h
    obtain ⟨-, π, -, h2⟩ := exc_of_active hR h
    have e : (Finset.univ.filter fun ρ : Equiv.Perm (Fin 3) => Exc R ρ) = {π} := by ext ρ; simp [h2]
    have on : ∀ k l, qE w R k l ≠ 0 → l = π k := by
      intro k l hk
      obtain ⟨-, ρ, h3, h4⟩ := exc_of_active hR ((rule_qE hw).supp R hR k l hk)
      rw [← h3, (h2 ρ).1 ((h4 ρ).2 rfl)]
    rw [sum_perm on]
    calc ∑ k, qE w R k (π k) ≤ ∑ k, w |R k (π k)| / ∑ k, w |R k (π k)| := by
          refine Finset.sum_le_sum fun k _ => ?_
          unfold qE; rw [e, Finset.sum_singleton]
          split_ifs
          · exact le_rfl
          · exact div_nonneg (hw _) (Finset.sum_nonneg fun _ _ => hw _)
      _ ≤ 1 := by rw [← Finset.sum_div]; exact div_self_le_one _
  · push Not at h
    have : ∀ k l, qE w R k l = 0 := fun k l => ite_eq_right (h k l)
    simp [this]

/-! ### The value at the matrices `R₊`, `R₋` -/

theorem nf_Rmat {s t u ε : ℝ} (he : ε = 1 ∨ ε = -1) (s0 : 0 < s) (t0 : 0 < t) (t1 : t ≤ 1) (u0 : 0 < u) (u1 : u ≤ 1)
    (h : s < t * u) : NF (Rmat ε s t u) s t u (√(1 - s ^ 2) / √(1 + t ^ 2)) (√(1 - s ^ 2) / √(1 + u ^ 2))
      (1 / (√(1 + t ^ 2) * √(1 + u ^ 2))) ε := by
  have hs : s < 1 := h.trans_le (mul_le_one₀ t1 u0.le u1)
  have hN : 0 < 1 - s ^ 2 := by nlinarith
  have a0 : 0 < √(1 + t ^ 2) := by positivity
  have c0 : 0 < √(1 + u ^ 2) := by positivity
  have r0 : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 hN
  have a2 := Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)
  have c2 := Real.sq_sqrt (by positivity : 0 ≤ 1 + u ^ 2)
  have r2 := Real.sq_sqrt hN.le
  have e2 : ε ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  refine ⟨s0, t0, u0, t1, u1, h, by positivity, by positivity, by positivity, he, ?_, ?_, ?_, ?_, rfl, rfl, ?_, rfl, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [div_pow, a2, r2]; field_simp
  · rw [div_pow, c2, r2]; field_simp
  · field_simp; exact r2.symm
  · have q : (Rmat ε s t u).det * (√(1 + t ^ 2) ^ 2 * √(1 + u ^ 2) ^ 2) = -ε * (√(1 + t ^ 2) ^ 2 * √(1 + u ^ 2) ^ 2) := by
      rw [det_fin_three]
      simp only [Rmat, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val, cons_val_fin_one]
      field_simp
      rw [r2, a2, c2]
      linear_combination (0 : ℝ) * e2
    exact mul_right_cancel₀ (by positivity) q
  · change √(1 - s ^ 2) * t / √(1 + t ^ 2) = _; ring
  · change √(1 - s ^ 2) * u / √(1 + u ^ 2) = _; ring
  · change (ε * t * u - s) / _ = _; ring
  · change (-(s * t) - ε * u) / _ = _; ring
  · change (-(s * u) - ε * t) / _ = _; ring
  · change (ε - s * t * u) / _ = _; ring

theorem NF.active {S : Mat} {s t u b d k ε : ℝ} (h : NF S s t u b d k ε) (hS : S = Rmat ε s t u) : Active S 0 0 := by
  subst hS
  have w : Weight gInd := weight_ind.1
  by_contra hn
  have h1 : rowR (Rmat ε s t u) 0 0 = t := by
    have : ratio (Rmat ε s t u 0 1) (Rmat ε s t u 0 2) = t := by
      have t0 := h.t0; have b0 := h.b0
      rw [h.e01, h.e02, ratio_of_le, abs_mul, abs_of_pos t0, abs_of_pos b0]
      · field_simp
      · rw [abs_mul, abs_of_pos t0]; exact mul_le_of_le_one_left (abs_nonneg _) h.t1
    exact this
  have h2 : colR (Rmat ε s t u) 0 0 = u := by
    have : ratio (Rmat ε s t u 1 0) (Rmat ε s t u 2 0) = u := by
      have t0 := h.u0; have b0 := h.d0
      rw [h.e10, h.e20, ratio_of_le, abs_mul, abs_of_pos t0, abs_of_pos b0]
      · field_simp
      · rw [abs_mul, abs_of_pos t0]; exact mul_le_of_le_one_left (abs_nonneg _) h.u1
    exact this
  exact hn (active_iff.2 (by rw [h1, h2, h.e00, abs_of_pos h.s0]; exact ⟨h.s0, h.lt⟩))

theorem w5_nonneg (v : ℝ) : 0 ≤ w5 v := le_max_left _ _

/-- **The reward is the summand (4)** of the rule, with `Z = D₀`. -/
theorem summand_qE {V : Type} {x : V → E} {p : Turn V} (s0 : 0 < sT x p) (t0 : 0 < tT x p) (t1 : tT x p ≤ 1)
    (u0 : 0 < uT x p) (u1 : uT x p ≤ 1) (h : sT x p < tT x p * uT x p)
    (hO : ∀ ε, ε = 1 ∨ ε = -1 → Orth (Rmat ε (sT x p) (tT x p) (uT x p))) :
    summand (ker {2} fun _ => 1) (qE w5) (21 / 4) x p = rew (sT x p) (tT x p) (uT x p) := by
  have key : ∀ ε, ε = 1 ∨ ε = -1 → ∀ i j k l : Fin 3,
      (if ε = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 1 2) i = j →
      (if ε = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 1 2) k = l → i = 1 → k = 2 →
      qE w5 (Rmat ε (sT x p) (tT x p) (uT x p)) 0 0 * (21 / 4 - JK (ker {2} fun _ => 1) (Rmat ε (sT x p) (tT x p) (uT x p))) =
        rew1 (Rmat ε (sT x p) (tT x p) (uT x p)) (sT x p) i j k l := by
    intro ε he i j k l hij hkl hi hk
    have nf := nf_Rmat he s0 t0 t1 u0 u1 h
    have p0 : (if ε = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 1 2) 0 = 0 := by split_ifs <;> decide
    have e : (Finset.univ.filter fun ρ : Equiv.Perm (Fin 3) => Exc (Rmat ε (sT x p) (tT x p) (uT x p)) ρ) =
        {if ε = 1 then (1 : Equiv.Perm (Fin 3)) else Equiv.swap 1 2} := by ext ρ; simp [nf.exc]
    rw [JK_four (hO ε he), rew1, qE, ite_eq_left (nf.active rfl), e, Finset.sum_singleton, Fin.sum_univ_three, p0, nf.e00,
      abs_of_pos s0]
    subst hi hk
    rw [hij, hkl]
  unfold summand rew
  rw [ite_eq_left h, key 1 (Or.inl rfl) 1 1 2 2 (by simp) (by simp) rfl rfl,
    key (-1) (Or.inr rfl) 1 2 2 1 (by rw [ite_eq_right (by norm_num)]; decide) (by rw [ite_eq_right (by norm_num)]; decide) rfl rfl]

/-- `R₊`, `R₋` are orthogonal. -/
theorem orth_Rmat {s t u ε : ℝ} (he : ε = 1 ∨ ε = -1) (s1 : s ^ 2 ≤ 1) : Orth (Rmat ε s t u) := by
  have hr := Real.sq_sqrt (sub_nonneg.2 s1)
  have e2 : ε ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have hA : (√(1 + t ^ 2))⁻¹ ^ 2 * (1 + t ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]; exact inv_mul_cancel₀ (by positivity)
  have hC : (√(1 + u ^ 2))⁻¹ ^ 2 * (1 + u ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]; exact inv_mul_cancel₀ (by positivity)
  have e : Rmat ε s t u = !![s, √(1 - s ^ 2) * (√(1 + t ^ 2))⁻¹, √(1 - s ^ 2) * t * (√(1 + t ^ 2))⁻¹;
      √(1 - s ^ 2) * (√(1 + u ^ 2))⁻¹, (ε * t * u - s) * ((√(1 + t ^ 2))⁻¹ * (√(1 + u ^ 2))⁻¹),
        (-(s * t) - ε * u) * ((√(1 + t ^ 2))⁻¹ * (√(1 + u ^ 2))⁻¹);
      √(1 - s ^ 2) * u * (√(1 + u ^ 2))⁻¹, (-(s * u) - ε * t) * ((√(1 + t ^ 2))⁻¹ * (√(1 + u ^ 2))⁻¹),
        (ε - s * t * u) * ((√(1 + t ^ 2))⁻¹ * (√(1 + u ^ 2))⁻¹)] := by
    unfold Rmat; simp only [div_eq_mul_inv, mul_inv]
  rw [Orth, mem_orthogonalGroup_iff, e]
  generalize √(1 - s ^ 2) = r at *
  generalize (√(1 + t ^ 2))⁻¹ = A at *
  generalize (√(1 + u ^ 2))⁻¹ = C at *
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]
  · linear_combination r ^ 2 * hA + hr
  · linear_combination (-(r * C * s)) * hA
  · linear_combination (-(r * C * s * u)) * hA
  · linear_combination (-(r * C * s)) * hA
  · linear_combination C ^ 2 * (ε ^ 2 * u ^ 2 + s ^ 2) * hA + C ^ 2 * hr + C ^ 2 * u ^ 2 * e2 + hC
  · linear_combination u * C ^ 2 * (s ^ 2 - ε ^ 2) * hA + u * C ^ 2 * hr - u * C ^ 2 * e2
  · linear_combination (-(r * C * s * u)) * hA
  · linear_combination u * C ^ 2 * (s ^ 2 - ε ^ 2) * hA + u * C ^ 2 * hr - u * C ^ 2 * e2
  · linear_combination C ^ 2 * (s ^ 2 * u ^ 2 + ε ^ 2) * hA + C ^ 2 * u ^ 2 * hr + C ^ 2 * e2 + hC

end ExceptionalTurn
