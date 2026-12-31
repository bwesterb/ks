import ManyInOneCap.Floor

/-! # The two bounds for the variance  -/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules OneMistake Islands OverlapIslands
open StarBases (sh c45 cap un norm_un)

namespace ManyInOneCap

variable {ι : Type} [Fintype ι]

/-! ### From above -/

theorem varUpper : VarUpper := by
  intro ι _ x hx k m h
  let A : ι ⊕ (ι × ι) → Set E := Sum.elim (fun i => cap (x i)) fun q => cap (x q.1) ∩ cap (x q.2)
  let c : ι ⊕ (ι × ι) → ℝ := Sum.elim (fun _ => (m : ℝ) + k) fun _ => -1
  have key := avg Finset.univ c A ?_ ((m : ℝ) * k) ?_
  · simp only [c, A, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, StarBases.sh_cap (hx _),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at key
    unfold var second
    set W : ℝ := ((Fintype.card ι : ℕ) : ℝ)
    linarith
  · rintro (i | q) _
    exacts [StarBases.measurableSet_cap _, (StarBases.measurableSet_cap _).inter (StarBases.measurableSet_cap _)]
  · intro p hp
    simp only [c, A, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, inter_indicator_one, Pi.mul_apply,
      ← Finset.mul_sum, ← Finset.sum_mul, ← count_eq]
    obtain ⟨h1, h2⟩ := h p hp
    have h1' : (k:ℝ) ≤ count x p := by exact_mod_cast h1
    have h2' : (count x p : ℝ) ≤ m := by exact_mod_cast h2
    nlinarith [mul_nonneg (sub_nonneg.2 h2') (sub_nonneg.2 h1')]

/-- `second x` is the mean of `Y²`, and `W ρ` the mean of `Y`, over the ball (the same as over the sphere, because `Y` depends
on the direction only). -/
theorem mean_sq (x : ι → E) (hx : ∀ i, x i ≠ 0) :
    (∫ p, (count x p : ℝ) ∂TenBases.ballMeasure) / (4 / 3 * Real.pi) = Fintype.card ι * (1 - c45) ∧
    (∫ p, (count x p : ℝ) ^ 2 ∂TenBases.ballMeasure) / (4 / 3 * Real.pi) = second x := by
  have i1 : ∀ i, Integrable ((cap (x i)).indicator (1 : E → ℝ)) TenBases.ballMeasure := fun i =>
    (integrable_const (1:ℝ)).indicator (StarBases.measurableSet_cap _)
  have i2 : ∀ i j, Integrable ((cap (x i) ∩ cap (x j)).indicator (1 : E → ℝ)) TenBases.ballMeasure := fun i j =>
    (integrable_const (1:ℝ)).indicator ((StarBases.measurableSet_cap _).inter (StarBases.measurableSet_cap _))
  constructor
  · simp only [count_eq]
    rw [integral_finsetSum _ fun i _ => i1 i, Finset.sum_div]
    simp only [integral_indicator_one (StarBases.measurableSet_cap _)]
    have : ∀ i, TenBases.ballMeasure.real (cap (x i)) / (4 / 3 * Real.pi) = 1 - c45 := fun i => StarBases.sh_cap (hx i)
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · have e : ∀ p, (count x p : ℝ) ^ 2 = ∑ i, ∑ j, (cap (x i) ∩ cap (x j)).indicator (1 : E → ℝ) p := fun p => by
      rw [count_eq, sq, Finset.sum_mul_sum]
      simp only [inter_indicator_one, Pi.mul_apply]
    simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j, Finset.sum_div]
    unfold second
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => i2 i j, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_one ((StarBases.measurableSet_cap _).inter (StarBases.measurableSet_cap _))]; rfl

/-! ### From below -/

lemma leg_rec27 : ∀ m ≤ 27, (∀ i < m, (leg m).getD (i + 1) 0 * ((2 * i + 2) * (2 * i + 1)) +
    (leg m).getD i 0 * (2 * (m - i) * (2 * m + 2 * i + 1)) = 0) ∧ 0 < (leg m).getD m 0 := by
  simp only [← legf_eq]; decide +kernel

/-- `∑∑ P_{2m}(x · y) ≥ 0`, degrees up to 54. -/
lemma P_psd {m : ℕ} (hm : m ≤ 27) (y : ι → E) (hy : ∀ i, ‖y i‖ = 1) : 0 ≤ ∑ a, ∑ b, P m (⟪y a, y b⟫_ℝ ^ 2) := by
  obtain ⟨h1, h2⟩ := leg_rec27 m hm
  have := legendre_psd (m := m) (q := fun i => ((leg m).getD i 0 : ℝ)) (fun i hi => by
    have := h1 i hi; beta_reduce; exact_mod_cast this)
    (by exact_mod_cast h2) Finset.univ (fun _ => 1) y fun i _ => hy i
  have l : (leg m).length = m + 1 := by simp [leg]
  unfold P
  simp only [← Finset.sum_div]
  refine div_nonneg ?_ (by positivity)
  simp only [pe_sum, l, ← pow_mul]
  simpa using this

lemma sum_psd (L : List (ℕ × ℤ)) (hL : ∀ t ∈ L, t.1 ≤ 27 ∧ 0 ≤ t.2) (y : ι → E) (hy : ∀ i, ‖y i‖ = 1) :
    0 ≤ ∑ a, ∑ b, (L.map fun t => (t.2 : ℝ) * P t.1 (⟪y a, y b⟫_ℝ ^ 2)).sum := by
  induction L with
  | nil => simp
  | cons t L ih =>
    obtain ⟨h1, h2⟩ := hL t List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_nonneg (mul_nonneg (by exact_mod_cast h2) (P_psd h1 y hy)) (ih fun u hu => hL u (List.mem_cons_of_mem _ hu))

theorem varLower : VarLower := by
  intro c hc ι _ x hx
  let y : ι → E := fun i => un (x i)
  have hy : ∀ i, ‖y i‖ = 1 := fun i => norm_un (hx i)
  have e0 : ∀ i j, sh (cap (x i) ∩ cap (x j)) = sh (cap (y i) ∩ cap (y j)) := fun i j => by
    simp only [y]; rw [StarBases.cap_un (hx i), StarBases.cap_un (hx j)]
  have g : ∀ i j, c.Q (⟪y i, y j⟫_ℝ ^ 2) + (if (i, j) ∈ same x then 1 - c45 - c.Q 1 else 0) ≤ sh (cap (x i) ∩ cap (x j)) := by
    intro i j
    by_cases h : (i, j) ∈ same x
    · rw [ite_eq_left h]
      obtain ⟨-, r, r0, hr⟩ := Finset.mem_filter.1 h
      simp only at hr
      have e1 : cap (x j) = cap (x i) := by
        ext p; rw [hr]; exact StarBases.near_smul p (x i) r0
      have e2 : ⟪y i, y j⟫_ℝ ^ 2 = 1 := by
        have n0 := norm_ne_zero_iff.2 (hx i)
        simp only [y, un]
        rw [hr, inner_smul_left, inner_smul_right, inner_smul_right, norm_smul, real_inner_self_eq_norm_sq, conj_trivial,
          Real.norm_eq_abs]
        have a0 : |r| ≠ 0 := abs_ne_zero.2 r0
        have a2 : |r| ^ 2 = r ^ 2 := sq_abs r
        field_simp
        rw [a2]
      rw [e1, inter_self, StarBases.sh_cap (hx i), e2]; linarith
    · rw [ite_eq_right h, add_zero, e0]; exact hc.below _ _ (hy i) (hy j)
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => g i j
  simp only [Finset.sum_add_distrib] at h1
  have e3 : ∑ i, ∑ j, (if (i, j) ∈ same x then 1 - c45 - c.Q 1 else 0) = (same x).card * (1 - c45 - c.Q 1) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2; congr 1; ext q; simp
  have h2 := sum_psd c.L hc.deg y hy
  have h3 : (Fintype.card ι : ℝ) ^ 2 * (c.q0 / c.N) ≤ ∑ i, ∑ j, c.Q (⟪y i, y j⟫_ℝ ^ 2) := by
    unfold Minorant.Q
    simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    nlinarith
  rw [e3] at h1
  unfold var second
  nlinarith

lemma same_ge (x : ι → E) : Fintype.card ι ≤ (same x).card := by
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun i => (i, i)) (fun i _ => ?_) fun i _ j _ h => (Prod.ext_iff.1 h).1
  exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, one_ne_zero, (one_smul _ _).symm⟩)

end ManyInOneCap
