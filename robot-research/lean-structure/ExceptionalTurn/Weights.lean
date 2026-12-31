import ExceptionalTurn.Entries

/-! # Section 3, first part: the condition (1) is necessary and sufficient; the examples -/

open scoped ENNReal
open Matrix Classical

namespace ExceptionalTurn

open Turns

variable {R : Mat} {g : ℝ → ℝ}

theorem gY_active {i j : Fin 3} (h : Active R i j) : gY g R i j = g (Y R i j).toReal := ite_eq_left h

theorem gY_not {i j : Fin 3} (h : ¬ Active R i j) : gY g R i j = 0 := ite_eq_right h

theorem gY_nonneg (hg : Weight g) (i j : Fin 3) : 0 ≤ gY g R i j := by
  by_cases h : Active R i j
  · rw [gY_active h]; exact hg.nonneg _ h.y_pos
  · rw [gY_not h]

/-- Only the entries of the exceptional permutation contribute. -/
theorem sum_perm {q : Fin 3 → Fin 3 → ℝ} {π : Equiv.Perm (Fin 3)} (h : ∀ i j, q i j ≠ 0 → j = π i) :
    ∑ i, ∑ j, q i j = ∑ i, q i (π i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_eq_single (π i) (fun j _ hj => ?_) (by simp)
  by_contra h0; exact hj (h i j h0)

/-- **Sufficiency of (1).** -/
theorem sum_le_one (hg : Weight g) (h1 : CondOne g) (hR : Orth R) : ∑ i, ∑ j, gY g R i j ≤ 1 := by
  obtain ⟨π, hπ⟩ := (partOne R hR).2
  rw [sum_perm (π := π) fun i j h => hπ i j (by by_contra h'; exact h (gY_not h'))]
  by_cases hs : ∃ i, Active R i (π i) ∧ (Y R i (π i)).toReal < 1 / 3
  · obtain ⟨i, ha, hy⟩ := hs
    have h2 := h1.2 _ ha.y_pos hy
    have h3 : ∀ k ∈ Finset.univ.erase i, gY g R k (π k) ≤ g (F (Y R i (π i)).toReal) := by
      intro k hk
      have hF := F_pos ha.y_pos.le ha.y_lt
      by_cases hb : Active R k (π k)
      · rw [gY_active hb]
        exact hg.anti _ _ hF (active_pair hR ha hb fun h => (Finset.mem_erase.1 hk).1 (Prod.mk.inj h).1)
      · rw [gY_not hb]; exact hg.nonneg _ hF
    have h4 := Finset.sum_le_card_nsmul _ _ _ h3
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h4
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), gY_active ha]
    simp only [Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat] at h4
    linarith
  · push Not at hs
    have h3 : ∀ i ∈ Finset.univ, gY g R i (π i) ≤ 1 / 3 := by
      intro i _
      by_cases hb : Active R i (π i)
      · rw [gY_active hb]; exact (hg.anti _ _ (by norm_num) (hs i hb)).trans h1.1
      · rw [gY_not hb]; norm_num
    have h4 := Finset.sum_le_card_nsmul _ _ _ h3
    rw [Finset.card_univ, Fintype.card_fin] at h4
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at h4
    linarith

/-- **Necessity of (1)**, from the matrices with `t = u = 1`. -/
theorem necessary (hg : Weight g) (h : ∀ R : Mat, Orth R → ∑ i, ∑ j, gY g R i j ≤ 1) : CondOne g := by
  have key : ∀ y, 0 < y → y ≤ 1 / 3 → g y + 2 * g (F y) ≤ 1 := by
    intro y h0 h3
    obtain ⟨R, hR, ne, e0, e1, e2⟩ := partTwoSharp y h0 h3
    have F1 : F y < 1 := by
      have := F_lt le_rfl h0 (by linarith : y ≤ 1); unfold F at this ⊢; norm_num at this ⊢; exact this
    have val : ∀ i z, 0 < z → z < 1 → Y R i i = ENNReal.ofReal z → gY g R i i = g z := by
      intro i z z0 z1 e
      rw [gY_active ⟨ne i i, by rw [e, ENNReal.ofReal_lt_one]; exact z1⟩, e, ENNReal.toReal_ofReal z0.le]
    have s := h R hR
    have d : ∑ i, gY g R i i ≤ ∑ i, ∑ j, gY g R i j :=
      Finset.sum_le_sum fun i _ => Finset.single_le_sum (fun j _ => gY_nonneg hg i j) (Finset.mem_univ i)
    rw [Fin.sum_univ_three, val 0 y h0 (by linarith) e0, val 1 _ (F_pos h0.le (by linarith)) F1 e1,
      val 2 _ (F_pos h0.le (by linarith)) F1 e2] at d
    linarith
  refine ⟨?_, fun y h0 h1 => key y h0 h1.le⟩
  have := key (1 / 3) (by norm_num) le_rfl
  rw [F_third] at this; linarith

theorem sharpWeights : SharpWeights := fun _ hg => ⟨fun h _ hR => sum_le_one hg h hR, necessary hg⟩

/-! ### The examples -/

/-- `y + 2 F(y) ≥ 1` for `0 ≤ y ≤ 1/3`. -/
theorem F_ge {y : ℝ} (h0 : 0 ≤ y) (h3 : y ≤ 1 / 3) : 1 ≤ y + 2 * F y := by
  have h : 0 < 1 + y := by linarith
  have := F_mul h0
  have e : (y + 2 * F y - 1) * (1 + y) = (1 - y) * (1 - 3 * y) := by linear_combination 2 * this
  have : 0 ≤ (y + 2 * F y - 1) * (1 + y) := by rw [e]; exact mul_nonneg (by linarith) (by linarith)
  have := nonneg_of_mul_nonneg_left this h
  linarith

theorem F_gt_third {y : ℝ} (h0 : 0 ≤ y) (h : y < 1 / 3) : 1 / 3 < F y := by
  have := F_lt h0 h (by norm_num); rwa [F_third] at this

/-- The indicator of `Y < 1/3`. -/
theorem weight_ind : Weight gInd ∧ CondOne gInd := by
  refine ⟨⟨fun y _ => ?_, fun y z _ h => ?_, fun y h => ?_⟩, ?_, fun y h0 h => ?_⟩
  · unfold gInd; split_ifs <;> norm_num
  · unfold gInd; split_ifs <;> first | (norm_num; done) | (exfalso; linarith)
  · unfold gInd; rw [ite_eq_right (by linarith)]
  · unfold gInd; norm_num
  · unfold gInd; rw [ite_eq_left h, ite_eq_right (F_gt_third h0.le h).not_gt]; norm_num

/-- `(1 - 2Y)₊`. -/
theorem weight_two : Weight (fun y => max 0 (1 - 2 * y)) ∧ CondOne fun y => max 0 (1 - 2 * y) := by
  refine ⟨⟨fun y _ => le_max_left _ _, fun y z _ h => max_le_max le_rfl (by linarith), fun y h => max_eq_left (by linarith)⟩,
    by norm_num, fun y h0 h => ?_⟩
  have h1 := F_ge h0.le h.le
  beta_reduce
  rw [max_eq_right (by linarith : 0 ≤ 1 - 2 * y)]
  rcases max_choice 0 (1 - 2 * F y) with e | e <;> rw [e] <;> linarith

/-- `(1 - Y)₊/2`. -/
theorem weight_half : Weight (fun y => max 0 (1 - y) / 2) ∧ CondOne fun y => max 0 (1 - y) / 2 := by
  refine ⟨⟨fun y _ => by positivity, fun y z _ h => ?_, fun y h => ?_⟩, by norm_num, fun y h0 h => ?_⟩
  · have := max_le_max (le_refl (0 : ℝ)) (by linarith : 1 - z ≤ 1 - y); linarith
  · beta_reduce; rw [max_eq_left (by linarith), zero_div]
  · have h1 := F_ge h0.le h.le
    have h2 := F_le_one h0.le (by linarith)
    beta_reduce
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    linarith

/-- `ψ` inverts `F` on `[0, 1]`. -/
theorem psi_F {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : psi (F y) = y := by
  have h : 0 < 1 + y := by linarith
  have hF := F_mul h0
  have e : (F y) ^ 2 + 8 * F y = (F y + 2 - 2 * y) ^ 2 := by linear_combination 4 * hF
  have := F_nonneg h0
  unfold psi
  rw [e, Real.sqrt_sq (by linarith)]; ring

theorem psi_mem {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 0 ≤ psi y ∧ psi y ≤ 1 := by
  unfold psi
  have a : √(y ^ 2 + 8 * y) ≤ y + 2 := (Real.sqrt_le_left (by linarith)).2 (by linarith)
  have b : y ≤ √(y ^ 2 + 8 * y) := Real.le_sqrt_of_sq_le (by linarith)
  constructor <;> linarith

theorem F_psi {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : F (psi y) = y := by
  obtain ⟨a, b⟩ := psi_mem h0 h1
  have h := Real.sq_sqrt (by positivity : 0 ≤ y ^ 2 + 8 * y)
  unfold F
  rw [div_eq_iff (by linarith)]
  unfold psi
  linear_combination h / 4

theorem psi_anti {y z : ℝ} (h0 : 0 ≤ y) (h : y ≤ z) (h1 : z ≤ 1) : psi z ≤ psi y := by
  by_contra hh
  obtain ⟨a, b⟩ := psi_mem h0 (h.trans h1)
  have := F_lt a (not_le.1 hh) (psi_mem (h0.trans h) h1).2
  rw [F_psi h0 (h.trans h1), F_psi (h0.trans h) h1] at this
  linarith

theorem psi_third : psi (1 / 3) = 1 / 3 := by
  have := psi_F (y := 1 / 3) (by norm_num) (by norm_num); rwa [F_third] at this

theorem psi_one : psi 1 = 0 := by
  have := psi_F (y := 0) le_rfl zero_le_one
  rwa [show F 0 = 1 by unfold F; norm_num] at this

/-- **Equality throughout (1).** -/
theorem gTheta_eq {θ : ℝ} (_t0 : 0 ≤ θ) (t1 : θ < 1 / 3) :
    gTheta θ (1 / 3) = 1 / 3 ∧ ∀ y, 0 < y → y < 1 / 3 → gTheta θ y + 2 * gTheta θ (F y) = 1 := by
  have h : 0 < 1 - 3 * θ := by linarith
  constructor
  · unfold gTheta; rw [ite_eq_left le_rfl, max_eq_right (by linarith)]
    field_simp; ring
  · intro y h0 h1
    unfold gTheta
    rw [ite_eq_left h1.le, ite_eq_right (F_gt_third h0.le h1).not_ge, ite_eq_left (F_le_one h0.le (by linarith)),
      psi_F h0.le (by linarith)]
    ring

theorem weight_theta {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1 / 3) : Weight (gTheta θ) ∧ CondOne (gTheta θ) := by
  have h : 0 < 1 - 3 * θ := by linarith
  have e := gTheta_eq t0 t1
  have hi : ∀ y, 1 / 3 ≤ y → y ≤ 1 → gTheta θ y = max 0 (psi y - θ) / (1 - 3 * θ) := by
    intro y a b
    rcases a.eq_or_lt with rfl | a
    · rw [e.1, psi_third, max_eq_right (by linarith)]; field_simp
    · unfold gTheta; rw [ite_eq_right a.not_ge, ite_eq_left b]
  have lo : ∀ y, y ≤ 1 / 3 → gTheta θ y = 1 - 2 * max 0 (y - θ) / (1 - 3 * θ) := fun y a => ite_eq_left a
  have ze : ∀ y, 1 ≤ y → gTheta θ y = 0 := by
    intro y a
    rcases a.eq_or_lt with rfl | a
    · rw [hi 1 (by norm_num) le_rfl, psi_one, max_eq_left (by linarith), zero_div]
    · unfold gTheta; rw [ite_eq_right (by linarith), ite_eq_right a.not_ge]
  have a1 : ∀ y z, y ≤ z → z ≤ 1 / 3 → gTheta θ z ≤ gTheta θ y := by
    intro y z a b
    rw [lo z b, lo y (a.trans b)]
    have := max_le_max (le_refl (0 : ℝ)) (by linarith : y - θ ≤ z - θ)
    have := div_le_div_of_nonneg_right (by linarith : 2 * max 0 (y - θ) ≤ 2 * max 0 (z - θ)) h.le
    linarith
  have a2 : ∀ y z, 1 / 3 ≤ y → y ≤ z → z ≤ 1 → gTheta θ z ≤ gTheta θ y := by
    intro y z a b c
    rw [hi z (a.trans b) c, hi y a (b.trans c)]
    exact div_le_div_of_nonneg_right (max_le_max le_rfl (by linarith [psi_anti (by linarith : 0 ≤ y) b c])) h.le
  have nn : ∀ y, 0 ≤ gTheta θ y := by
    intro y
    rcases le_total y (1 / 3) with a | a
    · have := a1 y (1 / 3) a le_rfl; rw [e.1] at this; linarith
    · rcases le_total y 1 with b | b
      · rw [hi y a b]; positivity
      · rw [ze y b]
  refine ⟨⟨fun y _ => nn y, fun y z _ yz => ?_, ze⟩, e.1.le, fun y h0 h1 => (e.2 y h0 h1).le⟩
  rcases le_total 1 z with c | c
  · rw [ze z c]; exact nn y
  · rcases le_total z (1 / 3) with a | a
    · exact a1 y z yz a
    · rcases le_total y (1 / 3) with b | b
      · exact (a2 _ z le_rfl a c).trans (a1 y _ b le_rfl)
      · exact a2 y z b yz c

end ExceptionalTurn
