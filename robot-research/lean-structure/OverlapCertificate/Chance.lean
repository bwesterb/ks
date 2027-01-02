import OverlapCertificate.Angle
import Mathlib.Analysis.Convex.Deriv

/-!
# The fractions, and the chance of a single ray
-/

open Finset Real
namespace OverlapCertificate

theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]

/-- The square of the projection as a function of the coordinate. -/
noncomputable def z (r : ℝ) : ℝ := 1 / (1 + exp (-2 * r))

theorem z_deriv (r : ℝ) : HasDerivAt z (2 * (z r * (1 - z r))) r := by
  have p := exp_pos (-2 * r)
  have h := ((((hasDerivAt_id r).const_mul (-2)).exp).const_add 1).fun_inv (by simp only [id]; positivity)
  have e : z = fun y => (1 + exp (-2 * id y))⁻¹ := by funext y; simp [z]
  rw [e]; convert h using 1
  simp only [id]; field_simp; ring

theorem z_deriv2 (r : ℝ) : HasDerivAt (fun r => 2 * (z r * (1 - z r))) (4 * (z r * (1 - z r) * (1 - 2 * z r))) r := by
  have h := z_deriv r
  convert (h.mul (h.const_sub 1)).const_mul 2 using 1
  ring

theorem z_pos (r : ℝ) : 0 < z r := by unfold z; have := exp_pos (-2 * r); positivity
theorem z_lt (r : ℝ) : z r < 1 := by unfold z; have := exp_pos (-2 * r); rw [div_lt_one (by positivity)]; linarith
theorem z_half {r : ℝ} (h : r ≤ 0) : z r ≤ 1 / 2 := by
  unfold z; have := one_le_exp (show 0 ≤ -2 * r by linarith); exact one_div_le_one_div_of_le (by norm_num) (by linarith)
theorem z_mono {r s : ℝ} (h : r ≤ s) : z r ≤ z s := by
  unfold z; have := exp_pos (-2 * s); exact one_div_le_one_div_of_le (by positivity) (by have := exp_le_exp.2 (show -2 * s ≤ -2 * r by linarith); linarith)

theorem chord_left {a b x : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (x0 : 0 ≤ x) (x1 : x ≤ 1) : z ((1 - x) * a + x * b) ≤ (1 - x) * z a + x * z b := by
  have c : ConvexOn ℝ (Set.Iic 0) z := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Iic 0) (fun r _ => (z_deriv r).continuousAt.continuousWithinAt) (fun r _ => (z_deriv r).hasDerivWithinAt) (fun r _ => (z_deriv2 r).hasDerivWithinAt) fun r hr => ?_
    rw [interior_Iic] at hr
    have := z_half (le_of_lt hr); have := z_pos r; have := z_lt r
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  exact c.2 ha hb (by linarith) x0 (by ring)

theorem chord_right {a b x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : z ((1 - x) * a + x * b) ≤ (1 - x) * z a + x * z b + x * (1 - x) * (b - a) ^ 2 / 4 := by
  have d1 : ∀ r, HasDerivAt (fun r => z r + r ^ 2 / 4) (2 * (z r * (1 - z r)) + r / 2) r := fun r => by
    convert (z_deriv r).add ((hasDerivAt_pow 2 r).div_const 4) using 1; push_cast; ring
  have d2 : ∀ r, HasDerivAt (fun r => 2 * (z r * (1 - z r)) + r / 2) (4 * (z r * (1 - z r) * (1 - 2 * z r)) + 1 / 2) r := fun r =>
    (z_deriv2 r).add ((hasDerivAt_id r).div_const 2)
  have c : ConvexOn ℝ Set.univ fun r => z r + r ^ 2 / 4 := by
    refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ (fun r _ => (d1 r).continuousAt.continuousWithinAt) (fun r _ => (d1 r).hasDerivWithinAt) (fun r _ => (d2 r).hasDerivWithinAt) fun r _ => ?_
    have := z_pos r; have := z_lt r
    generalize z r = y at *
    nlinarith [mul_nonneg (show 0 ≤ y by linarith) (sq_nonneg (10 * y - 8)), mul_nonneg (show 0 ≤ 1 - y by linarith) (sq_nonneg (10 * y - 8)), sq_nonneg (10 * y - 8)]
  have := c.2 (Set.mem_univ a) (Set.mem_univ b) (show 0 ≤ 1 - x by linarith) x0 (by ring)
  simp only [smul_eq_mul] at this
  nlinarith

/-! ### The fractions -/

/-- Value of row `i` at the left end of the cell `[n, n + 1)` of the grid. -/
noncomputable def lv (i : ℕ) (n : ℤ) : ℝ := if n < -(i : ℤ) then 0 else if (i : ℤ) ≤ n then 1 else (ent i (n + i).toNat : ℝ) / mass i
/-- Limit at the right end. -/
noncomputable def rv (i : ℕ) (n : ℤ) : ℝ := if n < -(i : ℤ) then 0 else if (i : ℤ) ≤ n then 1 else (ent i (n + 1 + i).toNat : ℝ) / mass i
/-- The fraction of the sector of row `i` at the coordinate `r`. -/
noncomputable def frac (i : ℕ) (r : ℝ) : ℝ := (1 - Int.fract (r / (19 / 300))) * lv i ⌊r / (19 / 300)⌋ + Int.fract (r / (19 / 300)) * rv i ⌊r / (19 / 300)⌋

theorem row {i : ℕ} (hi : i < 60) : 1 ≤ mass (i + 1) ∧ ent (i + 1) 0 = 0 ∧ ∀ j ≤ 2 * (i + 1), ent (i + 1) j ≤ mass (i + 1) := by
  have h := allTo_spec rows_ok i hi
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  exact ⟨h.1, h.2.1, fun j hj => by have := allTo_spec h.2.2 j (by omega); rwa [Nat.ble_eq] at this⟩

theorem quot_mem {i j : ℕ} (hi : i < 60) (hj : j ≤ 2 * (i + 1)) : 0 ≤ (ent (i + 1) j : ℝ) / mass (i + 1) ∧ (ent (i + 1) j : ℝ) / mass (i + 1) ≤ 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_le_one_of_le₀ (by exact_mod_cast (row hi).2.2 j hj) (Nat.cast_nonneg _)⟩

theorem lv_mem {i : ℕ} (hi : i < 60) (n : ℤ) : 0 ≤ lv (i + 1) n ∧ lv (i + 1) n ≤ 1 := by
  unfold lv; split_ifs with a b
  exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, quot_mem hi (by omega)]
theorem rv_mem {i : ℕ} (hi : i < 60) (n : ℤ) : 0 ≤ rv (i + 1) n ∧ rv (i + 1) n ≤ 1 := by
  unfold rv; split_ifs with a b
  exacts [⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, quot_mem hi (by omega)]

theorem frac_mem {i : ℕ} (hi : i < 60) (r : ℝ) : 0 ≤ frac (i + 1) r ∧ frac (i + 1) r ≤ 1 := by
  have a := Int.fract_nonneg (r / (19 / 300)); have b := (Int.fract_lt_one (r / (19 / 300))).le
  have ⟨c, c'⟩ := lv_mem hi ⌊r / (19 / 300)⌋; have ⟨d, d'⟩ := rv_mem hi ⌊r / (19 / 300)⌋
  unfold frac
  exact ⟨add_nonneg (mul_nonneg (by linarith) c) (mul_nonneg a d), by nlinarith⟩

theorem node_lv {i : ℕ} (hi : i < 60) (T : ℕ) : (node (i + 1) T : ℝ) ≤ mass (i + 1) * lv (i + 1) ((T : ℤ) - 60) := by
  have m := (row hi).1
  have m0 : (mass (i + 1) : ℝ) ≠ 0 := by positivity
  unfold node lv
  by_cases a : 60 ≤ T + (i + 1)
  · rw [ble_iff.2 a, cond_true, ite_eq_right (by omega)]
    by_cases b : T ≤ 60 + (i + 1)
    · rw [ble_iff.2 b, cond_true]
      split_ifs with c
      · rw [mul_one]; exact_mod_cast (row hi).2.2 _ (by omega)
      · rw [show ((T : ℤ) - 60 + ((i + 1 : ℕ) : ℤ)).toNat = T + (i + 1) - 60 by omega, mul_div_cancel₀ _ m0]
    · rw [Bool.eq_false_iff.2 fun h => b (ble_iff.1 h), cond_false, ite_eq_left (by omega), mul_one]
  · rw [Bool.eq_false_iff.2 fun h => a (ble_iff.1 h), cond_false, ite_eq_left (by omega)]; simp

theorem node_rv {i : ℕ} (hi : i < 60) (T : ℕ) : (node (i + 1) (T + 1) : ℝ) ≤ mass (i + 1) * rv (i + 1) ((T : ℤ) - 60) := by
  have m := (row hi).1
  have m0 : (mass (i + 1) : ℝ) ≠ 0 := by positivity
  unfold node rv
  by_cases a : 60 ≤ T + 1 + (i + 1)
  · rw [ble_iff.2 a, cond_true]
    by_cases b : T + 1 ≤ 60 + (i + 1)
    · rw [ble_iff.2 b, cond_true]
      split_ifs with c d
      · rw [show T + 1 + (i + 1) - 60 = 0 by omega, (row hi).2.1]; simp
      · omega
      · rw [show ((T : ℤ) - 60 + 1 + ((i + 1 : ℕ) : ℤ)).toNat = T + 1 + (i + 1) - 60 by omega, mul_div_cancel₀ _ m0]
    · rw [Bool.eq_false_iff.2 fun h => b (ble_iff.1 h), cond_false, ite_eq_right (by omega), ite_eq_left (by omega), mul_one]
  · rw [Bool.eq_false_iff.2 fun h => a (ble_iff.1 h), cond_false]
    push_cast; exact mul_nonneg (Nat.cast_nonneg _) (rv_mem hi _).1

theorem exp_steps (n : ℕ) : exp (-2 * ((n : ℝ) * (19 / 300))) = exp (-(19 / 600)) ^ (4 * n) := by
  rw [← exp_nat_mul]; congr 1; push_cast; ring

/-- A grid point to the right, with the loss of a chord. -/
theorem at_right {n : ℕ} (h : n ≤ 60) : 871729 / 1000000 * (z (n * (19 / 300)) + (19 / 300) ^ 2 / 16) ≤ (tot4 (60 + n) : ℝ) / 400000000112 := by
  have k := ble_iff.1 (allTo_spec right_ok n (by omega))
  have k := (Nat.cast_le (α := ℝ)).2 k
  push_cast at k
  generalize (tot4 (60 + n) : ℝ) = G at *
  have e := pow_le_pow_left₀ (by norm_num) exp_low (4 * n)
  rw [← exp_steps, div_pow] at e
  unfold z
  set D : ℝ := 1000000000000 ^ (4 * n)
  set X : ℝ := 968829471418 ^ (4 * n)
  have D0 : 0 < D := by positivity
  have X0 : 0 < X := by positivity
  have le : 1 / (1 + exp (-2 * ((n : ℝ) * (19 / 300)))) ≤ D / (D + X) := by
    rw [show D / (D + X) = 1 / (1 + X / D) by field_simp]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left le _) (by norm_num)) ?_
  rw [div_add' _ _ _ (by positivity), mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- A grid point to the left. -/
theorem at_left {n : ℕ} (h : n ≤ 60) : 871729 / 1000000 * z (-(n * (19 / 300))) ≤ (tot4 (60 - n) : ℝ) / 400000000112 := by
  have k := ble_iff.1 (allTo_spec left_ok n (by omega))
  have k := (Nat.cast_le (α := ℝ)).2 k
  push_cast at k
  generalize (tot4 (60 - n) : ℝ) = G at *
  have e := pow_le_pow_left₀ (exp_pos _).le exp_high (4 * n)
  rw [← exp_steps, div_pow] at e
  have z' : z (-(n * (19 / 300))) = exp (-2 * ((n : ℝ) * (19 / 300))) / (1 + exp (-2 * ((n : ℝ) * (19 / 300)))) := by
    have p := exp_pos (-2 * ((n : ℝ) * (19 / 300)))
    unfold z; rw [show -2 * -((n : ℝ) * (19 / 300)) = -(-2 * ((n : ℝ) * (19 / 300))) by ring, exp_neg]; field_simp; ring
  rw [z']
  have p := exp_pos (-2 * ((n : ℝ) * (19 / 300)))
  generalize exp (-2 * ((n : ℝ) * (19 / 300))) = y at *
  set D : ℝ := 1000000000000 ^ (4 * n)
  set X : ℝ := 968829471420 ^ (4 * n)
  have D0 : 0 < D := by positivity
  have X0 : 0 < X := by positivity
  have le : y / (1 + y) ≤ X / (D + X) := by
    rw [le_div_iff₀ D0] at e
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  refine le_trans (mul_le_mul_of_nonneg_left le (by norm_num)) ?_
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The weight of a row. -/
noncomputable def wgt (i : ℕ) : ℝ := (mass (i + 1) : ℝ) / 100000000028
/-- The weight of the constant sector. -/
noncomputable def wgt0 : ℝ := 174416113 / 100000000028

theorem wgt_sum : wgt0 + ∑ i ∈ range 60, wgt i = 1 := by
  have h := mass_sum
  rw [sumTo_eq] at h
  have h : ∑ i ∈ range 60, (mass (i + 1) : ℝ) = 99825583915 := by exact_mod_cast h
  unfold wgt wgt0; rw [← sum_div, h]; norm_num

theorem wgt_nonneg (i : ℕ) : 0 ≤ wgt i := div_nonneg (Nat.cast_nonneg _) (by norm_num)

/-- **The chance of a single ray**: at least `0.871729` times the square of the projection. -/
theorem marginal (r : ℝ) : 871729 / 1000000 * z r ≤ wgt0 * (1 / 4) + ∑ i ∈ range 60, wgt i * frac (i + 1) r := by
  have fl := Int.floor_add_fract (r / (19 / 300))
  have x0 := Int.fract_nonneg (r / (19 / 300)); have x1 := (Int.fract_lt_one (r / (19 / 300))).le
  have fd : ∀ i, frac i r = (1 - Int.fract (r / (19 / 300))) * lv i ⌊r / (19 / 300)⌋ + Int.fract (r / (19 / 300)) * rv i ⌊r / (19 / 300)⌋ := fun _ => rfl
  generalize ⌊r / (19 / 300)⌋ = n at *
  generalize Int.fract (r / (19 / 300)) = x at *
  have hr : r = (1 - x) * (n * (19 / 300)) + x * ((n + 1) * (19 / 300)) := by field_simp at fl; linarith
  have W := wgt_sum
  rcases lt_or_ge n (-60) with a | a
  · -- far to the left
    have l := at_left (n := 60) le_rfl
    have t : tot4 (60 - 60) = 174416113 := by
      unfold tot4; rw [sumTo_eq]
      refine (congrArg (fun s => 174416113 + 4 * s) (sum_eq_zero fun i hi => ?_)).trans rfl
      have := mem_range.1 hi
      unfold node
      by_cases q : 60 ≤ 60 - 60 + (i + 1)
      · obtain rfl : i = 59 := by omega
        rw [show Nat.ble 60 (60 - 60 + (59 + 1)) = true from rfl, show Nat.ble (60 - 60) (60 + (59 + 1)) = true from rfl]
        exact (row this).2.1
      · rw [Bool.eq_false_iff.2 fun h => q (ble_iff.1 h), cond_false]
    rw [t] at l
    have a' : (n : ℝ) + 1 ≤ -60 := by exact_mod_cast a
    have m : z r ≤ z (-((60 : ℕ) * (19 / 300))) := z_mono (by rw [hr]; push_cast; nlinarith)
    have s : 0 ≤ ∑ i ∈ range 60, wgt i * frac (i + 1) r := sum_nonneg fun i hi => mul_nonneg (wgt_nonneg i) (frac_mem (mem_range.1 hi) r).1
    have : wgt0 * (1 / 4) = (174416113 : ℕ) / 400000000112 := by unfold wgt0; norm_num
    linarith
  rcases le_or_gt 60 n with b | b
  · -- far to the right
    have s : ∑ i ∈ range 60, wgt i * frac (i + 1) r = ∑ i ∈ range 60, wgt i := sum_congr rfl fun i hi => by
      have := mem_range.1 hi
      rw [fd, lv, rv, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; ring
    rw [s]
    have := z_lt r
    have : wgt0 ≤ 1 / 100 := by unfold wgt0; norm_num
    linarith
  -- between two grid points
  obtain ⟨T, hT⟩ : ∃ T : ℕ, n = (T : ℤ) - 60 := ⟨(n + 60).toNat, by omega⟩
  have low : (1 - x) * ((tot4 T : ℝ) / 400000000112) + x * ((tot4 (T + 1) : ℝ) / 400000000112) ≤ wgt0 * (1 / 4) + ∑ i ∈ range 60, wgt i * frac (i + 1) r := by
    have e : ∀ T, (tot4 T : ℝ) / 400000000112 = wgt0 * (1 / 4) + ∑ i ∈ range 60, (node (i + 1) T : ℝ) / 100000000028 := fun T => by
      unfold tot4 wgt0; rw [sumTo_eq, ← sum_div]; push_cast; ring
    rw [e, e, show ∀ A B C : ℝ, (1 - x) * (A + B) + x * (A + C) = A + ((1 - x) * B + x * C) from fun A B C => by ring, mul_sum, mul_sum, ← sum_add_distrib]
    refine add_le_add_right (sum_le_sum fun i hi => ?_) _
    have hi := mem_range.1 hi
    have p := mul_le_mul_of_nonneg_left (node_lv hi T) (show 0 ≤ 1 - x by linarith)
    have q := mul_le_mul_of_nonneg_left (node_rv hi T) x0
    rw [fd, hT, wgt]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by norm_num)]
    linarith
  refine le_trans ?_ low
  rcases le_or_gt 0 n with c | c
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
    have l1 := at_right (n := m) (by omega)
    have l2 := at_right (n := m + 1) (by omega)
    rw [show 60 + m = T by omega] at l1
    rw [show 60 + (m + 1) = T + 1 by omega] at l2
    have ch := chord_right (a := (m : ℝ) * (19 / 300)) (b := ((m : ℝ) + 1) * (19 / 300)) x0 x1
    rw [hr]; push_cast at ch l2 ⊢
    have l1 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ 1 - x by linarith)
    have l2 := mul_le_mul_of_nonneg_left l2 x0
    nlinarith [sq_nonneg (2 * x - 1)]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    have l1 := at_left (n := m + 1) (by omega)
    have l2 := at_left (n := m) (by omega)
    rw [show 60 - (m + 1) = T by omega] at l1
    rw [show 60 - m = T + 1 by omega] at l2
    have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have ch := chord_left (a := (-(m : ℝ) - 1) * (19 / 300)) (b := (-(m : ℝ) - 1 + 1) * (19 / 300)) (by nlinarith) (by nlinarith) x0 x1
    rw [hr]; push_cast at ch l1 l2 ⊢
    rw [show -(((m : ℝ) + 1) * (19 / 300)) = (-(m : ℝ) - 1) * (19 / 300) by ring] at l1
    rw [show -((m : ℝ) * (19 / 300)) = (-(m : ℝ) - 1 + 1) * (19 / 300) by ring] at l2
    have l1 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ 1 - x by linarith)
    have l2 := mul_le_mul_of_nonneg_left l2 x0
    linarith

end OverlapCertificate
