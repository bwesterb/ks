import SevenApart.Residual
import SevenApart.Data.T7E0
import SevenApart.Data.T7E1
import SevenApart.Data.T7E2
import SevenApart.Data.T7E3
import NineRequired.Grid

/-!
# The table `margin7.txt` satisfies `AngularTable`

The arcs and the interpolation are checked by the programs of `NineRequired` (M72, written for 027b); new here is the bound on the
lines `c + c' = s / 48`, `s = 43, …, 48`, and the interpolation between two of them.
-/

open Real
open NineRequired

namespace SevenApart

/-- `OK.isTable` of `NineRequired` with the grid itself as result (the same proof). -/
theorem isGrid {d : Data} {L B C : ℕ} (h : d.OK L B C) :
    IsGrid 48 (fun t : Fin d.m => (d.p t : ℝ)) (fun t k => (d.w t k : ℝ)) (fun t => d.e t) (fun i j => (d.q i j : ℝ)) L B C ∧
      ∀ k ≤ 48, ∑ t : Fin d.m, ((d.w t k : ℕ) : ℝ) = (d.u k : ℝ) := by
  obtain ⟨hs, hk, he⟩ := h
  unfold Data.shapeOK at hs
  rw [Bool.and_eq_true, Nat.beq_eq] at hs
  obtain ⟨h49, hs⟩ := hs
  rw [List.all_eq_true] at hs
  have hs' : ∀ k < 49, (d.ws.getD k []).length = d.m ∧ ∀ t < d.m, d.w t k ≤ d.p t ∧ (d.e t = 0 ∨ d.e t < k ∨ d.w t k = 0) := by
    intro k hk
    have := hs k (List.mem_range.2 hk)
    rw [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at this
    refine ⟨this.1, fun t ht => ?_⟩
    have := this.2 t (List.mem_range.2 ht)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at this
    exact ⟨this.1, by tauto⟩
  have w0 : ∀ t k, 49 ≤ k → d.w t k = 0 := by
    intro t k hk
    unfold Data.w; rw [List.getD_eq_default _ _ (by omega : d.ws.length ≤ k)]; rfl
  have hu : ∀ k ≤ 48, ∑ t : Fin d.m, ((d.w t k : ℕ) : ℝ) = (d.u k : ℝ) := fun k hk => Data.sum_getD _ _ (hs' k (by omega)).1
  unfold Data.knotsOK at hk
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hk
  have k1 : ∀ i j, i + j ≤ 48 → d.q i j ≤ C ∧
      L + (d.q i j + (d.q i (48 - i - j) + d.q j (48 - i - j))) ≤ d.u i + (d.u j + d.u (48 - i - j)) := by
    intro i j hij
    have := hk.1 i (List.mem_range.2 (by omega))
    rw [List.all_eq_true] at this
    have := this j (List.mem_range.2 (by omega))
    rwa [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at this
  refine ⟨⟨by norm_num, fun t => Nat.cast_nonneg _, fun t k => Nat.cast_nonneg _, fun t k => ?_, fun t k h1 h2 => ?_,
      fun i j => by rw [Data.q_symm], fun i j hij τ t0 t1 => ?_, fun i j k hijk => ?_, fun i j hij => ?_, fun i j hij => ?_⟩, hu⟩
  · rcases lt_or_ge k 49 with h | h
    · exact_mod_cast ((hs' k h).2 t t.2).1
    · rw [w0 _ _ h, Nat.cast_zero]; exact Nat.cast_nonneg _
  · rcases lt_or_ge k 49 with h | h
    · rcases ((hs' k h).2 t t.2).2 with h | h | h
      · omega
      · omega
      · rw [h]; simp
    · rw [w0 _ _ h]; simp
  · obtain ⟨Ts, hT⟩ := he i (by omega)
    unfold Data.edgesOK at hT
    rw [List.all_eq_true] at hT
    have h := ck_sound hij _ 0 1 (by norm_num) (hT j (List.mem_range.2 (by omega))) τ t0 t1
    rw [Data.active_sum, Finset.sum_range] at h
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, div_one] at h
    exact_mod_cast h
  · have := (k1 i j (by omega)).2
    rw [show 48 - i - j = k by omega] at this
    rw [hu i (by omega), hu j (by omega), hu k (by omega)]
    have : ((L + (d.q i j + (d.q i k + d.q j k)) : ℕ) : ℝ) ≤ ((d.u i + (d.u j + d.u k) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  · have := hk.2 i (List.mem_range.2 (by omega))
    rw [Nat.ble_eq, show 48 - i = j by omega] at this
    rw [hu i (by omega), hu j (by omega)]
    have : ((B + d.q i j : ℕ) : ℝ) ≤ ((d.u i + d.u j : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  · exact_mod_cast (k1 i j hij).1

/-- The bounds on the last lines. -/
def lowN : ℕ → ℕ
  | 48 => 86835727549
  | 47 => 87582919980
  | 46 => 85596395023
  | 45 => 83548186718
  | 44 => 81537291105
  | 43 => 79532459896
  | _ => 0

theorem low_eq {s : ℕ} (h1 : 43 ≤ s) (h2 : s ≤ 48) : low s = lowN s := by interval_cases s <;> norm_num [low, lowN]

theorem lines : ((List.range 49).all fun s => (List.range (s + 1)).all fun a =>
    Nat.ble s 42 || Nat.ble (lowN s + table7.q a (s - a)) (table7.u a + table7.u (s - a))) = true := by decide +kernel

theorem table7_ok : table7.OK 86679554089 86835727549 313886017 where
  shape := table7_shape
  knots := table7_knots
  edges := by
    intro i hi
    interval_cases i
    · exact ⟨_, table7_edge0⟩
    · exact ⟨_, table7_edge1⟩
    · exact ⟨_, table7_edge2⟩
    · exact ⟨_, table7_edge3⟩
    · exact ⟨_, table7_edge4⟩
    · exact ⟨_, table7_edge5⟩
    · exact ⟨_, table7_edge6⟩
    · exact ⟨_, table7_edge7⟩
    · exact ⟨_, table7_edge8⟩
    · exact ⟨_, table7_edge9⟩
    · exact ⟨_, table7_edge10⟩
    · exact ⟨_, table7_edge11⟩
    · exact ⟨_, table7_edge12⟩
    · exact ⟨_, table7_edge13⟩
    · exact ⟨_, table7_edge14⟩
    · exact ⟨_, table7_edge15⟩
    · exact ⟨_, table7_edge16⟩
    · exact ⟨_, table7_edge17⟩
    · exact ⟨_, table7_edge18⟩
    · exact ⟨_, table7_edge19⟩
    · exact ⟨_, table7_edge20⟩
    · exact ⟨_, table7_edge21⟩
    · exact ⟨_, table7_edge22⟩
    · exact ⟨_, table7_edge23⟩
    · exact ⟨_, table7_edge24⟩
    · exact ⟨_, table7_edge25⟩
    · exact ⟨_, table7_edge26⟩
    · exact ⟨_, table7_edge27⟩
    · exact ⟨_, table7_edge28⟩
    · exact ⟨_, table7_edge29⟩
    · exact ⟨_, table7_edge30⟩
    · exact ⟨_, table7_edge31⟩
    · exact ⟨_, table7_edge32⟩
    · exact ⟨_, table7_edge33⟩
    · exact ⟨_, table7_edge34⟩
    · exact ⟨_, table7_edge35⟩
    · exact ⟨_, table7_edge36⟩
    · exact ⟨_, table7_edge37⟩
    · exact ⟨_, table7_edge38⟩
    · exact ⟨_, table7_edge39⟩
    · exact ⟨_, table7_edge40⟩
    · exact ⟨_, table7_edge41⟩
    · exact ⟨_, table7_edge42⟩
    · exact ⟨_, table7_edge43⟩
    · exact ⟨_, table7_edge44⟩
    · exact ⟨_, table7_edge45⟩
    · exact ⟨_, table7_edge46⟩
    · exact ⟨_, table7_edge47⟩

theorem angularTable : AngularTable := by
  obtain ⟨G, hu⟩ := isGrid table7_ok
  have T := G.isTable
  have ln : ∀ a b, 43 ≤ a + b → a + b ≤ 48 → low (a + b) ≤ ∑ t : Fin table7.m, ((table7.w t a : ℕ) : ℝ) +
      ∑ t : Fin table7.m, ((table7.w t b : ℕ) : ℝ) - (table7.q a b : ℝ) := by
    intro a b h1 h2
    have h := lines
    rw [List.all_eq_true] at h
    have h := h (a + b) (List.mem_range.2 (by omega))
    rw [List.all_eq_true] at h
    have h := h a (List.mem_range.2 (by omega))
    rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq, show a + b - a = b by omega] at h
    have h := h.resolve_left (by omega)
    rw [hu a (by omega), hu b (by omega), low_eq h1 h2]
    have : ((lowN (a + b) + table7.q a b : ℕ) : ℝ) ≤ ((table7.u a + table7.u b : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  refine ⟨Fin table7.m, inferInstance, _, _, ?_, T.p_nonneg, T.w_nonneg, T.w_le, ?_, ?_, ?_⟩
  · rw [Data.P_eq]
    have : table7.P = 100000000014 := by decide +kernel
    rw [this]; norm_num
  · intro c d f hc hd hf hs; have := T.triple c d f hc hd hf hs; norm_num at this ⊢; exact this
  · intro c d hc hd hs; have := T.contact c d hc hd hs; norm_num at this ⊢; exact this
  · intro c d hc hd M θ h43 θ0 θ1 hM hs
    obtain ⟨i, x, x0, x1, hi, rfl⟩ := exists_place G.N_pos hc
    obtain ⟨j, y, y0, y1, hj, rfl⟩ := exists_place G.N_pos hd
    push_cast at hs
    have hs' : (i + x) + (j + y) = M + θ := by linarith
    rw [U_eq G.N_pos x0 x1 (by push_cast; linarith), U_eq G.N_pos y0 y1 (by push_cast; linarith)]
    have m1 : (i : ℝ) + j < M + 1 := by linarith
    have m2 : (M : ℝ) < i + j + 2 := by linarith
    have m1' : i + j < M + 1 := by exact_mod_cast m1
    have m2' : M < i + j + 2 := by exact_mod_cast m2
    have hM' : M ≤ 48 := by
      have : (M : ℝ) < 49 := by linarith
      have : M < 49 := by exact_mod_cast this
      omega
    have top : θ = 0 ∨ M + 1 ≤ 48 := by
      rcases θ0.eq_or_lt with h | h
      · exact Or.inl h.symm
      · right
        have : (M : ℝ) < 48 := by linarith
        have : M < 48 := by exact_mod_cast this
        omega
    rcases (by omega : i + j = M ∨ i + j + 1 = M) with e | e
    · have e' : (i : ℝ) + j = M := by exact_mod_cast e
      have hxy : x + y = θ := by linarith
      have a := cell_lower G (i := i) (j := j) x0 x1 y0 y1 (by push_cast; linarith) hi hj (by linarith)
      have l0 := ln i j (by omega) (by omega)
      rw [e] at l0
      have l0 := mul_le_mul_of_nonneg_left l0 (show 0 ≤ 1 - θ by linarith)
      rcases top with h | h
      · have hx : x = 0 := by linarith
        have hy : y = 0 := by linarith
        subst hx; subst hy; subst h
        simp only [sub_zero, zero_mul, add_zero, one_mul] at a l0 ⊢
        linarith
      · have l1 := ln (i + 1) j (by omega) (by omega)
        have l2 := ln i (j + 1) (by omega) (by omega)
        rw [show i + 1 + j = M + 1 by omega] at l1
        rw [show i + (j + 1) = M + 1 by omega] at l2
        have l1 := mul_le_mul_of_nonneg_left l1 x0
        have l2 := mul_le_mul_of_nonneg_left l2 y0
        subst hxy
        linarith
    · have e' : (i : ℝ) + j + 1 = M := by exact_mod_cast e
      have hxy : x + y = 1 + θ := by linarith
      have l1 := ln (i + 1) j (by omega) (by omega)
      have l2 := ln i (j + 1) (by omega) (by omega)
      rw [show i + 1 + j = M by omega] at l1
      rw [show i + (j + 1) = M by omega] at l2
      rcases θ0.eq_or_lt with h | h
      · have a := cell_lower G (i := i) (j := j) x0 x1 y0 y1 (by push_cast; linarith) hi hj (by linarith)
        have l1 := mul_le_mul_of_nonneg_left l1 x0
        have l2 := mul_le_mul_of_nonneg_left l2 y0
        subst h
        have hy : y = 1 - x := by linarith
        subst hy
        linarith
      · have a := (cell_upper G (i := i) (j := j) x0 x1 y0 y1 (by push_cast; linarith) (by linarith)).2
        have l3 := ln (i + 1) (j + 1) (by omega) (by rcases top with h' | h' <;> [exact absurd h' h.ne'; omega])
        rw [show i + 1 + (j + 1) = M + 1 by omega] at l3
        have l1 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ 1 - y by linarith)
        have l2 := mul_le_mul_of_nonneg_left l2 (show 0 ≤ 1 - x by linarith)
        have l3 := mul_le_mul_of_nonneg_left l3 θ0
        have hθ : θ = x + y - 1 := by linarith
        subst hθ
        linarith

end SevenApart
