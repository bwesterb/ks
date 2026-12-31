import ActivePairs.Price
import NineRequired.Count

/-!
# The three tables of 027b with the prices `D` of 056aa, checked by the kernel

`repOK d C D`: at every knot, twice `Q` plus the increases is at most `2 (C + D)` for one marked end and `2 (C + 2 D)` for two.
-/

open Real Set NineRequired

namespace ActivePairs

/-- The sum over the rows `t < n` of the increases at the knot `(i, j)`. -/
def sumN (d : Data) (J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (i j : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => cond (Nat.ble (d.e t) i && Nat.ble (d.e t) j) (J (d.p t) (d.w t i) (d.w t (48 - i)) (d.w t j) (d.w t (48 - j))) 0 +
      sumN d J i j t

/-- **What the program `pair_repairs.py` checks for one table.** -/
def repOK (d : Data) (C D : ℕ) : Bool :=
  ((List.range d.m).all fun t => Nat.blt (2 * d.e t) 48) &&
    (List.range 49).all fun i => (List.range (49 - i)).all fun j =>
      Nat.ble (2 * d.q i j + sumN d oneN i j d.m) (2 * (C + D)) && Nat.ble (2 * d.q i j + sumN d twoN i j d.m) (2 * (C + 2 * D))

/-- In a row of positive weight no width vanishes at the knots above the threshold `e` and up to `48 - e`.  (Not checked by the
program.  It makes sure that `NineRequired.ov`, which ignores rows with a width 0, counts the same rows as the text.) -/
def posOK (d : Data) : Bool :=
  (List.range d.m).all fun t => Nat.beq (d.p t) 0 || (List.range 49).all fun k =>
    Nat.ble k (d.e t) || Nat.blt (48 - d.e t) k || Nat.blt 0 (d.w t k)

theorem pos3 : posOK table3 = true := by decide +kernel
theorem pos4 : posOK table4 = true := by decide +kernel
theorem pos5 : posOK table5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rep3 : repOK table3 485674784 5726800000 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rep4 : repOK table4 445812166 5605600000 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem rep5 : repOK table5 314758474 5392300000 = true := by decide +kernel

theorem sumN_eq (d : Data) {J : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {Jr : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (h : ∀ p a a' b b' : ℕ, Jr p a a' b b' ≤ (J p a a' b b' : ℝ)) (i j : ℕ) :
    gridInc Jr 48 (fun t : Fin d.m => (d.p t : ℝ)) (fun (t : Fin d.m) k => (d.w t k : ℝ)) (fun t => d.e t) i j ≤ (sumN d J i j d.m : ℝ) := by
  unfold gridInc
  rw [← Finset.sum_range fun t => if d.e t ≤ i ∧ d.e t ≤ j then
    Jr (d.p t) (d.w t i) (d.w t (48 - i)) (d.w t j) (d.w t (48 - j)) else 0]
  generalize d.m = n
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_comm, sumN, Nat.cast_add]
    refine add_le_add ?_ ih
    by_cases h' : d.e n ≤ i ∧ d.e n ≤ j
    · rw [ite_eq_left h', Nat.ble_eq_true_of_le h'.1, Nat.ble_eq_true_of_le h'.2]
      exact h _ _ _ _ _
    · have : (Nat.ble (d.e n) i && Nat.ble (d.e n) j) = false := by
        rw [← Bool.not_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]; exact h'
      rw [ite_eq_right h', this]; simp

/-- The width functions of a list. -/
noncomputable def width (d : Data) (t : Fin d.m) : ℝ → ℝ := wid 48 (fun (t : Fin d.m) k => (d.w t k : ℝ)) t

/-- A list that passes the tests of 027b satisfies the finite conditions (the proof of `NineRequired.Data.OK.isTable`, which does not
export this). -/
theorem isGrid {d : Data} {L B C : ℕ} (h : d.OK L B C) :
    IsGrid 48 (fun t : Fin d.m => (d.p t : ℝ)) (fun (t : Fin d.m) k => (d.w t k : ℝ)) (fun t => d.e t) (fun i j => (d.q i j : ℝ)) L B C := by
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
  refine ⟨by norm_num, fun t => Nat.cast_nonneg _, fun t k => Nat.cast_nonneg _, fun t k => ?_, fun t k h1 h2 => ?_,
      fun i j => by rw [Data.q_symm], fun i j hij τ t0 t1 => ?_, fun i j k hijk => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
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

/-- The threshold of a row. -/
noncomputable def thr (d : Data) (t : Fin d.m) : ℝ := (d.e t : ℝ) / (48 : ℕ)

/-- **A table with prices**: `w` are the widths, `θ` the activation thresholds. -/
structure IsRepair {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ) (θ : ι → ℝ) (C D : ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ θ t
  half : ∀ t, θ t < 1 / 2
  zero : ∀ t c, 0 < c → c ≤ θ t → w t c = 0
  pos : ∀ t c, 0 < p t → θ t < c → c < 1 → ¬(0 < θ t ∧ 1 - θ t ≤ c) → 0 < w t c
  one : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → ov p w c d + realInc one p w θ c d / 2 ≤ C + D
  two : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → ov p w c d + realInc two p w θ c d / 2 ≤ C + 2 * D

theorem isRepair {d : Data} {L B C D : ℕ} (h : d.OK L B C) (hr : repOK d C D = true) (hq : posOK d = true) :
    IsRepair (fun t : Fin d.m => (d.p t : ℝ)) (width d) (thr d) C D := by
  have G := isGrid h
  unfold repOK at hr
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hr
  obtain ⟨h1, h2⟩ := hr
  have k : ∀ i j, i + j ≤ 48 → 2 * d.q i j + sumN d oneN i j d.m ≤ 2 * (C + D) ∧ 2 * d.q i j + sumN d twoN i j d.m ≤ 2 * (C + 2 * D) := by
    intro i j hij
    have := h2 i (List.mem_range.2 (by omega))
    rw [List.all_eq_true] at this
    have := this j (List.mem_range.2 (by omega))
    rwa [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at this
  have e2 : ∀ t : Fin d.m, 2 * d.e t < 48 := fun t => by
    have := h1 t (List.mem_range.2 t.2)
    rwa [Nat.blt_eq] at this
  refine ⟨fun t => by unfold thr; positivity, fun t => ?_, fun t c h0 hc => ?_, fun t c h0 hc h1 h2 => ?_, fun c e hc he hs => ?_, fun c e hc he hs => ?_⟩
  · have : 2 * (d.e t : ℝ) < 48 := by exact_mod_cast e2 t
    unfold thr
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; push_cast; linarith
  · obtain ⟨i, x, x0, x1, hi, rfl⟩ := exists_place G.N_pos h0
    unfold thr at hc
    rw [div_le_div_iff_of_pos_right (by norm_num)] at hc
    have ht : (d.e t : ℝ) ≤ 48 := by have := e2 t; exact_mod_cast (by omega : d.e t ≤ 48)
    have e0 : 0 < d.e t := by have : (0 : ℝ) < d.e t := by linarith
                              exact_mod_cast this
    unfold width
    rw [wid_eq G.N_pos t x0 x1 (by push_cast; linarith)]
    have i1 : i ≤ d.e t := by have : (i : ℝ) ≤ d.e t := by linarith
                              exact_mod_cast this
    have z1 := G.W_zero t i i1 e0
    rcases x0.eq_or_lt with h | h
    · simp only [← h, z1]; ring
    · have i2 : i + 1 ≤ d.e t := by
        have : (i : ℝ) < d.e t := by linarith
        have : i < d.e t := by exact_mod_cast this
        omega
      have z2 := G.W_zero t (i + 1) i2 e0
      rw [z1, z2]; ring
  · have hq' : ∀ k : ℕ, d.e t < k → k ≤ 48 - d.e t → (0 : ℝ) < d.w t k := by
      intro k k1 k2
      unfold posOK at hq
      rw [List.all_eq_true] at hq
      have := hq t (List.mem_range.2 t.2)
      rw [Bool.or_eq_true, List.all_eq_true, Nat.beq_eq] at this
      have := this.resolve_left (fun h => by simp only [h, Nat.cast_zero, lt_irrefl] at h0) k (List.mem_range.2 (by omega))
      simp only [Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at this
      exact_mod_cast (by omega : 0 < d.w t k)
    have c0 : 0 < c := lt_of_le_of_lt (by unfold thr; positivity) hc
    obtain ⟨i, x, x0, x1, hi, rfl⟩ := exists_place G.N_pos c0
    unfold thr at hc h2
    rw [div_lt_div_iff_of_pos_right (by norm_num)] at hc
    rw [div_lt_one (by norm_num)] at h1
    have ei : d.e t ≤ i := by
      have : (d.e t : ℝ) < ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
      have : d.e t < i + 1 := by exact_mod_cast this
      omega
    have up : (i : ℝ) + x < 48 - d.e t ∨ d.e t = 0 := by
      rcases Nat.eq_zero_or_pos (d.e t) with h | h
      · exact Or.inr h
      · left
        have : (0 : ℝ) < d.e t := by exact_mod_cast h
        by_contra hcon
        refine h2 ⟨by positivity, ?_⟩
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by norm_num)]
        push_cast; linarith
    have et := e2 t
    have i48 : i + 1 ≤ 48 - d.e t := by
      have : ((i + d.e t : ℕ) : ℝ) < ((48 : ℕ) : ℝ) := by
        push_cast at h1 ⊢
        rcases up with h | h
        · linarith
        · rw [h]; push_cast; linarith
      have : i + d.e t < 48 := by exact_mod_cast this
      omega
    unfold width
    rw [wid_eq G.N_pos t x0 x1 h1.le]
    have b := hq' (i + 1) (by omega) i48
    have a : (0 : ℝ) ≤ d.w t i := Nat.cast_nonneg _
    rcases x0.eq_or_lt with h | h
    · have : d.e t < i := by
        have : (d.e t : ℝ) < i := by linarith
        exact_mod_cast this
      have := hq' i this (by omega)
      rw [← h]; simpa using this
    · have := mul_pos h b
      have := mul_nonneg (sub_nonneg.2 x1.le) a
      linarith
  · refine lift G one_conv (fun i j hij => ?_) hc he hs
    have := sumN_eq d one_le_N i j
    have : ((2 * d.q i j + sumN d oneN i j d.m : ℕ) : ℝ) ≤ ((2 * (C + D) : ℕ) : ℝ) := by exact_mod_cast (k i j hij).1
    push_cast at this
    linarith
  · refine lift G two_conv (fun i j hij => ?_) hc he hs
    have := sumN_eq d two_le_N i j
    have : ((2 * d.q i j + sumN d twoN i j d.m : ℕ) : ℝ) ≤ ((2 * (C + 2 * D) : ℕ) : ℝ) := by exact_mod_cast (k i j hij).2
    push_cast at this
    linarith

theorem isTable {d : Data} {L B C : ℕ} (h : d.OK L B C) : IsTable (fun t : Fin d.m => (d.p t : ℝ)) (width d) L B C := (isGrid h).isTable

end ActivePairs
