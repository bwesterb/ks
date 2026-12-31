import EightMargin.CheckerN
import SevenApart.Table

/-!
# Tables on any grid, and the bound for two rays whose heights have a sum just below 1

`NineRequired.Data` with `N` in place of 48.  New is `strip`: if `U + U - Q` is at least `B` on the line `c + d = 1` and at least `B₁` on
the line `c + d = 1 - 1 / N` of the grid, then it is at least `B - N h (B - B₁)` for `1 - h ≤ c + d ≤ 1`, `h ≤ 1 / N`
(027d: `A ≥ B - G (1 - c - d)` with `G = N (B - B₁)`).
-/

open Real Set

namespace EightMargin
open NineRequired

/-- All edges with `c = i / N`. -/
def edgesOK (N : ℕ) (d : Data) (i : ℕ) (Ts : List Tree) : Bool :=
  (List.range (N - i)).all fun j => ckN N (d.active i j d.m) i j (d.q i j) (d.q i (j + 1)) (Ts.getD j (.c 0)) 0 1

/-- The list data have the right lengths, `0 ≤ w ≤ p`, and `w` vanishes up to the activation index. -/
def shapeOK (N : ℕ) (d : Data) : Bool :=
  Nat.beq d.ws.length (N + 1) && ((List.range (N + 1)).all fun k => Nat.beq (d.ws.getD k []).length d.m &&
    (List.range d.m).all fun t => Nat.ble (d.w t k) (d.p t) && (Nat.beq (d.e t) 0 || Nat.blt (d.e t) k || Nat.beq (d.w t k) 0))

/-- The inequalities at the knots. -/
def knotsOK (N : ℕ) (d : Data) (L B C : ℕ) : Bool :=
  ((List.range (N + 1)).all fun i => (List.range (N + 1 - i)).all fun j =>
      Nat.ble (d.q i j) C && Nat.ble (L + (d.q i j + (d.q i (N - i - j) + d.q j (N - i - j)))) (d.u i + (d.u j + d.u (N - i - j)))) &&
    (List.range (N + 1)).all fun i => Nat.ble (B + d.q i (N - i)) (d.u i + d.u (N - i))

/-- The bound `B₁` on the line `i + j = N - 1`. -/
def lineOK (N : ℕ) (d : Data) (B₁ : ℕ) : Bool :=
  (List.range N).all fun i => Nat.ble (B₁ + d.q i (N - 1 - i)) (d.u i + d.u (N - 1 - i))

/-- A list that passes the three tests, `Ts` being the certificates for the edges. -/
structure OK (N : ℕ) (d : Data) (L B C : ℕ) : Prop where
  shape : shapeOK N d = true
  knots : knotsOK N d L B C = true
  edges : ∀ i < N, ∃ Ts, edgesOK N d i Ts = true

/-- A list that passes the tests is a grid (the proof of `NineRequired` with `N` for 48). -/
theorem isGrid {N : ℕ} (hN : 0 < N) {d : Data} {L B C : ℕ} (h : OK N d L B C) :
    IsGrid N (fun t : Fin d.m => (d.p t : ℝ)) (fun t k => (d.w t k : ℝ)) (fun t => d.e t) (fun i j => (d.q i j : ℝ)) L B C ∧
      ∀ k ≤ N, ∑ t : Fin d.m, ((d.w t k : ℕ) : ℝ) = (d.u k : ℝ) := by
  obtain ⟨hs, hk, he⟩ := h
  unfold shapeOK at hs
  rw [Bool.and_eq_true, Nat.beq_eq] at hs
  obtain ⟨hlen, hs⟩ := hs
  rw [List.all_eq_true] at hs
  have hs' : ∀ k < N + 1, (d.ws.getD k []).length = d.m ∧ ∀ t < d.m, d.w t k ≤ d.p t ∧ (d.e t = 0 ∨ d.e t < k ∨ d.w t k = 0) := by
    intro k hk
    have := hs k (List.mem_range.2 hk)
    rw [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at this
    refine ⟨this.1, fun t ht => ?_⟩
    have := this.2 t (List.mem_range.2 ht)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at this
    exact ⟨this.1, by tauto⟩
  have w0 : ∀ t k, N + 1 ≤ k → d.w t k = 0 := by
    intro t k hk
    unfold Data.w; rw [List.getD_eq_default _ _ (by omega : d.ws.length ≤ k)]; rfl
  have hu : ∀ k ≤ N, ∑ t : Fin d.m, ((d.w t k : ℕ) : ℝ) = (d.u k : ℝ) := fun k hk => Data.sum_getD _ _ (hs' k (by omega)).1
  unfold knotsOK at hk
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hk
  have k1 : ∀ i j, i + j ≤ N → d.q i j ≤ C ∧
      L + (d.q i j + (d.q i (N - i - j) + d.q j (N - i - j))) ≤ d.u i + (d.u j + d.u (N - i - j)) := by
    intro i j hij
    have := hk.1 i (List.mem_range.2 (by omega))
    rw [List.all_eq_true] at this
    have := this j (List.mem_range.2 (by omega))
    rwa [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at this
  refine ⟨⟨hN, fun t => Nat.cast_nonneg _, fun t k => Nat.cast_nonneg _, fun t k => ?_, fun t k h1 h2 => ?_,
      fun i j => by rw [Data.q_symm], fun i j hij τ t0 t1 => ?_, fun i j k hijk => ?_, fun i j hij => ?_, fun i j hij => ?_⟩, hu⟩
  · rcases lt_or_ge k (N + 1) with h | h
    · exact_mod_cast ((hs' k h).2 t t.2).1
    · rw [w0 _ _ h, Nat.cast_zero]; exact Nat.cast_nonneg _
  · rcases lt_or_ge k (N + 1) with h | h
    · rcases ((hs' k h).2 t t.2).2 with h | h | h
      · omega
      · omega
      · rw [h]; simp
    · rw [w0 _ _ h]; simp
  · obtain ⟨Ts, hT⟩ := he i (by omega)
    unfold edgesOK at hT
    rw [List.all_eq_true] at hT
    have h := ckN_sound hij _ 0 1 (by norm_num) (hT j (List.mem_range.2 (by omega))) τ t0 t1
    rw [Data.active_sum, Finset.sum_range] at h
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, div_one] at h
    exact_mod_cast h
  · have := (k1 i j (by omega)).2
    rw [show N - i - j = k by omega] at this
    rw [hu i (by omega), hu j (by omega), hu k (by omega)]
    have : ((L + (d.q i j + (d.q i k + d.q j k)) : ℕ) : ℝ) ≤ ((d.u i + (d.u j + d.u k) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  · have := hk.2 i (List.mem_range.2 (by omega))
    rw [Nat.ble_eq, show N - i = j by omega] at this
    rw [hu i (by omega), hu j (by omega)]
    have : ((B + d.q i j : ℕ) : ℝ) ≤ ((d.u i + d.u j : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  · exact_mod_cast (k1 i j hij).1


section strip
variable {ι : Type} [Fintype ι] {N : ℕ} {p : ι → ℝ} {W : ι → ℕ → ℝ} {e : ι → ℕ} {Q : ℕ → ℕ → ℝ} {L B C B₁ : ℝ}

theorem strip (G : IsGrid N p W e Q L B C) (h1 : ∀ i j, i + j + 1 = N → B₁ ≤ ∑ t, W t i + ∑ t, W t j - Q i j) (hB : B₁ ≤ B) {c d h : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hN : N * h ≤ 1) (hs : 1 - h ≤ c + d) (hs1 : c + d ≤ 1) :
    B - N * h * (B - B₁) ≤ U (wid N W) c + U (wid N W) d - ov p (wid N W) c d := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast G.N_pos
  obtain ⟨i, x, x0, x1, hi, rfl⟩ := exists_place G.N_pos hc
  obtain ⟨j, y, y0, y1, hj, rfl⟩ := exists_place G.N_pos hd
  rw [← add_div, div_le_one hN'] at hs1
  rw [← add_div, le_div_iff₀ hN'] at hs
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [U_eq G.N_pos x0 x1 (by linarith), U_eq G.N_pos y0 y1 (by linarith)]
  -- `k = N - N (c + d)`
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = N - ((i + x) + (j + y)) := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by linarith
  have k1 : k ≤ N * h := by linarith
  have key : (1 - k) * B + k * B₁ ≤ (1 - x) * ∑ t, W t i + x * ∑ t, W t (i + 1) + ((1 - y) * ∑ t, W t j + y * ∑ t, W t (j + 1)) -
      ov p (wid N W) ((i + x) / N) ((j + y) / N) := by
    rcases le_or_gt (x + y) 1 with hxy | hxy
    · have a := cell_lower G (i := i) (j := j) x0 x1 y0 y1 (by linarith) hi hj hxy
      have m1 : (N : ℝ) < i + j + 3 := by linarith
      have m2 : (i : ℝ) + j ≤ N := by linarith
      have m1' : N < i + j + 3 := by exact_mod_cast m1
      have m2' : i + j ≤ N := by exact_mod_cast m2
      rcases (by omega : i + j = N ∨ i + j + 1 = N ∨ i + j + 2 = N) with e | e | e
      · have e' : (i : ℝ) + j = N := by exact_mod_cast e
        have hx : x = 0 := by linarith
        have hy : y = 0 := by linarith
        have hk0 : k = 0 := by linarith
        subst hx; subst hy; subst hk0
        have := G.pair i j e
        linarith
      · have e' : (i : ℝ) + j + 1 = N := by exact_mod_cast e
        have hkk : k = 1 - x - y := by linarith
        have l0 := mul_le_mul_of_nonneg_left (h1 i j e) k0
        have l1 := mul_le_mul_of_nonneg_left (G.pair (i + 1) j (by omega)) x0
        have l2 := mul_le_mul_of_nonneg_left (G.pair i (j + 1) (by omega)) y0
        subst hkk
        linarith
      · have e' : (i : ℝ) + j + 2 = N := by exact_mod_cast e
        have hkk : k = 1 := by linarith
        have hy : y = 1 - x := by linarith
        have l1 := mul_le_mul_of_nonneg_left (h1 (i + 1) j (by omega)) x0
        have l2 := mul_le_mul_of_nonneg_left (h1 i (j + 1) (by omega)) y0
        subst hkk; subst hy
        linarith
    · have ⟨m, a⟩ := cell_upper G (i := i) (j := j) x0 x1 y0 y1 (by linarith) hxy
      have m1 : (N : ℝ) < i + j + 3 := by linarith
      have m1' : N < i + j + 3 := by exact_mod_cast m1
      have e : i + j + 2 = N := by omega
      have e' : (i : ℝ) + j + 2 = N := by exact_mod_cast e
      have l1 := mul_le_mul_of_nonneg_left (h1 (i + 1) j (by omega)) (show 0 ≤ 1 - y by linarith)
      have l2 := mul_le_mul_of_nonneg_left (h1 i (j + 1) (by omega)) (show 0 ≤ 1 - x by linarith)
      have l3 := mul_le_mul_of_nonneg_left (G.pair (i + 1) (j + 1) (by omega)) (show 0 ≤ x + y - 1 by linarith)
      have hkk : k = 2 - x - y := by linarith
      subst hkk
      linarith
  refine le_trans ?_ key
  nlinarith [mul_le_mul_of_nonneg_right k1 (sub_nonneg.2 hB)]

end strip

/-- **A table that serves for tilted pairs**: as `NineRequired.IsTable`, but the bound `β` for two rays holds whenever their heights have a
sum between `1 - δ` and 1.  `P` is the sum of the weights. -/
structure Tilt {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ) (P L C δ β : ℝ) : Prop where
  sum : ∑ t, p t = P
  p_nonneg : ∀ t, 0 ≤ p t
  w_nonneg : ∀ t c, 0 ≤ w t c
  w_le : ∀ t c, w t c ≤ p t
  triple : ∀ c d f, 0 < c → 0 < d → 0 < f → c + d + f = 1 → L ≤ U w c + U w d + U w f - ov p w c d - ov p w c f - ov p w d f
  pair : ∀ c d, 0 < c → 0 < d → 1 - δ ≤ c + d → c + d ≤ 1 → β ≤ U w c + U w d - ov p w c d
  contact : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → ov p w c d ≤ C

theorem tilt {N : ℕ} {d : Data} {L B C B₁ : ℕ} (G : IsGrid N (fun t : Fin d.m => (d.p t : ℝ)) (fun t k => (d.w t k : ℝ)) (fun t => d.e t)
      (fun i j => (d.q i j : ℝ)) L B C ∧ ∀ k ≤ N, ∑ t : Fin d.m, ((d.w t k : ℕ) : ℝ) = (d.u k : ℝ))
    (hl : lineOK N d B₁ = true) (hB : B₁ ≤ B) {δ : ℝ} (hδ : N * δ ≤ 1) :
    Tilt (fun t : Fin d.m => (d.p t : ℝ)) (wid N fun (t : Fin d.m) k => (d.w t k : ℝ)) (d.P : ℝ) L C δ (B - N * δ * (B - B₁)) := by
  obtain ⟨G, hu⟩ := G
  have T := G.isTable
  refine ⟨Data.P_eq, T.p_nonneg, T.w_nonneg, T.w_le, T.triple, fun c e hc he h1 h2 => ?_, T.contact⟩
  refine strip G (fun i j hij => ?_) (by exact_mod_cast hB) hc he hδ h1 h2
  unfold lineOK at hl
  rw [List.all_eq_true] at hl
  have := hl i (List.mem_range.2 (by omega))
  rw [Nat.ble_eq, show N - 1 - i = j by omega] at this
  rw [hu i (by omega), hu j (by omega)]
  have : ((B₁ + d.q i j : ℕ) : ℝ) ≤ ((d.u i + d.u j : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this
  linarith

end EightMargin
