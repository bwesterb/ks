import EightMargin.TablesN

/-!
# Two rays whose heights have a sum between `M / N` and 1

`linesOK N d M A`: on every line `c + d = s / N` of the grid with `M ≤ s ≤ N` the value `U + U - Q` is at least `A`.  The strip
`M / N ≤ c + d ≤ 1` is a union of grid triangles, so `A` is a bound on the whole strip (027h, section 1; there `N = 32`, `M = 30`).
-/

open Real Set

namespace NineCuts
open NineRequired EightMargin

def linesOK (N : ℕ) (d : Data) (M A : ℕ) : Bool :=
  (List.range (N + 1)).all fun i => (List.range (N + 1 - i)).all fun j =>
    Nat.blt (i + j) M || Nat.ble (A + d.q i j) (d.u i + d.u j)

variable {ι : Type} [Fintype ι] {N M : ℕ} {p : ι → ℝ} {W : ι → ℕ → ℝ} {e : ι → ℕ} {Q : ℕ → ℕ → ℝ} {L B C A : ℝ}

theorem strip_const (G : IsGrid N p W e Q L B C) (h1 : ∀ i j, M ≤ i + j → i + j ≤ N → A ≤ ∑ t, W t i + ∑ t, W t j - Q i j) {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hs : (M : ℝ) / N ≤ c + d) (hs1 : c + d ≤ 1) :
    A ≤ U (wid N W) c + U (wid N W) d - ov p (wid N W) c d := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast G.N_pos
  obtain ⟨i, x, x0, x1, hi, rfl⟩ := exists_place G.N_pos hc
  obtain ⟨j, y, y0, y1, hj, rfl⟩ := exists_place G.N_pos hd
  rw [← add_div, div_le_one hN'] at hs1
  rw [← add_div, div_le_div_iff_of_pos_right hN'] at hs
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [U_eq G.N_pos x0 x1 (by linarith), U_eq G.N_pos y0 y1 (by linarith)]
  rcases le_or_gt (x + y) 1 with hxy | hxy
  · have a := cell_lower G (i := i) (j := j) x0 x1 y0 y1 (by linarith) hi hj hxy
    rcases (add_nonneg x0 y0).eq_or_lt with h0 | h0
    · have hx : x = 0 := by linarith
      have hy : y = 0 := by linarith
      subst hx; subst hy
      have b1 : (i : ℝ) + j ≤ N := by linarith
      have b2 : (M : ℝ) ≤ i + j := by linarith
      have := h1 i j (by exact_mod_cast b2) (by exact_mod_cast b1)
      linarith
    · have b1 : (i : ℝ) + j < N := by linarith
      have b1' : i + j < N := by exact_mod_cast b1
      have b2 : (M : ℝ) ≤ i + j + 1 := by linarith
      have b2' : M ≤ i + j + 1 := by exact_mod_cast b2
      have l1 := mul_le_mul_of_nonneg_left (h1 (i + 1) j (by omega) (by omega)) x0
      have l2 := mul_le_mul_of_nonneg_left (h1 i (j + 1) (by omega) (by omega)) y0
      rcases Nat.lt_or_ge (i + j) M with h | h
      · -- the lower corner lies outside the strip: the point is on the line `M`
        have e1 : x + y = 1 := by
          have : (i : ℝ) + j + 1 ≤ M := by exact_mod_cast h
          linarith
        have hy : y = 1 - x := by linarith
        subst hy
        linarith
      · have l0 := mul_le_mul_of_nonneg_left (h1 i j h b1'.le) (show 0 ≤ 1 - x - y by linarith)
        linarith
  · obtain ⟨m, a⟩ := cell_upper G (i := i) (j := j) x0 x1 y0 y1 (by linarith) hxy
    have b2 : (M : ℝ) < i + j + 2 := by linarith
    have b2' : M < i + j + 2 := by exact_mod_cast b2
    have l1 := mul_le_mul_of_nonneg_left (h1 (i + 1) j (by omega) (by omega)) (show 0 ≤ 1 - y by linarith)
    have l2 := mul_le_mul_of_nonneg_left (h1 i (j + 1) (by omega) (by omega)) (show 0 ≤ 1 - x by linarith)
    have l3 := mul_le_mul_of_nonneg_left (h1 (i + 1) (j + 1) (by omega) (by omega)) (show 0 ≤ x + y - 1 by linarith)
    linarith

/-- A list that passes the tests serves for pairs with height sum at least `1 - δ = M / N`. -/
theorem tiltM {d : Data} {L B C A : ℕ} (h : OK N d L B C) (hN : 0 < N) (hl : linesOK N d M A = true) {δ : ℝ} (hδ : (M : ℝ) / N = 1 - δ) :
    Tilt (fun t : Fin d.m => (d.p t : ℝ)) (wid N fun (t : Fin d.m) k => (d.w t k : ℝ)) (d.P : ℝ) L C δ A := by
  obtain ⟨G, hu⟩ := isGrid hN h
  have T := G.isTable
  refine ⟨Data.P_eq, T.p_nonneg, T.w_nonneg, T.w_le, T.triple, fun c e hc he h1 h2 => ?_, T.contact⟩
  refine strip_const G (M := M) (fun i j h3 h4 => ?_) hc he (hδ ▸ h1) h2
  unfold linesOK at hl
  rw [List.all_eq_true] at hl
  have := hl i (List.mem_range.2 (by omega))
  rw [List.all_eq_true] at this
  have := this j (List.mem_range.2 (by omega))
  rw [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at this
  have := this.resolve_left (by omega)
  rw [hu i (by omega), hu j (by omega)]
  have : ((A + d.q i j : ℕ) : ℝ) ≤ ((d.u i + d.u j : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this
  linarith

end NineCuts
