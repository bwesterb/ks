import EightMargin.Tables

/-!
# The score of two rays in the strip `1 - δ ≤ c + d ≤ 1` (056bp36, section 2)

`strip`: with `A(i, j) = U(i) + U(j) - Q(i, j)` on the grid and `t = N δ₀ < 1`, the interpolated score is at least `β` in the strip as soon as `β ≤ A(i, j)` on `i + j = N` and
`β ≤ (1 - t) A(i + 1, j) + t A(i, j)`, `β ≤ (1 - t) A(i, j + 1) + t A(i, j)` on `i + j = N - 1`; if both heights exceed `s / N` this is needed only for `s ≤ i, j`.
`rowOK`: the check of this for `t = N / D`, in whole numbers, by the kernel.  `Score`: what the count needs of a table.
-/

open Real Set

namespace WiderMargin
open NineRequired EightMargin

section strip
variable {ι : Type} [Fintype ι] {N : ℕ} {p : ι → ℝ} {W : ι → ℕ → ℝ} {e : ι → ℕ} {Q : ℕ → ℕ → ℝ} {L B C : ℝ}

/-- Between `X` (at 0) and `(1 - t) X + t Y` (at `t`). -/
theorem between {X Y β k t : ℝ} (k0 : 0 ≤ k) (kt : k ≤ t) (h0 : β ≤ X) (h1 : β ≤ (1 - t) * X + t * Y) : β ≤ (1 - k) * X + k * Y := by
  rcases (k0.trans kt).eq_or_lt with h | h
  · have : k = 0 := by linarith
    subst this; linarith
  · have a := mul_le_mul_of_nonneg_left h1 k0
    have b := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 kt)
    have : t * β ≤ t * ((1 - k) * X + k * Y) := by linarith
    exact le_of_mul_le_mul_left this h

theorem strip (G : IsGrid N p W e Q L B C) {s : ℕ} {t β : ℝ} (ht : t < 1) (h0 : ∀ i j, i + j = N → β ≤ ∑ r, W r i + ∑ r, W r j - Q i j)
    (h1 : ∀ i j, i + j + 1 = N → s ≤ i → s ≤ j → β ≤ (1 - t) * (∑ r, W r (i + 1) + ∑ r, W r j - Q (i + 1) j) + t * (∑ r, W r i + ∑ r, W r j - Q i j))
    (h2 : ∀ i j, i + j + 1 = N → s ≤ i → s ≤ j → β ≤ (1 - t) * (∑ r, W r i + ∑ r, W r (j + 1) - Q i (j + 1)) + t * (∑ r, W r i + ∑ r, W r j - Q i j))
    {c d h : ℝ} (hc : 0 < c) (hd : 0 < d) (hsc : s ≤ N * c) (hsd : s ≤ N * d) (hN : N * h ≤ t) (hs : 1 - h ≤ c + d) (hs1 : c + d ≤ 1) :
    β ≤ U (wid N W) c + U (wid N W) d - ov p (wid N W) c d := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast G.N_pos
  obtain ⟨i, x, x0, x1, hi, rfl⟩ := exists_place G.N_pos hc
  obtain ⟨j, y, y0, y1, hj, rfl⟩ := exists_place G.N_pos hd
  have si : s ≤ i := by
    have : (s : ℝ) ≤ i + x := by have := hsc; rwa [mul_div_cancel₀ _ hN'.ne'] at this
    have : (s : ℝ) < i + 1 := by linarith
    have : s < i + 1 := by exact_mod_cast this
    omega
  have sj : s ≤ j := by
    have : (s : ℝ) ≤ j + y := by have := hsd; rwa [mul_div_cancel₀ _ hN'.ne'] at this
    have : (s : ℝ) < j + 1 := by linarith
    have : s < j + 1 := by exact_mod_cast this
    omega
  rw [← add_div, div_le_one hN'] at hs1
  rw [← add_div, le_div_iff₀ hN'] at hs
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [U_eq G.N_pos x0 x1 (by linarith), U_eq G.N_pos y0 y1 (by linarith)]
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = N - ((i + x) + (j + y)) := ⟨_, rfl⟩
  have k0 : 0 ≤ k := by linarith
  have k1 : k ≤ t := by linarith
  rcases le_or_gt (x + y) 1 with hxy | hxy
  · have a := cell_lower G (i := i) (j := j) x0 x1 y0 y1 (by linarith) hi hj hxy
    have m1 : (N : ℝ) < i + j + 2 := by linarith
    have m2 : (i : ℝ) + j ≤ N := by linarith
    have m1' : N < i + j + 2 := by exact_mod_cast m1
    have m2' : i + j ≤ N := by exact_mod_cast m2
    rcases (by omega : i + j = N ∨ i + j + 1 = N) with e | e
    · have e' : (i : ℝ) + j = N := by exact_mod_cast e
      have hx : x = 0 := by linarith
      have hy : y = 0 := by linarith
      subst hx; subst hy
      have := h0 i j e
      linarith
    · have e' : (i : ℝ) + j + 1 = N := by exact_mod_cast e
      have hkk : k = 1 - (x + y) := by linarith
      have b1 := mul_le_mul_of_nonneg_left (between k0 k1 (h0 (i + 1) j (by omega)) (h1 i j e si sj)) x0
      have b2 := mul_le_mul_of_nonneg_left (between k0 k1 (h0 i (j + 1) (by omega)) (h2 i j e si sj)) y0
      have pos : 0 < x + y := by linarith
      rw [hkk] at b1 b2
      generalize ∑ r, W r i = u at *
      generalize ∑ r, W r j = u' at *
      generalize ∑ r, W r (i + 1) = z at *
      generalize ∑ r, W r (j + 1) = z' at *
      refine le_of_mul_le_mul_left ?_ pos
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left a _) pos.le)
      linarith
  · have ⟨m, a⟩ := cell_upper G (i := i) (j := j) x0 x1 y0 y1 (by linarith) hxy
    have m1 : (N : ℝ) < i + j + 3 := by linarith
    have m1' : N < i + j + 3 := by exact_mod_cast m1
    have e : i + j + 2 = N := by omega
    have e' : (i : ℝ) + j + 2 = N := by exact_mod_cast e
    have hkk : k = (1 - y) + (1 - x) := by linarith
    have b1 := mul_le_mul_of_nonneg_left (between k0 k1 (h0 (i + 1) (j + 1) (by omega)) (h2 (i + 1) j (by omega) (by omega) sj)) (show 0 ≤ 1 - y by linarith)
    have b2 := mul_le_mul_of_nonneg_left (between k0 k1 (h0 (i + 1) (j + 1) (by omega)) (h1 i (j + 1) (by omega) si (by omega))) (show 0 ≤ 1 - x by linarith)
    have pos : 0 < (1 - y) + (1 - x) := by linarith
    rw [hkk] at b1 b2
    generalize ∑ r, W r i = u at *
    generalize ∑ r, W r j = u' at *
    generalize ∑ r, W r (i + 1) = z at *
    generalize ∑ r, W r (j + 1) = z' at *
    refine le_of_mul_le_mul_left ?_ pos
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left a _) pos.le)
    linarith

end strip

/-- **The strip check** for `D` and `s` (0 or 1: the first and last index are left out for `s = 1`), `f = D β`. -/
def rowOK (N : ℕ) (d : Data) (D s f : ℕ) : Bool :=
  ((List.range (N + 1)).all fun i => Nat.ble (f + D * d.q i (N - i)) (D * (d.u i + d.u (N - i)))) &&
    (List.range N).all fun i => Nat.blt i s || (Nat.blt (N - 1 - i) s ||
      (Nat.ble (f + ((D - N) * d.q (i + 1) (N - 1 - i) + N * d.q i (N - 1 - i))) ((D - N) * (d.u (i + 1) + d.u (N - 1 - i)) + N * (d.u i + d.u (N - 1 - i))) &&
        Nat.ble (f + ((D - N) * d.q i (N - i) + N * d.q i (N - 1 - i))) ((D - N) * (d.u i + d.u (N - i)) + N * (d.u i + d.u (N - 1 - i)))))

/-- **What the count needs of a table**: widths `w`, sum of the weights `P`, score `L` of three rays, cost `C` of a contact, and the score `β` of two rays whose heights exceed `η` and have a sum between
`1 - δ` and 1. -/
structure Score {ι : Type} [Fintype ι] (p : ι → ℝ) (w : ι → ℝ → ℝ) (P L C δ η β : ℝ) : Prop where
  sum : ∑ t, p t = P
  p_nonneg : ∀ t, 0 ≤ p t
  w_nonneg : ∀ t c, 0 ≤ w t c
  w_le : ∀ t c, w t c ≤ p t
  triple : ∀ c d f, 0 < c → 0 < d → 0 < f → c + d + f = 1 → L ≤ U w c + U w d + U w f - ov p w c d - ov p w c f - ov p w d f
  pair : ∀ c d, η < c → η < d → 1 - δ ≤ c + d → c + d ≤ 1 → β ≤ U w c + U w d - ov p w c d
  contact : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → ov p w c d ≤ C

/-- **The strip check is right.** -/
theorem score {N : ℕ} {d : Data} {L B C D s f : ℕ} (G : IsGrid N (fun t : Fin d.m => (d.p t : ℝ)) (fun t k => (d.w t k : ℝ)) (fun t => d.e t)
      (fun i j => (d.q i j : ℝ)) L B C ∧ ∀ k ≤ N, ∑ t : Fin d.m, ((d.w t k : ℕ) : ℝ) = (d.u k : ℝ)) (hD : N < D) (h : rowOK N d D s f = true) :
    Score (fun t : Fin d.m => (d.p t : ℝ)) (wid N fun (t : Fin d.m) k => (d.w t k : ℝ)) (d.P : ℝ) L C (1 / D) (s / N) (f / D) := by
  obtain ⟨G, hu⟩ := G
  have T := G.isTable
  have hN : (0 : ℝ) < N := by exact_mod_cast G.N_pos
  have hD' : (N : ℝ) < D := by exact_mod_cast hD
  have D0 : (0 : ℝ) < D := hN.trans hD'
  have cD : ((D - N : ℕ) : ℝ) = D - N := by rw [Nat.cast_sub hD.le]
  unfold rowOK at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨ha, hb⟩ := h
  have hb' : ∀ i j, i + j + 1 = N → s ≤ i → s ≤ j →
      f + ((D - N) * d.q (i + 1) j + N * d.q i j) ≤ (D - N) * (d.u (i + 1) + d.u j) + N * (d.u i + d.u j) ∧
      f + ((D - N) * d.q i (j + 1) + N * d.q i j) ≤ (D - N) * (d.u i + d.u (j + 1)) + N * (d.u i + d.u j) := by
    intro i j hij h1 h2
    have := hb i (List.mem_range.2 (by omega))
    rw [show N - 1 - i = j by omega, show N - i = j + 1 by omega] at this
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at this
    rcases this with h | h | h
    · omega
    · omega
    · exact h
  refine ⟨Data.P_eq, T.p_nonneg, T.w_nonneg, T.w_le, T.triple, fun c e hc he h1 h2 => ?_, T.contact⟩
  have s0 : (0 : ℝ) ≤ s / N := by positivity
  rw [div_lt_iff₀ hN] at hc he
  have sn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have c0 : 0 < c := by by_contra h; push Not at h; nlinarith
  have e0 : 0 < e := by by_contra h; push Not at h; nlinarith
  have key : ∀ X Y : ℝ, (f : ℝ) ≤ (D - N) * X + N * Y → (f : ℝ) / D ≤ (1 - N / D) * X + N / D * Y := by
    intro X Y h
    rw [div_le_iff₀ D0]
    have : ((1 - (N : ℝ) / D) * X + N / D * Y) * D = (D - N) * X + N * Y := by field_simp
    rwa [this]
  refine strip G (s := s) (t := N / D) (h := 1 / D) ((div_lt_one D0).2 hD') (fun i j hij => ?_) (fun i j hij si sj => key _ _ ?_) (fun i j hij si sj => key _ _ ?_)
    c0 e0 (by linarith) (by linarith) (by rw [mul_one_div]) h1 h2
  · have := ha i (List.mem_range.2 (by omega))
    rw [Nat.ble_eq, show N - i = j by omega] at this
    rw [hu i (by omega), hu j (by omega), div_le_iff₀ D0]
    have : ((f + D * d.q i j : ℕ) : ℝ) ≤ ((D * (d.u i + d.u j) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  · have := (hb' i j hij si sj).1
    rw [hu i (by omega), hu j (by omega), hu (i + 1) (by omega)]
    have : ((f + ((D - N) * d.q (i + 1) j + N * d.q i j) : ℕ) : ℝ) ≤ (((D - N) * (d.u (i + 1) + d.u j) + N * (d.u i + d.u j) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [cD] at this
    linarith
  · have := (hb' i j hij si sj).2
    rw [hu i (by omega), hu j (by omega), hu (j + 1) (by omega)]
    have : ((f + ((D - N) * d.q i (j + 1) + N * d.q i j) : ℕ) : ℝ) ≤ (((D - N) * (d.u i + d.u (j + 1)) + N * (d.u i + d.u j) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [cD] at this
    linarith

end WiderMargin
