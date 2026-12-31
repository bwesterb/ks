import SelectedAfterDeletion.Data.TAE0
import SelectedAfterDeletion.Data.TAE1
import SelectedAfterDeletion.Data.TAE2
import SelectedAfterDeletion.Data.TAE3
import NineRequired.Count
import SevenApart.Table

/-!
# The five prices of the two tables (068b, section 2)

The arcs and the interpolation are those of 027b (`NineRequired`).  New: linear inequalities in which single overlaps count twice.
-/

open NineRequired

namespace SelectedAfterDeletion

variable {ι : Type} [Fintype ι] {N : ℕ} {p : ι → ℝ} {W : ι → ℕ → ℝ} {e : ι → ℕ} {Q : ℕ → ℕ → ℝ} {L B C : ℝ}

/-- Between the knots: three heights with sum 1, overlaps with weights. -/
theorem triple_ext (G : IsGrid N p W e Q L B C) {l₁ l₂ l₃ K : ℝ} (h₁ : 0 ≤ l₁) (h₂ : 0 ≤ l₂) (h₃ : 0 ≤ l₃)
    (H : ∀ i j k, i + j + k = N → K ≤ ∑ t, W t i + ∑ t, W t j + ∑ t, W t k - l₁ * Q i j - l₂ * Q i k - l₃ * Q j k) (c d f : ℝ) (hc : 0 < c) (hd : 0 < d) (hf : 0 < f) (hs : c + d + f = 1) :
    K ≤ U (wid N W) c + U (wid N W) d + U (wid N W) f - l₁ * ov p (wid N W) c d - l₂ * ov p (wid N W) c f - l₃ * ov p (wid N W) d f := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast G.N_pos
  obtain ⟨i, x, x0, x1, hi, rfl⟩ := exists_place G.N_pos hc
  obtain ⟨j, y, y0, y1, hj, rfl⟩ := exists_place G.N_pos hd
  obtain ⟨k, z, z0, z1, hk, rfl⟩ := exists_place G.N_pos hf
  have hs' : (i + x) + (j + y) + (k + z) = N := by field_simp at hs; exact hs
  rw [U_eq G.N_pos x0 x1 (by linarith), U_eq G.N_pos y0 y1 (by linarith), U_eq G.N_pos z0 z1 (by linarith)]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x + y + z = m := ⟨(N : ℤ) - i - j - k, by push_cast; linarith⟩
  have m0 : (-1 : ℝ) < m := by linarith
  have m1 : (m : ℝ) < 3 := by linarith
  have m0' : -1 < m := by exact_mod_cast m0
  have m1' : m < 3 := by exact_mod_cast m1
  obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  · push_cast at hm
    have hx : x = 0 := by linarith
    have hy : y = 0 := by linarith
    have hz : z = 0 := by linarith
    subst hx; subst hy; subst hz
    have a := mul_le_mul_of_nonneg_left (cell_lower G (i := i) (j := j) x0 x1 y0 y1 (by linarith) hi hj (by linarith)) h₁
    have b := mul_le_mul_of_nonneg_left (cell_lower G (i := i) (j := k) x0 x1 z0 z1 (by linarith) hi hk (by linarith)) h₂
    have c := mul_le_mul_of_nonneg_left (cell_lower G (i := j) (j := k) y0 y1 z0 z1 (by linarith) hj hk (by linarith)) h₃
    have := H i j k (by have : ((i + j + k : ℕ) : ℝ) = N := by push_cast; linarith
                        exact_mod_cast this)
    linarith
  · push_cast at hm
    have a := mul_le_mul_of_nonneg_left (cell_lower G (i := i) (j := j) x0 x1 y0 y1 (by linarith) hi hj (by linarith)) h₁
    have b := mul_le_mul_of_nonneg_left (cell_lower G (i := i) (j := k) x0 x1 z0 z1 (by linarith) hi hk (by linarith)) h₂
    have c := mul_le_mul_of_nonneg_left (cell_lower G (i := j) (j := k) y0 y1 z0 z1 (by linarith) hj hk (by linarith)) h₃
    have n : i + j + k + 1 = N := by
      have : ((i + j + k + 1 : ℕ) : ℝ) = N := by push_cast; linarith
      exact_mod_cast this
    have v1 := mul_le_mul_of_nonneg_left (H (i + 1) j k (by omega)) x0
    have v2 := mul_le_mul_of_nonneg_left (H i (j + 1) k (by omega)) y0
    have v3 := mul_le_mul_of_nonneg_left (H i j (k + 1) (by omega)) z0
    have hz : z = 1 - x - y := by linarith
    subst hz
    linear_combination a + b + c + v1 + v2 + v3
  · push_cast at hm
    have a := mul_le_mul_of_nonneg_left (cell_upper G (i := i) (j := j) x0 x1 y0 y1 (by linarith) (by linarith)).2 h₁
    have b := mul_le_mul_of_nonneg_left (cell_upper G (i := i) (j := k) x0 x1 z0 z1 (by linarith) (by linarith)).2 h₂
    have c := mul_le_mul_of_nonneg_left (cell_upper G (i := j) (j := k) y0 y1 z0 z1 (by linarith) (by linarith)).2 h₃
    have n : i + j + k + 2 = N := by
      have : ((i + j + k + 2 : ℕ) : ℝ) = N := by push_cast; linarith
      exact_mod_cast this
    have v1 := mul_le_mul_of_nonneg_left (H i (j + 1) (k + 1) (by omega)) (show 0 ≤ 1 - x by linarith)
    have v2 := mul_le_mul_of_nonneg_left (H (i + 1) j (k + 1) (by omega)) (show 0 ≤ 1 - y by linarith)
    have v3 := mul_le_mul_of_nonneg_left (H (i + 1) (j + 1) k (by omega)) (show 0 ≤ 1 - z by linarith)
    have hz : z = 2 - x - y := by linarith
    subst hz
    linear_combination a + b + c + v1 + v2 + v3

/-- Two heights with sum 1. -/
theorem pair_ext (G : IsGrid N p W e Q L B C) {l K : ℝ} (hl : 0 ≤ l) (H : ∀ i j, i + j = N → K ≤ ∑ t, W t i + ∑ t, W t j - l * Q i j) (c d : ℝ) (hc : 0 < c) (hd : 0 < d) (hs : c + d = 1) :
    K ≤ U (wid N W) c + U (wid N W) d - l * ov p (wid N W) c d := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast G.N_pos
  obtain ⟨i, x, x0, x1, hi, rfl⟩ := exists_place G.N_pos hc
  obtain ⟨j, y, y0, y1, hj, rfl⟩ := exists_place G.N_pos hd
  have hs' : (i + x) + (j + y) = N := by field_simp at hs; exact hs
  rw [U_eq G.N_pos x0 x1 (by linarith), U_eq G.N_pos y0 y1 (by linarith)]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, x + y = m := ⟨(N : ℤ) - i - j, by push_cast; linarith⟩
  have m0 : (-1 : ℝ) < m := by linarith
  have m1 : (m : ℝ) < 2 := by linarith
  have m0' : -1 < m := by exact_mod_cast m0
  have m1' : m < 2 := by exact_mod_cast m1
  have a := fun h => mul_le_mul_of_nonneg_left (cell_lower G (i := i) (j := j) x0 x1 y0 y1 (by linarith) hi hj h) hl
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · push_cast at hm
    have hx : x = 0 := by linarith
    have hy : y = 0 := by linarith
    subst hx; subst hy
    have a := a (by linarith)
    have := H i j (by have : ((i + j : ℕ) : ℝ) = N := by push_cast; linarith
                      exact_mod_cast this)
    linarith
  · push_cast at hm
    have a := a (by linarith)
    have n : i + j + 1 = N := by
      have : ((i + j + 1 : ℕ) : ℝ) = N := by push_cast; linarith
      exact_mod_cast this
    have v1 := mul_le_mul_of_nonneg_left (H (i + 1) j (by omega)) x0
    have v2 := mul_le_mul_of_nonneg_left (H i (j + 1) (by omega)) y0
    have hy : y = 1 - x := by linarith
    subst hy
    linear_combination a + v1 + v2

/-- **The prices of a table**, in millionths of one event; `P` is the sum of the weights, `U` the weighted chance that a ray of a height is selected, `ov` the bound for two rays at a right angle.
`A`, `B`: a base with three or two active rays, missed or with an internal contact selected; `D`: discount for a ray in no other base; `C`: a contact; `F`: a missed base. -/
structure Priced (p : ι → ℝ) (w : ι → ℝ → ℝ) (P A B C D F : ℝ) : Prop where
  sum : ∑ t, p t = P
  pos : 0 < P
  p_nonneg : ∀ t, 0 ≤ p t
  w_nonneg : ∀ t c, 0 ≤ w t c
  w_le : ∀ t c, w t c ≤ p t
  missF : ∀ c d f, 0 < c → 0 < d → 0 < f → c + d + f = 1 → 1000000 * (P - (U w c + U w d + U w f) + (ov p w c d + ov p w c f + ov p w d f)) ≤ P * F
  full3 : ∀ c d f, 0 < c → 0 < d → 0 < f → c + d + f = 1 → 1000000 * (P - (U w c + U w d + U w f) + (ov p w c d + ov p w c f + ov p w d f)) ≤ P * (A - 3 * D)
  full1 : ∀ c d f, 0 < c → 0 < d → 0 < f → c + d + f = 1 → 1000000 * (P - (U w c + U w d + U w f) + (2 * ov p w c d + ov p w c f + ov p w d f)) ≤ P * (A - D)
  full0 : ∀ c d f, 0 < c → 0 < d → 0 < f → c + d + f = 1 → 1000000 * (P - (U w c + U w d + U w f) + 2 * (ov p w c d + ov p w c f + ov p w d f)) ≤ P * A
  missF2 : ∀ c d, 0 < c → 0 < d → c + d = 1 → 1000000 * (P - (U w c + U w d) + ov p w c d) ≤ P * F
  pair2 : ∀ c d, 0 < c → 0 < d → c + d = 1 → 1000000 * (P - (U w c + U w d) + ov p w c d) ≤ P * (B - 2 * D)
  pair0 : ∀ c d, 0 < c → 0 < d → c + d = 1 → 1000000 * (P - (U w c + U w d) + 2 * ov p w c d) ≤ P * B
  contact : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → 1000000 * ov p w c d ≤ P * C

/-- The inequalities at the knots. -/
def pricesOK (d : Data) (P C₀ A B C D F : ℕ) : Bool :=
  Nat.beq d.P P && (Nat.ble 1 P && (Nat.ble (1000000 * C₀) (P * C) &&
  (((List.range 49).all fun i => (List.range (49 - i)).all fun j =>
      let r := d.q i j + (d.q i (48 - i - j) + d.q j (48 - i - j))
      let s := P * A + 1000000 * (d.u i + (d.u j + d.u (48 - i - j)))
      Nat.ble (1000000 * (P + r)) (P * F + 1000000 * (d.u i + (d.u j + d.u (48 - i - j)))) && (Nat.ble (1000000 * (P + r) + P * (3 * D)) s &&
        (Nat.ble (1000000 * (P + r + d.q i j) + P * D) s && Nat.ble (1000000 * (P + 2 * r)) s))) &&
    (List.range 49).all fun i => Nat.ble (1000000 * (P + d.q i (48 - i))) (P * F + 1000000 * (d.u i + d.u (48 - i))) &&
      (Nat.ble (1000000 * (P + d.q i (48 - i)) + P * (2 * D)) (P * B + 1000000 * (d.u i + d.u (48 - i))) &&
        Nat.ble (1000000 * (P + 2 * d.q i (48 - i))) (P * B + 1000000 * (d.u i + d.u (48 - i)))))))

theorem priced_of {d : Data} {L B₀ C₀ P A B C D F : ℕ} (hd : d.OK L B₀ C₀) (h : pricesOK d P C₀ A B C D F = true) :
    ∃ w : Fin d.m → ℝ → ℝ, Priced (fun t : Fin d.m => (d.p t : ℝ)) w P A B C D F := by
  obtain ⟨G, hu⟩ := SevenApart.isGrid hd
  have T := G.isTable
  unfold pricesOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨hP, hP1, hC, h3, h2⟩ := h
  have R : ∀ i j k, i + j + k = 48 → (1000000 * (P + (d.q i j + (d.q i k + d.q j k))) ≤ P * F + 1000000 * (d.u i + (d.u j + d.u k)) ∧
      1000000 * (P + (d.q i j + (d.q i k + d.q j k))) + P * (3 * D) ≤ P * A + 1000000 * (d.u i + (d.u j + d.u k)) ∧
      1000000 * (P + (d.q i j + (d.q i k + d.q j k)) + d.q i j) + P * D ≤ P * A + 1000000 * (d.u i + (d.u j + d.u k)) ∧
      1000000 * (P + 2 * (d.q i j + (d.q i k + d.q j k))) ≤ P * A + 1000000 * (d.u i + (d.u j + d.u k))) := by
    intro i j k hs
    have := h3 i (by omega) j (by omega)
    rwa [show 48 - i - j = k by omega] at this
  have R2 : ∀ i j, i + j = 48 → (1000000 * (P + d.q i j) ≤ P * F + 1000000 * (d.u i + d.u j) ∧
      1000000 * (P + d.q i j) + P * (2 * D) ≤ P * B + 1000000 * (d.u i + d.u j) ∧ 1000000 * (P + 2 * d.q i j) ≤ P * B + 1000000 * (d.u i + d.u j)) := by
    intro i j hs
    have := h2 i (by omega)
    rwa [show 48 - i = j by omega] at this
  have P0 : (0 : ℝ) < P := by exact_mod_cast hP1
  have t3 : ∀ (l₁ l₂ l₃ X : ℝ), 0 ≤ l₁ → 0 ≤ l₂ → 0 ≤ l₃ →
      (∀ i j k, i + j + k = 48 → (1000000 * (P + (l₁ * d.q i j + (l₂ * d.q i k + l₃ * d.q j k))) : ℝ) ≤ X + 1000000 * (d.u i + (d.u j + d.u k))) →
      ∀ c d' f, 0 < c → 0 < d' → 0 < f → c + d' + f = 1 →
        1000000 * (P - (U (wid 48 fun (t : Fin d.m) k => (d.w t k : ℝ)) c + U (wid 48 fun (t : Fin d.m) k => (d.w t k : ℝ)) d' + U (wid 48 fun (t : Fin d.m) k => (d.w t k : ℝ)) f) +
          (l₁ * ov (fun t : Fin d.m => (d.p t : ℝ)) (wid 48 fun (t : Fin d.m) k => (d.w t k : ℝ)) c d' + l₂ * ov (fun t : Fin d.m => (d.p t : ℝ)) (wid 48 fun (t : Fin d.m) k => (d.w t k : ℝ)) c f +
            l₃ * ov (fun t : Fin d.m => (d.p t : ℝ)) (wid 48 fun (t : Fin d.m) k => (d.w t k : ℝ)) d' f)) ≤ X := by
    intro l₁ l₂ l₃ X h₁ h₂ h₃ H c d' f hc hd' hf hs
    have := triple_ext G h₁ h₂ h₃ (K := P - X / 1000000) (fun i j k hijk => by
      have := H i j k hijk
      rw [hu i (by omega), hu j (by omega), hu k (by omega)]
      linarith) c d' f hc hd' hf hs
    linarith
  have t2 : ∀ (l X : ℝ), 0 ≤ l → (∀ i j, i + j = 48 → (1000000 * (P + l * d.q i j) : ℝ) ≤ X + 1000000 * (d.u i + d.u j)) →
      ∀ c d', 0 < c → 0 < d' → c + d' = 1 →
        1000000 * (P - (U (wid 48 fun (t : Fin d.m) k => (d.w t k : ℝ)) c + U (wid 48 fun (t : Fin d.m) k => (d.w t k : ℝ)) d') +
          l * ov (fun t : Fin d.m => (d.p t : ℝ)) (wid 48 fun (t : Fin d.m) k => (d.w t k : ℝ)) c d') ≤ X := by
    intro l X hl H c d' hc hd' hs
    have := pair_ext G hl (K := P - X / 1000000) (fun i j hij => by
      have := H i j hij
      rw [hu i (by omega), hu j (by omega)]
      linarith) c d' hc hd' hs
    linarith
  refine ⟨_, ⟨by rw [Data.P_eq, hP], P0, T.p_nonneg, T.w_nonneg, T.w_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c d' f hc hd' hf hs
    have := t3 1 1 1 (P * F) (by norm_num) (by norm_num) (by norm_num) (fun i j k hijk => by
      have := (R i j k hijk).1
      have : ((1000000 * (P + (d.q i j + (d.q i k + d.q j k))) : ℕ) : ℝ) ≤ ((P * F + 1000000 * (d.u i + (d.u j + d.u k)) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith) c d' f hc hd' hf hs
    simpa only [one_mul] using this
  · intro c d' f hc hd' hf hs
    have := t3 1 1 1 (P * (A - 3 * D)) (by norm_num) (by norm_num) (by norm_num) (fun i j k hijk => by
      have := (R i j k hijk).2.1
      have : ((1000000 * (P + (d.q i j + (d.q i k + d.q j k))) + P * (3 * D) : ℕ) : ℝ) ≤ ((P * A + 1000000 * (d.u i + (d.u j + d.u k)) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith) c d' f hc hd' hf hs
    simpa only [one_mul] using this
  · intro c d' f hc hd' hf hs
    have := t3 2 1 1 (P * (A - D)) (by norm_num) (by norm_num) (by norm_num) (fun i j k hijk => by
      have := (R i j k hijk).2.2.1
      have : ((1000000 * (P + (d.q i j + (d.q i k + d.q j k)) + d.q i j) + P * D : ℕ) : ℝ) ≤ ((P * A + 1000000 * (d.u i + (d.u j + d.u k)) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith) c d' f hc hd' hf hs
    simpa only [one_mul] using this
  · intro c d' f hc hd' hf hs
    have := t3 2 2 2 (P * A) (by norm_num) (by norm_num) (by norm_num) (fun i j k hijk => by
      have := (R i j k hijk).2.2.2
      have : ((1000000 * (P + 2 * (d.q i j + (d.q i k + d.q j k))) : ℕ) : ℝ) ≤ ((P * A + 1000000 * (d.u i + (d.u j + d.u k)) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith) c d' f hc hd' hf hs
    linarith
  · intro c d' hc hd' hs
    have := t2 1 (P * F) (by norm_num) (fun i j hij => by
      have := (R2 i j hij).1
      have : ((1000000 * (P + d.q i j) : ℕ) : ℝ) ≤ ((P * F + 1000000 * (d.u i + d.u j) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith) c d' hc hd' hs
    simpa only [one_mul] using this
  · intro c d' hc hd' hs
    have := t2 1 (P * (B - 2 * D)) (by norm_num) (fun i j hij => by
      have := (R2 i j hij).2.1
      have : ((1000000 * (P + d.q i j) + P * (2 * D) : ℕ) : ℝ) ≤ ((P * B + 1000000 * (d.u i + d.u j) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith) c d' hc hd' hs
    simpa only [one_mul] using this
  · intro c d' hc hd' hs
    exact t2 2 (P * B) (by norm_num) (fun i j hij => by
      have := (R2 i j hij).2.2
      have : ((1000000 * (P + 2 * d.q i j) : ℕ) : ℝ) ≤ ((P * B + 1000000 * (d.u i + d.u j) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith) c d' hc hd' hs
  · intro c d' hc hd' hs
    have h1 := T.contact c d' hc hd' hs
    have : ((1000000 * C₀ : ℕ) : ℝ) ≤ ((P * C : ℕ) : ℝ) := by exact_mod_cast hC
    push_cast at this; linarith

theorem tableA_ok : tableA.OK 88908225325 88836682726 494722048 := by
  refine ⟨tableA_shape, tableA_knots, fun i hi => ?_⟩
  interval_cases i
  · exact ⟨_, tableA_edge0⟩
  · exact ⟨_, tableA_edge1⟩
  · exact ⟨_, tableA_edge2⟩
  · exact ⟨_, tableA_edge3⟩
  · exact ⟨_, tableA_edge4⟩
  · exact ⟨_, tableA_edge5⟩
  · exact ⟨_, tableA_edge6⟩
  · exact ⟨_, tableA_edge7⟩
  · exact ⟨_, tableA_edge8⟩
  · exact ⟨_, tableA_edge9⟩
  · exact ⟨_, tableA_edge10⟩
  · exact ⟨_, tableA_edge11⟩
  · exact ⟨_, tableA_edge12⟩
  · exact ⟨_, tableA_edge13⟩
  · exact ⟨_, tableA_edge14⟩
  · exact ⟨_, tableA_edge15⟩
  · exact ⟨_, tableA_edge16⟩
  · exact ⟨_, tableA_edge17⟩
  · exact ⟨_, tableA_edge18⟩
  · exact ⟨_, tableA_edge19⟩
  · exact ⟨_, tableA_edge20⟩
  · exact ⟨_, tableA_edge21⟩
  · exact ⟨_, tableA_edge22⟩
  · exact ⟨_, tableA_edge23⟩
  · exact ⟨_, tableA_edge24⟩
  · exact ⟨_, tableA_edge25⟩
  · exact ⟨_, tableA_edge26⟩
  · exact ⟨_, tableA_edge27⟩
  · exact ⟨_, tableA_edge28⟩
  · exact ⟨_, tableA_edge29⟩
  · exact ⟨_, tableA_edge30⟩
  · exact ⟨_, tableA_edge31⟩
  · exact ⟨_, tableA_edge32⟩
  · exact ⟨_, tableA_edge33⟩
  · exact ⟨_, tableA_edge34⟩
  · exact ⟨_, tableA_edge35⟩
  · exact ⟨_, tableA_edge36⟩
  · exact ⟨_, tableA_edge37⟩
  · exact ⟨_, tableA_edge38⟩
  · exact ⟨_, tableA_edge39⟩
  · exact ⟨_, tableA_edge40⟩
  · exact ⟨_, tableA_edge41⟩
  · exact ⟨_, tableA_edge42⟩
  · exact ⟨_, tableA_edge43⟩
  · exact ⟨_, tableA_edge44⟩
  · exact ⟨_, tableA_edge45⟩
  · exact ⟨_, tableA_edge46⟩
  · exact ⟨_, tableA_edge47⟩

theorem prices_A : pricesOK tableA 100000000013 494722048 116520 115365 4948 1865 111635 = true := by decide +kernel
theorem prices_B : pricesOK table5 100000000012 314758474 135392 110980 3148 1573 125950 = true := by decide +kernel

/-- **Table A.** -/
theorem priced_A : ∃ (n : ℕ) (p : Fin n → ℝ) (w : Fin n → ℝ → ℝ), Priced p w 100000000013 116520 115365 4948 1865 111635 := by
  obtain ⟨w, h⟩ := priced_of tableA_ok prices_A
  exact ⟨_, _, w, by exact_mod_cast h⟩

/-- **Table B.** -/
theorem priced_B : ∃ (n : ℕ) (p : Fin n → ℝ) (w : Fin n → ℝ → ℝ), Priced p w 100000000012 135392 110980 3148 1573 125950 := by
  obtain ⟨w, h⟩ := priced_of table5_ok prices_B
  exact ⟨_, _, w, by exact_mod_cast h⟩

end SelectedAfterDeletion
