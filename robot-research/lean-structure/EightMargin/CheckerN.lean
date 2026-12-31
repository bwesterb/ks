import NineRequired.Checker

/-!
# The checker for the grid edges, for any grid size

`NineRequired.ck` (M72) is written for the grid `1 / 48`; this is the same program and the same proof with `N` in place of 48.
The table `margin4.txt` of 027d has `N = 64`.
-/

open Real Set

namespace EightMargin
open NineRequired

/-- The check on `τ ∈ [a / R, (a + 1) / R]`. -/
def ckN (N : ℕ) (h : List (ℕ × ℕ × ℕ)) (i j Q₁ Q₂ : ℕ) : Tree → ℕ → ℕ → Bool
  | .c u, a, R => pt (i * R) (j * R + a) (N * R) u && (endOK h Q₁ Q₂ a R u && endOK h Q₁ Q₂ (a + 1) R u)
  | .h u v, a, R => Nat.ble 1 i && (Nat.ble (i * R + (j * R + a + 1) + 1) (N * R) && (cvNeg (i * R) (j * R + a + 1) (N * R) &&
      (pt (i * R) (j * R + a) (N * R) u && (pt (i * R) (j * R + a + 1) (N * R) v &&
        (endOK h Q₁ Q₂ a R u && endOK h Q₁ Q₂ (a + 1) R v)))))
  | .t d u v, a, R => Nat.ble 1 i && (Nat.ble 1 (j * R + a) && (cvPos (i * R) (j * R + a) (N * R) &&
      (Nat.ble u d && (Nat.ble d v && (Nat.ble v MM && (pt (2 * (i * R)) (2 * (j * R + a) + 1) (2 * (N * R)) d &&
        (slopeOK (2 * (i * R)) (2 * (j * R + a) + 1) (2 * (N * R)) (d - u) (v - d) &&
          (endOK h Q₁ Q₂ a R u && endOK h Q₁ Q₂ (a + 1) R v))))))))
  | .n l r, a, R => ckN N h i j Q₁ Q₂ l (2 * a) (2 * R) && ckN N h i j Q₁ Q₂ r (2 * a + 1) (2 * R)

/-- **The checker is right.** -/
theorem ckN_sound {N : ℕ} {h : List (ℕ × ℕ × ℕ)} {i j Q₁ Q₂ : ℕ} (hij : i + j + 1 ≤ N) (T : Tree) :
    ∀ a R : ℕ, a < R → ckN N h i j Q₁ Q₂ T a R = true → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      lsum h ((a + μ) / R) (D ((i : ℝ) / N) ((j + (a + μ) / R) / N)) ≤ (1 - (a + μ) / R) * Q₁ + (a + μ) / R * Q₂ := by
  have hM := MM_pos
  have hN0 : 0 < N := by omega
  have hN : (0 : ℝ) < N := by exact_mod_cast hN0
  induction T with
  | n l r ihl ihr =>
    intro a R ha hk μ m0 m1
    have hR' : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    simp only [ckN, Bool.and_eq_true] at hk
    rcases le_total μ (1 / 2) with h | h
    · have := ihl (2 * a) (2 * R) (by omega) hk.1 (2 * μ) (by linarith) (by linarith)
      have e : (((2 * a : ℕ) : ℝ) + 2 * μ) / ((2 * R : ℕ) : ℝ) = (a + μ) / R := by push_cast; field_simp
      rwa [e] at this
    · have := ihr (2 * a + 1) (2 * R) (by omega) hk.2 (2 * μ - 1) (by linarith) (by linarith)
      have e : (((2 * a + 1 : ℕ) : ℝ) + (2 * μ - 1)) / ((2 * R : ℕ) : ℝ) = (a + μ) / R := by push_cast; field_simp; ring
      rwa [e] at this
  | c u =>
    intro a R ha hk μ m0 m1
    have hR' : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    simp only [ckN, Bool.and_eq_true] at hk
    have b : i * R + (j * R + a) < N * R := by nlinarith
    have p := pt_sound b hk.1
    have ar : ((a : ℝ) + μ) / R ≤ 1 := by
      rw [div_le_one hR']; have : (a : ℝ) + 1 ≤ R := by exact_mod_cast ha
      linarith
    refine line_sound ha hk.2.1 hk.2.2 m0 m1 ?_
    have e1 : ((i * R : ℕ) : ℝ) / ((N * R : ℕ) : ℝ) = i / N := by push_cast; field_simp
    have e2 : ((j * R + a : ℕ) : ℝ) / ((N * R : ℕ) : ℝ) = (j + (a : ℝ) / R) / N := by push_cast; field_simp
    rw [e1, e2] at p
    have q := D_mono (c := (i : ℝ) / N) (d₁ := (j + (a : ℝ) / R) / N) (d₂ := (j + (a + μ) / R) / N) (by positivity) (by positivity)
      (by gcongr; linarith) (by
        have : (i : ℝ) + j + 1 ≤ N := by exact_mod_cast hij
        rw [← add_div, div_le_one hN]; linarith)
    linarith
  | h u v =>
    intro a R ha hk μ m0 m1
    have hR' : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    simp only [ckN, Bool.and_eq_true, Nat.ble_eq] at hk
    obtain ⟨hi, hs, hc, hu, hv, k1, k2⟩ := hk
    refine line_sound ha k1 k2 m0 m1 ?_
    have hTT : 0 < N * R := Nat.mul_pos hN0 (by omega)
    have hTr : (0 : ℝ) < ((N * R : ℕ) : ℝ) := by exact_mod_cast hTT
    have p1 := pt_sound (by omega) hu
    have p2 := pt_sound (by omega) hv
    have e1 : ((i * R : ℕ) : ℝ) / ((N * R : ℕ) : ℝ) = i / N := by push_cast; field_simp
    have cvn : cv ((i * R : ℕ) / (N * R : ℕ) : ℝ) ((j * R + a + 1 : ℕ) / (N * R : ℕ) : ℝ) ≤ 0 := by
      have := cv_eq (X := i * R) (y := j * R + a + 1) hTT
      unfold cvNeg at hc
      rw [Nat.ble_eq] at hc
      have hc : ((5 * (N * R) * (j * R + a + 1) + i * R * (N * R) : ℕ) : ℝ) ≤
        ((N * R * (N * R) + 4 * (j * R + a + 1) * (j * R + a + 1) + 3 * (i * R) * (j * R + a + 1) : ℕ) : ℝ) := by exact_mod_cast hc
      by_contra hcon
      push Not at hcon
      have := mul_pos (pow_pos hTr 2) hcon
      linarith
    have hip : (0 : ℝ) < i := by exact_mod_cast hi
    have := D_chord (c := ((i * R : ℕ) : ℝ) / (N * R : ℕ)) (a := ((j * R + a : ℕ) : ℝ) / (N * R : ℕ))
      (b := ((j * R + a + 1 : ℕ) : ℝ) / (N * R : ℕ)) (by rw [e1]; positivity) (by positivity)
      (div_le_div_of_nonneg_right (by push_cast; linarith) hTr.le) (by
        rw [← add_div, div_lt_one hTr]; exact_mod_cast hs) cvn (sub_nonneg.2 m1) m0 (by ring)
    refine le_trans ?_ (this.trans (le_of_eq ?_))
    · exact add_le_add (mul_le_mul_of_nonneg_left p1 (sub_nonneg.2 m1)) (mul_le_mul_of_nonneg_left p2 m0)
    · rw [e1]; congr 1; push_cast; field_simp; ring
  | t d u v =>
    intro a R ha hk μ m0 m1
    have hR' : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
    simp only [ckN, Bool.and_eq_true, Nat.ble_eq] at hk
    obtain ⟨hi, hj, hc, hud, hdv, hvM, hd, hs, k1, k2⟩ := hk
    refine line_sound ha k1 k2 m0 m1 ?_
    have hTT : 0 < N * R := Nat.mul_pos hN0 (by omega)
    have hTr : (0 : ℝ) < ((N * R : ℕ) : ℝ) := by exact_mod_cast hTT
    have b : i * R + (j * R + a) + 1 ≤ N * R := by nlinarith
    have pd := pt_sound (by omega) hd
    have hip : (0 : ℝ) < i := by exact_mod_cast hi
    have hiR : 0 < i * R := Nat.mul_pos hi (by omega)
    have ⟨s1, s2⟩ := slope_sound (by omega) (by omega) (by omega) hs
    have e1 : ((2 * (i * R) : ℕ) : ℝ) / ((2 * (N * R) : ℕ) : ℝ) = i / N := by push_cast; field_simp
    have e2 : ((2 * (j * R + a) + 1 : ℕ) : ℝ) / ((2 * (N * R) : ℕ) : ℝ) = (j + (a + 1 / 2) / R) / N := by push_cast; field_simp; ring
    have e3 : ((i * R : ℕ) : ℝ) / ((N * R : ℕ) : ℝ) = i / N := by push_cast; field_simp
    have e4 : ((j * R + a : ℕ) : ℝ) / ((N * R : ℕ) : ℝ) = (j + a / R) / N := by push_cast; field_simp
    rw [e1, e2] at pd s1 s2
    have cvp : 0 ≤ cv ((i : ℝ) / N) ((j + a / R) / N) := by
      have := cv_eq (X := i * R) (y := j * R + a) hTT
      rw [e3, e4] at this
      unfold cvPos at hc
      rw [Nat.ble_eq] at hc
      have hc : ((N * R * (N * R) + 4 * (j * R + a) * (j * R + a) + 3 * (i * R) * (j * R + a) : ℕ) : ℝ) ≤
        ((5 * (N * R) * (j * R + a) + i * R * (N * R) : ℕ) : ℝ) := by exact_mod_cast hc
      by_contra hcon
      push Not at hcon
      have := mul_neg_of_pos_of_neg (pow_pos hTr 2) hcon
      linarith
    have ku : ((d - u : ℕ) : ℝ) = d - u := by rw [Nat.cast_sub hud]
    have kv : ((v - d : ℕ) : ℝ) = v - d := by rw [Nat.cast_sub hdv]
    rw [ku, sub_div] at s1
    rw [kv, sub_div] at s2
    have b' : (i : ℝ) + (j + (a + 1) / R) ≤ N := by
      have h0 : (i : ℝ) * R + (j * R + a) + 1 ≤ N * R := by exact_mod_cast b
      have h2 : ((i : ℝ) + (j + (a + 1) / R)) * R ≤ N * R := by
        have : ((i : ℝ) + (j + (a + 1) / R)) * R = i * R + (j * R + a) + 1 := by field_simp; ring
        rw [this]; exact h0
      exact le_of_mul_le_mul_right h2 hR'
    have mono : ∀ s t : ℝ, s < t → (j + (a + s) / R) / N < (j + (a + t) / R) / N := fun s t h => by gcongr
    have aR : 0 < (j + (a : ℝ) / R) / N := by rw [← e4]; exact div_pos (by exact_mod_cast hj) hTr
    have m2 := mono (1 / 2) 1 (by norm_num)
    have b2 : (i : ℝ) / N + (j + (a + 1) / R) / N ≤ 1 := by rw [← add_div, div_le_one hN]; exact b'
    rcases lt_or_ge ((i : ℝ) / N + (j + (a + μ) / R) / N) 1 with hlt | hge
    · have T := D_tangent (c := (i : ℝ) / N) (a := (j + a / R) / N) (m := (j + (a + 1 / 2) / R) / N) (y := (j + (a + μ) / R) / N)
        (by positivity) aR (by gcongr; linarith) (by linarith) (by gcongr; linarith) hlt cvp
      refine le_trans ?_ T
      have e5 : (j + (a + μ) / R) / N - (j + (a + 1 / 2) / R) / N = (2 * μ - 1) / ((2 * (N * R) : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [e5, mul_div_left_comm (DK _ _)]
      generalize DK ((i : ℝ) / N) ((j + (a + 1 / 2) / R) / N) / ((2 * (N * R) : ℕ) : ℝ) = K at s1 s2
      generalize D ((i : ℝ) / N) ((j + (a + 1 / 2) / R) / N) = δ at pd
      nlinarith [mul_nonneg m0 (sub_nonneg.2 s2), mul_nonneg (sub_nonneg.2 m1) (sub_nonneg.2 s1)]
    · -- the end `c + d = 1`
      have hμ : μ = 1 := by
        by_contra hne
        have := mono μ 1 (lt_of_le_of_ne m1 hne)
        linarith
      subst hμ
      have := D_one (c := (i : ℝ) / N) (d := (j + (a + 1) / R) / N) (by linarith) (by positivity) (by positivity)
      rw [this, sub_self, zero_mul, zero_add, one_mul, div_le_one hM]
      exact_mod_cast hvM


end EightMargin
