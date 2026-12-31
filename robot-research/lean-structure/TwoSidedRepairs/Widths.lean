import ActivePairs.Tab
import NineRequired.Grid

/-!
# Widths that are not monotone: the numbers Ω, J, Γ (056al section 4)

`Ω`: the largest drop of `w` from an earlier to a later height; `J`: the largest downward slope; `Γ`: the largest drop of `w c - w (1 - c)`.
They are read off at the knots (`wid_drop`).  `cross_of`: `4 Ω ≤ p` and `J Ω ≤ 0.58² p²` give inequality (2) of 056al.
-/

open Real Set NineRequired

namespace TwoSidedRepairs

/-- `2 arctan (1/2) / π ≥ 0.29`, in the form `arctan (1/2) ≥ 0.29 π / 2`. -/
theorem arctan_half : 0.29 * π / 2 ≤ arctan (1 / 2) := by
  have hπ := pi_lt_d4
  have h0 := pi_pos
  have : (0.456 : ℝ) ≤ arctan (1 / 2) := by
    have b1 := sin_bound (x := 0.456) (by norm_num [abs_of_pos])
    have b2 := cos_bound (x := 0.456) (by norm_num [abs_of_pos])
    rw [abs_le] at b1 b2
    have e : |(0.456 : ℝ)| = 0.456 := abs_of_pos (by norm_num)
    rw [e] at b1 b2
    have c : 0 < cos 0.456 := by linarith [b2.1, show (1 : ℝ) - 0.456 ^ 2 / 2 - 0.456 ^ 4 * (5 / 96) > 0 by norm_num]
    have t : tan 0.456 ≤ 1 / 2 := by
      rw [tan_eq_sin_div_cos, div_le_iff₀ c]
      have := b1.2; have := b2.1
      norm_num at *
      linarith
    rw [← arctan_tan (x := 0.456) (by linarith) (by linarith [pi_gt_d2])]
    exact arctan_mono t
  linarith

/-- The bound for `arctan` used in 056al: `(2 / π) arctan r ≥ 0.58 r` for `0 ≤ r ≤ 1/2`. -/
theorem arctan_lower {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) : 0.58 * r ≤ 2 * arctan r / π := by
  have c := arctan_concave.2 (show (0 : ℝ) ∈ Ici 0 by simp) (show (1 / 2 : ℝ) ∈ Ici 0 by norm_num [mem_Ici])
    (show (0 : ℝ) ≤ 1 - 2 * r by linarith) (show (0 : ℝ) ≤ 2 * r by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, arctan_zero, zero_add] at c
  rw [show 2 * r * (1 / 2) = r by ring] at c
  have := mul_le_mul_of_nonneg_left arctan_half (show (0 : ℝ) ≤ 2 * r by linarith)
  rw [le_div_iff₀ pi_pos]
  linarith

/-- `1 - D ≥ 2 arctan √q / π` with `q = 1 - c - d`. -/
theorem one_sub_D {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : c + d < 1) : 2 * arctan √(1 - c - d) / π ≤ 1 - D c d := by
  have hπ := pi_pos
  rw [D_eq h]
  set q := 1 - c - d
  have q0 : 0 < q := by simp only [q]; linarith
  have q1 : q < 1 := by simp only [q]; linarith
  have r0 := sqrt_pos.2 q0
  have r1 : √q < 1 := by rw [sqrt_lt' one_pos]; simpa using q1
  have rs := sq_sqrt q0.le
  have key : √(c * d / q) ≤ ((2 * √q / (1 - √q ^ 2)))⁻¹ := by
    rw [sqrt_le_left (by rw [rs]; exact inv_nonneg.2 (div_nonneg (by linarith) (by linarith))), inv_div, div_pow, mul_pow, rs, div_le_div_iff₀ q0 (by linarith)]
    have : 4 * (c * d) ≤ (1 - q) ^ 2 := by simp only [q]; nlinarith [sq_nonneg (c - d)]
    nlinarith
  have a := arctan_mono key
  rw [arctan_inv_of_pos (div_pos (by linarith) (by rw [rs]; linarith)), ← two_mul_arctan (by linarith) r1] at a
  have := div_le_div_of_nonneg_right a hπ.le
  have e : (π / 2 - 2 * arctan √q) / π = 1 / 2 - 2 * arctan √q / π := by field_simp
  rw [e] at this
  linarith

/-- **Inequality (2) of 056al** from the numbers `Ω` and `J`. -/
theorem cross_of {p Ω J X c d : ℝ} (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (hs : c + d ≤ 1) (h1 : X ≤ Ω) (h2 : X ≤ J * (1 - c - d))
    (o1 : 4 * Ω ≤ p) (o2 : J * Ω ≤ 0.58 ^ 2 * p ^ 2) : X ≤ p * (1 - D c d) := by
  rcases le_or_gt X 0 with h0 | h0
  · exact h0.trans (mul_nonneg hp.le (by linarith [D_le_one c d]))
  rcases hs.eq_or_lt with h | h
  · rw [show 1 - c - d = 0 by linarith, mul_zero] at h2; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_sub_D hc hd h) hp.le)
  set q := 1 - c - d
  have q0 : 0 < q := by simp only [q]; linarith
  have rs := sq_sqrt q0.le
  have r0 := sqrt_pos.2 q0
  rcases le_or_gt √q (1 / 2) with k | k
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (arctan_lower r0.le k) hp.le)
    refine le_of_sq_le_sq ?_ (by positivity)
    have J0 : 0 < J := (mul_pos_iff_of_pos_right q0).1 (h0.trans_le h2)
    calc X ^ 2 = X * X := by ring
      _ ≤ (J * q) * Ω := mul_le_mul h2 h1 h0.le (by positivity)
      _ = (J * Ω) * q := by ring
      _ ≤ 0.58 ^ 2 * p ^ 2 * q := mul_le_mul_of_nonneg_right o2 q0.le
      _ = (p * (0.58 * √q)) ^ 2 := by rw [mul_pow, mul_pow, rs]; ring
  · have a := arctan_mono k.le
    have b := arctan_half
    have : (1 / 4 : ℝ) ≤ 2 * arctan √q / π := by
      rw [le_div_iff₀ pi_pos]; linarith [pi_pos]
    nlinarith

section
variable {ι : Type} {N : ℕ} {W : ι → ℕ → ℝ} {t : ι}

/-- **Drops are attained at the knots**: between the knots `lo` and `hi`, a drop of the straight-line function is at most the largest drop from an
earlier to a later knot. -/
theorem wid_drop (hN : 0 < N) {lo hi : ℕ} {Ω : ℝ} (hhi : hi ≤ N) (H : ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → W t i - W t j ≤ Ω) {y z : ℝ}
    (y0 : 0 < y) (h1 : (lo : ℝ) / N ≤ y) (h2 : y ≤ z) (h3 : z ≤ (hi : ℝ) / N) : wid N W t y - wid N W t z ≤ Ω := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨i, a, a0, a1, ia, rfl⟩ := exists_place hN y0
  obtain ⟨j, b, b0, b1, jb, rfl⟩ := exists_place hN (y0.trans_le h2)
  rw [div_le_div_iff_of_pos_right hN'] at h1 h2 h3
  have hhi' : (hi : ℝ) ≤ N := by exact_mod_cast hhi
  rw [wid_eq hN t a0 a1 (by linarith), wid_eq hN t b0 b1 (by linarith)]
  have li : lo ≤ i := by
    have : (lo : ℝ) < ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
    have : lo < i + 1 := by exact_mod_cast this
    omega
  have ij : i ≤ j := by
    have : (i : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    have : i < j + 1 := by exact_mod_cast this
    omega
  have jh : j ≤ hi := by have : (j : ℝ) ≤ hi := by linarith
                         exact_mod_cast this
  have jh' : 0 < b → j + 1 ≤ hi := fun h => by
    have : (j : ℝ) < hi := by linarith
    have : j < hi := by exact_mod_cast this
    omega
  have Ω0 : 0 ≤ Ω := by simpa using H i i li le_rfl (ij.trans jh)
  rcases ij.eq_or_lt with rfl | ij
  · have ab : a ≤ b := by linarith
    rcases b0.eq_or_lt with h | h
    · have : a = 0 := by linarith
      rw [← h, this]; linarith
    · have := H i (i + 1) li (by omega) (jh' h)
      have q : (b - a) * (W t i - W t (i + 1)) ≤ (b - a) * Ω := mul_le_mul_of_nonneg_left this (by linarith)
      have : (b - a) * Ω ≤ 1 * Ω := mul_le_mul_of_nonneg_right (by linarith) Ω0
      linarith
  · have k1 := H i j li ij.le jh
    have k2 := H (i + 1) j (by omega) (by omega) jh
    have m1 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 1 - a by linarith)
    have m2 := mul_le_mul_of_nonneg_left k2 a0
    rcases b0.eq_or_lt with h | h
    · rw [← h]; linarith
    · have k3 := H i (j + 1) li (by omega) (jh' h)
      have k4 := H (i + 1) (j + 1) (by omega) (by omega) (jh' h)
      have m3 := mul_le_mul_of_nonneg_left k3 (show 0 ≤ 1 - a by linarith)
      have m4 := mul_le_mul_of_nonneg_left k4 a0
      have n1 := mul_le_mul_of_nonneg_left (add_le_add m1 m2) (show 0 ≤ 1 - b by linarith)
      have n2 := mul_le_mul_of_nonneg_left (add_le_add m3 m4) b0
      linarith

theorem wid_add (hN : 0 < N) {W' : ι → ℕ → ℝ} {J : ℝ} (h : ∀ k, W' t k = W t k + J * (k / N)) {y : ℝ} (y0 : 0 < y) (y1 : y ≤ 1) :
    wid N W' t y = wid N W t y + J * y := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨i, a, a0, a1, ia, rfl⟩ := exists_place hN y0
  rw [div_le_one hN'] at y1
  rw [wid_eq hN t a0 a1 y1, wid_eq hN t a0 a1 y1, h, h]
  push_cast; field_simp; ring

theorem wid_refl (hN : 0 < N) {W' : ι → ℕ → ℝ} (h : ∀ k, W' t k = W t k - W t (N - k)) {y : ℝ} (y0 : 0 < y) (y1 : y ≤ 1) :
    wid N W' t y = wid N W t y - wid N W t (1 - y) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨i, a, a0, a1, ia, rfl⟩ := exists_place hN y0
  rw [div_le_one hN'] at y1
  rw [wid_eq hN t a0 a1 y1, wid_eq hN t a0 a1 y1, ActivePairs.wid_compl hN t a0 a1 y1 ia, h, h]
  ring
end

end TwoSidedRepairs
