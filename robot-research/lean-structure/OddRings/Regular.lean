import OddRings.Space

/-!
# Rings with equal turns that always go round the same way

All diagonals equal to `-C`, all volumes equal to `S > 0`: the ring is regular, the azimuth advances by an angle `f` between 90 and 120 degrees,
`m f` is a multiple of 360 degrees, and the total turn is more than 270 degrees.
-/

open scoped InnerProductSpace
open TriangleRules (E)
open BowTies Finset Real

namespace OddRings
variable {m : ℕ} {s : ℕ → E}

lemma ne_of_unit {u : E} (h : ‖u‖ = 1) : u ≠ 0 := fun k => by rw [k, norm_zero] at h; norm_num at h

/-- The linear recursion of the ring. -/
lemma recursion (h : Seq m s) {C S : ℝ} (hS : 0 < S) (hD : ∀ i, D s i = -C) (hN : ∀ i, N s i = S) (i : ℕ) :
    s (i + 3) = C • s (i + 2) - C • s (i + 1) + s i := by
  have o1 := h.orth i; have o2 := h.orth (i + 1); have o3 := h.orth (i + 2)
  have o1' := h.orth' i; have o2' := h.orth' (i + 1); have o3' := h.orth' (i + 2)
  have d1 : ⟪s i, s (i + 2)⟫_ℝ = -C := hD i
  have d2' : ⟪s (i + 3), s (i + 1)⟫_ℝ = -C := by rw [real_inner_comm]; exact hD (i + 1)
  have n0 : det3 (s i) (s (i + 1)) (s (i + 2)) = S := hN i
  have n1 : det3 (s (i + 1)) (s (i + 2)) (s (i + 3)) = S := hN (i + 1)
  rw [det_cycle] at n0
  have c2 : ⟪cross (s (i + 1)) (s (i + 2)), s (i + 1)⟫_ℝ = 0 := cross_orth_left _ _
  have c3 : ⟪cross (s (i + 1)) (s (i + 2)), s (i + 2)⟫_ℝ = 0 := cross_orth_right _ _
  have n5 : cross (s (i + 1)) (s (i + 2)) ≠ 0 := by
    intro e; rw [det3, e, inner_zero_left] at n1; exact hS.ne n1
  by_contra k
  refine no_four (ne_of_unit (h.unit (i + 1))) (ne_of_unit (h.unit (i + 2))) n5 (sub_ne_zero.2 k) o2
    (by rw [real_inner_comm]; exact c2) (by rw [real_inner_comm]; exact c3) ?_ ?_ ?_
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    rw [d2', o2', h.one, o1]; ring
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    rw [o3', o2, h.one, d1]; ring
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
    rw [real_inner_comm, real_inner_comm (cross _ _) (s (i + 2)), c3, real_inner_comm (cross _ _) (s (i + 1)), c2, real_inner_comm (cross _ _) (s i)]
    simp only [det3] at n0 n1
    rw [n0, n1]; ring

/-- The angle between a turn of 90 degrees and the advance: `a > 3 d` if `cos a = 1 - 2 sin d`. -/
lemma three_times {C d : ℝ} (d0 : 0 < d) (d1 : d < π / 6) (h : C = 1 - 2 * sin d) : 3 * d < arccos C := by
  have hp := pi_pos
  have s0 : 0 < sin d := sin_pos_of_pos_of_lt_pi d0 (by linarith)
  have s1 : sin d < 1 / 2 := by
    rw [← sin_pi_div_six]; exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) d1
  have c0 : 0 ≤ cos d := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have sc := sin_sq_add_cos_sq d
  have k : 1 < cos d * (1 + 2 * sin d) := by
    have pos : 0 ≤ cos d * (1 + 2 * sin d) := by positivity
    refine (one_lt_sq_iff₀ pos).1 ?_
    · rw [mul_pow, show cos d ^ 2 = 1 - sin d ^ 2 by linarith]
      nlinarith [mul_pos s0 (sub_pos.2 s1), mul_pos s0 s0, mul_pos (mul_pos s0 s0) (sub_pos.2 s1), mul_pos (mul_pos (mul_pos s0 s0) s0) (sub_pos.2 s1)]
  have e : C < cos (3 * d) := by
    rw [h, cos_three_mul]
    have : 4 * cos d ^ 3 - 3 * cos d = cos d * (1 - 2 * sin d) * (1 + 2 * sin d) := by
      have : cos d ^ 3 = cos d * (1 - sin d ^ 2) := by rw [show 1 - sin d ^ 2 = cos d ^ 2 by linarith]; ring
      rw [this]; ring
    rw [this]
    nlinarith [mul_pos (sub_pos.2 k) (sub_pos.2 s1)]
  calc 3 * d = arccos (cos (3 * d)) := (arccos_cos (by linarith) (by linarith)).symm
    _ < arccos C := arccos_lt_arccos (by rw [h]; linarith) e (cos_le_one _)

theorem regular_bound (h : Seq m s) (hm : Odd m) {C S : ℝ} (hS : 0 < S) (C0 : 0 < C) (C1 : C < 1)
    (hD : ∀ i, D s i = -C) (hN : ∀ i, N s i = S) : 3 * π / 2 < m * arccos C := by
  have hp := pi_pos
  set f := arccos ((C - 1) / 2) with hf
  have cf : cos f = (C - 1) / 2 := cos_arccos (by linarith) (by linarith)
  have f1 : π / 2 < f := by
    by_contra k; push Not at k
    have : 0 ≤ cos f := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [arccos_nonneg ((C - 1) / 2)]) k
    linarith
  have f2 : f ≤ π := arccos_le_pi _
  have f3 : f < π := by
    refine lt_of_le_of_ne f2 fun k => ?_
    rw [k, cos_pi] at cf; linarith
  have sf : 0 < sin f := sin_pos_of_pos_of_lt_pi (by linarith) f3
  -- the differences turn by `f` in a plane
  let v : ℕ → E := fun i => s (i + 1) - s i
  have hrec : ∀ i, v (i + 2) = (2 * cos f) • v (i + 1) - v i := by
    intro i
    simp only [v]
    rw [show i + 2 + 1 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring, recursion h hS hD hN i, cf]
    module
  have formula : ∀ i : ℕ, sin f • v (i + 1) = sin ((i + 1 : ℕ) * f) • v 1 - sin (i * f) • v 0 ∧
      sin f • v i = sin ((i : ℕ) * f) • v 1 - sin (i * f - f) • v 0 := by
    intro i
    induction i with
    | zero => constructor <;> simp
    | succ i ih =>
      obtain ⟨a, b⟩ := ih
      refine ⟨?_, by rw [a]; congr 3; push_cast; ring⟩
      rw [show i + 1 + 1 = i + 2 by ring, hrec, smul_sub, smul_comm, a, b]
      have e1 : sin ((i + 2 : ℕ) * f) = 2 * cos f * sin ((i + 1 : ℕ) * f) - sin (i * f) := by
        have u := sin_add ((i + 1 : ℕ) * f) f
        have k := sin_sub ((i + 1 : ℕ) * f) f
        rw [show ((i + 2 : ℕ) : ℝ) * f = (i + 1 : ℕ) * f + f by push_cast; ring, show (i:ℝ) * f = (i + 1 : ℕ) * f - f by push_cast; ring, u, k]; ring
      have e2 : sin ((i + 1 : ℕ) * f) = 2 * cos f * sin (i * f) - sin (i * f - f) := by
        rw [show ((i + 1 : ℕ) : ℝ) * f = i * f + f by push_cast; ring, sin_add, sin_sub]; ring
      rw [e1, e2]; module
  have vp : ∀ i, v (i + m) = v i := fun i => by simp only [v]; rw [h.per, show i + m + 1 = i + 1 + m by ring, h.per]
  have F := (formula m).1
  have v1 : v (m + 1) = v 1 := by rw [add_comm]; exact vp 1
  rw [v1] at F
  -- two test vectors
  have a0 : ⟪v 0, s 1⟫_ℝ = 1 := by
    have a := h.one 1; have b := h.orth 0
    simp only [zero_add] at b
    simp only [v, zero_add]; rw [inner_sub_left, a, b]; ring
  have a1 : ⟪v 1, s 1⟫_ℝ = -1 := by
    have a := h.one 1; have b := h.orth' 1
    simp only [v]; rw [inner_sub_left, a, b]; ring
  have b0 : ⟪v 0, s 0⟫_ℝ = -1 := by
    have a := h.one 0; have b := h.orth' 0
    simp only [v]; rw [inner_sub_left, a, b]; ring
  have b1 : ⟪v 1, s 0⟫_ℝ = -C := by
    have a : ⟪s 2, s 0⟫_ℝ = -C := by rw [real_inner_comm]; exact hD 0
    have b := h.orth' 0
    simp only [zero_add] at b
    simp only [v]; rw [inner_sub_left, a, b]; ring
  have F1 := congrArg (fun z => ⟪z, s 1⟫_ℝ) F
  have F0 := congrArg (fun z => ⟪z, s 0⟫_ℝ) F
  simp only [inner_sub_left, real_inner_smul_left, a0, a1, b0, b1] at F0 F1
  have X : (sin ((m + 1 : ℕ) * f) - sin f) * (1 + C) = 0 := by linear_combination F0 + F1
  have X' : sin ((m + 1 : ℕ) * f) = sin f := by
    rcases mul_eq_zero.1 X with k | k
    · linarith
    · linarith
  have Y : sin (m * f) = 0 := by rw [X'] at F1; linarith
  have Z : cos (m * f) = 1 := by
    rw [show ((m + 1 : ℕ) : ℝ) * f = m * f + f by push_cast; ring, sin_add, Y] at X'
    have : (cos (m * f) - 1) * sin f = 0 := by linarith
    rcases mul_eq_zero.1 this with k | k
    · linarith
    · exact absurd k sf.ne'
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 Z
  -- an odd multiple of 90 degrees
  have m0 : (0:ℝ) < m := by exact_mod_cast hm.pos
  have q1 : (m:ℝ) < 4 * k := by
    have : m * (π / 2) < k * (2 * π) := by rw [hk]; exact mul_lt_mul_of_pos_left f1 m0
    nlinarith
  have q2 : (m:ℝ) + 1 ≤ 4 * k := by
    have : (m:ℤ) < 4 * k := by exact_mod_cast q1
    have : (m:ℤ) + 1 ≤ 4 * k := by omega
    exact_mod_cast this
  have d6 : f - π / 2 < π / 6 := by
    by_contra q; push Not at q
    have : cos f ≤ cos (2 * π / 3) := cos_le_cos_of_nonneg_of_le_pi (by linarith) f2 (by linarith)
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at this
    linarith
  have t := three_times (C := C) (d := f - π / 2) (by linarith) d6 (by rw [sin_sub_pi_div_two, cf]; ring)
  have t' := mul_lt_mul_of_pos_left t m0
  nlinarith

end OddRings
