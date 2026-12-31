import OverlapIslands.Main

/-!
# The addition theorem, averaged over finitely many rotations

`p`, `q` unit vectors, `x` the axis.  Turn `q` around `x` by the `N` multiples of `2π/N`, `N > 2m`: the mean of
`P_{2m}(p · R q)` is `P_{2m}(p · x) P_{2m}(q · x)` (`mean_leg`, for `m ≤ 7`).  This replaces the integral over the azimuth of
the text, and no addition theorem is quoted: the identity is checked for each degree up to 14.
-/

open scoped InnerProductSpace ComplexConjugate
open TriangleRules OverlapIslands

namespace ManyInOneCap

/-- The mean of `cosⁿ`, times `rⁿ` where `W = r²`. -/
noncomputable def mom (W : ℝ) (n : ℕ) : ℝ := if Even n then (n.choose (n / 2) : ℝ) / 2 ^ n * W ^ (n / 2) else 0

lemma sum_re_pow {N : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω N) (n1 : ‖ω‖ = 1) (w : ℂ) {n : ℕ} (hn : n < N) :
    ∑ k ∈ Finset.range N, (w * ω ^ k).re ^ n = N * mom (Complex.normSq w) n := by
  have N0 : N ≠ 0 := by omega
  have ω0 : ω ≠ 0 := by rintro rfl; simp at n1
  have cω : conj ω = ω⁻¹ := by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, n1]; simp
  have geo : ∀ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range N, (ω ^ j * (ω⁻¹) ^ (n - j)) ^ k = if 2 * j = n then (N : ℂ) else 0 := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    by_cases h : 2 * j = n
    · have : n - j = j := by omega
      rw [ite_eq_left h, this, ← mul_pow, mul_inv_cancel₀ ω0]; simp
    · rw [ite_eq_right h]
      have r1 : ω ^ j * (ω⁻¹) ^ (n - j) ≠ 1 := by
        intro e
        rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ ω0)] at e
        have := hω.pow_inj (by omega) (by omega) e
        omega
      have r2 : (ω ^ j * (ω⁻¹) ^ (n - j)) ^ N = 1 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm (n - j), pow_mul, pow_mul, inv_pow, hω.pow_eq_one]; simp
      rw [geom_sum_eq r1, r2]; simp
  have c : ((∑ k ∈ Finset.range N, (w * ω ^ k).re ^ n : ℝ) : ℂ) = (N * mom (Complex.normSq w) n : ℝ) := by
    push_cast
    have e : ∀ k, ((w * ω ^ k).re : ℂ) ^ n =
        ∑ j ∈ Finset.range (n + 1), (w ^ j * conj w ^ (n - j) * n.choose j / 2 ^ n) * (ω ^ j * (ω⁻¹) ^ (n - j)) ^ k := by
      intro k
      rw [Complex.re_eq_add_conj, div_pow, add_pow, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, cω]
      simp only [mul_pow, ← pow_mul]
      rw [mul_comm k j, mul_comm k (n - j)]; ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j hj => by rw [geo j hj]]
    unfold mom
    by_cases h : Even n
    · obtain ⟨l, rfl⟩ := h
      have l2 : (l + l) / 2 = l := by omega
      rw [ite_eq_left ⟨l, rfl⟩, l2, Finset.sum_eq_single l]
      · rw [ite_eq_left (by ring), show l + l - l = l by omega, ← mul_pow, Complex.mul_conj]; push_cast; ring
      · intro j _ hj; rw [ite_eq_right (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · rw [ite_eq_right h, Finset.sum_eq_zero]
      · simp
      · intro j _; rw [ite_eq_right (fun e => h ⟨j, by omega⟩), mul_zero]
  exact_mod_cast c

/-- The mean of `(a + r cos)ⁿ`. -/
lemma mean_pow {N : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω N) (n1 : ‖ω‖ = 1) (a : ℝ) (w : ℂ) {n : ℕ} (hn : n < N) :
    ∑ k ∈ Finset.range N, (a + (w * ω ^ k).re) ^ n =
      N * ∑ j ∈ Finset.range (n + 1), mom (Complex.normSq w) j * a ^ (n - j) * n.choose j := by
  simp only [add_comm a, add_pow]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_re_pow hω n1 w (by have := Finset.mem_range.1 hj; omega)]; ring

/-- The polynomial identity behind the addition theorem. -/
lemma leg_id {m : ℕ} (hm : m ≤ 7) (s t : ℝ) :
    ∑ i ∈ Finset.range (m + 1), ((leg m).getD i 0 : ℝ) *
      ∑ j ∈ Finset.range (2 * i + 1), mom ((1 - s ^ 2) * (1 - t ^ 2)) j * (s * t) ^ (2 * i - j) * (2 * i).choose j =
    pe (leg m) (s ^ 2) * pe (leg m) (t ^ 2) / 4 ^ m := by
  have e0 : leg 0 = [1] := by decide +kernel
  have e1 : leg 1 = [-2, 6] := by decide +kernel
  have e2 : leg 2 = [6, -60, 70] := by decide +kernel
  have e3 : leg 3 = [-20, 420, -1260, 924] := by decide +kernel
  have e4 : leg 4 = [70, -2520, 13860, -24024, 12870] := by decide +kernel
  have e5 : leg 5 = [-252, 13860, -120120, 360360, -437580, 184756] := by decide +kernel
  have e6 : leg 6 = [924, -72072, 900900, -4084080, 8314020, -7759752, 2704156] := by decide +kernel
  have e7 : leg 7 = [-3432, 360360, -6126120, 38798760, -116396280, 178474296, -135207800, 40116600] := by decide +kernel
  have M : ∀ W : ℝ, mom W 0 = 1 ∧ mom W 1 = 0 ∧ mom W 2 = 1 / 2 * W ∧ mom W 3 = 0 ∧ mom W 4 = 3 / 8 * W ^ 2 ∧ mom W 5 = 0 ∧
      mom W 6 = 5 / 16 * W ^ 3 ∧ mom W 7 = 0 ∧ mom W 8 = 35 / 128 * W ^ 4 ∧ mom W 9 = 0 ∧ mom W 10 = 63 / 256 * W ^ 5 ∧
      mom W 11 = 0 ∧ mom W 12 = 231 / 1024 * W ^ 6 ∧ mom W 13 = 0 ∧ mom W 14 = 429 / 2048 * W ^ 7 := by
    intro W
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [mom, Nat.even_iff, Nat.choose] <;> norm_num
  obtain ⟨M0, M1, M2, M3, M4, M5, M6, M7, M8, M9, M10, M11, M12, M13, M14⟩ := M ((1 - s ^ 2) * (1 - t ^ 2))
  interval_cases m <;>
    simp [Finset.sum_range_succ, e0, e1, e2, e3, e4, e5, e6, e7, M0, M1, M2, M3, M4, M5, M6, M7, M8, M9, M10, M11, M12, M13, M14,
      Nat.choose] <;> ring

/-- **The mean over the turns.** -/
theorem mean_leg {m N : ℕ} (hm : m ≤ 7) (hN : 2 * m < N) {ω : ℂ} (hω : IsPrimitiveRoot ω N) (n1 : ‖ω‖ = 1) (s t : ℝ) (w : ℂ)
    (hw : Complex.normSq w = (1 - s ^ 2) * (1 - t ^ 2)) :
    ∑ k ∈ Finset.range N, pe (leg m) ((s * t + (w * ω ^ k).re) ^ 2) = N * (pe (leg m) (s ^ 2) * pe (leg m) (t ^ 2) / 4 ^ m) := by
  have l : (leg m).length = m + 1 := by simp [leg]
  rw [← leg_id hm, Finset.mul_sum]
  have e : ∀ k, pe (leg m) ((s * t + (w * ω ^ k).re) ^ 2) =
      ∑ i ∈ Finset.range (m + 1), ((leg m).getD i 0 : ℝ) * (s * t + (w * ω ^ k).re) ^ (2 * i) := fun k => by
    rw [pe_sum, l]; simp only [← pow_mul]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [← Finset.mul_sum, mean_pow hω n1 _ w (by omega), hw]; ring

/-! ### Turns around an axis -/

/-- The basis turned around its first member by the angle of `z`. -/
noncomputable def turned (b : OrthonormalBasis (Fin 3) ℝ E) (z : ℂ) : Fin 3 → E :=
  ![b 0, z.re • b 1 + z.im • b 2, -z.im • b 1 + z.re • b 2]

lemma turned_orthonormal (b : OrthonormalBasis (Fin 3) ℝ E) {z : ℂ} (hz : ‖z‖ = 1) : Orthonormal ℝ (turned b z) := by
  have h : z.re * z.re + z.im * z.im = 1 := by rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]; norm_num
  have o := orthonormal_iff_ite.1 b.orthonormal
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [turned, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, o, -real_inner_self_eq_norm_sq, -inner_self_eq_norm_sq_to_K] <;> linarith

/-- The turn. -/
noncomputable def turn (b : OrthonormalBasis (Fin 3) ℝ E) {z : ℂ} (hz : ‖z‖ = 1) : E ≃ₗᵢ[ℝ] E :=
  b.equiv (OrthonormalBasis.mk (turned_orthonormal b hz)
    ((turned_orthonormal b hz).linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge) (Equiv.refl _)

lemma turn_basis (b : OrthonormalBasis (Fin 3) ℝ E) {z : ℂ} (hz : ‖z‖ = 1) (i : Fin 3) : turn b hz (b i) = turned b z i := by
  unfold turn; rw [OrthonormalBasis.equiv_apply_basis]; simp

lemma inner_turn (b : OrthonormalBasis (Fin 3) ℝ E) {z : ℂ} (hz : ‖z‖ = 1) (p q : E) :
    ⟪p, turn b hz q⟫_ℝ = ⟪p, b 0⟫_ℝ * ⟪q, b 0⟫_ℝ +
      ((⟨⟪p, b 1⟫_ℝ * ⟪q, b 1⟫_ℝ + ⟪p, b 2⟫_ℝ * ⟪q, b 2⟫_ℝ, ⟪p, b 1⟫_ℝ * ⟪q, b 2⟫_ℝ - ⟪p, b 2⟫_ℝ * ⟪q, b 1⟫_ℝ⟩ : ℂ) * z).re := by
  conv_lhs => rw [← b.sum_repr q]
  simp only [Fin.sum_univ_three, b.repr_apply_apply]
  rw [real_inner_comm (b 0) q, real_inner_comm (b 1) q, real_inner_comm (b 2) q]
  simp [turn_basis, turned, inner_add_right, inner_smul_right, Complex.mul_re]; ring

lemma turn_axis (b : OrthonormalBasis (Fin 3) ℝ E) {z : ℂ} (hz : ‖z‖ = 1) (q : E) : ⟪turn b hz q, b 0⟫_ℝ = ⟪q, b 0⟫_ℝ := by
  have : turn b hz (b 0) = b 0 := by rw [turn_basis]; rfl
  conv_lhs => rw [← this]
  exact (turn b hz).inner_map_map q (b 0)

lemma norm_coords (b : OrthonormalBasis (Fin 3) ℝ E) (q : E) :
    ⟪q, b 0⟫_ℝ ^ 2 + ⟪q, b 1⟫_ℝ ^ 2 + ⟪q, b 2⟫_ℝ ^ 2 = ‖q‖ ^ 2 := by
  rw [← b.sum_sq_norm_inner_left q]; simp [Fin.sum_univ_three]

/-- **The mean over the turns of `q`**, for a unit vector `p` and any `q ≠ 0`. -/
theorem mean_turn (b : OrthonormalBasis (Fin 3) ℝ E) {m N : ℕ} (hm : m ≤ 7) (hN : 2 * m < N) {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    (n1 : ∀ k : ℕ, ‖ω ^ k‖ = 1) {p q : E} (hp : ‖p‖ = 1) (hq : q ≠ 0) :
    ∑ k ∈ Finset.range N, pe (leg m) (⟪p, turn b (n1 k) q⟫_ℝ ^ 2 / ‖q‖ ^ 2) =
      N * (pe (leg m) (⟪p, b 0⟫_ℝ ^ 2) * pe (leg m) (⟪q, b 0⟫_ℝ ^ 2 / ‖q‖ ^ 2) / 4 ^ m) := by
  have q0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have cp := norm_coords b p
  have cq := norm_coords b q
  rw [hp] at cp
  have key := mean_leg hm hN hω (by simpa using n1 1) ⟪p, b 0⟫_ℝ (⟪q, b 0⟫_ℝ / ‖q‖)
    (⟨(⟪p, b 1⟫_ℝ * ⟪q, b 1⟫_ℝ + ⟪p, b 2⟫_ℝ * ⟪q, b 2⟫_ℝ) / ‖q‖, (⟪p, b 1⟫_ℝ * ⟪q, b 2⟫_ℝ - ⟪p, b 2⟫_ℝ * ⟪q, b 1⟫_ℝ) / ‖q‖⟩) (by
      rw [Complex.normSq_apply, div_pow]
      have e1 : 1 - ⟪p, b 0⟫_ℝ ^ 2 = ⟪p, b 1⟫_ℝ ^ 2 + ⟪p, b 2⟫_ℝ ^ 2 := by linarith
      have e2 : 1 - ⟪q, b 0⟫_ℝ ^ 2 / ‖q‖ ^ 2 = (⟪q, b 1⟫_ℝ ^ 2 + ⟪q, b 2⟫_ℝ ^ 2) / ‖q‖ ^ 2 := by
        field_simp; linarith
      rw [e1, e2]; field_simp; ring)
  rw [div_pow] at key
  rw [← key]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_turn, ← div_pow]; congr 2
  simp only [Complex.mul_re]; field_simp

end ManyInOneCap
