import FourTests.Logs
import ThreePoles.Statement

/-! Consequence for the frames of good poles of 085 (library ThreePoles): they can be found among averages of rotations, a convex problem once the classes and signs are given. -/

open scoped InnerProductSpace
open Matrix TriangleRules OneMistake ThreePoles

namespace FourTests
variable {V : Type}

/-- Three classes of rays, each missing at most one base, with signs, and an **average** `W` of frames whose column `i` has a score above `c` with every signed ray of class `i`. -/
def AverageFrame (x : V → E) (T : Finset (Finset V)) : Prop :=
  ∃ (L : Fin 3 → Set V) (s : Fin 3 → V → ℝ), ∃ W ∈ Averages, (∀ i, (failing T (L i)).card ≤ 1) ∧ (∀ i v, s i v = 1 ∨ s i v = -1) ∧
    ∀ i, ∀ v ∈ L i, c * ‖x v‖ < s i v * ∑ k, x v k * W k i

theorem norm_sq_dot (v : E) : ‖v‖ ^ 2 = (fun k => v k) ⬝ᵥ (fun k => v k) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]; simp [dotProduct, Fin.sum_univ_three]

/-- **A frame of good poles exists exactly if an average of frames fits three such classes.**  The second hypothesis holds for uncolourable lists: every cap misses a base. -/
theorem goodFrame_iff [Fintype V] {x : V → E} {T : Finset (Finset V)} (hx : ∀ v, x v ≠ 0) (hU : ∀ p : E, p ≠ 0 → (failing T (cap x p)).Nonempty) :
    (∃ p, GoodFrame x T p) ↔ AverageFrame x T := by
  classical
  have c2 := c_sq
  constructor
  · rintro ⟨p, hp, hg⟩
    -- make the frame positive
    have on : ∀ i j, ∑ k, p i k * p j k = if i = j then 1 else 0 := fun i j => by
      have := orthonormal_iff_ite.1 hp i j; rw [inner_eq] at this; rw [Fin.sum_univ_three]; exact this
    have ex : ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ (Matrix.of fun k i => r * p i k : M3) ∈ SO3 := by
      have h1 : ∀ r : ℝ, r * r = 1 → (Matrix.of fun k i => r * p i k : M3)ᵀ * (Matrix.of fun k i => r * p i k : M3) = 1 := fun r hr => by
        ext i j
        have : ((Matrix.of fun k i => r * p i k : M3)ᵀ * (Matrix.of fun k i => r * p i k : M3)) i j = (r * r) * ∑ k, p i k * p j k := by
          simp [Matrix.mul_apply, Fin.sum_univ_three]; ring
        rw [this, hr, on, one_mul, Matrix.one_apply]
      have h2 : (Matrix.of fun k i => (1 : ℝ) * p i k : M3).det * (Matrix.of fun k i => (1 : ℝ) * p i k : M3).det = 1 := by
        have := congrArg Matrix.det (h1 1 (by norm_num)); rwa [det_mul, det_transpose, det_one] at this
      rcases mul_self_eq_one_iff.1 h2 with e | e
      · exact ⟨1, .inl rfl, h1 1 (by norm_num), e⟩
      · refine ⟨-1, .inr rfl, h1 (-1) (by norm_num), ?_⟩
        have : (Matrix.of fun k i => (-1 : ℝ) * p i k : M3) = -(Matrix.of fun k i => (1 : ℝ) * p i k : M3) := by ext; simp
        rw [this, det_neg, e]; norm_num
    obtain ⟨r, hr, hR⟩ := ex
    let y : Fin 3 → V → ℝ := fun i v => ∑ k, x v k * (r * p i k)
    refine ⟨fun i => cap x (p i), fun i v => if 0 < y i v then 1 else -1, _, subset_convexHull ℝ _ hR, fun i => (hg i).le, fun i v => by dsimp only; split_ifs <;> simp, fun i v hv => ?_⟩
    have near : ‖p i‖ ^ 2 * ‖x v‖ ^ 2 < 2 * ⟪p i, x v⟫_ℝ ^ 2 := hv
    rw [hp.1 i, one_pow, one_mul] at near
    have yy : y i v ^ 2 = ⟪p i, x v⟫_ℝ ^ 2 := by
      have : y i v = r * ⟪p i, x v⟫_ℝ := by rw [inner_eq]; simp only [y, Fin.sum_univ_three]; ring
      rw [this, mul_pow]; rcases hr with rfl | rfl <;> norm_num
    have ab : c * ‖x v‖ < |y i v| := by
      apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
      rw [mul_pow, c2, sq_abs, yy]; linarith
    show c * ‖x v‖ < (if 0 < y i v then 1 else -1) * y i v
    split_ifs with h
    · rwa [abs_of_pos h, ← one_mul (y i v)] at ab
    · rw [abs_of_nonpos (not_lt.1 h)] at ab; linarith
  · rintro ⟨L, s, W, hW, h1, hs, hp⟩
    let N : {z : Fin 3 × V // z.2 ∈ L z.1} → Test := fun z => ⟨fun k => s z.1.1 z.1.2 * ‖x z.1.2‖⁻¹ * x z.1.2 k, z.1.1, c⟩
    have nz : ∀ v, 0 < ‖x v‖ := fun v => norm_pos_iff.2 (hx v)
    have sq : ∀ i v, s i v * s i v = 1 := fun i v => by rcases hs i v with e | e <;> rw [e] <;> norm_num
    have sc : ∀ z U, (N z).score U = ‖x z.1.2‖⁻¹ * (s z.1.1 z.1.2 * ∑ k, x z.1.2 k * U k z.1.1) := fun z U => by
      simp only [N, Test.score, dotProduct, Fin.sum_univ_three, Matrix.col, Matrix.transpose_apply]; ring
    obtain ⟨R, hR, hpass⟩ := (oneFrame _ N (fun z => ⟨by
        have h := norm_sq_dot (x z.1.2)
        have e : (N z).x ⬝ᵥ (N z).x = (s z.1.1 z.1.2 * s z.1.1 z.1.2) * (‖x z.1.2‖⁻¹ ^ 2 * ‖x z.1.2‖ ^ 2) := by
          rw [h]; simp only [N, dotProduct, Fin.sum_univ_three]; ring
        rw [e, sq, ← mul_pow, inv_mul_cancel₀ (nz _).ne']; norm_num, le_rfl, c_lt_one⟩)).2 ⟨W, hW, fun z => by
        rw [sc]; show c < _
        rw [lt_inv_mul_iff₀ (nz _), mul_comm]; exact hp _ _ z.2⟩
    let p : Fin 3 → E := fun i => WithLp.toLp 2 (R.col i)
    have pk : ∀ i k, p i k = R k i := fun _ _ => rfl
    have hon : Orthonormal ℝ p := by
      rw [orthonormal_iff_ite]; intro i j
      have := congrFun (congrFun hR.1 i) j
      rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at this
      rw [inner_eq]; exact this
    refine ⟨p, hon, fun i => le_antisymm ?_ (Finset.card_pos.2 (hU _ (hon.ne_zero i)))⟩
    refine (Finset.card_le_card fun t ht => ?_).trans (h1 i)
    simp only [failing, Finset.mem_filter] at ht ⊢
    refine ⟨ht.1, fun v hv hL => ht.2 v hv ?_⟩
    show ‖p i‖ ^ 2 * ‖x v‖ ^ 2 < 2 * ⟪p i, x v⟫_ℝ ^ 2
    have h := hpass ⟨(i, v), hL⟩
    rw [sc] at h
    have h : c * ‖x v‖ < s i v * ∑ k, x v k * R k i := by
      have h' : c < ‖x v‖⁻¹ * (s i v * ∑ k, x v k * R k i) := h
      rwa [lt_inv_mul_iff₀ (nz _), mul_comm] at h'
    have h2 := pow_lt_pow_left₀ h (mul_nonneg c_pos.le (nz v).le) two_ne_zero
    have e : ∑ k, x v k * R k i = ⟪p i, x v⟫_ℝ := by rw [inner_eq, Fin.sum_univ_three]; simp only [pk]; ring
    rw [mul_pow, mul_pow, c2, e, pow_two (s i v), sq, one_mul] at h2
    rw [hon.1 i]; linarith

end FourTests
