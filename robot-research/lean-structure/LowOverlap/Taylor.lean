import LowOverlap.Poly
import MarkedComparisons.Tangent
import Mates.Area

/-!
# Polynomial bounds for the cosine, the tangent, the penalties, and the gap function

`F t = t / π - f t = (2/π) arcsin (sin (t/2) / √2)`: the gap function of the text (`f` = `Mates.f`).  `cc θ`: penalty and harmonic term of one
blocker at the azimuth `θ` from a mate.
-/

open Real
open Mates (f)

namespace LowOverlap

/-! ### Taylor polynomials -/

noncomputable def cs (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range (n + 1), (-1) ^ k * x ^ (2 * k) / (2 * k).factorial
noncomputable def sn (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range (n + 1), (-1) ^ k * x ^ (2 * k + 1) / (2 * k + 1).factorial

lemma deriv_sn (n : ℕ) (x : ℝ) : HasDerivAt (sn n) (cs n x) x := by
  unfold sn cs
  refine HasDerivAt.fun_sum fun k _ => ?_
  have := ((hasDerivAt_pow (2 * k + 1) x).const_mul ((-1 : ℝ) ^ k)).div_const ((2 * k + 1).factorial : ℝ)
  refine this.congr_deriv ?_
  rw [Nat.factorial_succ]; push_cast; field_simp

lemma deriv_cs (n : ℕ) (x : ℝ) : HasDerivAt (cs (n + 1)) (-sn n x) x := by
  have e : cs (n + 1) = fun x : ℝ => (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 2) / (2 * k + 2).factorial) + 1 := by
    ext x; unfold cs; rw [Finset.sum_range_succ']; simp [mul_add]
  rw [e]
  unfold sn
  rw [← Finset.sum_neg_distrib]
  refine (HasDerivAt.fun_sum fun k _ => ?_).add_const 1
  have := ((hasDerivAt_pow (2 * k + 2) x).const_mul ((-1 : ℝ) ^ (k + 1))).div_const ((2 * k + 2).factorial : ℝ)
  refine this.congr_deriv ?_
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, Nat.factorial_succ (2 * k + 1)]; push_cast; field_simp; ring

lemma nonneg_of_deriv {g g' : ℝ → ℝ} (h0 : 0 ≤ g 0) (hd : ∀ x, HasDerivAt g (g' x) x) (h : ∀ x, 0 ≤ x → 0 ≤ g' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  have : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => by
      rw [(hd y).deriv]; rw [interior_Ici] at hy; exact h y (le_of_lt hy)
  exact h0.trans (this (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx)

theorem taylor (n : ℕ) : (∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ n * (cs n x - cos x)) ∧ ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ n * (sn n x - sin x) := by
  have step : ∀ n, (∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ n * (cs n x - cos x)) → ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ n * (sn n x - sin x) := fun n h x hx =>
    nonneg_of_deriv (g := fun x => (-1) ^ n * (sn n x - sin x)) (by simp [sn]) (fun x => ((deriv_sn n x).sub (hasDerivAt_sin x)).const_mul _) h hx
  induction n with
  | zero => 
    have h : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ 0 * (cs 0 x - cos x) := fun x _ => by simp [cs, cos_le_one]
    exact ⟨h, step 0 h⟩
  | succ n ih =>
    have h : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1) ^ (n + 1) * (cs (n + 1) x - cos x) := fun x hx =>
      nonneg_of_deriv (g := fun x => (-1) ^ (n + 1) * (cs (n + 1) x - cos x)) (by simp [cs, Finset.sum_range_succ'])
        (fun x => ((deriv_cs n x).sub (hasDerivAt_cos x)).const_mul _) (fun y hy => by have := ih.2 y hy; rw [pow_succ]; linarith) hx
    exact ⟨h, step _ h⟩

/-- Upper bound of degree 8, lower bound of degree 10, for the cosine. -/
def c8 : List ℚ := [1, 0, -1 / 2, 0, 1 / 24, 0, -1 / 720, 0, 1 / 40320]
def c12 : List ℚ := [1, 0, -1 / 2, 0, 1 / 24, 0, -1 / 720, 0, 1 / 40320, 0, -1 / 3628800, 0, 1 / 479001600]
def c10 : List ℚ := [1, 0, -1 / 2, 0, 1 / 24, 0, -1 / 720, 0, 1 / 40320, 0, -1 / 3628800]
def c6 : List ℚ := [1, 0, -1 / 2, 0, 1 / 24, 0, -1 / 720]

variable {x : ℝ}

lemma cos_le_c8 (hx : 0 ≤ x) : cos x ≤ ev c8 x := by
  have := (taylor 4).1 x hx
  norm_num [cs, Finset.sum_range_succ, Nat.factorial] at this
  norm_num [ev, c8]; linarith
lemma cos_le_c12 (hx : 0 ≤ x) : cos x ≤ ev c12 x := by
  have := (taylor 6).1 x hx
  norm_num [cs, Finset.sum_range_succ, Nat.factorial] at this
  norm_num [ev, c12]; linarith
lemma c10_le_cos (hx : 0 ≤ x) : ev c10 x ≤ cos x := by
  have := (taylor 5).1 x hx
  norm_num [cs, Finset.sum_range_succ, Nat.factorial] at this
  norm_num [ev, c10]; linarith
lemma c6_le_cos (hx : 0 ≤ x) : ev c6 x ≤ cos x := by
  have := (taylor 3).1 x hx
  norm_num [cs, Finset.sum_range_succ, Nat.factorial] at this
  norm_num [ev, c6]; linarith

/-- Lower bound for the tangent. -/
def t5 : List ℚ := [0, 1, 0, 1 / 3, 0, 13 / 100]

lemma t5_le_tan (h0 : 0 ≤ x) (h1 : x ≤ 1) : ev t5 x ≤ tan x := by
  have c0 : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
  rw [tan_eq_sin_div_cos, le_div_iff₀ c0]
  have a := (taylor 2).1 x h0
  have b := (taylor 3).2 x h0
  norm_num [cs, sn, Finset.sum_range_succ, Nat.factorial] at a b
  have T0 : 0 ≤ ev t5 x := by norm_num [ev, t5]; positivity
  have h := mul_le_mul_of_nonneg_left (show cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 by linarith) T0
  refine h.trans ?_
  have k : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 - ev t5 x * (1 - x ^ 2 / 2 + x ^ 4 / 24) =
      x ^ 5 * (1 / 300 + (13 / 200 - 1 / 72 - 1 / 5040) * x ^ 2 - 13 / 2400 * x ^ 4) := by
    norm_num [ev, t5]; ring
  have p : 0 ≤ x ^ 5 * (1 / 300 + (13 / 200 - 1 / 72 - 1 / 5040) * x ^ 2 - 13 / 2400 * x ^ 4) := by
    have : x ^ 4 ≤ x ^ 2 := pow_le_pow_of_le_one h0 h1 (by norm_num)
    exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg x])
  linarith

/-! ### The gap function -/

/-- The gap function of the text. -/
noncomputable def F (t : ℝ) : ℝ := t / π - f t

lemma F_deriv (t : ℝ) : HasDerivAt F (sin (arctan (cos (t / 2))) / π) t := by
  have := ((hasDerivAt_id t).div_const π).sub (Mates.f_deriv (x := t))
  refine this.congr_deriv ?_
  ring

lemma sin_atan_sq (t : ℝ) : sin (arctan (cos (t / 2))) ^ 2 * (3 + cos t) = 1 + cos t := by
  have h : cos (t / 2) ^ 2 = (1 + cos t) / 2 := by rw [cos_sq]; rw [show 2 * (t / 2) = t by ring]; ring
  have p : 0 < 1 + cos (t / 2) ^ 2 := by positivity
  rw [sin_arctan, div_pow, sq_sqrt p.le, h]
  have := neg_one_le_cos t
  have : (0:ℝ) < 3 + cos t := by linarith
  rw [show 1 + (1 + cos t) / 2 = (3 + cos t) / 2 by ring]
  field_simp

/-- The derivative of a polynomial. -/
def der : List ℚ → List ℚ
  | [] => []
  | _ :: p => add p (0 :: der p)

lemma ev_deriv : ∀ (p : List ℚ) (x : ℝ), HasDerivAt (ev p) (ev (der p) x) x
  | [], x => by simpa [ev, der] using hasDerivAt_const x (0:ℝ)
  | c :: p, x => by
      have h := ((hasDerivAt_id x).mul (ev_deriv p x)).const_add (c : ℝ)
      refine h.congr_deriv ?_
      simp only [der, ev_add, ev, id]; push_cast; ring

/-- Upper and lower bound for the gap function. -/
def Fu : List ℚ := [0, 0.2250794, 0, -0.014068636 / 3, 0, -0.001021897 / 5, 0, -0.000034246 / 7, 0, 0.000003936 / 9]
def Fl : List ℚ := [0, 0.2250785, 0, -0.014068636 / 3, 0, -0.001021897 / 5, 0, -0.000034246 / 7, 0, 0.000003935 / 9]

/-- `(3 + c) (3.14159265 p')² - 1 - c`. -/
def chk (P c d : List ℚ) (s : ℚ) : List ℚ := smul s (add (mul (add [3] c) (mul (smul P.sum d) (smul P.sum d))) (add [-1] (smul (-1) c)))

end LowOverlap
