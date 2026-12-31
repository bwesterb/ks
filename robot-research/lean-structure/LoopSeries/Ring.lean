import LoopSeries.Statement
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# One odd ring: the product of the factors `w = p/(1-p)` is at most `cos(π/l)^l` (083, section 2)
-/

open Finset
open scoped InnerProductSpace

namespace LoopSeries

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The product of `n` cosines of angles between 0 and `π/2` is at most the `n`-th power of the cosine of the mean angle. -/
theorem prod_cos_le {n : ℕ} (hn : n ≠ 0) (d : ℕ → ℝ) (h0 : ∀ i < n, 0 ≤ d i) (h1 : ∀ i < n, d i ≤ Real.pi / 2) :
    ∏ i ∈ range n, Real.cos (d i) ≤ Real.cos ((∑ i ∈ range n, d i) / n) ^ n := by
  have npos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have c0 : ∀ i ∈ range n, 0 ≤ Real.cos (d i) := fun i hi =>
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [h0 i (mem_range.1 hi), Real.pi_pos], h1 i (mem_range.1 hi)⟩
  have sw : ∑ _i ∈ range n, (1 / n : ℝ) = 1 := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  have am := Real.geom_mean_le_arith_mean_weighted (range n) (fun _ => (1 / n : ℝ)) (fun i => Real.cos (d i)) (fun _ _ => by positivity) sw c0
  have jen := strictConcaveOn_cos_Icc.concaveOn.le_map_sum (t := range n) (w := fun _ => (1 / n : ℝ)) (p := d) (fun _ _ => by positivity) sw
    (fun i hi => ⟨by linarith [h0 i (mem_range.1 hi), Real.pi_pos], h1 i (mem_range.1 hi)⟩)
  simp only [smul_eq_mul] at jen
  have e : ∑ i ∈ range n, (1 / n : ℝ) * d i = (∑ i ∈ range n, d i) / n := by rw [← mul_sum]; ring
  rw [e] at jen
  have g0 : 0 ≤ ∏ i ∈ range n, Real.cos (d i) ^ (1 / n : ℝ) := prod_nonneg fun i hi => Real.rpow_nonneg (c0 i hi) _
  calc ∏ i ∈ range n, Real.cos (d i) = (∏ i ∈ range n, Real.cos (d i) ^ (1 / n : ℝ)) ^ n := by
        rw [← prod_pow]
        refine prod_congr rfl fun i hi => ?_
        rw [one_div, Real.rpow_inv_natCast_pow (c0 i hi) hn]
    _ ≤ _ := pow_le_pow_left₀ g0 (am.trans jen) n

/-- The angle between the ends of a path of vectors is at most the sum of the angles of its steps. -/
theorem angle_le_sum (s : ℕ → H) (n : ℕ) :
    InnerProductGeometry.angle (s 0) (s n) ≤ (∑ i ∈ range n, InnerProductGeometry.angle (s i) (s (i + 1))) ∨ n = 0 := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    left
    rw [sum_range_succ]
    rcases ih with h | rfl
    · exact (InnerProductGeometry.angle_le_angle_add_angle (s 0) (s n) (s (n + 1))).trans (by linarith)
    · simp

/-- **The inequality for unit vectors** whose neighbours have inner products `-√(w i · w (i+1))`, round an odd ring. -/
theorem ring_of_units {l : ℕ} (hl : Odd l) (v : ℕ → H) (w : ℕ → ℝ) (hv : ∀ i, ‖v i‖ = 1) (w0 : ∀ i, 0 < w i) (close : v l = v 0)
    (wc : w l = w 0) (hvv : ∀ i < l, ⟪v i, v (i + 1)⟫_ℝ = -√(w i * w (i + 1))) :
    ∏ i ∈ range l, w i ≤ Real.cos (Real.pi / l) ^ l := by
  have l0 : l ≠ 0 := by rintro rfl; simp at hl
  have lpos : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero l0
  let s : ℕ → H := fun i => (-1 : ℝ) ^ i • v i
  have hs : ∀ i, ‖s i‖ = 1 := fun i => by simp [s, norm_smul, hv]
  let d : ℕ → ℝ := fun i => InnerProductGeometry.angle (s i) (s (i + 1))
  have cosd : ∀ i < l, Real.cos (d i) = √(w i * w (i + 1)) := by
    intro i hi
    simp only [d, InnerProductGeometry.cos_angle, hs, mul_one, div_one]
    simp only [s, real_inner_smul_left, real_inner_smul_right, hvv i hi, pow_succ]
    rw [show (-1 : ℝ) ^ i * -1 * ((-1) ^ i * -√(w i * w (i + 1))) = ((-1) ^ i * (-1) ^ i) * √(w i * w (i + 1)) by ring, ← mul_pow]
    simp
  have d0 : ∀ i, 0 ≤ d i := fun i => InnerProductGeometry.angle_nonneg _ _
  have d1 : ∀ i < l, d i ≤ Real.pi / 2 := by
    intro i hi
    by_contra h
    have hc := Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.1 h) (by linarith [InnerProductGeometry.angle_le_pi (s i) (s (i + 1)), Real.pi_pos])
    rw [cosd i hi] at hc
    exact absurd hc (not_lt.2 (Real.sqrt_nonneg _))
  have tot : Real.pi ≤ ∑ i ∈ range l, d i := by
    have h := (angle_le_sum s l).resolve_right l0
    have e : s l = -s 0 := by simp [s, close, hl.neg_one_pow]
    rw [e, InnerProductGeometry.angle_self_neg_of_nonzero (by intro h; have := hs 0; rw [h, norm_zero] at this; norm_num at this)] at h
    exact h
  have prod : ∏ i ∈ range l, Real.cos (d i) = ∏ i ∈ range l, w i := by
    rw [prod_congr rfl fun i hi => cosd i (mem_range.1 hi)]
    have shift : ∏ i ∈ range l, w (i + 1) = ∏ i ∈ range l, w i := by
      have h1 := prod_range_succ w l
      have h2 := prod_range_succ' w l
      rw [h1, wc] at h2
      exact (mul_right_cancel₀ (w0 0).ne' h2).symm
    have sq : (∏ i ∈ range l, √(w i * w (i + 1))) ^ 2 = (∏ i ∈ range l, w i) ^ 2 := by
      rw [← prod_pow, prod_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (w0 i).le (w0 (i + 1)).le), prod_mul_distrib, shift, sq]
    exact (pow_left_inj₀ (prod_nonneg fun i _ => Real.sqrt_nonneg _) (prod_nonneg fun i _ => (w0 i).le) two_ne_zero).1 sq
  rw [← prod]
  refine (prod_cos_le l0 d (fun i _ => d0 i) d1).trans ?_
  have m1 : (∑ i ∈ range l, d i) / l ≤ Real.pi / 2 := by
    rw [div_le_iff₀ lpos]
    calc ∑ i ∈ range l, d i ≤ ∑ _i ∈ range l, Real.pi / 2 := sum_le_sum fun i hi => d1 i (mem_range.1 hi)
      _ = Real.pi / 2 * l := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have m2 : Real.pi / l ≤ (∑ i ∈ range l, d i) / l := by gcongr
  have p0 : 0 ≤ Real.pi / l := by positivity
  exact pow_le_pow_left₀ (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], m1⟩)
    (Real.cos_le_cos_of_nonneg_of_le_pi p0 (by linarith [Real.pi_pos]) m2) l

/-- **083 (3), general form**: unit vectors `x 0, …, x (l-1)` of any real inner product space, `x l = x 0`, neighbours orthogonal, `l` odd; and
`p i = ∑ k, ⟪x i, u k⟫²` for finitely many vectors `u k` with `∑ ‖u k‖² = 1`.  (So `p i = xᵢᵀ Q xᵢ` with `Q = ∑ u k u kᵀ`: every positive
semidefinite `Q` of trace one has this form.) -/
theorem odd_ring_general {K : Type} [Fintype K] {l : ℕ} (hl : Odd l) (x : ℕ → H) (u : K → H) (hx : ∀ i, ‖x i‖ = 1) (close : x l = x 0)
    (orth : ∀ i < l, ⟪x i, x (i + 1)⟫_ℝ = 0) (hu : ∑ k, ‖u k‖ ^ 2 = 1) (h1 : ∀ i, ∑ k, ⟪x i, u k⟫_ℝ ^ 2 < 1) :
    ∏ i ∈ range l, ((∑ k, ⟪x i, u k⟫_ℝ ^ 2) / (1 - ∑ k, ⟪x i, u k⟫_ℝ ^ 2)) ≤ Real.cos (Real.pi / l) ^ l := by
  set p : ℕ → ℝ := fun i => ∑ k, ⟪x i, u k⟫_ℝ ^ 2 with hp
  have p0 : ∀ i, 0 ≤ p i := fun i => sum_nonneg fun k _ => sq_nonneg _
  have cosnn : 0 ≤ Real.cos (Real.pi / l) := by
    have l2 : (2 : ℝ) ≤ l := by
      by_contra h
      have : l = 1 := by
        obtain ⟨m, rfl⟩ := hl
        have : 2 * m + 1 < 2 := by exact_mod_cast not_le.1 h
        omega
      subst this
      have := orth 0 one_pos
      rw [zero_add, close, real_inner_self_eq_norm_sq, hx] at this
      norm_num at this
    have h3 : Real.pi / l ≤ Real.pi / 2 := div_le_div_of_nonneg_left Real.pi_pos.le two_pos l2
    have h4 : 0 ≤ Real.pi / l := by positivity
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h3⟩
  by_cases hz : ∃ i ∈ range l, p i = 0
  · obtain ⟨i, hi, h⟩ := hz
    rw [prod_eq_zero hi (by change p i / (1 - p i) = 0; rw [h, zero_div])]
    exact pow_nonneg cosnn l
  push Not at hz
  have pc : p l = p 0 := by simp only [hp, close]
  have l0 : l ≠ 0 := by rintro rfl; simp at hl
  -- all `p` with an index at most `l` are positive; replace the others
  let q : ℕ → ℕ := fun i => if i ≤ l then i else 0
  have pp : ∀ i, 0 < p (q i) := by
    intro i
    refine lt_of_le_of_ne (p0 _) (Ne.symm ?_)
    simp only [q]; split_ifs with h
    · rcases h.lt_or_eq with h | rfl
      · exact hz i (mem_range.2 h)
      · rw [pc]; exact hz 0 (mem_range.2 (Nat.pos_of_ne_zero l0))
    · exact hz 0 (mem_range.2 (Nat.pos_of_ne_zero l0))
  let v : ℕ → PiLp 2 fun _ : K => H := fun i => (√(p i * (1 - p i)))⁻¹ • WithLp.toLp 2 fun k => ⟪x i, u k⟫_ℝ • x i - p i • u k
  have rpos : ∀ i, 0 < p (q i) * (1 - p (q i)) := fun i => mul_pos (pp i) (sub_pos.2 (h1 _))
  have ip : ∀ i j, ⟪(WithLp.toLp 2 fun k => ⟪x i, u k⟫_ℝ • x i - p i • u k : PiLp 2 fun _ : K => H),
      WithLp.toLp 2 fun k => ⟪x j, u k⟫_ℝ • x j - p j • u k⟫_ℝ = ⟪x i, x j⟫_ℝ * ∑ k, ⟪x i, u k⟫_ℝ * ⟪x j, u k⟫_ℝ - p i * p j := by
    intro i j
    rw [PiLp.inner_apply]
    have : ∀ k, ⟪⟪x i, u k⟫_ℝ • x i - p i • u k, ⟪x j, u k⟫_ℝ • x j - p j • u k⟫_ℝ
        = ⟪x i, x j⟫_ℝ * (⟪x i, u k⟫_ℝ * ⟪x j, u k⟫_ℝ) - p j * ⟪x i, u k⟫_ℝ ^ 2 - p i * ⟪x j, u k⟫_ℝ ^ 2 + p i * p j * ‖u k‖ ^ 2 := by
      intro k
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm (x j) (u k)]
      ring
    simp only [this]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hu]
    change _ - p j * p i - p i * p j + _ = _
    ring
  have main := ring_of_units hl (fun i => v (q i)) (fun i => p (q i) / (1 - p (q i))) (fun i => ?_)
    (fun i => div_pos (pp i) (sub_pos.2 (h1 _))) (by simp [q, v, pc, close]) (by simp [q, pc]) fun i hi => ?_
  · refine le_trans (le_of_eq (prod_congr rfl fun i hi => ?_)) main
    simp only [q, if_pos (mem_range.1 hi).le]; rfl
  · have h : ⟪v (q i), v (q i)⟫_ℝ = 1 := by
      simp only [v, real_inner_smul_left, real_inner_smul_right, ip]
      have e : ∑ k, ⟪x (q i), u k⟫_ℝ * ⟪x (q i), u k⟫_ℝ = p (q i) := sum_congr rfl fun k _ => by ring
      rw [e, real_inner_self_eq_norm_sq, hx, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (rpos i).le]
      rw [inv_mul_eq_div, div_eq_one_iff_eq (rpos i).ne']; ring
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (v (q i))]
  · have q1 : q i = i := by simp [q, hi.le]
    have q2 : q (i + 1) = i + 1 := by simp only [q, if_pos (Nat.succ_le_of_lt hi)]
    have r1 := rpos i
    have r2 := rpos (i + 1)
    have a1 := pp i
    have a2 := pp (i + 1)
    rw [q1] at r1 a1 ⊢
    rw [q2] at r2 a2 ⊢
    have b1 := sub_pos.2 (h1 i)
    have b2 := sub_pos.2 (h1 (i + 1))
    change 0 < 1 - p i at b1
    change 0 < 1 - p (i + 1) at b2
    simp only [v, real_inner_smul_left, real_inner_smul_right, ip, orth i hi, zero_mul, zero_sub]
    have e : √(p i / (1 - p i) * (p (i + 1) / (1 - p (i + 1)))) = p i * p (i + 1) / (√(p i * (1 - p i)) * √(p (i + 1) * (1 - p (i + 1)))) := by
      rw [← Real.sqrt_mul r1.le, eq_div_iff (Real.sqrt_ne_zero'.2 (mul_pos r1 r2)), ← Real.sqrt_mul (by positivity)]
      rw [show p i / (1 - p i) * (p (i + 1) / (1 - p (i + 1))) * (p i * (1 - p i) * (p (i + 1) * (1 - p (i + 1)))) = (p i * p (i + 1)) ^ 2 by
        field_simp]
      exact Real.sqrt_sq (by positivity)
    rw [e]
    field_simp

/-- **083 (3)**: `p i = (u·xᵢ)²` for one unit vector `u`. -/
theorem odd_ring {l : ℕ} (hl : Odd l) (x : ℕ → H) {u : H} (hx : ∀ i, ‖x i‖ = 1) (close : x l = x 0)
    (orth : ∀ i < l, ⟪x i, x (i + 1)⟫_ℝ = 0) (hu : ‖u‖ = 1) (h1 : ∀ i, ⟪x i, u⟫_ℝ ^ 2 < 1) :
    ∏ i ∈ range l, (⟪x i, u⟫_ℝ ^ 2 / (1 - ⟪x i, u⟫_ℝ ^ 2)) ≤ Real.cos (Real.pi / l) ^ l := by
  have := odd_ring_general (K := Unit) hl x (fun _ => u) hx close orth (by simp [hu]) (by simpa using h1)
  simpa using this

/-- **083 (3) is sharp** for every odd `l ≥ 3`, in ℝ³. -/
theorem odd_ring_sharp {l : ℕ} (hl : Odd l) (h3 : 3 ≤ l) : ∃ (x : ℕ → EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3)),
    (∀ i, ‖x i‖ = 1) ∧ x l = x 0 ∧ (∀ i, ⟪x i, x (i + 1)⟫_ℝ = 0) ∧ ‖u‖ = 1 ∧ (∀ i, 0 < ⟪x i, u⟫_ℝ ^ 2 ∧ ⟪x i, u⟫_ℝ ^ 2 < 1) ∧
    ∏ i ∈ range l, (⟪x i, u⟫_ℝ ^ 2 / (1 - ⟪x i, u⟫_ℝ ^ 2)) = Real.cos (Real.pi / l) ^ l := by
  have lr : (3 : ℝ) ≤ l := by exact_mod_cast h3
  have lpos : (0 : ℝ) < l := by linarith
  set c := Real.cos (Real.pi / l) with hc
  have c0 : 0 < c := by
    have h4 : 0 < Real.pi / l := div_pos Real.pi_pos lpos
    have h5 : Real.pi / l < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, h5⟩
  set P := c / (1 + c)
  have P0 : 0 < P := by positivity
  have P1 : 1 - P = 1 / (1 + c) := by simp only [P]; field_simp; ring
  have P1' : 0 < 1 - P := by rw [P1]; positivity
  set φ := Real.pi - Real.pi / l
  have cφ : Real.cos φ = -c := Real.cos_pi_sub _
  let x : ℕ → EuclideanSpace ℝ (Fin 3) := fun i => !₂[√(1 - P) * Real.cos (i * φ), √(1 - P) * Real.sin (i * φ), √P]
  have ip : ∀ i j, ⟪x i, x j⟫_ℝ = (1 - P) * Real.cos (j * φ - i * φ) + P := by
    intro i j
    rw [PiLp.inner_apply, Fin.sum_univ_three, Real.cos_sub]
    simp only [x, RCLike.inner_apply, conj_trivial, Matrix.cons_val]
    linear_combination (Real.cos (j * φ) * Real.cos (i * φ) + Real.sin (j * φ) * Real.sin (i * φ)) * Real.mul_self_sqrt P1'.le
      + Real.mul_self_sqrt P0.le
  have iu : ∀ i, ⟪x i, EuclideanSpace.single 2 (1 : ℝ)⟫_ℝ ^ 2 = P := by
    intro i
    rw [EuclideanSpace.inner_single_right]
    simp [x, Real.sq_sqrt P0.le]
  refine ⟨x, EuclideanSpace.single 2 1, fun i => ?_, ?_, fun i => ?_, by simp, fun i => ?_, ?_⟩
  · have h := ip i i
    rw [sub_self, Real.cos_zero, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (x i)]
  · obtain ⟨m, hm⟩ := hl
    have e : (l : ℝ) * φ = m * (2 * Real.pi) := by
      simp only [φ]; rw [mul_sub, mul_div_cancel₀ _ lpos.ne', hm]; push_cast; ring
    have e' : Real.sin (m * (2 * Real.pi)) = 0 := by simpa using Real.sin_add_nat_mul_two_pi 0 m
    simp only [x, e, Real.cos_nat_mul_two_pi, e', Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero]
  · rw [ip, show ((i + 1 : ℕ) : ℝ) * φ - i * φ = φ by push_cast; ring, cφ, P1]
    simp only [P]; field_simp; ring
  · rw [iu]; exact ⟨P0, by linarith⟩
  · rw [prod_congr rfl fun i _ => by rw [iu i], prod_const, card_range]
    congr 1
    rw [P1]; simp only [P]; field_simp

end LoopSeries
