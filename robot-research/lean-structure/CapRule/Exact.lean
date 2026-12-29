import CapRule.Lens
import CapRule.Checker
import Polygon.Exact
import PatternRule.Pairs

/-!
# The exact number for one neighbour

`q` is convex on `[0, 90°]`: `q' = -(1/(√2 π)) √(cos θ)/cos(θ/2)` increases.  So the share
`c - q(θ) - q(90° - θ)` is largest at 45 degrees (`k_exact`).  `numbers_exact`: `kx` for one
neighbour, `kx/2` for two; `kx_bounds`: `0.05071 < kx < 0.05072`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace CapRule

open TriangleRules (E)
open StarBases PatternRule Polygon

/-- The derivative of `q`. -/
lemma hasDerivAt_q {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    HasDerivAt q (-(√2 / (2 * Real.pi)) * √(2 - 1 / Real.cos (θ / 2) ^ 2)) θ := by
  have hπ := Real.pi_pos
  have S0 : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have C0 : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have SC := Real.sin_sq_add_cos_sq (θ / 2)
  have hc : 0 < 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ _ two_ne_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  have hh : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
  have hs : HasDerivAt (fun x => √2 * Real.sin (x / 2)) (√2 * (Real.cos (θ / 2) * (1 / 2))) θ :=
    ((Real.hasDerivAt_sin _).comp θ hh).const_mul _
  have ht : HasDerivAt (fun x => Real.tan (x / 2)) (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)) θ :=
    HasDerivAt.comp (h₂ := Real.tan) θ (Real.hasDerivAt_tan C0.ne') hh
  have b1 : √2 * Real.sin (θ / 2) < 1 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  have b2 : Real.tan (θ / 2) < 1 := by
    rw [Real.tan_eq_sin_div_cos, div_lt_one C0]; nlinarith
  have b3 : 0 < Real.tan (θ / 2) := by rw [Real.tan_eq_sin_div_cos]; positivity
  have h1 := (Real.hasDerivAt_arcsin (by linarith [mul_pos r0 S0]) b1.ne).comp θ hs
  have h2 := (Real.hasDerivAt_arccos (by linarith) b2.ne).comp θ ht
  have h := ((h1.const_mul (2 / Real.pi)).const_sub 1).sub (h2.const_mul (√2 / Real.pi))
  refine h.congr_deriv ?_
  set C := Real.cos (θ / 2)
  set S := Real.sin (θ / 2)
  set R := √(2 * C ^ 2 - 1) with hR
  have R0 : 0 < R := Real.sqrt_pos.2 hc
  have R2 : R ^ 2 = 2 * C ^ 2 - 1 := Real.sq_sqrt hc.le
  have e1 : √(1 - (√2 * S) ^ 2) = R := by
    rw [hR]; congr 1; rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  have e2 : √(1 - Real.tan (θ / 2) ^ 2) = R / C := by
    rw [← Real.sqrt_sq C0.le, hR, ← Real.sqrt_div hc.le]; congr 1
    rw [Real.tan_eq_sin_div_cos, div_pow, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]; linarith
  have e3 : √(2 - 1 / C ^ 2) = R / C := by
    rw [← Real.sqrt_sq C0.le, hR, ← Real.sqrt_div hc.le]; congr 1
    simp only [Real.sqrt_sq C0.le]; field_simp
  rw [e1, e2, e3]
  field_simp
  linear_combination R2

lemma continuousOn_q : ContinuousOn q (Icc 0 (Real.pi / 2)) := by
  unfold q
  have ht : ContinuousOn (fun θ : ℝ => Real.tan (θ / 2)) (Icc 0 (Real.pi / 2)) := by
    intro θ hθ
    have : Real.cos (θ / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne'
    exact ((Real.continuousAt_tan.2 this).comp (f := fun θ : ℝ => θ / 2)
      (by fun_prop)).continuousWithinAt
  exact (continuousOn_const.sub (continuousOn_const.mul
    (Real.continuous_arcsin.comp (by fun_prop)).continuousOn)).sub
    (continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn ht))

/-- **`q` is convex.** -/
theorem q_convex : ConvexOn ℝ (Icc 0 (Real.pi / 2)) q := by
  have hπ := Real.pi_pos
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) continuousOn_q ?_ ?_
  · rw [interior_Icc]
    exact fun θ hθ => (hasDerivAt_q hθ.1 hθ.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs t ht hst
    rw [(hasDerivAt_q hs.1 hs.2).deriv, (hasDerivAt_q ht.1 ht.2).deriv]
    have ct : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have cc : Real.cos (t / 2) ≤ Real.cos (s / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hs.1]) (by linarith [ht.2]) (by linarith)
    refine mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt ?_) (by
      rw [neg_nonpos]; positivity)
    have : 1 / Real.cos (s / 2) ^ 2 ≤ 1 / Real.cos (t / 2) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ct.le cc 2)
    linarith

lemma q_two {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    2 * q (Real.pi / 4) ≤ q θ + q (Real.pi / 2 - θ) := by
  have h := q_convex.2 (show θ ∈ Icc 0 (Real.pi / 2) from ⟨h0, h1⟩)
    (show Real.pi / 2 - θ ∈ Icc 0 (Real.pi / 2) from ⟨by linarith, by linarith⟩)
    (show (0:ℝ) ≤ 1 / 2 by norm_num) (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * θ + 1 / 2 * (Real.pi / 2 - θ) = Real.pi / 4 by ring] at h
  linarith

/-- **The share exactly**: `f ⟂ z`, all of length 1, `θ` the angle between the lines of `f` and `x`. -/
theorem one_exact {z x y f : E} (hz : ‖z‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hf : ‖f‖ = 1)
    (hzx : ⟪z, x⟫_ℝ = 0) (hzy : ⟪z, y⟫_ℝ = 0) (hxy : ⟪x, y⟫_ℝ = 0) (hfz : ⟪f, z⟫_ℝ = 0) :
    sh (gap z x y ∩ cap f) = c - q (Real.arccos |⟪f, x⟫_ℝ|)
      - q (Real.pi / 2 - Real.arccos |⟪f, x⟫_ℝ|) := by
  have n0 : ∀ v : E, ‖v‖ = 1 → v ≠ 0 := fun v h => by rintro rfl; simp at h
  have l1 := lens f x (n0 f hf) (n0 x hx)
  have l2 := lens f y (n0 f hf) (n0 y hy)
  rw [hf, hx, one_mul, div_one] at l1
  rw [hf, hy, one_mul, div_one] at l2
  have e : Real.arccos |⟪f, y⟫_ℝ| = Real.pi / 2 - Real.arccos |⟪f, x⟫_ℝ| := by
    have p := norm_sq_frame hz hx hy hzx hzy hxy f f
    rw [real_inner_self_eq_norm_sq, hf, hfz] at p
    have : |⟪f, y⟫_ℝ| = √(1 - |⟪f, x⟫_ℝ| ^ 2) := by
      rw [sq_abs, ← Real.sqrt_sq_eq_abs]; congr 1; linarith
    rw [Real.arccos_eq_arcsin (abs_nonneg _), Real.arccos, sub_sub_cancel, sq_abs]
    congr 1; rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
  rw [e] at l2
  have d : Disjoint (cap f ∩ cap x) (cap f ∩ cap y) :=
    (disjoint_cap (n0 x hx) (n0 y hy) hxy).mono inter_subset_right inter_subset_right
  have my := (measurableSet_cap f).inter (measurableSet_cap y)
  have mG := (measurableSet_gap z x y).inter (measurableSet_cap f)
  have hU : cap f = ((cap f ∩ cap x) ∪ (cap f ∩ cap y)) ∪ (gap z x y ∩ cap f) := by
    ext p
    constructor
    · intro h
      by_cases h1 : Near p x
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      by_cases h2 : Near p y
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr ⟨⟨fun h3 => near_not_orth (n0 f hf) (n0 z hz) h h3 hfz, h1, h2⟩, h⟩
    · rintro ((h | h) | h)
      exacts [h.1, h.1, h.2]
  have h := congrArg sh hU
  rw [sh_union _ mG, sh_union d my, l1, l2, sh_cap (n0 f hf), ← c_eq] at h
  · linarith
  · refine disjoint_left.2 fun p h h' => ?_
    rcases h with h | h
    exacts [h'.1.2.1 h.2, h'.1.2.2 h.2]

lemma one_le {z x y f : E} (hz : z ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hf : f ≠ 0)
    (hzx : ⟪z, x⟫_ℝ = 0) (hzy : ⟪z, y⟫_ℝ = 0) (hxy : ⟪x, y⟫_ℝ = 0) (hfz : ⟪f, z⟫_ℝ = 0) :
    sh (gap z x y ∩ cap f) ≤ kx := by
  rw [← gap_un hz hx hy, ← cap_un hf, one_exact (norm_un hz) (norm_un hx) (norm_un hy) (norm_un hf)
    (inner_un hzx) (inner_un hzy) (inner_un hxy) (inner_un hfz)]
  have := q_two (Real.arccos_nonneg |⟪un f, un x⟫_ℝ|)
    (Real.arccos_le_pi_div_two.2 (abs_nonneg _))
  unfold kx; linarith

/-- `k = kx`, `h = kx/2`. -/
theorem numbers_exact : Numbers kx (kx / 2) :=
  numbers_half (h := g / 4) ⟨fun _ _ _ _ hz hx hy hf h1 h2 h3 h4 => one_le hz hx hy hf h1 h2 h3 h4,
    numbers_lean.two⟩

/-- **The bisector attains it**, for every orthonormal base. -/
theorem bisector {z x y : E} (hz : ‖z‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hzx : ⟪z, x⟫_ℝ = 0) (hzy : ⟪z, y⟫_ℝ = 0) (hxy : ⟪x, y⟫_ℝ = 0) :
    sh (gap z x y ∩ cap (x + y)) = kx := by
  have hyx : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact hxy
  have hxz : ⟪x, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact hzx
  have hyz : ⟪y, z⟫_ℝ = 0 := by rw [real_inner_comm]; exact hzy
  have r : (√2 / 2) * (√2 / 2) = (1:ℝ) / 2 := by
    have : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
    linarith
  have nf : ‖(√2 / 2) • (x + y)‖ = 1 := norm_one (by
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      inner_self_one hx, inner_self_one hy, hxy, hyx, conj_trivial]; linear_combination 2 * r)
  have ec : cap ((√2 / 2) • (x + y)) = cap (x + y) := by
    ext p; exact near_smul p _ (by positivity)
  have ei : ⟪(√2 / 2) • (x + y), x⟫_ℝ = √2 / 2 := by
    simp only [inner_smul_left, inner_add_left, inner_self_one hx, hyx, conj_trivial]; ring
  rw [← ec, one_exact hz hx hy nf hzx hzy hxy (by
    simp only [inner_smul_left, inner_add_left, hxz, hyz]; ring), ei, abs_of_pos (by positivity),
    ← Real.cos_pi_div_four, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring]
  unfold kx; ring

theorem k_exact : KTheorem := by
  constructor
  · have o := ax_orthonormal
    have n : ∀ i, ax i ≠ 0 := fun i h => by have := o.1 i; rw [h, norm_zero] at this; norm_num at this
    have h01 : ⟪ax 0, ax 1⟫_ℝ = 0 := o.2 (by decide)
    have h02 : ⟪ax 0, ax 2⟫_ℝ = 0 := o.2 (by decide)
    have h12 : ⟪ax 1, ax 2⟫_ℝ = 0 := o.2 (by decide)
    refine ⟨ax 0, ax 1, ax 2, ax 1 + ax 2, n 0, n 1, n 2, ?_, h01, h02, h12, ?_,
      (bisector (o.1 0) (o.1 1) (o.1 2) h01 h02 h12).symm⟩
    · intro h
      have := congrArg (fun v => ⟪ax 1, v⟫_ℝ) h
      simp only [inner_add_right, h12, inner_self_one (o.1 1), inner_zero_right] at this
      norm_num at this
    · rw [real_inner_comm, inner_add_right, h01, h02, add_zero]
  · rintro s ⟨z, x, y, f, hz, hx, hy, hf, h1, h2, h3, h4, rfl⟩
    exact one_le hz hx hy hf h1 h2 h3 h4

/-! ### The number -/

/-- **Closed form**: `kx = (2 + 2√2) arccos(√2 - 1)/π - 1 - 1/√2`. -/
theorem kx_eq : kx = (2 + 2 * √2) / Real.pi * Real.arccos (√2 - 1) - 1 - 1 / √2 := by
  have hπ := Real.pi_pos
  have r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  have C0 : 0 < Real.cos (Real.pi / 8) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have S0 : 0 < Real.sin (Real.pi / 8) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have SC := Real.sin_sq_add_cos_sq (Real.pi / 8)
  have e1 : 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) = √2 / 2 := by
    rw [← Real.sin_two_mul, ← Real.sin_pi_div_four]; congr 1; ring
  have e2 : 2 * Real.sin (Real.pi / 8) ^ 2 = 1 - √2 / 2 := by
    have : Real.cos (2 * (Real.pi / 8)) = √2 / 2 := by
      rw [← Real.cos_pi_div_four]; congr 1; ring
    rw [Real.cos_two_mul] at this; linarith
  have e3 : Real.tan (Real.pi / 4 / 2) = √2 - 1 := by
    rw [show Real.pi / 4 / 2 = Real.pi / 8 by ring, Real.tan_eq_sin_div_cos, div_eq_iff C0.ne']
    refine mul_left_cancel₀ (mul_pos two_pos S0).ne' ?_
    linear_combination e2 - (√2 - 1) * e1 - r2 / 2
  have b1 : √2 * Real.sin (Real.pi / 8) ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
  have e4 : 2 * Real.arcsin (√2 * Real.sin (Real.pi / 4 / 2)) = Real.arccos (√2 - 1) := by
    rw [show Real.pi / 4 / 2 = Real.pi / 8 by ring]
    have a0 : 0 ≤ Real.arcsin (√2 * Real.sin (Real.pi / 8)) := Real.arcsin_nonneg.2 (by positivity)
    have a1 := Real.arcsin_le_pi_div_two (√2 * Real.sin (Real.pi / 8))
    rw [← Real.arccos_cos (x := 2 * Real.arcsin (√2 * Real.sin (Real.pi / 8))) (by linarith)
      (by linarith)]
    congr 1
    rw [Real.cos_two_mul, Real.cos_sq', Real.sin_arcsin (by linarith [mul_pos r0 S0]) b1, mul_pow,
      Real.sq_sqrt (by norm_num)]
    linear_combination -2 * e2
  unfold kx c q
  rw [e3, ← e4]
  field_simp
  ring

lemma cos_hi : Real.cos 1.14372 < 0.4142115520693 + 1 / 10 ^ 9 := by
  have h0 : Real.cos (28593 / 25000 / 2 ^ 10) ≤ 0.9999993762516 := by
    have h := (abs_le.1 (Real.cos_bound (x := 28593 / 25000 / 2 ^ 10) (by rw [abs_of_pos (by norm_num)]; norm_num))).2
    rw [abs_of_pos (by norm_num)] at h; norm_num at h ⊢; linarith
  have h1 := dbl_le (d := 0.9999975050072) h0 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h2 := dbl_le (d := 0.9999900200413) h1 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h3 := dbl_le (d := 0.9999600803644) h2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h4 := dbl_le (d := 0.9998403246448) h3 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h5 := dbl_le (d := 0.9993613495717) h4 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h6 := dbl_le (d := 0.9974462140356) h5 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h7 := dbl_le (d := 0.9897978997880) h6 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h8 := dbl_le (d := 0.9593997648495) h7 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h9 := dbl_le (d := 0.8408958175866) h8 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h10 := dbl_le (d := 0.4142115520693) h9 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  norm_num at h10 ⊢; linarith

lemma cos_lo : 0.4142141112322 - 1 / 10 ^ 9 < Real.cos 1.143717 := by
  have h0 : 0.9999993762547 ≤ Real.cos (1143717 / 1000000 / 2 ^ 10) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos; norm_num
  have h1 := le_dbl (d := 0.9999975050195) h0 (by norm_num) (by norm_num)
  have h2 := le_dbl (d := 0.9999900200904) h1 (by norm_num) (by norm_num)
  have h3 := le_dbl (d := 0.9999600805607) h2 (by norm_num) (by norm_num)
  have h4 := le_dbl (d := 0.9998403254299) h3 (by norm_num) (by norm_num)
  have h5 := le_dbl (d := 0.9993613527115) h4 (by norm_num) (by norm_num)
  have h6 := le_dbl (d := 0.9974462265867) h5 (by norm_num) (by norm_num)
  have h7 := le_dbl (d := 0.9897979498640) h6 (by norm_num) (by norm_num)
  have h8 := le_dbl (d := 0.9593999631099) h7 (by norm_num) (by norm_num)
  have h9 := le_dbl (d := 0.8408965784305) h8 (by norm_num) (by norm_num)
  have h10 := le_dbl (d := 0.4142141112322) h9 (by norm_num) (by norm_num)
  norm_num at h10 ⊢; linarith

/-- `0.05071 < kx < 0.05072`. -/
theorem kx_bounds : 0.05071 < kx ∧ kx < 0.05072 := by
  have hπ := Real.pi_pos
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have s1 : (1.4142135:ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : √2 < (1.4142136:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have r2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have a1 : Real.arccos (√2 - 1) < 1.14372 := by
    rw [← Real.arccos_cos (x := 1.14372) (by norm_num) (by linarith)]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) (by linarith [cos_hi]) (by linarith)
  have a2 : 1.143717 < Real.arccos (√2 - 1) := by
    rw [← Real.arccos_cos (x := 1.143717) (by norm_num) (by linarith)]
    exact Real.arccos_lt_arccos (by linarith) (by linarith [cos_lo]) (Real.cos_le_one _)
  have e : 1 / √2 = √2 / 2 := by rw [div_eq_div_iff (by positivity) two_ne_zero, r2, one_mul]
  rw [kx_eq, e, div_mul_eq_mul_div]
  constructor
  · have : (1.757818:ℝ) < (2 + 2 * √2) * Real.arccos (√2 - 1) / Real.pi := by
      rw [lt_div_iff₀ hπ]; nlinarith
    linarith
  · have : (2 + 2 * √2) * Real.arccos (√2 - 1) / Real.pi < (1.757825:ℝ) := by
      rw [div_lt_iff₀ hπ]; nlinarith
    linarith

/-- The checker with the exact number: `k = 0.05072`, `h = 0.02536`. -/
theorem no_rays_exact {s : String} : Capped 507200 253600 s → ThreeSquares.NoRays s :=
  no_rays_of numbers_exact (by have := kx_bounds.2; norm_num; linarith)
    (by have := kx_bounds.2; norm_num; linarith)

end CapRule
