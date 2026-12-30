import OverlapIslands.Poly
import CapRule.Lens

/-!
# A polynomial below the share near two rays

`CapRule.lens` gives the share of the directions near both of two rays at the angle `arccos c` as
`q (arccos c)`.  Two power series, one in `√c` and one in `√(1-c)`, lie below it (`low_x`, `low_y`: compare
derivatives); a polynomial `Q` in `c²` is then compared with them by the checker (`lens_ge`).
-/

open Set
open CapRule (q)

namespace OverlapIslands

lemma q_arccos {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    q (Real.arccos c) = 1 - 2 / Real.pi * Real.arcsin √(1 - c) -
      √2 / Real.pi * Real.arccos √((1 - c) / (1 + c)) := by
  have hc : Real.cos (Real.arccos c) = c := Real.cos_arccos (by linarith) h1
  have t0 := Real.arccos_nonneg c
  have t1 := Real.arccos_le_pi_div_two.2 h0
  have hπ := Real.pi_pos
  set θ := Real.arccos c
  have s0 : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have c0 : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : c = 2 * Real.cos (θ / 2) ^ 2 - 1 := by rw [← hc, ← Real.cos_two_mul]; congr 1; ring
  have h3 := Real.sin_sq_add_cos_sq (θ / 2)
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold q
  congr 3
  · congr 1
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by linarith) (by positivity)]
    nlinarith
  · rw [Real.tan_eq_sin_div_cos, eq_comm, show (1 - c) / (1 + c) = (Real.sin (θ / 2) / Real.cos (θ / 2)) ^ 2 by
      rw [div_pow]
      rw [div_eq_div_iff (by nlinarith) (by positivity)]
      have : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := by linarith
      rw [this, h2]; ring]
    exact Real.sqrt_sq (by positivity)

/-- `(1/√2)·arcsin (√2 x/√(1+x²))` has the derivative `1/((1+x²)√(1-x²))`. -/
lemma der_x {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasDerivAt (fun x => Real.arcsin x - 1 / √2 * Real.arcsin (√2 * x / √(1 + x ^ 2)))
      (x ^ 2 / ((1 + x ^ 2) * √(1 - x ^ 2))) x := by
  have r0 : 0 < √2 := by positivity
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have p1 : 0 < 1 - x ^ 2 := by nlinarith
  have p2 : 0 < 1 + x ^ 2 := by positivity
  have t0 : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 p2
  have t2 : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt p2.le
  have u0 : 0 < √(1 - x ^ 2) := Real.sqrt_pos.2 p1
  have u2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt p1.le
  have e : √(1 - (√2 * x / √(1 + x ^ 2)) ^ 2) = √(1 - x ^ 2) / √(1 + x ^ 2) := by
    rw [← Real.sqrt_div p1.le]; congr 1
    rw [div_pow, mul_pow, r2, t2]; field_simp; ring
  have lt : √2 * x / √(1 + x ^ 2) < 1 := by
    rw [div_lt_one t0, ← sq_lt_sq₀ (by positivity) t0.le, mul_pow, r2, t2]; linarith
  have g0 : 0 ≤ √2 * x / √(1 + x ^ 2) := by positivity
  have d1 : HasDerivAt (fun x : ℝ => √(1 + x ^ 2)) (x / √(1 + x ^ 2)) x := by
    have := ((hasDerivAt_pow 2 x).const_add 1).sqrt p2.ne'
    convert this using 1; field_simp; norm_num; ring
  have d2 := (((hasDerivAt_id x).const_mul √2).div d1 t0.ne')
  have d3 := (Real.hasDerivAt_arcsin (x := √2 * x / √(1 + x ^ 2)) (by linarith) lt.ne).comp x d2
  have d4 := (Real.hasDerivAt_arcsin (x := x) (by linarith) h1.ne).sub (d3.const_mul (1 / √2))
  refine d4.congr_deriv ?_
  rw [e]
  simp only [id, mul_one]
  have t3 : √(1 + x ^ 2) ^ 3 = √(1 + x ^ 2) * (1 + x ^ 2) := by rw [pow_succ, t2]; ring
  field_simp
  rw [t2]; ring

/-- `(1/√2)·arcsin (y/√(2-y²))` has the derivative `1/((2-y²)√(1-y²))`. -/
lemma der_y {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    HasDerivAt (fun y => Real.arcsin y - 1 / √2 * Real.arcsin (y / √(2 - y ^ 2)))
      (√(1 - y ^ 2) / (2 - y ^ 2)) y := by
  have r0 : 0 < √2 := by positivity
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have p1 : 0 < 1 - y ^ 2 := by nlinarith
  have p2 : 0 < 2 - y ^ 2 := by linarith
  have t0 : 0 < √(2 - y ^ 2) := Real.sqrt_pos.2 p2
  have t2 : √(2 - y ^ 2) ^ 2 = 2 - y ^ 2 := Real.sq_sqrt p2.le
  have u0 : 0 < √(1 - y ^ 2) := Real.sqrt_pos.2 p1
  have u2 : √(1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt p1.le
  have e : √(1 - (y / √(2 - y ^ 2)) ^ 2) = √2 * √(1 - y ^ 2) / √(2 - y ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_div (by positivity)]; congr 1
    rw [div_pow, t2]; field_simp; ring
  have lt : y / √(2 - y ^ 2) < 1 := by
    rw [div_lt_one t0, ← sq_lt_sq₀ h0 t0.le, t2]; linarith
  have g0 : 0 ≤ y / √(2 - y ^ 2) := by positivity
  have d1 : HasDerivAt (fun y : ℝ => √(2 - y ^ 2)) (-y / √(2 - y ^ 2)) y := by
    have := ((hasDerivAt_pow 2 y).const_sub 2).sqrt p2.ne'
    convert this using 1; field_simp; norm_num; ring
  have d2 := ((hasDerivAt_id y).div d1 t0.ne')
  have d3 := (Real.hasDerivAt_arcsin (x := y / √(2 - y ^ 2)) (by linarith) lt.ne).comp y d2
  have d4 := (Real.hasDerivAt_arcsin (x := y) (by linarith) h1.ne).sub (d3.const_mul (1 / √2))
  refine d4.congr_deriv ?_
  rw [e]
  simp only [id]
  field_simp
  rw [t2, u2, r2]; ring

/-- Coefficients of the derivative of `xᵏ⁺¹ c(x²)`. -/
def dd : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, c :: cs => (((k + 1 : ℕ) : ℤ) * c) :: dd (k + 2) cs

lemma der_pe (c : List ℤ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ (k + 1) * pe c (x ^ 2)) (x ^ k * pe (dd k c) (x ^ 2)) x := by
  induction c generalizing k with
  | nil => simpa [dd] using hasDerivAt_const x (0:ℝ)
  | cons c cs ih =>
    have h := ((hasDerivAt_pow (k + 1) x).const_mul (c:ℝ)).add (ih (k + 2))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp only [dd, pe_cons, Nat.add_sub_cancel]; push_cast; ring
    · simp only [pe_cons, Pi.add_apply]; ring

/-- `10¹²` times the coefficients of the series in `√c`. -/
def Rx : List ℤ := [212206590704, -63661968225, 79576875215, -39772030404, 48127258146, -26584416093, 21154280541,
  29132045907, -104808209175, 196092149724, -187003133415, 86137326737]
/-- `10¹²` times the coefficients of the series in `√(1-c)`. -/
def Ry : List ℤ := [318309886211, -1068, -7957687731, -5685634854, -3570061644, -2454793634, -349030041, -5178073425,
  9868500843, -17456045609, 15774900552, -7458674877]

/-- `4·10⁴⁶ - 314159265359² (1+w)² (1-w) r(w)² ≥ 0`. -/
lemma chk_x : pos 12 25 49 (add [4 * 10 ^ 46] (sm (-314159265359 ^ 2)
    (mul (mul (mul [1, 1] [1, 1]) [1, -1]) (mul (dd 2 Rx) (dd 2 Rx))))) = true := by decide +kernel
/-- `314159265358² (2-w)² r(w)² - 4·10⁴⁶ (1-w) ≥ 0`. -/
lemma chk_y : pos 12 25 49 (add (sm (314159265358 ^ 2) (mul (mul [2, -1] [2, -1]) (mul (dd 0 Ry) (dd 0 Ry))))
    (sm (-4 * 10 ^ 46) [1, -1])) = true := by decide +kernel
lemma chk_y0 : pos 12 25 49 (dd 0 Ry) = true := by decide +kernel

lemma sq_range {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 5 / 7) : 0 ≤ x ^ 2 ∧ x ^ 2 ≤ ((25 : ℤ) : ℝ) / ((49 : ℤ) : ℝ) :=
  ⟨by positivity, by push_cast; nlinarith⟩

/-- The series in `√c` lies below. -/
lemma low_x {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 5 / 7) :
    x ^ 3 * pe Rx (x ^ 2) / 10 ^ 12 ≤
      2 / Real.pi * (Real.arcsin x - 1 / √2 * Real.arcsin (√2 * x / √(1 + x ^ 2))) := by
  have hπ := Real.pi_pos
  have d : ∀ x ∈ Icc (0:ℝ) (5 / 7), HasDerivAt (fun x => 2 / Real.pi * (Real.arcsin x - 1 / √2 * Real.arcsin (√2 * x / √(1 + x ^ 2))) -
      x ^ 3 * pe Rx (x ^ 2) / 10 ^ 12) (2 / Real.pi * (x ^ 2 / ((1 + x ^ 2) * √(1 - x ^ 2))) - x ^ 2 * pe (dd 2 Rx) (x ^ 2) / 10 ^ 12) x :=
    fun x hx => ((der_x hx.1 (by linarith [hx.2])).const_mul _).sub ((der_pe Rx 2 x).div_const _)
  have m : MonotoneOn (fun x => 2 / Real.pi * (Real.arcsin x - 1 / √2 * Real.arcsin (√2 * x / √(1 + x ^ 2))) -
      x ^ 3 * pe Rx (x ^ 2) / 10 ^ 12) (Icc 0 (5 / 7)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx := interior_subset hx
    rw [(d x hx).deriv]
    obtain ⟨w0, w1⟩ := sq_range hx.1 hx.2
    have c := pos_pe chk_x (by norm_num) (by norm_num) w0 w1
    simp only [add_pe, sm_pe, mul_pe, pe_cons, pe_nil] at c
    push_cast at c w1
    set w := x ^ 2
    set p := pe (dd 2 Rx) w
    have s0 : 0 < √(1 - w) := Real.sqrt_pos.2 (by linarith)
    have s2 : √(1 - w) ^ 2 = 1 - w := Real.sq_sqrt (by linarith)
    have key : p / 10 ^ 12 ≤ 2 / Real.pi * (1 / ((1 + w) * √(1 - w))) := by
      rcases le_or_gt p 0 with hp | hp
      · exact (div_nonpos_of_nonpos_of_nonneg hp (by norm_num)).trans (by positivity)
      have k1 : 314159265359 * (1 + w) * √(1 - w) * p ≤ 2 * 10 ^ 23 := by
        refine le_of_sq_le_sq ?_ (by norm_num)
        have : (314159265359 * (1 + w) * √(1 - w) * p) ^ 2 = 314159265359 ^ 2 * (1 + w) ^ 2 * √(1 - w) ^ 2 * p ^ 2 := by ring
        rw [this, s2]; nlinarith
      have k2 : Real.pi ≤ 314159265359 / 10 ^ 11 := by linarith [Real.pi_lt_d20]
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by norm_num) (by positivity)]
      have := mul_le_mul_of_nonneg_right k2 (by positivity : 0 ≤ (1 + w) * √(1 - w) * p)
      nlinarith
    have := mul_le_mul_of_nonneg_left key w0
    have e1 : w * (2 / Real.pi * (1 / ((1 + w) * √(1 - w)))) = 2 / Real.pi * (w / ((1 + w) * √(1 - w))) := by ring
    have e2 : w * (p / 10 ^ 12) = w * p / 10 ^ 12 := by ring
    rw [e1, e2] at this; linarith
  have := m ⟨le_rfl, by norm_num⟩ ⟨h0, h1⟩ h0
  simp at this; simpa using this

/-- The series in `√(1-c)` lies above. -/
lemma low_y {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 5 / 7) :
    2 / Real.pi * (Real.arcsin y - 1 / √2 * Real.arcsin (y / √(2 - y ^ 2))) ≤ y * pe Ry (y ^ 2) / 10 ^ 12 := by
  have hπ := Real.pi_pos
  have d : ∀ y ∈ Icc (0:ℝ) (5 / 7), HasDerivAt (fun y => y ^ (0 + 1) * pe Ry (y ^ 2) / 10 ^ 12 -
      2 / Real.pi * (Real.arcsin y - 1 / √2 * Real.arcsin (y / √(2 - y ^ 2))))
      (y ^ 0 * pe (dd 0 Ry) (y ^ 2) / 10 ^ 12 - 2 / Real.pi * (√(1 - y ^ 2) / (2 - y ^ 2))) y :=
    fun y hy => ((der_pe Ry 0 y).div_const _).sub ((der_y hy.1 (by linarith [hy.2])).const_mul _)
  have m : MonotoneOn (fun y => y ^ (0 + 1) * pe Ry (y ^ 2) / 10 ^ 12 -
      2 / Real.pi * (Real.arcsin y - 1 / √2 * Real.arcsin (y / √(2 - y ^ 2)))) (Icc 0 (5 / 7)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y hy => (d y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
    have hy := interior_subset hy
    rw [(d y hy).deriv]
    obtain ⟨w0, w1⟩ := sq_range hy.1 hy.2
    have c := pos_pe chk_y (by norm_num) (by norm_num) w0 w1
    have p0 := pos_pe chk_y0 (by norm_num) (by norm_num) w0 w1
    simp only [add_pe, sm_pe, mul_pe, pe_cons, pe_nil] at c
    push_cast at c w1
    set w := y ^ 2
    set p := pe (dd 0 Ry) w
    have s0 : 0 < √(1 - w) := Real.sqrt_pos.2 (by linarith)
    have s2 : √(1 - w) ^ 2 = 1 - w := Real.sq_sqrt (by linarith)
    have w2 : 0 < 2 - w := by linarith
    have k1 : 2 * 10 ^ 23 * √(1 - w) ≤ 314159265358 * (2 - w) * p := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, s2]; nlinarith
    have k2 : 314159265358 / 10 ^ 11 ≤ Real.pi := by linarith [Real.pi_gt_d20]
    have : 2 / Real.pi * (√(1 - w) / (2 - w)) ≤ p / 10 ^ 12 := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_right k2 (by positivity : 0 ≤ (2 - w) * p)
      nlinarith
    rw [pow_zero, one_mul]; linarith
  have := m ⟨le_rfl, by norm_num⟩ ⟨h0, h1⟩ h0
  simp at this; simpa using this

/-- **The comparison.**  `Q/N` in `c²` lies below the share near two rays at the angle `arccos c`, if the
checker accepts two polynomials, in `x = √c` and in `y = √(1-c)`. -/
theorem lens_ge {Q : List ℤ} {N : ℤ} (hN : 0 < N) {n : ℕ}
    (h1 : pos n 5 7 (add (0 :: 0 :: 0 :: dbl (sm N Rx)) (sm (-10 ^ 12) (dbl (dbl Q)))) = true)
    (h2 : pos n 5 7 (add (add [292893218813 * N] (sm (-N) (0 :: dbl Ry))) (sm (-10 ^ 12) (dbl (flip (dbl Q))))) = true)
    {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) : pe Q (c ^ 2) / N ≤ q (Real.arccos c) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hπ := Real.pi_pos
  have r0 : 0 < √2 := by positivity
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [q_arccos c0 c1]
  rcases le_total c (1 / 2) with h | h
  · have x0 := Real.sqrt_nonneg c
    have x2 : √c ^ 2 = c := Real.sq_sqrt c0
    have x1 : √c ≤ 5 / 7 := (Real.sqrt_le_sqrt h).trans (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
    have a := pos_pe h1 (by norm_num) (by norm_num) x0 (by push_cast; exact x1)
    have b := low_x x0 x1
    simp only [add_pe, sm_pe, dbl_pe, pe_cons, x2] at a
    push_cast at a
    have e1 : Real.arcsin √(1 - c) = Real.pi / 2 - Real.arcsin √c := by
      rw [← Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_arcsin x0, x2]
    have e2 : Real.arccos √((1 - c) / (1 + c)) = Real.arcsin (√2 * √c / √(1 + √c ^ 2)) := by
      rw [Real.arccos_eq_arcsin (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), x2,
        ← Real.sqrt_mul (by norm_num), ← Real.sqrt_div (by positivity)]
      congr 2; field_simp; ring
    rw [e1, e2]
    have e3 : √2 / Real.pi = 2 / Real.pi * (1 / √2) := by field_simp; rw [r2]
    have e4 : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp
    have goal : pe Q (c ^ 2) / N ≤ √c ^ 3 * pe Rx (√c ^ 2) / 10 ^ 12 := by
      rw [div_le_div_iff₀ hN' (by norm_num), x2]; linarith
    rw [e3, mul_sub, e4, mul_assoc]; rw [mul_sub] at b; linarith
  · have y0 := Real.sqrt_nonneg (1 - c)
    have y2 : √(1 - c) ^ 2 = 1 - c := Real.sq_sqrt (by linarith)
    have y1 : √(1 - c) ≤ 5 / 7 := (Real.sqrt_le_sqrt (by linarith : 1 - c ≤ 1 / 2)).trans
      (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
    have a := pos_pe h2 (by norm_num) (by norm_num) y0 (by push_cast; exact y1)
    have b := low_y y0 y1
    simp only [add_pe, sm_pe, dbl_pe, pe_cons, pe_nil, y2, flip_pe] at a
    push_cast at a
    rw [show 1 - (1 - c) = c by ring] at a
    have e2 : √((1 - c) / (1 + c)) = √(1 - c) / √(2 - √(1 - c) ^ 2) := by
      rw [Real.sqrt_div (by linarith), y2]; congr 2; ring
    rw [e2, Real.arccos_eq_pi_div_two_sub_arcsin]
    have e3 : √2 / Real.pi = 2 / Real.pi * (1 / √2) := by field_simp; rw [r2]
    have e4 : 2 / Real.pi * (1 / √2) * (Real.pi / 2) = 1 / √2 := by field_simp
    have r3 : 1 / √2 < 0.70710678118655 := by
      rw [div_lt_iff₀ r0, ← div_lt_iff₀' (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num
    have goal : pe Q (c ^ 2) / N ≤ 0.292893218813 - √(1 - c) * pe Ry (√(1 - c) ^ 2) / 10 ^ 12 := by
      rw [div_le_iff₀ hN', y2]; linarith
    rw [e3, mul_sub, e4]; rw [mul_sub] at b; linarith

/-- The same for the share of two caps. -/
theorem caps_ge {Q : List ℤ} {N : ℤ} (hN : 0 < N) {n : ℕ}
    (h1 : pos n 5 7 (add (0 :: 0 :: 0 :: dbl (sm N Rx)) (sm (-10 ^ 12) (dbl (dbl Q)))) = true)
    (h2 : pos n 5 7 (add (add [292893218813 * N] (sm (-N) (0 :: dbl Ry))) (sm (-10 ^ 12) (dbl (flip (dbl Q))))) = true)
    {v w : TriangleRules.E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    pe Q (inner ℝ v w ^ 2) / N ≤ StarBases.sh (StarBases.cap v ∩ StarBases.cap w) := by
  have v0 : v ≠ 0 := by rintro rfl; simp at hv
  have w0 : w ≠ 0 := by rintro rfl; simp at hw
  rw [CapRule.lens v w v0 w0, hv, hw, mul_one, div_one, ← sq_abs]
  refine lens_ge hN h1 h2 (abs_nonneg _) ?_
  have := abs_real_inner_le_norm v w; rwa [hv, hw, mul_one] at this

end OverlapIslands
