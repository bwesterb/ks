import Polygon.Main

/-!
# Two neighbours per ray: the exact largest value, and its first digits

`1 - 3 q(4) = best`; it is attained when the neighbours of each ray are the two bisectors of the two
other rays: then the event consists of eight triangles bounded by great circles.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace Polygon

open TriangleRules (E)
open StarBases TakeOver PatternRule

lemma two_q : 1 - 3 * q 4 = best := by
  have hπ := Real.pi_pos
  have h2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have p2 : (0:ℝ) < √2 := by positivity
  have hs : Real.sin (Real.pi / 8) ^ 2 = (2 - √2) / 4 := by
    have h := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h
    have := Real.sin_sq_add_cos_sq (Real.pi / 8)
    linarith
  have s0 : 0 ≤ Real.sin (Real.pi / 8) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have s1 := Real.sin_le_one (Real.pi / 8)
  set x := Real.sin (Real.pi / 8) / √2 with hx
  have x0 : 0 ≤ x := by positivity
  have x1 : x ≤ √2 / 2 := by
    rw [hx, div_le_div_iff₀ p2 two_pos, h2]; linarith
  have xx : x ^ 2 = (2 - √2) / 8 := by rw [hx, div_pow, hs, sq √2, h2]; ring
  have a1 : Real.arccos x ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 x0
  have a0 : Real.pi / 4 ≤ Real.arccos x := by
    rw [← Real.arccos_cos (x := Real.pi / 4) (by positivity) (by linarith), Real.cos_pi_div_four]
    exact Real.arccos_le_arccos x1
  have xl : x ≤ 1 := by nlinarith
  have key : Real.arccos ((2 * √2 - 1) / 4) = 2 * Real.pi - 4 * Real.arccos x := by
    rw [← Real.arccos_cos (x := 2 * Real.pi - 4 * Real.arccos x) (by linarith) (by linarith),
      Real.cos_two_pi_sub, show 4 * Real.arccos x = 2 * (2 * Real.arccos x) by ring,
      Real.cos_two_mul, Real.cos_two_mul, Real.cos_arccos (by linarith) xl, xx]
    congr 1; nlinarith
  unfold best q
  rw [key]
  push_cast
  rw [show Real.pi / (2 * 4) = Real.pi / 8 by ring, ← hx]
  field_simp
  ring

/-- One of the eight triangles, in a frame. -/
def Oct (a b c : E) : Set E :=
  {p | √2 * ⟪p, a⟫_ℝ < ⟪p, b⟫_ℝ + ⟪p, c⟫_ℝ ∧ √2 * ⟪p, b⟫_ℝ < ⟪p, a⟫_ℝ + ⟪p, c⟫_ℝ ∧
    √2 * ⟪p, c⟫_ℝ < ⟪p, a⟫_ℝ + ⟪p, b⟫_ℝ}

lemma oct_ge {a b c : E} (h : Frame a b c) : best / 8 ≤ sh (Oct a b c) := by
  have hπ := Real.pi_pos
  have h2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have p2 : (0:ℝ) < √2 := by positivity
  have aa := inner_self_one h.na
  have bb := inner_self_one h.nb
  have cc := inner_self_one h.nc
  have ab := h.ab
  have ac := h.ac
  have bc := h.bc
  have ba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have ca : ⟪c, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact ac
  have cb : ⟪c, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact bc
  have n : ∀ x y z : ℝ, x * x + y * y + z * z = 1 → ‖x • a + y • b + z • c‖ = 1 := by
    intro x y z hh
    apply norm_one
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, aa, bb, cc, ab,
      ac, bc, ba, ca, cb, conj_trivial]
    linear_combination hh
  have i : ∀ x y z x' y' z' : ℝ, x * x' + y * y' + z * z' = -((2 * √2 - 1) / 4) →
      ⟪x • a + y • b + z • c, x' • a + y' • b + z' • c⟫_ℝ = -((2 * √2 - 1) / 4) := by
    intro x y z x' y' z' hh
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, aa, bb, cc, ab,
      ac, bc, ba, ca, cb, conj_trivial]
    linear_combination hh
  have i1 := i (-√2 / 2) (1 / 2) (1 / 2) (1 / 2) (-√2 / 2) (1 / 2) (by ring)
  have i2 := i (-√2 / 2) (1 / 2) (1 / 2) (1 / 2) (1 / 2) (-√2 / 2) (by ring)
  have i3 := i (1 / 2) (-√2 / 2) (1 / 2) (1 / 2) (1 / 2) (-√2 / 2) (by ring)
  have small : |-((2 * √2 - 1) / 4)| < 1 := by rw [abs_neg, abs_lt]; constructor <;> nlinarith
  have t := sh_tri (n (-√2 / 2) (1 / 2) (1 / 2) (by linear_combination h2 / 4))
    (n (1 / 2) (-√2 / 2) (1 / 2) (by linear_combination h2 / 4))
    (n (1 / 2) (1 / 2) (-√2 / 2) (by linear_combination h2 / 4))
    (by rw [i1]; exact small) (by rw [i2]; exact small) (by rw [i3]; exact small)
  rw [i1, i2, i3, Real.arccos_neg] at t
  refine le_trans (le_of_eq ?_) (t.trans (sh_mono ?_))
  · unfold best; field_simp; ring
  · rintro p ⟨h1, h2, h3⟩
    simp only [inner_smul_right, inner_add_right] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩

lemma oct_pos {x y z : ℝ} (h1 : √2 * x < y + z) (h2 : √2 * y < x + z) (h3 : √2 * z < x + y) :
    0 < x ∧ 0 < y ∧ 0 < z := by
  have h : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have a : (1.4:ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have b : √2 < (1.5:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s : 0 < x + y + z := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- A sign. -/
def sg (t : Bool) : ℝ := if t then 1 else -1

lemma sg_sq (t : Bool) : sg t * sg t = 1 := by cases t <;> norm_num [sg]

/-- The neighbours on the bisectors. -/
noncomputable def bis (b : Fin 3 → E) (i : Fin 3) (j : Fin 2) : E :=
  if j = 0 then b (i + 1) + b (i + 2) else b (i + 1) - b (i + 2)

/-- **The bisectors attain the bound**, for every orthonormal base. -/
theorem bisectors {b : Fin 3 → E} (h : Frame (b 0) (b 1) (b 2)) :
    Position (d := fun _ => 2) b (bis b) ∧
      dir.real (Wrong (d := fun _ => 2) b (bis b)) = best := by
  have h10 : ⟪b 1, b 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ab
  have h20 : ⟪b 2, b 0⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.ac
  have h21 : ⟪b 2, b 1⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.bc
  have h01 := h.ab
  have h02 := h.ac
  have h12 := h.bc
  have n : ∀ i, ‖b i‖ = 1 := by
    intro i; fin_cases i
    exacts [h.na, h.nb, h.nc]
  have o : ∀ i j, i ≠ j → ⟪b i, b j⟫_ℝ = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
  have o' : ∀ i : Fin 3, ⟪b (i + 1), b (i + 2)⟫_ℝ = 0 := fun i => o _ _ (by revert i; decide)
  have nb : ∀ i j, ‖bis b i j‖ ^ 2 = 2 := by
    intro i j
    have e1 := norm_add_sq_real (b (i + 1)) (b (i + 2))
    have e2 := norm_sub_sq_real (b (i + 1)) (b (i + 2))
    rw [o' i, n, n] at e1 e2
    unfold bis; split_ifs
    · rw [e1]; norm_num
    · rw [e2]; norm_num
  have pos : Position (d := fun _ => 2) b (bis b) := by
    refine ⟨fun i h0 => ?_, o, fun i j h0 => ?_, fun i j => ?_⟩
    · have := n i; rw [h0] at this; simp at this
    · have := nb i j; rw [h0] at this; simp at this
    · have e1 := o i (i + 1) (by revert i; decide)
      have e2 := o i (i + 2) (by clear e1; revert i; decide)
      unfold bis; split_ifs
      · rw [inner_add_right, e1, e2, add_zero]
      · rw [inner_sub_right, e1, e2, sub_zero]
  refine ⟨pos, le_antisymm ?_ ?_⟩
  · refine (wrong_le pos).trans (le_of_eq ?_)
    rw [← two_q]; simp
  rw [dir_real]
  -- the eight triangles
  let T : Bool × Bool × Bool → Set E :=
    fun e => Oct (sg e.1 • b 0) (sg e.2.1 • b 1) (sg e.2.2 • b 2)
  have fr : ∀ e : Bool × Bool × Bool,
      Frame (sg e.1 • b 0) (sg e.2.1 • b 1) (sg e.2.2 • b 2) := by
    intro e
    have m : ∀ (t : Bool) i, ‖sg t • b i‖ = 1 := by
      intro t i; rw [norm_smul, n]; cases t <;> norm_num [sg]
    constructor <;> first | exact m _ _ | simp [inner_smul_left, inner_smul_right, h01, h02, h12]
  have mT : ∀ e, MeasurableSet (T e) := by
    intro e
    simp only [T, Oct, ofPred_and]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop)))
  have sgn : ∀ (s t : Bool) (x : ℝ), 0 < sg s * x → 0 < sg t * x → s = t := by
    intro s t x h1 h2
    cases s <;> cases t <;> simp only [sg] at h1 h2 ⊢ <;> norm_num at h1 h2 <;> linarith
  have dT : Pairwise (Function.onFun Disjoint T) := by
    intro e e' hne
    refine disjoint_left.2 fun p h1 h2 => hne ?_
    obtain ⟨a1, a2, a3⟩ := oct_pos h1.1 h1.2.1 h1.2.2
    obtain ⟨b1, b2, b3⟩ := oct_pos h2.1 h2.2.1 h2.2.2
    simp only [inner_smul_right] at a1 a2 a3 b1 b2 b3
    exact Prod.ext (sgn _ _ _ a1 b1) (Prod.ext (sgn _ _ _ a2 b2) (sgn _ _ _ a3 b3))
  have sub : (⋃ e, T e) ⊆ Wrong (d := fun _ => 2) b (bis b) := by
    intro p hp
    obtain ⟨e, h1, h2, h3⟩ := mem_iUnion.1 hp
    obtain ⟨a1, a2, a3⟩ := oct_pos h1 h2 h3
    simp only [inner_smul_right] at h1 h2 h3 a1 a2 a3
    have r2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
    have np := h.norm_sq p
    have one : ∀ (x y z : ℝ) (r s t : Bool), 0 < sg r * x → √2 * (sg r * x) < sg s * y + sg t * z →
        2 * x ^ 2 < y ^ 2 + z ^ 2 + 2 * (sg s * sg t) * (y * z) := by
      intro x y z r s t hx hh
      have := mul_self_lt_mul_self (by positivity) hh
      have e1 := sg_sq r
      have e2 := sg_sq s
      have e3 := sg_sq t
      have l : √2 * (sg r * x) * (√2 * (sg r * x)) = 2 * x ^ 2 := by
        linear_combination (sg r * x) ^ 2 * r2 + 2 * x ^ 2 * e1
      have r : (sg s * y + sg t * z) * (sg s * y + sg t * z)
          = y ^ 2 + z ^ 2 + 2 * (sg s * sg t) * (y * z) := by
        linear_combination y ^ 2 * e2 + z ^ 2 * e3
      rw [l, r] at this; exact this
    have two : ∀ (x y z : ℝ) (r s t : Bool), 0 < sg r * x → √2 * (sg r * x) < sg s * y + sg t * z →
        2 * x ^ 2 ≤ x ^ 2 + y ^ 2 + z ^ 2 ∧ (x ^ 2 < (y + z) ^ 2 / 2 ∨ x ^ 2 < (y - z) ^ 2 / 2) := by
      intro x y z r s t hx hh
      have := one x y z r s t hx hh
      have c : sg s * sg t = 1 ∨ sg s * sg t = -1 := by cases s <;> cases t <;> norm_num [sg]
      rcases c with c | c <;> rw [c] at this
      · exact ⟨by nlinarith [sq_nonneg (y - z)], Or.inl (by nlinarith)⟩
      · exact ⟨by nlinarith [sq_nonneg (y + z)], Or.inr (by nlinarith)⟩
    have fin : ∀ i : Fin 3, 2 * ⟪p, b i⟫_ℝ ^ 2 ≤ ‖p‖ ^ 2 →
        (⟪p, b i⟫_ℝ ^ 2 < (⟪p, b (i + 1)⟫_ℝ + ⟪p, b (i + 2)⟫_ℝ) ^ 2 / 2 ∨
          ⟪p, b i⟫_ℝ ^ 2 < (⟪p, b (i + 1)⟫_ℝ - ⟪p, b (i + 2)⟫_ℝ) ^ 2 / 2) →
        2 * share p (b i) ≤ ‖p‖ ^ 2 ∧ ∃ j, share p (b i) < share p (bis b i j) := by
      intro i g1 g2
      have s0 : share p (b i) = ⟪p, b i⟫_ℝ ^ 2 := by unfold share; rw [n]; norm_num
      refine ⟨by rw [s0]; exact g1, ?_⟩
      rcases g2 with g2 | g2
      · exact ⟨0, by rw [s0]; unfold share; rw [nb]; simpa [bis, inner_add_right] using g2⟩
      · exact ⟨1, by rw [s0]; unfold share; rw [nb]; simpa [bis, inner_sub_right] using g2⟩
    have t0 := two _ _ _ _ _ _ a1 h1
    have t1 := two _ _ _ _ _ _ a2 h2
    have t2 := two _ _ _ _ _ _ a3 h3
    intro i
    apply fin i
    · rw [np]
      fin_cases i
      · exact t0.1
      · change 2 * ⟪p, b 1⟫_ℝ ^ 2 ≤ _; linarith [t1.1]
      · change 2 * ⟪p, b 2⟫_ℝ ^ 2 ≤ _; linarith [t2.1]
    · fin_cases i
      · exact t0.2
      · change ⟪p, b 1⟫_ℝ ^ 2 < (⟪p, b 2⟫_ℝ + ⟪p, b 0⟫_ℝ) ^ 2 / 2 ∨
          ⟪p, b 1⟫_ℝ ^ 2 < (⟪p, b 2⟫_ℝ - ⟪p, b 0⟫_ℝ) ^ 2 / 2
        exact t1.2.imp (fun h => by linarith) fun h => by linarith
      · exact t2.2
  refine le_trans ?_ (sh_mono sub)
  have hsum : sh (⋃ e, T e) = ∑ e, sh (T e) := by
    unfold sh
    rw [measureReal_iUnion_fintype dT mT, Finset.sum_div]
  rw [hsum]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun e _ => oct_ge (fr e))
  simp; ring

/-- **Two neighbours per ray, exactly.** -/
theorem two : TwoTheorem := by
  constructor
  · obtain ⟨a, h⟩ := exists_third (b := EuclideanSpace.single (0 : Fin 3) (1:ℝ))
      (c := EuclideanSpace.single (1 : Fin 3) (1:ℝ)) (by simp) (by simp)
      (by simp [EuclideanSpace.inner_single_left])
    obtain ⟨h1, h2⟩ := bisectors
      (b := ![a, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]) h
    exact ⟨_, _, h1, h2.symm⟩
  · rintro s ⟨b, u, h, rfl⟩
    refine (wrong_le h).trans (le_of_eq ?_)
    rw [← two_q]; simp

/-! ### The number -/

lemma dbl_le {x c d : ℝ} (h : Real.cos x ≤ c) (h0 : 0 ≤ Real.cos x) (hd : 2 * c ^ 2 - 1 ≤ d) :
    Real.cos (2 * x) ≤ d := by
  rw [Real.cos_two_mul]; nlinarith

lemma le_dbl {x c d : ℝ} (h : c ≤ Real.cos x) (h0 : 0 ≤ c) (hd : d ≤ 2 * c ^ 2 - 1) :
    d ≤ Real.cos (2 * x) := by
  rw [Real.cos_two_mul]; nlinarith

lemma cos_upper : Real.cos 1.0961 < 0.4570685596996 + 1 / 10 ^ 9 := by
  have h0 : Real.cos (10961 / 10000 / 2 ^ 8) ≤ 0.9999908337943 := by
    have h := (abs_le.1 (Real.cos_bound (x := 10961 / 10000 / 2 ^ 8) (by rw [abs_of_pos (by norm_num)]; norm_num))).2
    rw [abs_of_pos (by norm_num)] at h; norm_num at h ⊢; linarith
  have h1 := dbl_le (d := 0.9999633353453) h0 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h2 := dbl_le (d := 0.9998533440698) h1 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h3 := dbl_le (d := 0.9994134192952) h2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h4 := dbl_le (d := 0.9976543653347) h3 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h5 := dbl_le (d := 0.9906284653428) h4 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h6 := dbl_le (d := 0.9626895126949) h5 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h7 := dbl_le (d := 0.8535421957055) h6 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  have h8 := dbl_le (d := 0.4570685596996) h7 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).le (by norm_num)
  norm_num at h8 ⊢; linarith

lemma cos_lower : 0.4571126447728 - 1 / 10 ^ 9 < Real.cos 1.09605 := by
  have h0 : 0.9999977086532 ≤ Real.cos (21921 / 20000 / 2 ^ 9) := by
    refine le_trans ?_ Real.one_sub_sq_div_two_le_cos; norm_num
  have h1 := le_dbl (d := 0.9999908346233) h0 (by norm_num) (by norm_num)
  have h2 := le_dbl (d := 0.9999633386612) h1 (by norm_num) (by norm_num)
  have h3 := le_dbl (d := 0.9998533573329) h2 (by norm_num) (by norm_num)
  have h4 := le_dbl (d := 0.9994134723397) h3 (by norm_num) (by norm_num)
  have h5 := le_dbl (d := 0.9976545773881) h4 (by norm_num) (by norm_num)
  have h6 := le_dbl (d := 0.9906293115668) h5 (by norm_num) (by norm_num)
  have h7 := le_dbl (d := 0.9626928658706) h6 (by norm_num) (by norm_num)
  have h8 := le_dbl (d := 0.8535551079962) h7 (by norm_num) (by norm_num)
  have h9 := le_dbl (d := 0.4571126447728) h8 (by norm_num) (by norm_num)
  norm_num at h9 ⊢; linarith

/-- `0.0933 < best < 0.0934`. -/
theorem number : NumberTheorem := by
  have hπ := Real.pi_pos
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have s1 : (1.41421356:ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : √2 < (1.41421357:ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have l1 : -1 ≤ (2 * √2 - 1) / 4 := by linarith
  have l2 : (2 * √2 - 1) / 4 ≤ 1 := by linarith
  have a1 : Real.arccos ((2 * √2 - 1) / 4) < 1.0961 := by
    rw [← Real.arccos_cos (x := 1.0961) (by norm_num) (by linarith)]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) (by linarith [cos_upper]) l2
  have a2 : 1.09605 < Real.arccos ((2 * √2 - 1) / 4) := by
    rw [← Real.arccos_cos (x := 1.09605) (by norm_num) (by linarith)]
    exact Real.arccos_lt_arccos l1 (by linarith [cos_lower]) (Real.cos_le_one _)
  constructor
  · unfold best
    rw [lt_sub_iff_add_lt, div_mul_eq_mul_div, lt_div_iff₀ hπ]; linarith
  · unfold best
    rw [sub_lt_iff_lt_add, div_mul_eq_mul_div, div_lt_iff₀ hπ]; linarith

/-- The bound asked for: with two neighbours per ray, in any position, less than `0.0934`. -/
theorem two_lt {b : Fin 3 → E} {u : ∀ i : Fin 3, Fin ((fun _ => 2 : Fin 3 → ℕ) i) → E}
    (h : Position b u) : dir.real (Wrong b u) < 0.0934 :=
  (two.2 ⟨b, u, h, rfl⟩).trans_lt number.2

/-- The entry of the table for two neighbours per ray. -/
theorem table_two : table (fun _ => 2) = best := by
  rw [← two_q]; simp [table]

end Polygon
