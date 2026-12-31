import OddRings.Path
import BowTies.Space
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Three-space: determinants, and one-parameter changes of two neighbouring rays
-/

open scoped InnerProductSpace
open TriangleRules (E)
open BowTies Finset

namespace OddRings

/-- The determinant of three vectors. -/
noncomputable def det3 (u v w : E) : ℝ := ⟪cross u v, w⟫_ℝ

lemma det_coord (u v w : E) : det3 u v w =
    (u 1 * v 2 - u 2 * v 1) * w 0 + (u 2 * v 0 - u 0 * v 2) * w 1 + (u 0 * v 1 - u 1 * v 0) * w 2 := by
  rw [det3, inner_coord]; simp [cross]

lemma det_cycle (u v w : E) : det3 u v w = det3 v w u := by rw [det_coord, det_coord]; ring

/-- The product of two determinants is the determinant of the scalar products. -/
lemma det_mul (a b c x y z : E) : det3 a b c * det3 x y z =
    ⟪a, x⟫_ℝ * (⟪b, y⟫_ℝ * ⟪c, z⟫_ℝ - ⟪b, z⟫_ℝ * ⟪c, y⟫_ℝ) - ⟪a, y⟫_ℝ * (⟪b, x⟫_ℝ * ⟪c, z⟫_ℝ - ⟪b, z⟫_ℝ * ⟪c, x⟫_ℝ)
      + ⟪a, z⟫_ℝ * (⟪b, x⟫_ℝ * ⟪c, y⟫_ℝ - ⟪b, y⟫_ℝ * ⟪c, x⟫_ℝ) := by
  simp only [det_coord, inner_coord]; ring

lemma cross_cross (a b c y : E) : ⟪cross (cross a b) c, y⟫_ℝ = ⟪a, c⟫_ℝ * ⟪b, y⟫_ℝ - ⟪b, c⟫_ℝ * ⟪a, y⟫_ℝ := by
  simp only [inner_coord]; simp [cross]; ring

lemma self_one {u : E} (h : ‖u‖ = 1) : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h]; norm_num

/-- The signed volume at the pivot `i + 1`: its absolute value is the sine of the turn. -/
noncomputable def N (s : ℕ → E) (i : ℕ) : ℝ := det3 (s i) (s (i + 1)) (s (i + 2))

variable {m : ℕ} {s : ℕ → E}

lemma Seq.orth' (h : Seq m s) (i : ℕ) : ⟪s (i + 1), s i⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.orth i
lemma Seq.one (h : Seq m s) (i : ℕ) : ⟪s i, s i⟫_ℝ = 1 := self_one (h.unit i)

lemma N_shift (k i : ℕ) : N (fun i => s (i + k)) i = N s (i + k) := by simp only [N]; congr 2 <;> ring_nf
lemma Seq.N_per (h : Seq m s) (i : ℕ) : N s (i + m) = N s i := by
  simp only [N]; rw [h.per, show i + m + 1 = i + 1 + m by ring, h.per, show i + m + 2 = i + 2 + m by ring, h.per]

lemma Seq.sq_add (h : Seq m s) (i : ℕ) : D s i ^ 2 + N s i ^ 2 = 1 := by
  have a := h.orth i; have b := h.orth (i + 1); have c := h.orth' i; have d := h.orth' (i + 1)
  have e : ⟪s (i + 2), s i⟫_ℝ = D s i := by rw [real_inner_comm]; rfl
  rw [pow_two (N s i), N, det_mul, h.one, h.one, h.one, a, b, c, d, e]
  change _ + (1 * (1 * 1 - 0 * 0) - 0 * (0 * 1 - 0 * D s i) + D s i * (0 * 0 - 1 * D s i)) = 1
  ring

lemma acos_abs_deriv {x : ℝ → ℝ} {x' c t : ℝ} (hx : HasDerivAt x x' t) (h0 : x t ≠ 0) (hc : c ≠ 0) (h1 : x t ^ 2 + c ^ 2 = 1) :
    HasDerivAt (fun u => Real.arccos |x u|) (-(x t / |x t| * x' / |c|)) t := by
  have c2 : 0 < c ^ 2 := by positivity
  have p := abs_pos.2 h0
  have a1 : |x t| < 1 := by rw [← sq_lt_one_iff₀ (abs_nonneg _), sq_abs]; linarith
  have d1 : HasDerivAt (fun u => |x u|) (x t / |x t| * x') t := by
    rcases lt_or_gt_of_ne h0 with k | k
    · rw [abs_of_neg k, div_neg, div_self h0]
      refine (hx.neg.congr_of_eventuallyEq ?_).congr_deriv (by ring)
      filter_upwards [hx.continuousAt.eventually_lt continuousAt_const k] with u hu
      exact abs_of_neg hu
    · rw [abs_of_pos k, div_self h0]
      refine (hx.congr_of_eventuallyEq ?_).congr_deriv (by ring)
      filter_upwards [continuousAt_const.eventually_lt hx.continuousAt k] with u hu
      exact abs_of_pos hu
  have d2 := (Real.hasDerivAt_arccos (x := |x t|) (by linarith) a1.ne).comp t d1
  refine d2.congr_deriv ?_
  rw [sq_abs, show 1 - x t ^ 2 = c ^ 2 by linarith, Real.sqrt_sq_eq_abs]; ring

/-! ### Turning one ray, the next one follows -/

section move
variable (r : ℕ → E)

/-- Ray 2 turned about ray 1. -/
noncomputable def A (t : ℝ) : E := Real.cos t • r 2 + Real.sin t • cross (r 1) (r 2)
/-- A vector orthogonal to `A t` and to ray 4. -/
noncomputable def Q (t : ℝ) : E := (-(N r 2)⁻¹) • cross (A r t) (r 4)
/-- The new ray 3. -/
noncomputable def B (t : ℝ) : E := ‖Q r t‖⁻¹ • Q r t

lemma cross_add_smul (a b : ℝ) (u v w : E) : cross (a • u + b • v) w = a • cross u w + b • cross v w := by
  ext i; fin_cases i <;> simp [cross] <;> ring

lemma A_deriv : HasDerivAt (A r) (cross (r 1) (r 2)) 0 := by
  have := ((Real.hasDerivAt_cos 0).smul_const (r 2)).add ((Real.hasDerivAt_sin 0).smul_const (cross (r 1) (r 2)))
  exact this.congr_deriv (by simp)

lemma Q_deriv : HasDerivAt (Q r) ((-(N r 2)⁻¹) • cross (cross (r 1) (r 2)) (r 4)) 0 := by
  have := (((Real.hasDerivAt_cos 0).smul_const (cross (r 2) (r 4))).add
    ((Real.hasDerivAt_sin 0).smul_const (cross (cross (r 1) (r 2)) (r 4)))).const_smul (-(N r 2)⁻¹)
  have e : Q r = fun t => (-(N r 2)⁻¹) • (Real.cos t • cross (r 2) (r 4) + Real.sin t • cross (cross (r 1) (r 2)) (r 4)) := by
    funext t; rw [Q, A, cross_add_smul]
  rw [e]
  exact this.congr_deriv (by simp)

variable {r}

lemma A_zero : A r 0 = r 2 := by simp [A]

lemma Q_zero (h : Seq m r) (hN : N r 2 ≠ 0) : Q r 0 = r 3 := by
  have h3 := h.one 3
  have h23 := h.orth 2; have h34 := h.orth 3; have h43 := h.orth' 3; have h32 := h.orth' 2
  simp only [Nat.reduceAdd] at h23 h34 h43 h32
  rw [Q, A_zero]
  -- the difference is orthogonal to rays 2, 4 and 3
  have key : cross (r 2) (r 4) = (-(N r 2)) • r 3 := by
    have n4 : r 4 ≠ 0 := fun k => by have := h.unit 4; rw [k, norm_zero] at this; norm_num at this
    have n3 : r 3 ≠ 0 := fun k => by have := h.unit 3; rw [k, norm_zero] at this; norm_num at this
    have n2 : r 2 ≠ 0 := fun k => by have := h.unit 2; rw [k, norm_zero] at this; norm_num at this
    by_contra k
    have k' := sub_ne_zero.2 k
    -- three vectors orthogonal two by two: r 3, r 2, cross (r 2) (r 3)
    have c2 : ⟪cross (r 2) (r 3), r 2⟫_ℝ = 0 := cross_orth_left _ _
    have c3 : ⟪cross (r 2) (r 3), r 3⟫_ℝ = 0 := cross_orth_right _ _
    have n5 : cross (r 2) (r 3) ≠ 0 := by
      intro e; apply hN; rw [N, det3]; simp only [Nat.reduceAdd]; rw [e, inner_zero_left]
    refine no_four n2 n3 n5 k' h23 (by rw [real_inner_comm]; exact c2) (by rw [real_inner_comm]; exact c3) ?_ ?_ ?_
    · rw [inner_sub_left, real_inner_smul_left, h32, cross_orth_left]; ring
    · rw [inner_sub_left, real_inner_smul_left, h3]
      have : ⟪cross (r 2) (r 4), r 3⟫_ℝ = -N r 2 := by
        rw [N]; change det3 (r 2) (r 4) (r 3) = -det3 (r 2) (r 3) (r 4); rw [det_coord, det_coord]; ring
      rw [this]; ring
    · rw [inner_sub_left, real_inner_smul_left, real_inner_comm (cross (r 2) (r 3)) (r 3), c3]
      have : ⟪cross (r 2) (r 4), cross (r 2) (r 3)⟫_ℝ = ⟪r 2, r 2⟫_ℝ * ⟪r 4, r 3⟫_ℝ - ⟪r 2, r 3⟫_ℝ * ⟪r 4, r 2⟫_ℝ := by
        simp only [inner_coord]; simp [cross]; ring
      rw [this, h43, h23]; ring
  rw [key, smul_smul, neg_mul_neg, inv_mul_cancel₀ hN, one_smul]

lemma A_unit (h : Seq m r) (t : ℝ) : ‖A r t‖ = 1 := by
  have h2 := h.one 2; have h1 := h.one 1; have h12 := h.orth 1
  simp only [Nat.reduceAdd] at h12
  have : ‖A r t‖ ^ 2 = 1 := by
    have cc : ⟪cross (r 1) (r 2), cross (r 1) (r 2)⟫_ℝ = ⟪r 1, r 1⟫_ℝ * ⟪r 2, r 2⟫_ℝ - ⟪r 1, r 2⟫_ℝ ^ 2 := by
      simp only [inner_coord]; simp [cross]; ring
    rw [← real_inner_self_eq_norm_sq, A]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (cross (r 1) (r 2)) (r 2), cross_orth_right, cc, h1, h2, h12]
    linear_combination Real.sin_sq_add_cos_sq t
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

lemma A_orth (h : Seq m r) (t : ℝ) : ⟪r 1, A r t⟫_ℝ = 0 := by
  have h12 := h.orth 1
  simp only [Nat.reduceAdd] at h12
  rw [A, inner_add_right, real_inner_smul_right, real_inner_smul_right, h12, real_inner_comm, cross_orth_left]; ring

lemma B_orth_left (t : ℝ) : ⟪A r t, B r t⟫_ℝ = 0 := by
  rw [B, Q, real_inner_smul_right, real_inner_smul_right, real_inner_comm, cross_orth_left]; ring

lemma B_orth_right (t : ℝ) : ⟪B r t, r 4⟫_ℝ = 0 := by
  rw [B, Q, real_inner_smul_left, real_inner_smul_left, cross_orth_right]; ring

lemma B_unit {t : ℝ} (h : Q r t ≠ 0) : ‖B r t‖ = 1 := by
  rw [B, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

lemma B_zero (h : Seq m r) (hN : N r 2 ≠ 0) : B r 0 = r 3 := by
  rw [B, Q_zero h hN, h.unit]; simp

lemma Q_ne (h : Seq m r) (hN : N r 2 ≠ 0) : ∀ᶠ t in nhds 0, Q r t ≠ 0 := by
  refine (Q_deriv r).continuousAt.eventually_ne ?_
  rw [Q_zero h hN]; intro k; have := h.unit 3; rw [k, norm_zero] at this; norm_num at this

/-- The derivative of the scalar product of the new ray 3 with a fixed vector. -/
lemma B_deriv (h : Seq m r) (hN : N r 2 ≠ 0) (y : E) :
    HasDerivAt (fun t => ⟪B r t, y⟫_ℝ) (-(N r 2)⁻¹ * (⟪r 1, r 4⟫_ℝ * ⟪r 2, y⟫_ℝ - D r 2 * ⟪r 1, y⟫_ℝ) - (N r 2)⁻¹ * D r 2 * D r 1 * ⟪r 3, y⟫_ℝ) 0 := by
  have dq := Q_deriv r
  have q0 := Q_zero h hN
  have h23 := h.orth 2
  simp only [Nat.reduceAdd] at h23
  have n1 : HasDerivAt (fun t => ‖Q r t‖ ^ 2) _ 0 := dq.norm_sq
  have n0 : ‖Q r 0‖ ^ 2 = 1 := by rw [q0, h.unit]; norm_num
  have n2 := n1.sqrt (by rw [n0]; norm_num)
  have n3 := n2.inv (by rw [n0]; norm_num)
  have ip := dq.inner ℝ (hasDerivAt_const (0:ℝ) y)
  have := n3.mul ip
  have e : (fun t => ⟪B r t, y⟫_ℝ) = fun t => (√(‖Q r t‖ ^ 2))⁻¹ * ⟪Q r t, y⟫_ℝ := by
    funext t; rw [B, real_inner_smul_left, Real.sqrt_sq (norm_nonneg _)]
  rw [e]
  refine this.congr_deriv ?_
  have c1 : ∀ z, ⟪(-(N r 2)⁻¹) • cross (cross (r 1) (r 2)) (r 4), z⟫_ℝ = -(N r 2)⁻¹ * (⟪r 1, r 4⟫_ℝ * ⟪r 2, z⟫_ℝ - D r 2 * ⟪r 1, z⟫_ℝ) :=
    fun z => by rw [real_inner_smul_left, cross_cross]; rfl
  rw [Pi.inv_apply, n0, q0, real_inner_comm _ (r 3), c1, c1, h23, inner_zero_right, Real.sqrt_one]
  change _ + _ = _ - _ * _ * ⟪r 1, r 3⟫_ℝ * _
  ring

end move

end OddRings
