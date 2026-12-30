import TwoWinners.Angular
import TwoWinners.ConeUpper

/-! # Both constants of the angular theorem are sharp -/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
open TriangleRules (E)

namespace TwoWinners

open Polygon (Frame sg inner_self_one)
open StarBases (sh sh_mono sh_nonneg)
open WeightedWinners (One mside)
open PatternRule (dir dir_real)

/-! ### One end, from below -/

/-- **One end exactly**, in the case that is needed. -/
theorem one_end_ge {a m n : E} (h : Frame a m n) {c s : ℝ} (c0 : 0 < c) (s0 : 0 < s)
    (sq : c ^ 2 + s ^ 2 = 1) : ends 1 c s ≤ dir.real (One a m n (c • m + s • n) 1) := by
  have n4 : √(2 * (1 + (1:ℝ) ^ 2)) = 2 := by
    rw [show 2 * (1 + (1:ℝ) ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have c1 : c < 1 := by nlinarith
  have s1 : s < 1 := by nlinarith
  have cs : 1 < c + s := by nlinarith [mul_pos c0 s0]
  have key : ∀ m n : E, Frame a m n → ends 1 c s / 4 = sh {p | 0 < ⟪p, a - m⟫_ℝ ∧ 0 < ⟪p, a - n⟫_ℝ ∧
      0 < ⟪p, (1:ℝ) • (c • m + s • n) - a⟫_ℝ} := fun m n h =>
    (sh_triangle_eq h one_pos c0.le s0.le sq (by rw [n4]; linarith) (by rw [n4]; linarith)).symm
  -- one triangle
  have tri : ∀ x y z : ℝ, y < x → z < x → x < c * y + s * z → 0 < x ∧ -x < y ∧ -x < z := by
    intro x y z h1 h2 h3
    have x0 : 0 < x := by nlinarith
    refine ⟨x0, ?_, ?_⟩ <;> nlinarith
  have fr' : Frame a (-m) (-n) := ⟨h.na, by rw [norm_neg]; exact h.nb, by rw [norm_neg]; exact h.nc,
    by rw [inner_neg_right, h.ab, neg_zero], by rw [inner_neg_right, h.ac, neg_zero],
    by rw [inner_neg_left, inner_neg_right, h.bc]; simp⟩
  set T : E → E → Set E := fun m n => {p | 0 < ⟪p, a - m⟫_ℝ ∧ 0 < ⟪p, a - n⟫_ℝ ∧
      0 < ⟪p, (1:ℝ) • (c • m + s • n) - a⟫_ℝ} with hT
  have mT : ∀ m n, MeasurableSet (T m n) := fun m n => by
    simp only [hT, ofPred_and]; exact (mside _).inter ((mside _).inter (mside _))
  have un : ∀ m n p, p ∈ T m n → 0 < ⟪p, a⟫_ℝ ∧ ⟪p, m⟫_ℝ < ⟪p, a⟫_ℝ ∧ ⟪p, n⟫_ℝ < ⟪p, a⟫_ℝ ∧ -⟪p, a⟫_ℝ < ⟪p, m⟫_ℝ ∧
      -⟪p, a⟫_ℝ < ⟪p, n⟫_ℝ ∧ ⟪p, a⟫_ℝ < c * ⟪p, m⟫_ℝ + s * ⟪p, n⟫_ℝ := by
    rintro m n p ⟨h1, h2, h3⟩
    simp only [inner_sub_right, inner_add_right, inner_smul_right, one_mul] at h1 h2 h3
    obtain ⟨k1, k2, k3⟩ := tri _ _ _ (sub_pos.1 h1) (sub_pos.1 h2) (sub_pos.1 h3)
    exact ⟨k1, by linarith, by linarith, k2, k3, by linarith⟩
  set P := T m n ∪ T (-m) (-n) with hP
  have mP : MeasurableSet P := (mT _ _).union (mT _ _)
  have pos : ∀ p ∈ P, 0 < ⟪p, a⟫_ℝ := by rintro p (h | h) <;> exact (un _ _ p h).1
  have one : ∀ p ∈ P, p ∈ One a m n (c • m + s • n) 1 := by
    rintro p (h | h)
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := un _ _ p h
      refine ⟨sq_lt_sq.2 ?_, sq_lt_sq.2 ?_, ?_⟩
      · rw [abs_of_pos h1]; exact abs_lt.2 ⟨h4, h2⟩
      · rw [abs_of_pos h1]; exact abs_lt.2 ⟨h5, h3⟩
      · rw [one_pow, one_mul, inner_add_right, inner_smul_right, inner_smul_right]
        exact pow_lt_pow_left₀ h6 h1.le two_ne_zero
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := un _ _ p h
      simp only [inner_neg_right] at h2 h3 h4 h5 h6
      refine ⟨sq_lt_sq.2 ?_, sq_lt_sq.2 ?_, ?_⟩
      · rw [abs_of_pos h1]; exact abs_lt.2 ⟨by linarith, by linarith⟩
      · rw [abs_of_pos h1]; exact abs_lt.2 ⟨by linarith, by linarith⟩
      · rw [one_pow, one_mul, inner_add_right, inner_smul_right, inner_smul_right, ← neg_sq (_ + _)]
        exact pow_lt_pow_left₀ (by linarith) h1.le two_ne_zero
  have d1 : Disjoint (T m n) (T (-m) (-n)) := by
    refine disjoint_left.2 fun p h h' => ?_
    have h1 := un _ _ p h; have h2 := (un _ _ p h').2.2.2.2.2
    simp only [inner_neg_right] at h2
    linarith [h1.1, h1.2.2.2.2.2]
  have sP : sh P = ends 1 c s / 2 := by
    rw [hP, StarBases.sh_union d1 (mT _ _), ← key m n h, ← key _ _ fr']; ring
  have d2 : Disjoint P {p | -p ∈ P} := by
    refine disjoint_left.2 fun p h h' => ?_
    have h1 := pos p h; have h2 := pos _ h'
    rw [inner_neg_left] at h2; linarith
  have mN : MeasurableSet {p : E | -p ∈ P} := measurable_neg mP
  have : sh (P ∪ {p | -p ∈ P}) = ends 1 c s := by
    rw [StarBases.sh_union d2 mN, Polygon.sh_neg, sP]; ring
  rw [← this, dir_real]
  refine sh_mono ?_
  rintro p (h | h)
  · exact one p h
  · have := one _ h
    simpa [WeightedWinners.One] using this

/-! ### The lost part, from above -/

/-- `Lost` with its borders, and only the conditions that matter. -/
def Loss (a b c : E) (θ φ : ℝ) : Set E :=
  {p | 0 ≤ ⟪p, a⟫_ℝ ∧ 0 ≤ ⟪p, b⟫_ℝ ∧ 0 ≤ ⟪p, c⟫_ℝ ∧ ⟪p, a⟫_ℝ ≤ ⟪p, b⟫_ℝ ∧
    ⟪p, b⟫_ℝ * Real.cos θ + ⟪p, c⟫_ℝ * Real.sin θ ≤ ⟪p, a⟫_ℝ ∧
    ⟪p, b⟫_ℝ ≤ ⟪p, a⟫_ℝ * Real.cos φ + ⟪p, c⟫_ℝ * Real.sin φ}

noncomputable def cx (s t : ℝ) : ℝ := √2 * (rE s * rS t) + rC s * rE t
noncomputable def cy (s t : ℝ) : ℝ := √2 * (rE t * rS s) + rE s * rC t
def cz (s t : ℝ) : ℝ := 2 * (rS s * rS t) - rC s * rC t

/-- The upper bound, divided by `(s - t)²`. -/
noncomputable def RR (s t : ℝ) : ℝ :=
  8 * ((√2 - 1 + s) * (√2 - 1 + t)) * rm ^ 3 / (8 * Real.pi *
    ((5 - 2 * √2 - (√2 - 1) * t) * (5 - 2 * √2 - (√2 - 1) * s) * (cx s t + cy s t + (√2 - 1) * cz s t)))

theorem corner_facts {s t : ℝ} (hs : -(√2 - 1) < s) (hs' : s < √2 - 1) (ht : -(√2 - 1) < t) (ht' : t < √2 - 1) :
    0 < cx s t ∧ 0 < cy s t ∧ 0 ≤ cz s t ∧
      cy s t - cx s t = (4 + 2 * √2) * (√2 - 1 + s) * (√2 - 1 + t) * (s - t) := by
  have g1 := q_gt; have g2 := q_lt
  have E0 : ∀ s, -(√2 - 1) < s → s < √2 - 1 → 0 < rE s := by
    intro s h h'
    have e : rE s = (√2 + 1) * (√2 - 1 + s) * (1 - (√2 - 1) * s) := by
      unfold rE; linear_combination (√2 * s + s ^ 2 - s - 1) * q2
    rw [e]; exact mul_pos (mul_pos (by linarith) (by linarith)) (by nlinarith)
  have C0 : ∀ s, -(√2 - 1) < s → s < √2 - 1 → 0 < rC s := by
    intro s h h'
    have e : rC s = (√2 - 1 - s) * (s + √2 + 1) := by unfold rC; linear_combination (-1 : ℝ) * q2
    rw [e]; exact mul_pos (by linarith) (by linarith)
  have q0 : 0 < √2 := by linarith
  have := E0 s hs hs'; have := E0 t ht ht'; have := C0 s hs hs'; have Ct := C0 t ht ht'
  have := rS_pos s; have := rS_pos t
  refine ⟨by unfold cx; positivity, by unfold cy; positivity, ?_, ?_⟩
  · have := mul_le_mul (rC_le s) (rC_le t) Ct.le (by positivity)
    have e : √2 * rS s * (√2 * rS t) = 2 * (rS s * rS t) := by linear_combination (rS s * rS t) * q2
    unfold cz; linarith
  · unfold cx cy rE rC rS
    linear_combination (√2 * (-2 * s + 2 * t) - 2 * s ^ 2 + 2 * t ^ 2) * q2

set_option maxHeartbeats 2000000 in
theorem loss_le {a b c : E} (h : Frame a b c) {θ φ s t : ℝ} (hθ : Half θ s) (hφ : Half φ t)
    (hs : -(√2 - 1) < s) (hs' : s < √2 - 1) (ht : -(√2 - 1) < t) (ht' : t < √2 - 1) (hst : s ≠ t) :
    sh (Loss a b c θ φ) ≤ if t < s then (s - t) ^ 2 * RR s t else 0 := by
  have g1 := q_gt; have g2 := q_lt
  have rm0 := rm_pos
  obtain ⟨x0, y0, z0, exy⟩ := corner_facts hs hs' ht ht'
  set x := cx s t with hx
  set y := cy s t with hy
  set z := cz s t with hz
  have us : 0 < √2 - 1 + s := by linarith
  have ut : 0 < √2 - 1 + t := by linarith
  have es : 0 < 1 - (√2 - 1) * s := by nlinarith
  have et : 0 < 1 - (√2 - 1) * t := by nlinarith
  have q0 : 0 < √2 := by linarith
  let V : Matrix (Fin 3) (Fin 3) ℝ := ![![1 - (√2 - 1) * t, 1 - (√2 - 1) * t, √2 - 1 + t],
    ![1 - (√2 - 1) * s, 1 - (√2 - 1) * s, √2 - 1 + s], ![x, y, z]]
  have dV : V.det = -((4 - 2 * √2) * (s - t) * (y - x)) := by
    have e : V.det = (1 - (√2 - 1) * t) * (1 - (√2 - 1) * s) * z - (1 - (√2 - 1) * t) * (√2 - 1 + s) * y -
        (1 - (√2 - 1) * t) * (1 - (√2 - 1) * s) * z + (1 - (√2 - 1) * t) * (√2 - 1 + s) * x +
        (√2 - 1 + t) * (1 - (√2 - 1) * s) * y - (√2 - 1 + t) * (1 - (√2 - 1) * s) * x := Matrix.det_fin_three V
    rw [e]
    linear_combination (s * x - s * y - t * x + t * y) * q2
  have st0 : s - t ≠ 0 := sub_ne_zero.2 hst
  have dV' : V.det = -(8 * ((√2 - 1 + s) * (√2 - 1 + t)) * (s - t) ^ 2) := by
    rw [dV, exy]; linear_combination (4 * ((√2 - 1 + s) * (√2 - 1 + t)) * (s - t) ^ 2) * q2
  have w : 0 < 8 * ((√2 - 1 + s) * (√2 - 1 + t)) * (s - t) ^ 2 := by positivity
  have d0 : V.det ≠ 0 := by rw [dV']; exact neg_ne_zero.2 w.ne'
  have ws : 0 < √2 * rS s := mul_pos q0 (rS_pos s)
  have wt : 0 < √2 * rS t := mul_pos q0 (rS_pos t)
  -- the three linear forms on the combination
  have forms : ∀ p ∈ Loss a b c θ φ, ∃ l : Fin 3 → ℝ, (∀ j, cf a b c p j = ∑ i, l i * V i j) ∧
      0 ≤ l 0 * (s - t) ∧ 0 ≤ l 1 * (s - t) ∧ 0 ≤ l 2 * (s - t) := by
    rintro p ⟨p1, p2, p3, p4, p5, p6⟩
    have hu : IsUnit V.det := isUnit_iff_ne_zero.2 d0
    refine ⟨Matrix.vecMul (cf a b c p) V⁻¹, fun j => ?_, ?_⟩
    · have : Matrix.vecMul (Matrix.vecMul (cf a b c p) V⁻¹) V = cf a b c p := by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul V hu, Matrix.vecMul_one]
      conv_lhs => rw [← this]
      rfl
    have hl : ∀ j, cf a b c p j = ∑ i, Matrix.vecMul (cf a b c p) V⁻¹ i * V i j := fun j => by
      have : Matrix.vecMul (Matrix.vecMul (cf a b c p) V⁻¹) V = cf a b c p := by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul V hu, Matrix.vecMul_one]
      conv_lhs => rw [← this]
      rfl
    generalize Matrix.vecMul (cf a b c p) V⁻¹ = l at hl
    have h0 := hl 0; have h1 := hl 1; have h2 := hl 2
    rw [Fin.sum_univ_three] at h0 h1 h2
    change ⟪p, a⟫_ℝ = l 0 * (1 - (√2 - 1) * t) + l 1 * (1 - (√2 - 1) * s) + l 2 * x at h0
    change ⟪p, b⟫_ℝ = l 0 * (1 - (√2 - 1) * t) + l 1 * (1 - (√2 - 1) * s) + l 2 * y at h1
    change ⟪p, c⟫_ℝ = l 0 * (√2 - 1 + t) + l 1 * (√2 - 1 + s) + l 2 * z at h2
    refine ⟨?_, ?_, ?_⟩
    · have k := mul_le_mul_of_nonneg_left p5 ws.le
      have e : √2 * rS s * (⟪p, b⟫_ℝ * Real.cos θ + ⟪p, c⟫_ℝ * Real.sin θ) = ⟪p, b⟫_ℝ * rC s + ⟪p, c⟫_ℝ * rE s := by
        rw [← hθ.sin, ← hθ.cos]; ring
      rw [e, h0, h1, h2] at k
      have i1 : √2 * rS s * (1 - (√2 - 1) * t) - rC s * (1 - (√2 - 1) * t) - rE s * (√2 - 1 + t) =
          2 * √2 * ((√2 - 1 + s) * (s - t)) := by
        unfold rE rC rS; linear_combination (-s ^ 2 * t - 2 * s + t) * q2
      have i2 : √2 * rS s * (1 - (√2 - 1) * s) - rC s * (1 - (√2 - 1) * s) - rE s * (√2 - 1 + s) = 0 := by
        unfold rE rC rS; linear_combination (-s ^ 3 - s) * q2
      have i3 : √2 * rS s * x - rC s * y - rE s * z = 0 := by
        rw [hx, hy, hz]; unfold cx cy cz rE rC rS
        linear_combination (-s ^ 4 * t ^ 2 - s ^ 4 + 2 * s ^ 3 * t ^ 2 + 2 * s ^ 3 + 2 * s * t ^ 2 + 2 * s + t ^ 2 + 1) * q2
      have : 0 ≤ (2 * √2 * (√2 - 1 + s)) * (l 0 * (s - t)) := by
        have : (2 * √2 * (√2 - 1 + s)) * (l 0 * (s - t)) = √2 * rS s * (l 0 * (1 - (√2 - 1) * t) +
            l 1 * (1 - (√2 - 1) * s) + l 2 * x) - ((l 0 * (1 - (√2 - 1) * t) + l 1 * (1 - (√2 - 1) * s) + l 2 * y) *
              rC s + (l 0 * (√2 - 1 + t) + l 1 * (√2 - 1 + s) + l 2 * z) * rE s) := by
          linear_combination (-l 0) * i1 - l 1 * i2 - l 2 * i3
        rw [this]; linarith
      exact nonneg_of_mul_nonneg_right this (by positivity)
    · have k := mul_le_mul_of_nonneg_left p6 wt.le
      have e : √2 * rS t * (⟪p, a⟫_ℝ * Real.cos φ + ⟪p, c⟫_ℝ * Real.sin φ) = ⟪p, a⟫_ℝ * rC t + ⟪p, c⟫_ℝ * rE t := by
        rw [← hφ.sin, ← hφ.cos]; ring
      rw [e, h0, h1, h2] at k
      have i1 : rC t * (1 - (√2 - 1) * t) + rE t * (√2 - 1 + t) - √2 * rS t * (1 - (√2 - 1) * t) = 0 := by
        unfold rE rC rS; linear_combination (t ^ 3 + t) * q2
      have i2 : rC t * (1 - (√2 - 1) * s) + rE t * (√2 - 1 + s) - √2 * rS t * (1 - (√2 - 1) * s) =
          2 * √2 * ((√2 - 1 + t) * (s - t)) := by
        unfold rE rC rS; linear_combination (s * t ^ 2 - s + 2 * t) * q2
      have i3 : rC t * x + rE t * z - √2 * rS t * y = 0 := by
        rw [hx, hy, hz]; unfold cx cy cz rE rC rS
        linear_combination (s ^ 2 * t ^ 4 - 2 * s ^ 2 * t ^ 3 - 2 * s ^ 2 * t - s ^ 2 + t ^ 4 - 2 * t ^ 3 - 2 * t - 1) * q2
      have : 0 ≤ (2 * √2 * (√2 - 1 + t)) * (l 1 * (s - t)) := by
        have : (2 * √2 * (√2 - 1 + t)) * (l 1 * (s - t)) = ((l 0 * (1 - (√2 - 1) * t) + l 1 * (1 - (√2 - 1) * s) +
            l 2 * x) * rC t + (l 0 * (√2 - 1 + t) + l 1 * (√2 - 1 + s) + l 2 * z) * rE t) -
              √2 * rS t * (l 0 * (1 - (√2 - 1) * t) + l 1 * (1 - (√2 - 1) * s) + l 2 * y) := by
          linear_combination (-l 0) * i1 - l 1 * i2 - l 2 * i3
        rw [this]; linarith
      exact nonneg_of_mul_nonneg_right this (by positivity)
    · have : 0 ≤ ((4 + 2 * √2) * (√2 - 1 + s) * (√2 - 1 + t)) * (l 2 * (s - t)) := by
        have : ((4 + 2 * √2) * (√2 - 1 + s) * (√2 - 1 + t)) * (l 2 * (s - t)) = l 2 * (y - x) := by rw [exy]; ring
        rw [this]; linarith
      exact nonneg_of_mul_nonneg_right this (by positivity)
  split_ifs with hts
  · have pt : 0 < s - t := by linarith
    -- the unit vector `(1, 1, u) / √m`
    have k1 : 0 < 5 - 2 * √2 - (√2 - 1) * t := by nlinarith
    have k2 : 0 < 5 - 2 * √2 - (√2 - 1) * s := by nlinarith
    have u0 : 0 < √2 - 1 := by linarith
    have k3 : 0 < x + y + (√2 - 1) * z := by positivity
    let e : Fin 3 → ℝ := ![rm⁻¹, rm⁻¹, (√2 - 1) * rm⁻¹]
    let r : Fin 3 → ℝ := ![(5 - 2 * √2 - (√2 - 1) * t) * rm⁻¹, (5 - 2 * √2 - (√2 - 1) * s) * rm⁻¹,
      (x + y + (√2 - 1) * z) * rm⁻¹]
    have key := cone_le h V r e (by intro i; fin_cases i <;> simp [r] <;> positivity) (by
        rw [Fin.sum_univ_three]
        change rm⁻¹ ^ 2 + rm⁻¹ ^ 2 + ((√2 - 1) * rm⁻¹) ^ 2 ≤ 1
        have : rm⁻¹ ^ 2 + rm⁻¹ ^ 2 + ((√2 - 1) * rm⁻¹) ^ 2 = (5 - 2 * √2) * (rm⁻¹ * rm⁻¹) := by
          linear_combination rm⁻¹ ^ 2 * q2
        rw [this, ← rm_sq]; apply le_of_eq; field_simp) (by
        intro i
        rw [Fin.sum_univ_three]
        fin_cases i
        · change (5 - 2 * √2 - (√2 - 1) * t) * rm⁻¹ ≤ (1 - (√2 - 1) * t) * rm⁻¹ + (1 - (√2 - 1) * t) * rm⁻¹ +
            (√2 - 1 + t) * ((√2 - 1) * rm⁻¹)
          apply le_of_eq; linear_combination (-rm⁻¹) * q2
        · change (5 - 2 * √2 - (√2 - 1) * s) * rm⁻¹ ≤ (1 - (√2 - 1) * s) * rm⁻¹ + (1 - (√2 - 1) * s) * rm⁻¹ +
            (√2 - 1 + s) * ((√2 - 1) * rm⁻¹)
          apply le_of_eq; linear_combination (-rm⁻¹) * q2
        · change (x + y + (√2 - 1) * z) * rm⁻¹ ≤ x * rm⁻¹ + y * rm⁻¹ + z * ((√2 - 1) * rm⁻¹)
          apply le_of_eq; ring) d0
    refine (sh_mono fun p hp => ?_).trans (key.trans (le_of_eq ?_))
    · obtain ⟨l, hl, l0, l1, l2⟩ := forms p hp
      refine ⟨l, fun i => ?_, hl⟩
      fin_cases i
      · exact nonneg_of_mul_nonneg_left l0 pt
      · exact nonneg_of_mul_nonneg_left l1 pt
      · exact nonneg_of_mul_nonneg_left l2 pt
    · rw [dV', abs_neg, abs_of_pos w, RR, ← hx, ← hy, ← hz]
      change _ / (8 * Real.pi * ((5 - 2 * √2 - (√2 - 1) * t) * rm⁻¹ * ((5 - 2 * √2 - (√2 - 1) * s) * rm⁻¹) *
        ((x + y + (√2 - 1) * z) * rm⁻¹))) = _
      have := Real.pi_pos
      generalize (5 - 2 * √2 - (√2 - 1) * t) = A at *
      generalize (5 - 2 * √2 - (√2 - 1) * s) = B at *
      generalize x + y + (√2 - 1) * z = C at *
      field_simp
  · have pt : s - t < 0 := by
      have := lt_of_le_of_ne (not_lt.1 hts) hst; linarith
    have sub : Loss a b c θ φ ⊆ {0} := by
      intro p hp
      obtain ⟨l, hl, l0, l1, l2⟩ := forms p hp
      have l0 : l 0 ≤ 0 := by by_contra hh; nlinarith
      have l1 : l 1 ≤ 0 := by by_contra hh; nlinarith
      have l2 : l 2 ≤ 0 := by by_contra hh; nlinarith
      have h1 := hl 1; have h2 := hl 2; have h0 := hl 0
      rw [Fin.sum_univ_three] at h1 h2 h0
      change ⟪p, a⟫_ℝ = l 0 * (1 - (√2 - 1) * t) + l 1 * (1 - (√2 - 1) * s) + l 2 * x at h0
      change ⟪p, b⟫_ℝ = l 0 * (1 - (√2 - 1) * t) + l 1 * (1 - (√2 - 1) * s) + l 2 * y at h1
      change ⟪p, c⟫_ℝ = l 0 * (√2 - 1 + t) + l 1 * (√2 - 1 + s) + l 2 * z at h2
      have p1 := hp.1; have p2 := hp.2.1; have p3 := hp.2.2.1
      have n1 := mul_nonpos_of_nonpos_of_nonneg l0 et.le
      have n2 := mul_nonpos_of_nonpos_of_nonneg l1 es.le
      have n3 := mul_nonpos_of_nonpos_of_nonneg l2 x0.le
      have n4 := mul_nonpos_of_nonpos_of_nonneg l2 y0.le
      have n5 := mul_nonpos_of_nonpos_of_nonneg l2 z0
      have n6 := mul_nonpos_of_nonpos_of_nonneg l0 ut.le
      have n7 := mul_nonpos_of_nonpos_of_nonneg l1 us.le
      have z1 : ⟪p, a⟫_ℝ = 0 := by linarith
      have z2 : ⟪p, b⟫_ℝ = 0 := by linarith
      have z3 : ⟪p, c⟫_ℝ = 0 := by linarith
      have := h.norm_sq p
      rw [z1, z2, z3] at this
      have : ‖p‖ = 0 := by nlinarith [norm_nonneg p]
      exact norm_eq_zero.1 this
    refine (sh_mono sub).trans (le_of_eq ?_)
    have : (TenBases.ballMeasure : Measure E) {0} = 0 := by
      rw [TenBases.ballMeasure, Measure.restrict_apply' measurableSet_ball]
      exact measure_mono_null inter_subset_left (measure_singleton _)
    unfold sh Measure.real; rw [this]; simp

end TwoWinners
