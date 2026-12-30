import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Section 1 of the text: vectors of `ℝ³` in coordinates, their exponents to the base `√2`, and what the hypothesis on
equal products says about pairs and bases. -/
namespace EqualProducts

/-- Vectors in coordinates. -/
abbrev R3 := Fin 3 → ℝ
def dot (v w : R3) : ℝ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2
/-- Condition (1) of the text for a pair: two of the three absolute products are equal. -/
def EqProd (v w : R3) : Prop :=
  |v 0 * w 0| = |v 1 * w 1| ∨ |v 0 * w 0| = |v 2 * w 2| ∨ |v 1 * w 1| = |v 2 * w 2|

/-- Three different indices. -/
def D (i j k : Fin 3) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

namespace D
variable {i j k : Fin 3}
theorem r1 (h : D i j k) : D j k i := ⟨h.2.2, h.1.symm, h.2.1.symm⟩
theorem r2 (h : D i j k) : D k i j := h.r1.r1
theorem s (h : D i j k) : D i k j := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem cov (h : D i j k) (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
  revert i j k l; unfold D; decide
theorem dot (h : D i j k) (v w : R3) : dot v w = v i * w i + v j * w j + v k * w k := by
  revert h; unfold D EqualProducts.dot
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> ring
end D
theorem ex_D (i : Fin 3) : ∃ j k, D i j k := by revert i; unfold D; decide
theorem ex_D2 {i j : Fin 3} (h : i ≠ j) : ∃ k, D i j k := by revert i j; unfold D; decide

theorem dot_comm (v w : R3) : dot v w = dot w v := by unfold dot; ring

/-- `v` is on axis `i`. -/
def Ax (i : Fin 3) (v : R3) : Prop := v i ≠ 0 ∧ ∀ j, j ≠ i → v j = 0
/-- `v` is in the coordinate plane `i` and not on an axis. -/
def Pl (i : Fin 3) (v : R3) : Prop := v i = 0 ∧ ∀ j, j ≠ i → v j ≠ 0
/-- `v` is interior: no coordinate is zero. -/
def In (v : R3) : Prop := ∀ i, v i ≠ 0
/-- `v` is interior and the two coordinates other than `i` have equal absolute value. -/
def InI (i : Fin 3) (v : R3) : Prop := In v ∧ ∀ j k, j ≠ i → k ≠ i → |v j| = |v k|

theorem kinds {v : R3} (h : v ≠ 0) : (∃ i, Ax i v) ∨ (∃ i, Pl i v) ∨ In v := by
  have h' : ¬(v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) := fun q => h (by ext i; fin_cases i <;> simp [q])
  by_cases a : v 0 = 0 <;> by_cases b : v 1 = 0 <;> by_cases c : v 2 = 0
  · exact absurd ⟨a, b, c⟩ h'
  · exact .inl ⟨2, c, fun j hj => by fin_cases j <;> simp_all⟩
  · exact .inl ⟨1, b, fun j hj => by fin_cases j <;> simp_all⟩
  · exact .inr (.inl ⟨0, a, fun j hj => by fin_cases j <;> simp_all⟩)
  · exact .inl ⟨0, a, fun j hj => by fin_cases j <;> simp_all⟩
  · exact .inr (.inl ⟨1, b, fun j hj => by fin_cases j <;> simp_all⟩)
  · exact .inr (.inl ⟨2, c, fun j hj => by fin_cases j <;> simp_all⟩)
  · exact .inr (.inr fun j => by fin_cases j <;> assumption)

theorem sq_pos_of_ne_zero' {x : ℝ} (h : x ≠ 0) : 0 < x ^ 2 := by positivity

/-! ### Exponents -/

theorem lam_pos : (0 : ℝ) < √2 := by positivity
theorem lam_one : (1 : ℝ) < √2 := by
  rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The exponent of the ratio of two coordinates: `|v i| = (√2)^(ex v i j) |v j|`. -/
noncomputable def ex (v : R3) (i j : Fin 3) : ℝ := Real.logb (√2) (|v i| / |v j|)

theorem ex_eq {v : R3} {i j : Fin 3} (hi : v i ≠ 0) (hj : v j ≠ 0) :
    ex v i j = Real.logb (√2) |v i| - Real.logb (√2) |v j| := by
  unfold ex; rw [Real.logb_div (abs_ne_zero.2 hi) (abs_ne_zero.2 hj)]

theorem ex_swap {v : R3} {i j : Fin 3} (hi : v i ≠ 0) (hj : v j ≠ 0) : ex v j i = -ex v i j := by
  rw [ex_eq hi hj, ex_eq hj hi]; ring

theorem ex_abs {v : R3} {i j : Fin 3} (hi : v i ≠ 0) (hj : v j ≠ 0) :
    |v i| = (√2) ^ (ex v i j) * |v j| := by
  unfold ex
  rw [Real.rpow_logb lam_pos lam_one.ne' (div_pos (abs_pos.2 hi) (abs_pos.2 hj))]
  field_simp [abs_ne_zero.2 hj]

theorem ex_zero_iff {v : R3} {i j : Fin 3} (hi : v i ≠ 0) (hj : v j ≠ 0) :
    ex v i j = 0 ↔ |v i| = |v j| := by
  constructor
  · intro h; have := ex_abs hi hj; rw [h] at this; simpa using this
  · intro h; rw [ex_eq hi hj, h]; ring

theorem logb_two : Real.logb (√2) 2 = 2 := by
  rw [Real.logb_eq_iff_rpow_eq lam_pos lam_one.ne' (by norm_num)]
  norm_num

/-- Orthogonal in two coordinates: opposite exponents. -/
theorem ex_orth {v w : R3} {j k : Fin 3} (vj : v j ≠ 0) (vk : v k ≠ 0) (wj : w j ≠ 0) (wk : w k ≠ 0)
    (h : v j * w j + v k * w k = 0) : ex w j k = -ex v j k := by
  have h2 : |v j| * |w j| = |v k| * |w k| := by
    rw [← abs_mul, ← abs_mul, show v j * w j = -(v k * w k) by linarith, abs_neg]
  have h3 := congrArg (Real.logb (√2)) h2
  rw [Real.logb_mul (abs_ne_zero.2 vj) (abs_ne_zero.2 wj), Real.logb_mul (abs_ne_zero.2 vk) (abs_ne_zero.2 wk)] at h3
  rw [ex_eq wj wk, ex_eq vj vk]; linarith

/-- A double product: the exponents add up to 2. -/
theorem ex_two {v w : R3} {j k : Fin 3} (vj : v j ≠ 0) (vk : v k ≠ 0) (wj : w j ≠ 0) (wk : w k ≠ 0)
    (h : |v j| * |w j| = 2 * (|v k| * |w k|)) : ex w j k + ex v j k = 2 := by
  have h3 := congrArg (Real.logb (√2)) h
  have a := abs_ne_zero.2 vj; have b := abs_ne_zero.2 vk
  have c := abs_ne_zero.2 wj; have d := abs_ne_zero.2 wk
  rw [Real.logb_mul a c, Real.logb_mul two_ne_zero (mul_ne_zero b d), Real.logb_mul b d, logb_two] at h3
  rw [ex_eq wj wk, ex_eq vj vk]; linarith

theorem ex_neg_two {v : R3} {j k : Fin 3} (vj : v j ≠ 0) (vk : v k ≠ 0) (h : |v k| = 2 * |v j|) :
    ex v j k = -2 := by
  have h3 := congrArg (Real.logb (√2)) h
  rw [Real.logb_mul two_ne_zero (abs_ne_zero.2 vj), logb_two] at h3
  rw [ex_eq vj vk]; linarith

theorem InI.ex_eq {v : R3} {i j k : Fin 3} (h : InI i v) (hj : j ≠ i) (hk : k ≠ i) : ex v i j = ex v i k := by
  unfold ex; rw [h.2 j k hj hk]

theorem InI.of {v : R3} {i j k : Fin 3} (d : D i j k) (h : In v) (e : |v j| = |v k|) : InI i v := by
  refine ⟨h, fun a b ha hb => ?_⟩
  rcases d.cov a with rfl | rfl | rfl <;> rcases d.cov b with rfl | rfl | rfl <;> first | rfl | exact e | exact e.symm | exact absurd rfl ha | exact absurd rfl hb

/-! ### Pairs -/

/-- The two equal products have the same sign and the third is minus their sum: equation (2). -/
theorem label {v w : R3} (hv : In v) (hw : In w) (h0 : dot v w = 0) (h : EqProd v w) :
    ∃ q r s, D q r s ∧ v r * w r = v s * w s ∧ v q * w q = -2 * (v r * w r) := by
  have key : ∀ q r s, D q r s → |v r * w r| = |v s * w s| →
      v r * w r = v s * w s ∧ v q * w q = -2 * (v r * w r) := by
    intro q r s d e
    rw [d.dot] at h0
    rcases abs_eq_abs.1 e with e | e
    · exact ⟨e, by linarith⟩
    · exact absurd (by linarith : v q * w q = 0) (mul_ne_zero (hv q) (hw q))
  rcases h with e | e | e
  · exact ⟨2, 0, 1, by unfold D; decide, key _ _ _ (by unfold D; decide) e⟩
  · exact ⟨1, 0, 2, by unfold D; decide, key _ _ _ (by unfold D; decide) e⟩
  · exact ⟨0, 1, 2, by unfold D; decide, key _ _ _ (by unfold D; decide) e⟩

/-- **Interior right angles** (end of section 1): either a common index with exponents of sum 2, or two different indices with both exponents `-2`. -/
theorem pair_InI {v w : R3} {i l : Fin 3} (hv : InI i v) (hw : InI l w) (h0 : dot v w = 0) (h : EqProd v w) :
    (∃ q r s, D q r s ∧ InI q v ∧ InI q w ∧ ex w q r + ex v q r = 2 ∧ v r * w r = v s * w s) ∨
    ((∀ j, j ≠ i → ex v i j = -2) ∧ (∀ j, j ≠ l → ex w l j = -2)) := by
  obtain ⟨q, r, s, d, e1, e2⟩ := label hv.1 hw.1 h0 h
  have pv : ∀ x, 0 < |v x| := fun x => abs_pos.2 (hv.1 x)
  have pw : ∀ x, 0 < |w x| := fun x => abs_pos.2 (hw.1 x)
  have a1 : |v r| * |w r| = |v s| * |w s| := by rw [← abs_mul, ← abs_mul, e1]
  have a2 : |v q| * |w q| = 2 * (|v r| * |w r|) := by rw [← abs_mul, ← abs_mul, e2, abs_mul]; norm_num
  have fin : InI q v → InI q w → ((∃ q r s, D q r s ∧ InI q v ∧ InI q w ∧ ex w q r + ex v q r = 2 ∧ v r * w r = v s * w s) ∨
    ((∀ j, j ≠ i → ex v i j = -2) ∧ (∀ j, j ≠ l → ex w l j = -2))) := fun x y => Or.inl
    ⟨q, r, s, d, x, y, ex_two (hv.1 q) (hv.1 r) (hw.1 q) (hw.1 r) a2, e1⟩
  by_cases hi : q = i
  · subst hi
    have : |v r| = |v s| := hv.2 r s d.1.symm d.2.1.symm
    refine fin hv (InI.of d hw.1 ?_)
    rw [this] at a1; exact mul_left_cancel₀ (pv s).ne' a1
  by_cases hl : q = l
  · subst hl
    have : |w r| = |w s| := hw.2 r s d.1.symm d.2.1.symm
    refine fin (InI.of d hv.1 ?_) hw
    rw [this] at a1; exact mul_right_cancel₀ (pw s).ne' a1
  right
  -- now `i, l ∈ {r, s}`
  have same : ∀ r s, D q r s → |v r| * |w r| = |v s| * |w s| → |v q| * |w q| = 2 * (|v r| * |w r|) → i = r → l = r → False := by
    intro r s d a1 a2 ei el
    subst ei; subst el
    rw [hv.2 q s d.1 d.2.2.symm, hw.2 q s d.1 d.2.2.symm] at a2
    have := mul_pos (pv s) (pw s); linarith
  have diff : ∀ r s, D q r s → |v r| * |w r| = |v s| * |w s| → |v q| * |w q| = 2 * (|v r| * |w r|) → i = r → l = s →
      ((∀ j, j ≠ i → ex v i j = -2) ∧ (∀ j, j ≠ l → ex w l j = -2)) := by
    intro r s d a1 a2 ei el
    subst ei; subst el
    have h1 : |v q| = 2 * |v i| := by
      rw [hw.2 q i d.2.1 d.2.2] at a2
      exact mul_right_cancel₀ (pw i).ne' (by linarith)
    have h2 : |w q| = 2 * |w l| := by
      rw [a1, hv.2 q l d.1 d.2.2.symm] at a2
      exact mul_left_cancel₀ (pv l).ne' (by linarith)
    exact ⟨fun j hj => by rw [hv.ex_eq hj d.1]; exact ex_neg_two (hv.1 _) (hv.1 _) h1,
      fun j hj => by rw [hw.ex_eq hj d.2.1]; exact ex_neg_two (hw.1 _) (hw.1 _) h2⟩
  have a2' : |v q| * |w q| = 2 * (|v s| * |w s|) := by rw [a2, a1]
  rcases d.cov i with x | x | x
  · exact absurd x.symm hi
  · rcases d.cov l with y | y | y
    · exact absurd y.symm hl
    · exact (same r s d a1 a2 x y).elim
    · exact diff r s d a1 a2 x y
  · rcases d.cov l with y | y | y
    · exact absurd y.symm hl
    · exact diff s r d.s a1.symm a2' x y
    · exact (same s r d.s a1.symm a2' x y).elim

/-- `label` without order. -/
theorem label' {v w : R3} (hv : In v) (hw : In w) (h0 : dot v w = 0) (h : EqProd v w) :
    ∃ q, ∃ a : ℝ, a ≠ 0 ∧ v q * w q = -2 * a ∧ ∀ r, r ≠ q → v r * w r = a := by
  obtain ⟨q, r, s, d, e1, e2⟩ := label hv hw h0 h
  refine ⟨q, v r * w r, mul_ne_zero (hv r) (hw r), e2, fun t ht => ?_⟩
  rcases d.cov t with rfl | rfl | rfl
  · exact absurd rfl ht
  · rfl
  · exact e1.symm

/-- **A base with a plane ray and two interiors**: the plane ray is a diagonal, both interiors have the same index. -/
theorem base_plane {u v w : R3} {i j k : Fin 3} (d : D i j k) (hu : Pl i u) (hv : In v) (hw : In w)
    (uv : dot u v = 0) (uw : dot u w = 0) (vw : dot v w = 0) (h : EqProd v w) :
    |v j| = |v k| ∧ |w j| = |w k| := by
  have uj := hu.2 j d.1.symm
  rw [d.dot, hu.1] at uv uw
  have p : v j * w k = v k * w j := by
    have : u j * (v j * w k - v k * w j) = 0 := by linear_combination w k * uv - v k * uw
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h uj
    · linarith
  obtain ⟨q, a, ha, e1, e2⟩ := label' hv hw vw h
  have sg : 0 < (v j * w j) * (v k * w k) := by
    have : (v j * w j) * (v k * w k) = (v k * w j) ^ 2 := by linear_combination (v k * w j) * p
    rw [this]; exact sq_pos_of_ne_zero' (mul_ne_zero (hv k) (hw j))
  have a2 : 0 < a * a := mul_self_pos.2 ha
  have qi : q = i := by
    rcases d.cov q with x | x | x
    · exact x
    · subst x; rw [e1, e2 k d.2.2.symm] at sg; nlinarith
    · subst x; rw [e1, e2 j d.2.2] at sg; nlinarith
  subst qi
  have e3 : v j * w j = v k * w k := by rw [e2 j d.1.symm, e2 k d.2.1.symm]
  constructor
  · apply (sq_eq_sq_iff_abs_eq_abs _ _).1
    apply mul_right_cancel₀ (hw k)
    linear_combination v j * p + v k * e3
  · apply (sq_eq_sq_iff_abs_eq_abs _ _).1
    apply mul_right_cancel₀ (hv k)
    linear_combination w k * e3 - w j * p

/-- Two right angles with the same label at one ray: the other two rays are not orthogonal. -/
theorem label_ne {u v w : R3} {q q' : Fin 3} {a b : ℝ} (hu : In u) (ha : a ≠ 0) (hb : b ≠ 0)
    (e1 : u q * v q = -2 * a) (e2 : ∀ r, r ≠ q → u r * v r = a)
    (f1 : u q' * w q' = -2 * b) (f2 : ∀ r, r ≠ q' → u r * w r = b) (vw : dot v w = 0) : q ≠ q' := by
  rintro rfl
  obtain ⟨r, s, d⟩ := ex_D q
  rw [d.dot] at vw
  have g1 := e2 r d.1.symm; have g2 := e2 s d.2.1.symm
  have k1 := f2 r d.1.symm; have k2 := f2 s d.2.1.symm
  have z : (a * b) * (4 * (u r * u s) ^ 2 + (u q * u s) ^ 2 + (u q * u r) ^ 2) = 0 := by
    have t1 : (u q * v q) * (u q * w q) = 4 * (a * b) := by rw [e1, f1]; ring
    have t2 : (u r * v r) * (u r * w r) = a * b := by rw [g1, k1]
    have t3 : (u s * v s) * (u s * w s) = a * b := by rw [g2, k2]
    linear_combination (u q * u r * u s) ^ 2 * vw - (u r * u s) ^ 2 * t1 - (u q * u s) ^ 2 * t2 - (u q * u r) ^ 2 * t3
  rcases mul_eq_zero.1 z with h | h
  · exact mul_ne_zero ha hb h
  · have := sq_pos_of_ne_zero' (mul_ne_zero (hu r) (hu s))
    nlinarith [sq_nonneg (u q * u s), sq_nonneg (u q * u r)]

/-- **A base of three interiors**: all exponents are `-2`. -/
theorem base_int {u v w : R3} (hu : In u) (hv : In v) (hw : In w)
    (uv : dot u v = 0) (uw : dot u w = 0) (vw : dot v w = 0) (h1 : EqProd u v) (h2 : EqProd u w) (h3 : EqProd v w) :
    ∃ i, InI i u ∧ ∀ j, j ≠ i → ex u i j = -2 := by
  obtain ⟨x, a, ha, e1, e2⟩ := label' hu hv uv h1
  obtain ⟨y, b, hb, f1, f2⟩ := label' hu hw uw h2
  obtain ⟨z, c, hc, g1, g2⟩ := label' hv hw vw h3
  have xy : x ≠ y := label_ne hu ha hb e1 e2 f1 f2 vw
  have xz : x ≠ z := label_ne hv ha hc (by rw [mul_comm]; exact e1) (fun r hr => by rw [mul_comm]; exact e2 r hr) g1 g2 uw
  have yz : y ≠ z := label_ne hw hb hc (by rw [mul_comm]; exact f1) (fun r hr => by rw [mul_comm]; exact f2 r hr)
    (by rw [mul_comm]; exact g1) (fun r hr => by rw [mul_comm]; exact g2 r hr) uv
  have two : ∀ t, t ≠ z → |u t| = 2 * |u z| := by
    intro t ht
    have : (u t) ^ 2 = (2 * u z) ^ 2 := by
      have k : (u t * v t) * (u t * w t) = -2 * (a * b) := by
        rcases (show D x y z from ⟨xy, xz, yz⟩).cov t with rfl | rfl | rfl
        · rw [e1, f2 t xy]; ring
        · rw [f1, e2 t xy.symm]; ring
        · exact absurd rfl ht
      have k' : (u z * v z) * (u z * w z) = a * b := by rw [e2 z xz.symm, f2 z yz.symm]
      apply mul_right_cancel₀ hc
      linear_combination k + 2 * k' - (u t) ^ 2 * g2 t ht - 2 * (u z) ^ 2 * g1
    rw [(sq_eq_sq_iff_abs_eq_abs _ _).1 this, abs_mul]; norm_num
  exact ⟨z, ⟨hu, fun j k hj hk => by rw [two j hj, two k hk]⟩, fun j hj => ex_neg_two (hu z) (hu j) (two j hj)⟩

end EqualProducts
