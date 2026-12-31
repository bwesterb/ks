import PathSigns.Statement
import TriangleRules.Frame

/-!
# Sections 1, 3 and 4: what real rays satisfy

`path_identity` is (1).  `signSystem`, `edgeTest`, `sizeSystem`: unit vectors on different lines
with right angles on the edges solve the three systems.  Nothing is assumed about the graph.
-/

open scoped InnerProductSpace

namespace PathSigns

open TriangleRules ThreeSquares

theorem inner3 (a b : E) : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem W_swap (a x b : E) : W b x a = -W a x b := by unfold W; ring

/-- The product of two determinants with `x, y` in common. -/
theorem W_mul (a x y b : E) : W a x y * W x y b =
    ⟪a, b⟫_ℝ * (⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ ^ 2)
    - ⟪a, x⟫_ℝ * (⟪x, b⟫_ℝ * ⟪y, y⟫_ℝ - ⟪x, y⟫_ℝ * ⟪y, b⟫_ℝ)
    + ⟪a, y⟫_ℝ * (⟪x, b⟫_ℝ * ⟪x, y⟫_ℝ - ⟪x, x⟫_ℝ * ⟪y, b⟫_ℝ) := by
  simp only [inner3, W]; ring

/-- **(1)**: `a · b = det (a, x, y) det (x, y, b)` for unit vectors `x, y` with `a ⟂ x ⟂ y ⟂ b`. -/
theorem path_identity {a x y b : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ax : ⟪a, x⟫_ℝ = 0)
    (xy : ⟪x, y⟫_ℝ = 0) (yb : ⟪y, b⟫_ℝ = 0) : ⟪a, b⟫_ℝ = W a x y * W x y b := by
  have h1 : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have h2 : ⟪y, y⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  rw [W_mul, h1, h2, ax, xy, yb]; ring

/-- `det (a, x, b)² + (a · b)² = 1` for unit vectors with `a, b ⟂ x`. -/
theorem W_sq {a x b : E} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) (hb : ‖b‖ = 1) (ax : ⟪a, x⟫_ℝ = 0)
    (xb : ⟪x, b⟫_ℝ = 0) : W a x b ^ 2 + ⟪a, b⟫_ℝ ^ 2 = 1 := by
  have h0 : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have h1 : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have h2 : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have g : W a x b ^ 2 = ⟪a, a⟫_ℝ * (⟪x, x⟫_ℝ * ⟪b, b⟫_ℝ - ⟪x, b⟫_ℝ ^ 2)
      - ⟪a, x⟫_ℝ * (⟪a, x⟫_ℝ * ⟪b, b⟫_ℝ - ⟪x, b⟫_ℝ * ⟪a, b⟫_ℝ)
      + ⟪a, b⟫_ℝ * (⟪a, x⟫_ℝ * ⟪x, b⟫_ℝ - ⟪x, x⟫_ℝ * ⟪a, b⟫_ℝ) := by
    simp only [inner3, W]; ring
  rw [g, h0, h1, h2, ax, xb]; ring

/-- Unit vectors on different lines. -/
theorem sq_ne_one {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (h : ∀ r : ℝ, b ≠ r • a) : ⟪a, b⟫_ℝ ^ 2 ≠ 1 := by
  intro e
  apply h ⟪a, b⟫_ℝ
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb, real_inner_comm a b]
  linear_combination -e

theorem W_ne {a x b : E} (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) (hb : ‖b‖ = 1) (ax : ⟪a, x⟫_ℝ = 0)
    (xb : ⟪x, b⟫_ℝ = 0) (h : ∀ r : ℝ, b ≠ r • a) : W a x b ≠ 0 := fun e => by
  have := W_sq ha hx hb ax xb
  rw [e] at this; exact sq_ne_one ha hb h (by linarith)

/-- The dot products of two orthogonal vectors with a base. -/
theorem base_sum {a b c u v : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (ab : ⟪a, b⟫_ℝ = 0)
    (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) (uv : ⟪u, v⟫_ℝ = 0) :
    ⟪u, a⟫_ℝ * ⟪v, a⟫_ℝ + ⟪u, b⟫_ℝ * ⟪v, b⟫_ℝ + ⟪u, c⟫_ℝ * ⟪v, c⟫_ℝ = 0 := by
  have := (show IsFrame a b c from ⟨ha, hb, hc, ab, ac, bc⟩).inner u v
  rw [← this, uv]

/-! ### Sign bits -/

/-- The sign bit: 1 for a negative number. -/
noncomputable def bit (r : ℝ) : ZMod 2 := if r < 0 then 1 else 0

theorem bit_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) : bit (r * s) = bit r + bit s := by
  unfold bit
  rcases lt_or_gt_of_ne hr with h | h <;> rcases lt_or_gt_of_ne hs with k | k
  · rw [if_neg (not_lt.2 (mul_pos_of_neg_of_neg h k).le), if_pos h, if_pos k]; decide
  · rw [if_pos (mul_neg_of_neg_of_pos h k), if_pos h, if_neg (not_lt.2 k.le)]; decide
  · rw [if_pos (mul_neg_of_pos_of_neg h k), if_pos k, if_neg (not_lt.2 h.le)]; decide
  · rw [if_neg (not_lt.2 (mul_pos h k).le), if_neg (not_lt.2 h.le), if_neg (not_lt.2 k.le)]; decide

theorem bit_neg' {r : ℝ} (h : r ≠ 0) : bit (-r) = bit r + 1 := by
  rw [show -r = r * (-1) by ring, bit_mul h (by norm_num)]; congr 1; unfold bit; norm_num

/-- Three nonzero numbers with sum 0 do not have equal signs. -/
theorem not_same {r s t : ℝ} (hr : r ≠ 0) (h : r + s + t = 0) : ¬(bit r = bit s ∧ bit s = bit t) := by
  rintro ⟨h1, h2⟩
  unfold bit at h1 h2
  have := lt_or_gt_of_ne hr
  by_cases a : r < 0 <;> by_cases b : s < 0 <;> by_cases c : t < 0 <;> simp [a, b, c] at h1 h2
  · linarith
  · rcases this with h' | h' <;> linarith

/-! ### Graphs -/

variable {V : Type*} {G : SimpleGraph V} {x : V → E}

/-- An embedding by unit vectors. -/
structure UnitRays (G : SimpleGraph V) (x : V → E) : Prop where
  unit : ∀ v, ‖x v‖ = 1
  lines : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  orth : ∀ v w, G.Adj v w → ⟪x v, x w⟫_ℝ = 0

theorem exists_unit (h : IsEmbedding G x) : ∃ y : V → E, UnitRays G y := by
  have n : ∀ v, ‖x v‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (h.ne_zero v)
  refine ⟨fun v => ‖x v‖⁻¹ • x v, fun v => ?_, fun v w vw r e => ?_, fun v w a => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (n v)]
  · apply h.not_parallel v w vw (‖x w‖ * (r * ‖x v‖⁻¹))
    rw [← smul_smul, ← smul_smul, ← e, smul_smul, mul_inv_cancel₀ (n w), one_smul]
  · rw [real_inner_smul_left, real_inner_smul_right, h.orth v w a]; ring

namespace UnitRays

variable (h : UnitRays G x)
include h

theorem wedge_ne {c a b : V} (ca : G.Adj c a) (cb : G.Adj c b) (ab : a ≠ b) : W (x a) (x c) (x b) ≠ 0 :=
  W_ne (h.unit _) (h.unit _) (h.unit _) (h.orth _ _ ca.symm) (h.orth _ _ cb) (h.lines _ _ ab)

theorem path {p a b q : V} (w : Walk G p a b q) :
    ⟪x p, x q⟫_ℝ = W (x p) (x a) (x b) * W (x a) (x b) (x q) :=
  path_identity (h.unit _) (h.unit _) (h.orth _ _ w.pa) (h.orth _ _ w.ab) (h.orth _ _ w.bq)

theorem path_ne {p a b q : V} (w : Walk G p a b q) :
    W (x p) (x a) (x b) ≠ 0 ∧ W (x a) (x b) (x q) ≠ 0 :=
  ⟨h.wedge_ne w.pa.symm w.ab w.pb, h.wedge_ne w.ab.symm w.bq w.aq⟩

theorem dot_ne {p a b q : V} (w : Walk G p a b q) : ⟪x p, x q⟫_ℝ ≠ 0 := by
  rw [h.path w]; exact mul_ne_zero (h.path_ne w).1 (h.path_ne w).2

theorem self (p : V) : ⟪x p, x p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h.unit]; norm_num

/-- **Section 1**: the signs of real rays solve the affine system. -/
theorem signSystem : SignSystem G (fun p q => bit ⟪x p, x q⟫_ℝ) fun c a b => bit (W (x a) (x c) (x b)) where
  reverse c a b ca cb ab := by rw [W_swap, bit_neg' (h.wedge_ne ca cb ab)]
  symm p q := by rw [real_inner_comm]
  closed p := by rw [h.self]; unfold bit; norm_num
  path p a b q w := by rw [h.path w, bit_mul (h.path_ne w).1 (h.path_ne w).2]

/-- **Section 3**: they pass the test of an edge against a base. -/
theorem edgeTest : EdgeTest G (fun p q => bit ⟪x p, x q⟫_ℝ) := by
  intro u v a b c uv ab ac bc hz
  have n : ∀ z, z = a ∨ z = b ∨ z = c → ⟪x u, x z⟫_ℝ ≠ 0 ∧ ⟪x v, x z⟫_ℝ ≠ 0 := fun z k => by
    obtain ⟨⟨s, t, w⟩, s', t', w'⟩ := hz z k
    exact ⟨h.dot_ne w, h.dot_ne w'⟩
  have s := base_sum (h.unit a) (h.unit b) (h.unit c) (h.orth _ _ ab) (h.orth _ _ ac) (h.orth _ _ bc) (h.orth _ _ uv)
  have na := n a (by simp); have nb := n b (by simp); have nc := n c (by simp)
  have := not_same (mul_ne_zero na.1 na.2) s
  rwa [bit_mul na.1 na.2, bit_mul nb.1 nb.2, bit_mul nc.1 nc.2] at this

/-- **Section 4**: the logarithms of the magnitudes solve the multiplicative system. -/
theorem sizeSystem : SizeSystem G (fun p q => Real.log |⟪x p, x q⟫_ℝ|)
    fun c a b => Real.log |W (x a) (x c) (x b)| where
  reverse c a b := by rw [W_swap, abs_neg]
  symm p q := by rw [real_inner_comm]
  closed p := by rw [h.self]; simp
  nonpos c a b ca cb _ := by
    have := W_sq (h.unit a) (h.unit c) (h.unit b) (h.orth _ _ ca.symm) (h.orth _ _ cb)
    exact Real.log_nonpos (abs_nonneg _) (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg ⟪x a, x b⟫_ℝ]))
  base c a b ca cb ab := by
    have := W_sq (h.unit a) (h.unit c) (h.unit b) (h.orth _ _ ca.symm) (h.orth _ _ cb)
    rw [h.orth _ _ ab] at this
    rw [show |W (x a) (x c) (x b)| = 1 from (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rw [sq_abs]; linarith)]
    simp
  once c a b d ca cb cd ab ad bd := by
    rintro ⟨e1, e2⟩
    have key : ∀ z, G.Adj c z → a ≠ z → Real.log |W (x a) (x c) (x z)| = 0 → ⟪x a, x z⟫_ℝ = 0 := fun z cz az e => by
      have := W_sq (h.unit a) (h.unit c) (h.unit z) (h.orth _ _ ca.symm) (h.orth _ _ cz)
      have n := abs_pos.2 (h.wedge_ne ca cz az)
      have one : |W (x a) (x c) (x z)| = 1 := by rw [← Real.exp_log n, e, Real.exp_zero]
      rw [← sq_abs, one] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have p1 := key b cb ab e1; have p2 := key d cd ad e2
    have e := path_identity (h.unit c) (h.unit a) (h.orth _ _ cb.symm) (h.orth _ _ ca) p2
    have s1 := W_sq (h.unit b) (h.unit c) (h.unit a) (h.orth _ _ cb.symm) (h.orth _ _ ca)
    have s2 := W_sq (h.unit c) (h.unit a) (h.unit d) (h.orth _ _ ca) p2
    rw [real_inner_comm, p1] at s1
    rw [h.orth _ _ cd] at s2
    apply sq_ne_one (h.unit b) (h.unit d) (h.lines _ _ bd)
    rw [e, mul_pow]
    rw [show W (x b) (x c) (x a) ^ 2 = 1 by linarith, show W (x c) (x a) (x d) ^ 2 = 1 by linarith]; norm_num
  path p a b q w := by
    rw [h.path w, abs_mul, Real.log_mul (abs_ne_zero.2 (h.path_ne w).1) (abs_ne_zero.2 (h.path_ne w).2)]

end UnitRays

end PathSigns
