import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

/-!
# The products of the 17 rays of 057, section 4

Written by `dev/genfam.py`.  Rays 0..4: `A, B, C, D, E`; then `F₊ F₋ G₊ G₋ H₊ H₋` with parameters `a, b, k` and `L₊ L₋ M₊ M₋ N₊ N₋` with
parameters `a', b', k'`.  The text has `a' = a`; two parameters with the same `t` are allowed here.
-/

set_option linter.unusedVariables false

namespace TypeCosts

/-- The product of two vectors of ℝ³. -/
def dot (u v : ℝ × ℝ × ℝ) : ℝ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- The 17 vectors of the text (with `a', b', k'` in the last six). -/
def vec (a b k a' b' k' t : ℝ) : Fin 17 → ℝ × ℝ × ℝ :=
  ![(0, 0, 1),
    (1, 0, 0),
    (0, 1, 0),
    (1, t, 0),
    (-t, 1, 0),
    (0, 1, a),
    (0, 1, -a),
    (-1, -t, k),
    (-1, -t, -k),
    (-b, a, -1),
    (b, -a, -1),
    (-1, 0, a'),
    (-1, 0, -a'),
    (-t, 1, -k'),
    (-t, 1, k'),
    (a', b', 1),
    (-a', -b', 1)]

/-- `b = √(1 - a²)`, `k = b / (1 + a²)`, `t = a k`, with `0 < a < 1`. -/
structure Par (a b k t : ℝ) : Prop where
  a0 : 0 < a
  b0 : 0 < b
  c : a ^ 2 + b ^ 2 = 1
  e : k * (1 + a ^ 2) = b
  r : t = a * k

/-- The facts used in the table. -/
structure T (a b k a' b' k' t : ℝ) : Prop where
  one : (1 : ℝ) ≠ 0
  a0 : a ≠ 0
  b0 : b ≠ 0
  k0 : k ≠ 0
  a0' : a' ≠ 0
  b0' : b' ≠ 0
  k0' : k' ≠ 0
  t0 : t ≠ 0
  a2 : 2 * a ≠ 0
  k2 : 2 * k ≠ 0
  a2' : 2 * a' ≠ 0
  k2' : 2 * k' ≠ 0
  t2 : 2 * t ≠ 0
  tt : 1 + t ^ 2 ≠ 0
  s0 : a + t * b ≠ 0
  s0' : a' + t * b' ≠ 0
  ff : 1 - a ^ 2 ≠ 0
  ff' : 1 - a' ^ 2 ≠ 0
  gg : 1 + t ^ 2 - k ^ 2 ≠ 0
  gg' : 1 + t ^ 2 - k' ^ 2 ≠ 0
  aa : a * a' ≠ 0
  kk : k * k' ≠ 0
  fm : 1 - a * k' ≠ 0
  fm2 : 1 + a * k' ≠ 0
  gl : 1 - k * a' ≠ 0
  gl2 : 1 + k * a' ≠ 0
  fn : a + b' ≠ 0
  gn : k + a' + t * b' ≠ 0
  hl : b + a' ≠ 0
  hm : a + t * b + k' ≠ 0
  hn : a * b' - b * a' - 1 ≠ 0
  hn2 : -(a * b' - b * a') - 1 ≠ 0
  q : b - t * a = k
  q' : b' - t * a' = k'
  r : t = a * k
  r' : t = a' * k'
  c : a ^ 2 + b ^ 2 = 1
  c' : a' ^ 2 + b' ^ 2 = 1

theorem Par.pos {a b k t : ℝ} (h : Par a b k t) : 0 < k ∧ 0 < t ∧ a < 1 ∧ b < 1 ∧ k < 1 ∧ b - t * a = k := by
  have h1 := h.a0
  have h2 := h.b0
  have h3 := h.c
  have h4 := h.e
  have hk : 0 < k := by
    by_contra hk
    have := mul_nonneg (sub_nonneg.2 (not_lt.1 hk)) (by positivity : 0 ≤ 1 + a ^ 2)
    nlinarith
  have hb : b < 1 := by nlinarith
  refine ⟨hk, by rw [h.r]; positivity, by nlinarith, hb, ?_, by rw [h.r]; linear_combination -h4⟩
  nlinarith [mul_pos hk (pow_pos h1 2)]

theorem Par.table {a b k a' b' k' t : ℝ} (h : Par a b k t) (h' : Par a' b' k' t) : T a b k a' b' k' t := by
  obtain ⟨k0, t0, a1, b1, k1, q⟩ := h.pos
  obtain ⟨k0', -, a1', b1', k1', q'⟩ := h'.pos
  have a0 := h.a0; have b0 := h.b0; have a0' := h'.a0; have b0' := h'.b0
  have c := h.c; have c' := h'.c
  have sq1 : ∀ {z : ℝ}, 0 < z → z < 1 → z ^ 2 < 1 := fun h0 h1 => by nlinarith
  have pr1 : ∀ {z w : ℝ}, 0 < z → z < 1 → 0 < w → w < 1 → z * w < 1 := fun h0 h1 h2 h3 => by nlinarith
  have w : (a * b' - b * a') ^ 2 + (a * a' + b * b') ^ 2 = 1 := by
    linear_combination (a' ^ 2 + b' ^ 2) * c + c'
  have wp : 0 < a * a' + b * b' := by positivity
  exact
    { one := one_ne_zero
      a0 := a0.ne', b0 := b0.ne', k0 := k0.ne', a0' := a0'.ne', b0' := b0'.ne', k0' := k0'.ne', t0 := t0.ne'
      a2 := by positivity, k2 := by positivity, a2' := by positivity, k2' := by positivity, t2 := by positivity, tt := by positivity
      s0 := by positivity, s0' := by positivity
      ff := by have := sq1 a0 a1; linarith
      ff' := by have := sq1 a0' a1'; linarith
      gg := by have := sq1 k0 k1; nlinarith [sq_nonneg t]
      gg' := by have := sq1 k0' k1'; nlinarith [sq_nonneg t]
      aa := by positivity, kk := by positivity
      fm := by have := pr1 a0 a1 k0' k1'; linarith
      fm2 := by positivity
      gl := by have := pr1 k0 k1 a0' a1'; linarith
      gl2 := by positivity
      fn := by positivity, gn := by positivity, hl := by positivity, hm := by positivity
      hn := fun e => by
        rw [show a * b' - b * a' = 1 by linarith] at w
        nlinarith [mul_pos wp wp]
      hn2 := fun e => by
        rw [show a * b' - b * a' = -1 by linarith] at w
        nlinarith [mul_pos wp wp]
      q := q, q' := q', r := h.r, r' := h'.r, c := c, c' := c' }

variable {a b k a' b' k' t : ℝ}

theorem T.p0_1 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 1) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p0_2 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 2) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p0_3 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 3) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p0_4 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 4) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p0_5 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 5) = 0 ↔ False :=
  iff_of_false (fun e => h.a0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p0_6 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 6) = 0 ↔ False :=
  iff_of_false (fun e => h.a0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p0_7 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 7) = 0 ↔ False :=
  iff_of_false (fun e => h.k0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p0_8 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 8) = 0 ↔ False :=
  iff_of_false (fun e => h.k0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p0_9 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 9) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p0_10 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 10) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p0_11 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 11) = 0 ↔ False :=
  iff_of_false (fun e => h.a0' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p0_12 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 12) = 0 ↔ False :=
  iff_of_false (fun e => h.a0' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p0_13 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 13) = 0 ↔ False :=
  iff_of_false (fun e => h.k0' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p0_14 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 14) = 0 ↔ False :=
  iff_of_false (fun e => h.k0' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p0_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 15) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p0_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t 16) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p1_2 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 2) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p1_3 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 3) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p1_4 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 4) = 0 ↔ False :=
  iff_of_false (fun e => h.t0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p1_5 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 5) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p1_6 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 6) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p1_7 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 7) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p1_8 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 8) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p1_9 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 9) = 0 ↔ False :=
  iff_of_false (fun e => h.b0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p1_10 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 10) = 0 ↔ False :=
  iff_of_false (fun e => h.b0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p1_11 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 11) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p1_12 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 12) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p1_13 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 13) = 0 ↔ False :=
  iff_of_false (fun e => h.t0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p1_14 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 14) = 0 ↔ False :=
  iff_of_false (fun e => h.t0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p1_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 15) = 0 ↔ False :=
  iff_of_false (fun e => h.a0' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p1_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t 16) = 0 ↔ False :=
  iff_of_false (fun e => h.a0' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p2_3 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t 3) = 0 ↔ False :=
  iff_of_false (fun e => h.t0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p2_4 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t 4) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p2_5 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t 5) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p2_6 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t 6) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p2_7 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t 7) = 0 ↔ False :=
  iff_of_false (fun e => h.t0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p2_8 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t 8) = 0 ↔ False :=
  iff_of_false (fun e => h.t0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p2_9 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t 9) = 0 ↔ False :=
  iff_of_false (fun e => h.a0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p2_10 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t 10) = 0 ↔ False :=
  iff_of_false (fun e => h.a0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p2_11 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t 11) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p2_12 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t 12) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p2_13 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t 13) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p2_14 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t 14) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p2_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t 15) = 0 ↔ False :=
  iff_of_false (fun e => h.b0' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p2_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t 16) = 0 ↔ False :=
  iff_of_false (fun e => h.b0' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p3_4 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 3) (vec a b k a' b' k' t 4) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p3_5 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 3) (vec a b k a' b' k' t 5) = 0 ↔ False :=
  iff_of_false (fun e => h.t0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p3_6 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 3) (vec a b k a' b' k' t 6) = 0 ↔ False :=
  iff_of_false (fun e => h.t0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p3_7 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 3) (vec a b k a' b' k' t 7) = 0 ↔ False :=
  iff_of_false (fun e => h.tt (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p3_8 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 3) (vec a b k a' b' k' t 8) = 0 ↔ False :=
  iff_of_false (fun e => h.tt (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p3_9 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 3) (vec a b k a' b' k' t 9) = 0 ↔ False :=
  iff_of_false (fun e => h.k0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e + (-h.q))) id

theorem T.p3_10 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 3) (vec a b k a' b' k' t 10) = 0 ↔ False :=
  iff_of_false (fun e => h.k0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e + (-h.q))) id

theorem T.p3_11 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 3) (vec a b k a' b' k' t 11) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p3_12 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 3) (vec a b k a' b' k' t 12) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p3_13 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 3) (vec a b k a' b' k' t 13) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p3_14 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 3) (vec a b k a' b' k' t 14) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p3_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 3) (vec a b k a' b' k' t 15) = 0 ↔ False :=
  iff_of_false (fun e => h.s0' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p3_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 3) (vec a b k a' b' k' t 16) = 0 ↔ False :=
  iff_of_false (fun e => h.s0' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p4_5 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 4) (vec a b k a' b' k' t 5) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p4_6 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 4) (vec a b k a' b' k' t 6) = 0 ↔ False :=
  iff_of_false (fun e => h.one (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p4_7 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 4) (vec a b k a' b' k' t 7) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p4_8 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 4) (vec a b k a' b' k' t 8) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p4_9 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 4) (vec a b k a' b' k' t 9) = 0 ↔ False :=
  iff_of_false (fun e => h.s0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p4_10 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 4) (vec a b k a' b' k' t 10) = 0 ↔ False :=
  iff_of_false (fun e => h.s0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p4_11 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 4) (vec a b k a' b' k' t 11) = 0 ↔ False :=
  iff_of_false (fun e => h.t0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p4_12 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 4) (vec a b k a' b' k' t 12) = 0 ↔ False :=
  iff_of_false (fun e => h.t0 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p4_13 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 4) (vec a b k a' b' k' t 13) = 0 ↔ False :=
  iff_of_false (fun e => h.tt (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p4_14 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 4) (vec a b k a' b' k' t 14) = 0 ↔ False :=
  iff_of_false (fun e => h.tt (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p4_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 4) (vec a b k a' b' k' t 15) = 0 ↔ False :=
  iff_of_false (fun e => h.k0' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e + (-h.q'))) id

theorem T.p4_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 4) (vec a b k a' b' k' t 16) = 0 ↔ False :=
  iff_of_false (fun e => h.k0' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e + (-h.q'))) id

theorem T.p5_6 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 5) (vec a b k a' b' k' t 6) = 0 ↔ False :=
  iff_of_false (fun e => h.ff (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p5_7 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 5) (vec a b k a' b' k' t 7) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; linear_combination -h.r) trivial

theorem T.p5_8 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 5) (vec a b k a' b' k' t 8) = 0 ↔ False :=
  iff_of_false (fun e => h.t2 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e + (h.r))) id

theorem T.p5_9 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 5) (vec a b k a' b' k' t 9) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p5_10 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 5) (vec a b k a' b' k' t 10) = 0 ↔ False :=
  iff_of_false (fun e => h.a2 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p5_11 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 5) (vec a b k a' b' k' t 11) = 0 ↔ False :=
  iff_of_false (fun e => h.aa (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p5_12 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 5) (vec a b k a' b' k' t 12) = 0 ↔ False :=
  iff_of_false (fun e => h.aa (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p5_13 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 5) (vec a b k a' b' k' t 13) = 0 ↔ False :=
  iff_of_false (fun e => h.fm (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p5_14 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 5) (vec a b k a' b' k' t 14) = 0 ↔ False :=
  iff_of_false (fun e => h.fm2 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p5_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 5) (vec a b k a' b' k' t 15) = 0 ↔ False :=
  iff_of_false (fun e => h.fn (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p5_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 5) (vec a b k a' b' k' t 16) = 0 ↔ b' = a := by
  simp only [vec, dot, Matrix.cons_val]; constructor <;> intro e <;> linear_combination (-1) * e

theorem T.p6_7 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 6) (vec a b k a' b' k' t 7) = 0 ↔ False :=
  iff_of_false (fun e => h.t2 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e + (h.r))) id

theorem T.p6_8 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 6) (vec a b k a' b' k' t 8) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; linear_combination -h.r) trivial

theorem T.p6_9 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 6) (vec a b k a' b' k' t 9) = 0 ↔ False :=
  iff_of_false (fun e => h.a2 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p6_10 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 6) (vec a b k a' b' k' t 10) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p6_11 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 6) (vec a b k a' b' k' t 11) = 0 ↔ False :=
  iff_of_false (fun e => h.aa (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p6_12 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 6) (vec a b k a' b' k' t 12) = 0 ↔ False :=
  iff_of_false (fun e => h.aa (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p6_13 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 6) (vec a b k a' b' k' t 13) = 0 ↔ False :=
  iff_of_false (fun e => h.fm2 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p6_14 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 6) (vec a b k a' b' k' t 14) = 0 ↔ False :=
  iff_of_false (fun e => h.fm (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p6_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 6) (vec a b k a' b' k' t 15) = 0 ↔ b' = a := by
  simp only [vec, dot, Matrix.cons_val]; constructor <;> intro e <;> linear_combination (1) * e

theorem T.p6_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 6) (vec a b k a' b' k' t 16) = 0 ↔ False :=
  iff_of_false (fun e => h.fn (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p7_8 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 7) (vec a b k a' b' k' t 8) = 0 ↔ False :=
  iff_of_false (fun e => h.gg (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p7_9 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 7) (vec a b k a' b' k' t 9) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; linear_combination 1*h.q) trivial

theorem T.p7_10 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 7) (vec a b k a' b' k' t 10) = 0 ↔ False :=
  iff_of_false (fun e => h.k2 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e + (-h.q))) id

theorem T.p7_11 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 7) (vec a b k a' b' k' t 11) = 0 ↔ False :=
  iff_of_false (fun e => h.gl2 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p7_12 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 7) (vec a b k a' b' k' t 12) = 0 ↔ False :=
  iff_of_false (fun e => h.gl (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p7_13 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 7) (vec a b k a' b' k' t 13) = 0 ↔ False :=
  iff_of_false (fun e => h.kk (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p7_14 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 7) (vec a b k a' b' k' t 14) = 0 ↔ False :=
  iff_of_false (fun e => h.kk (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p7_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 7) (vec a b k a' b' k' t 15) = 0 ↔ k = a' + t * b' := by
  simp only [vec, dot, Matrix.cons_val]; constructor <;> intro e <;> linear_combination (1) * e

theorem T.p7_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 7) (vec a b k a' b' k' t 16) = 0 ↔ False :=
  iff_of_false (fun e => h.gn (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p8_9 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 8) (vec a b k a' b' k' t 9) = 0 ↔ False :=
  iff_of_false (fun e => h.k2 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e + (-h.q))) id

theorem T.p8_10 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 8) (vec a b k a' b' k' t 10) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; linear_combination -1*h.q) trivial

theorem T.p8_11 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 8) (vec a b k a' b' k' t 11) = 0 ↔ False :=
  iff_of_false (fun e => h.gl (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p8_12 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 8) (vec a b k a' b' k' t 12) = 0 ↔ False :=
  iff_of_false (fun e => h.gl2 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p8_13 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 8) (vec a b k a' b' k' t 13) = 0 ↔ False :=
  iff_of_false (fun e => h.kk (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p8_14 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 8) (vec a b k a' b' k' t 14) = 0 ↔ False :=
  iff_of_false (fun e => h.kk (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p8_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 8) (vec a b k a' b' k' t 15) = 0 ↔ False :=
  iff_of_false (fun e => h.gn (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p8_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 8) (vec a b k a' b' k' t 16) = 0 ↔ k = a' + t * b' := by
  simp only [vec, dot, Matrix.cons_val]; constructor <;> intro e <;> linear_combination (-1) * e

theorem T.p9_10 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 9) (vec a b k a' b' k' t 10) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; linear_combination -h.c) trivial

theorem T.p9_11 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 9) (vec a b k a' b' k' t 11) = 0 ↔ b = a' := by
  simp only [vec, dot, Matrix.cons_val]; constructor <;> intro e <;> linear_combination (1) * e

theorem T.p9_12 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 9) (vec a b k a' b' k' t 12) = 0 ↔ False :=
  iff_of_false (fun e => h.hl (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p9_13 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 9) (vec a b k a' b' k' t 13) = 0 ↔ False :=
  iff_of_false (fun e => h.hm (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p9_14 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 9) (vec a b k a' b' k' t 14) = 0 ↔ k' = a + t * b := by
  simp only [vec, dot, Matrix.cons_val]; constructor <;> intro e <;> linear_combination (-1) * e

theorem T.p9_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 9) (vec a b k a' b' k' t 15) = 0 ↔ False :=
  iff_of_false (fun e => h.hn (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p9_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 9) (vec a b k a' b' k' t 16) = 0 ↔ False :=
  iff_of_false (fun e => h.hn2 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p10_11 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 10) (vec a b k a' b' k' t 11) = 0 ↔ False :=
  iff_of_false (fun e => h.hl (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p10_12 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 10) (vec a b k a' b' k' t 12) = 0 ↔ b = a' := by
  simp only [vec, dot, Matrix.cons_val]; constructor <;> intro e <;> linear_combination (-1) * e

theorem T.p10_13 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 10) (vec a b k a' b' k' t 13) = 0 ↔ k' = a + t * b := by
  simp only [vec, dot, Matrix.cons_val]; constructor <;> intro e <;> linear_combination (1) * e

theorem T.p10_14 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 10) (vec a b k a' b' k' t 14) = 0 ↔ False :=
  iff_of_false (fun e => h.hm (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p10_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 10) (vec a b k a' b' k' t 15) = 0 ↔ False :=
  iff_of_false (fun e => h.hn2 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p10_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 10) (vec a b k a' b' k' t 16) = 0 ↔ False :=
  iff_of_false (fun e => h.hn (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p11_12 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 11) (vec a b k a' b' k' t 12) = 0 ↔ False :=
  iff_of_false (fun e => h.ff' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p11_13 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 11) (vec a b k a' b' k' t 13) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; linear_combination h.r') trivial

theorem T.p11_14 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 11) (vec a b k a' b' k' t 14) = 0 ↔ False :=
  iff_of_false (fun e => h.t2 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e + (h.r'))) id

theorem T.p11_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 11) (vec a b k a' b' k' t 15) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p11_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 11) (vec a b k a' b' k' t 16) = 0 ↔ False :=
  iff_of_false (fun e => h.a2' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p12_13 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 12) (vec a b k a' b' k' t 13) = 0 ↔ False :=
  iff_of_false (fun e => h.t2 (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e + (h.r'))) id

theorem T.p12_14 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 12) (vec a b k a' b' k' t 14) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; linear_combination h.r') trivial

theorem T.p12_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 12) (vec a b k a' b' k' t 15) = 0 ↔ False :=
  iff_of_false (fun e => h.a2' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e)) id

theorem T.p12_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 12) (vec a b k a' b' k' t 16) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; ring) trivial

theorem T.p13_14 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 13) (vec a b k a' b' k' t 14) = 0 ↔ False :=
  iff_of_false (fun e => h.gg' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e)) id

theorem T.p13_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 13) (vec a b k a' b' k' t 15) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; linear_combination 1*h.q') trivial

theorem T.p13_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 13) (vec a b k a' b' k' t 16) = 0 ↔ False :=
  iff_of_false (fun e => h.k2' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (-1) * e + (-h.q'))) id

theorem T.p14_15 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 14) (vec a b k a' b' k' t 15) = 0 ↔ False :=
  iff_of_false (fun e => h.k2' (by simp only [vec, dot, Matrix.cons_val] at e; linear_combination (1) * e + (-h.q'))) id

theorem T.p14_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 14) (vec a b k a' b' k' t 16) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; linear_combination -1*h.q') trivial

theorem T.p15_16 (h : T a b k a' b' k' t) : dot (vec a b k a' b' k' t 15) (vec a b k a' b' k' t 16) = 0 ↔ True :=
  iff_of_true (by simp only [vec, dot, Matrix.cons_val]; linear_combination -h.c') trivial

end TypeCosts
