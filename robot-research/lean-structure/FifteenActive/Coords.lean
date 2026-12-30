import FifteenActive.Statement

/-! # Exact arithmetic with `t⁴ = 1 - 2 t²`, and coordinates in 3-space -/

open scoped InnerProductSpace
open TriangleRules

namespace FifteenActive

/-! ### The number `root` -/

theorem sqrt2_gt : 1 < Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem root_pos : 0 < root := Real.sqrt_pos.2 (by linarith [sqrt2_gt])

theorem root_sq : root ^ 2 = Real.sqrt 2 - 1 := Real.sq_sqrt (by linarith [sqrt2_gt])

theorem root_four : root ^ 4 = 1 - 2 * root ^ 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [show root ^ 4 = (root ^ 2) ^ 2 by ring, root_sq]; nlinarith

/-- The positive root of `a⁴ + 2 a² = 1`. -/
theorem eq_root {a : ℝ} (ha : 0 < a) (h : a ^ 4 = 1 - 2 * a ^ 2) : a = root := by
  have h1 := root_four
  have h2 : (a ^ 2 - root ^ 2) * (a ^ 2 + root ^ 2 + 2) = 0 := by linear_combination h - h1
  have h3 : a ^ 2 = root ^ 2 := by
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · nlinarith [sq_nonneg a, sq_nonneg root]
  exact (pow_left_inj₀ ha.le root_pos.le two_ne_zero).1 h3

theorem int_sqrt2 {m n : ℤ} (h : (m : ℝ) + n * Real.sqrt 2 = 0) : m = 0 ∧ n = 0 := by
  have hn : n = 0 := by
    by_contra hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    apply irrational_sqrt_two
    refine ⟨(-m : ℚ) / n, ?_⟩
    push_cast
    field_simp
    linarith
  subst hn
  refine ⟨?_, rfl⟩
  simpa using h

/-- The numbers `1, t, t², t³` are independent over the whole numbers. -/
theorem val_eq_zero {x : Z4} : x.val = 0 ↔ x = ⟨0, 0, 0, 0⟩ := by
  constructor
  · intro h
    obtain ⟨a, b, c, d⟩ := x
    simp only [Z4.val] at h
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    set s := Real.sqrt 2 with hsd
    have h2 := root_sq
    have h1 : ((a : ℝ) + c * (s - 1)) ^ 2 = (s - 1) * (b + d * (s - 1)) ^ 2 := by
      have e : (a : ℝ) + c * (s - 1) = -(root * (b + d * (s - 1))) := by
        rw [← h2]; linear_combination h
      rw [e, ← h2]; ring
    have h3 := int_sqrt2 (m := a ^ 2 - 2 * a * c + 3 * c ^ 2 - (-b ^ 2 + 6 * b * d - 7 * d ^ 2))
      (n := 2 * a * c - 2 * c ^ 2 - (b ^ 2 - 4 * b * d + 5 * d ^ 2)) (by
        push_cast
        rw [← hsd]
        linear_combination h1 + (- c ^ 2 + 2 * b * d - 3 * d ^ 2 + d ^ 2 * s : ℝ) * hs)
    have h4 : ((a : ℝ) ^ 2 - 2 * a * c + 3 * c ^ 2 - (-b ^ 2 + 6 * b * d - 7 * d ^ 2)) = 0 := by
      exact_mod_cast h3.1
    have h5 : (2 * a * c - 2 * c ^ 2 - (b ^ 2 - 4 * b * d + 5 * d ^ 2) : ℝ) = 0 := by
      exact_mod_cast h3.2
    -- the conjugate equation, with `-s` for `s`
    have h6 : ((a : ℝ) + c * (-s - 1)) ^ 2 + (s + 1) * (b + d * (-s - 1)) ^ 2 = 0 := by
      linear_combination h4 - s * h5 + (c ^ 2 - 2 * b * d + 3 * d ^ 2 + d ^ 2 * s : ℝ) * hs
    have hs1 := sqrt2_gt
    have h7 : (a : ℝ) + c * (-s - 1) = 0 := by
      have := mul_nonneg (show 0 ≤ s + 1 by linarith) (sq_nonneg ((b : ℝ) + d * (-s - 1)))
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    have h8 : (b : ℝ) + d * (-s - 1) = 0 := by
      rw [h7] at h6
      have : (s + 1) * ((b : ℝ) + d * (-s - 1)) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact pow_eq_zero_iff two_ne_zero |>.1 h
    have h9 := int_sqrt2 (m := a - c) (n := -c) (by push_cast; rw [← hsd]; linarith)
    have h10 := int_sqrt2 (m := b - d) (n := -d) (by push_cast; rw [← hsd]; linarith)
    obtain ⟨h9, h9'⟩ := h9
    obtain ⟨h10, h10'⟩ := h10
    rw [Z4.mk.injEq]
    omega
  · rintro rfl; simp [Z4.val]

/-! ### Sums and products in `Z4` -/

def Z4.add (x y : Z4) : Z4 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def Z4.sub (x y : Z4) : Z4 := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
/-- `t⁴ = 1 - 2t²`, `t⁵ = t - 2t³`, `t⁶ = -2 + 5t²`. -/
def Z4.mul (x y : Z4) : Z4 :=
  let p4 := x.b * y.d + x.c * y.c + x.d * y.b
  let p5 := x.c * y.d + x.d * y.c
  let p6 := x.d * y.d
  ⟨x.a * y.a + p4 - 2 * p6, x.a * y.b + x.b * y.a + p5,
    x.a * y.c + x.b * y.b + x.c * y.a - 2 * p4 + 5 * p6,
    x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a - 2 * p5⟩

theorem val_add (x y : Z4) : (x.add y).val = x.val + y.val := by
  simp only [Z4.val, Z4.add]; push_cast; ring
theorem val_sub (x y : Z4) : (x.sub y).val = x.val - y.val := by
  simp only [Z4.val, Z4.sub]; push_cast; ring
theorem val_mul (x y : Z4) : (x.mul y).val = x.val * y.val := by
  have h := root_four
  simp only [Z4.val, Z4.mul]; push_cast
  linear_combination (-(x.b * y.d + x.c * y.c + x.d * y.b) - root * (x.c * y.d + x.d * y.c)
    - x.d * y.d * (root ^ 2 - 2) : ℝ) * h

/-! ### Dot and cross products -/

/-- The dot product in coordinates. -/
def dot (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
/-- The cross product in coordinates. -/
def crs (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def dotZ (u v : Fin 3 → Z4) : Z4 := (((u 0).mul (v 0)).add ((u 1).mul (v 1))).add ((u 2).mul (v 2))
def crsZ (u v : Fin 3 → Z4) : Fin 3 → Z4 :=
  ![((u 1).mul (v 2)).sub ((u 2).mul (v 1)), ((u 2).mul (v 0)).sub ((u 0).mul (v 2)),
    ((u 0).mul (v 1)).sub ((u 1).mul (v 0))]
/-- The right angle test for the example. -/
def oZ (i j : ℕ) : Bool := decide (dotZ (exZ i) (exZ j) = ⟨0, 0, 0, 0⟩)

theorem inner_eq_dot (u v : E) : ⟪u, v⟫_ℝ = dot u v := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, dot, RCLike.inner_apply, conj_trivial]; ring

theorem ex_apply (i : ℕ) (k : Fin 3) : ex i k = (exZ i k).val := by
  fin_cases k <;> simp [ex]

theorem inner_ex (i j : ℕ) : ⟪ex i, ex j⟫_ℝ = (dotZ (exZ i) (exZ j)).val := by
  rw [inner_eq_dot]; simp only [dot, dotZ, ex_apply, val_add, val_mul]

theorem inner_ex_zero {i j : ℕ} : ⟪ex i, ex j⟫_ℝ = 0 ↔ oZ i j = true := by
  rw [inner_ex, val_eq_zero, oZ, decide_eq_true_iff]

/-- Two vectors at right angles to `u` and `v`, where `u × v ≠ 0`, are parallel. -/
theorem par_of_perp {u v w m : E} (hc : crs u v ≠ 0) (hm : m ≠ 0) (h1 : ⟪w, u⟫_ℝ = 0)
    (h2 : ⟪w, v⟫_ℝ = 0) (h3 : ⟪m, u⟫_ℝ = 0) (h4 : ⟪m, v⟫_ℝ = 0) : ∃ r : ℝ, w = r • m := by
  have key : ∀ w : E, ⟪w, u⟫_ℝ = 0 → ⟪w, v⟫_ℝ = 0 → ∃ r : ℝ, ∀ k, w k = r * crs u v k := by
    intro w h1 h2
    rw [inner_eq_dot] at h1 h2
    simp only [dot] at h1 h2
    have e01 : w 0 * crs u v 1 = w 1 * crs u v 0 := by
      simp only [crs, Matrix.cons_val]; linear_combination u 2 * h2 - v 2 * h1
    have e02 : w 0 * crs u v 2 = w 2 * crs u v 0 := by
      simp only [crs, Matrix.cons_val]; linear_combination v 1 * h1 - u 1 * h2
    have e12 : w 1 * crs u v 2 = w 2 * crs u v 1 := by
      simp only [crs, Matrix.cons_val]; linear_combination u 0 * h2 - v 0 * h1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    simp only [Pi.zero_apply] at hi
    refine ⟨w i / crs u v i, fun k => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hi]
    fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  obtain ⟨r, hr⟩ := key w h1 h2
  obtain ⟨s, hs⟩ := key m h3 h4
  have hs0 : s ≠ 0 := by
    rintro rfl; apply hm; ext k; simpa using hs k
  refine ⟨r / s, ?_⟩
  ext k
  rw [PiLp.smul_apply, smul_eq_mul, hr, hs]; field_simp

theorem crs_ne_zero {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (h : ⟪u, v⟫_ℝ = 0) : crs u v ≠ 0 := by
  intro hc
  have hu' : 0 < ⟪u, u⟫_ℝ := real_inner_self_pos.2 hu
  have hv' : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.2 hv
  rw [inner_eq_dot] at h hu' hv'
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  simp only [crs, Matrix.cons_val, Pi.zero_apply] at h0 h1 h2
  have : dot u u * dot v v = 0 := by
    simp only [dot] at *
    linear_combination (u 1 * v 2 - u 2 * v 1) * h0 + (u 2 * v 0 - u 0 * v 2) * h1 +
      (u 0 * v 1 - u 1 * v 0) * h2 + (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * h
  exact absurd this (mul_pos hu' hv').ne'

/-- Two vectors at right angles to both `a` and `b`, with `a ⟂ b`, are parallel. -/
theorem perp_unique {a b u w : E} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ⟪a, b⟫_ℝ = 0) (hw : w ≠ 0)
    (h1 : ⟪u, a⟫_ℝ = 0) (h2 : ⟪u, b⟫_ℝ = 0) (h3 : ⟪w, a⟫_ℝ = 0) (h4 : ⟪w, b⟫_ℝ = 0) :
    ∃ r : ℝ, u = r • w := par_of_perp (crs_ne_zero ha hb hab) hw h1 h2 h3 h4

/-- If `h ⟂ a, b`, `h ⟂ p` and `a ⟂ b`, then `p` is in the span of `a` and `b`. -/
theorem mem_span_pair {a b h p : E} (ha : a ≠ 0) (hb : b ≠ 0) (hh : h ≠ 0) (hab : ⟪a, b⟫_ℝ = 0)
    (h1 : ⟪h, a⟫_ℝ = 0) (h2 : ⟪h, b⟫_ℝ = 0) (hp : ⟪h, p⟫_ℝ = 0) :
    ∃ r s : ℝ, p = r • a + s • b := by
  have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
  have ha' : ⟪a, a⟫_ℝ ≠ 0 := inner_self_ne_zero.2 ha
  have hb' : ⟪b, b⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hb
  set r := ⟪p, a⟫_ℝ / ⟪a, a⟫_ℝ with hr
  set s := ⟪p, b⟫_ℝ / ⟪b, b⟫_ℝ with hs
  obtain ⟨k, hk⟩ := perp_unique (u := p - (r • a + s • b)) ha hb hab hh
    (by simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hba, hr]; field_simp; ring)
    (by simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hab, hs]; field_simp; ring)
    h1 h2
  have hz : ⟪h, p - (r • a + s • b)⟫_ℝ = 0 := by
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, h1, h2, hp]; ring
  rw [hk, real_inner_smul_right] at hz
  have hk0 : k = 0 := (mul_eq_zero.1 hz).resolve_right (inner_self_ne_zero.2 hh)
  refine ⟨r, s, ?_⟩
  rw [hk0, zero_smul, sub_eq_zero] at hk
  exact hk

/-! ### Facts about the example, by kernel computation -/

/-- The four active 1s of the second colouring. -/
def ones : Finset ℕ := {1, 4, 11, 17}
/-- The four labels at a right angle to the state. -/
def hors : Finset ℕ := {8, 10, 15, 18}

theorem ex_ne_zero_fact : ∀ i ∈ Finset.range 20, exZ i ≠ fun _ => ⟨0, 0, 0, 0⟩ := by decide +kernel
theorem ex_crs_fact : ∀ i ∈ Finset.range 20, ∀ j ∈ Finset.range 20, i ≠ j →
    crsZ (exZ i) (exZ j) ≠ fun _ => ⟨0, 0, 0, 0⟩ := by decide +kernel
theorem triples_fact : ∀ i ∈ actives, ∀ j ∈ actives, oZ i j = true → ∀ k ∈ actives,
    oZ i k = true → oZ j k = true → ({i, j, k} : Finset ℕ) ∈ triples := by decide +kernel
theorem triples_hit : ∀ t ∈ triples, ∃ s ∈ ones, s ∈ t := by decide +kernel
theorem pairs_fact : ∀ i ∈ actives, ∀ j ∈ actives, oZ i j = true →
    dotZ (crsZ (exZ i) (exZ j)) (exZ 19) = ⟨0, 0, 0, 0⟩ → ({i, j} : Finset ℕ) ∈ pairs := by
  decide +kernel
theorem pairs_hor : ∀ i ∈ actives, ∀ j ∈ actives, ({i, j} : Finset ℕ) ∈ pairs → i ≠ j →
    ∃ k ∈ hors, oZ k i = true ∧ oZ k j = true := by decide +kernel
theorem ones_fact : ∀ i ∈ ones, ∀ j ∈ ones, i ≠ j → oZ i j = false := by decide +kernel
theorem ones_sub : ones ⊆ actives := by decide
theorem hors_ones : ∀ i ∈ hors, ∀ j ∈ ones, oZ i j = false := by decide +kernel
theorem hors_fact : ∀ i ∈ hors, ∀ j ∈ hors, i ≠ j → oZ i j = false := by decide +kernel
theorem hors_state : ∀ i ∈ hors, oZ i 19 = true := by decide +kernel
theorem actives_state : ∀ i ∈ actives, oZ i 19 = false := by decide +kernel
theorem blocked_fact : ∀ i ∈ ones, ∀ j ∈ ones,
    dotZ (crsZ (exZ i) (exZ 19)) (crsZ (exZ j) (exZ 19)) ≠ ⟨0, 0, 0, 0⟩ := by decide +kernel

theorem ex_ne_zero {i : ℕ} (hi : i < 20) : ex i ≠ 0 := by
  intro h
  apply ex_ne_zero_fact i (Finset.mem_range.2 hi)
  funext k
  rw [← val_eq_zero, ← ex_apply, h]; rfl

theorem crs_ex (i j : ℕ) (k : Fin 3) : crs (ex i) (ex j) k = (crsZ (exZ i) (exZ j) k).val := by
  fin_cases k <;> simp [crs, crsZ, ex_apply, val_sub, val_mul]

theorem crs_ex_ne {i j : ℕ} (hi : i < 20) (hj : j < 20) (hij : i ≠ j) : crs (ex i) (ex j) ≠ 0 := by
  intro h
  apply ex_crs_fact i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj) hij
  funext k
  rw [← val_eq_zero, ← crs_ex, h]; rfl

theorem ex_not_parallel {i j : ℕ} (hi : i < 20) (hj : j < 20) (hij : i ≠ j) (r : ℝ) :
    ex j ≠ r • ex i := by
  intro h
  apply crs_ex_ne hi hj hij
  rw [h]
  funext k
  fin_cases k <;> simp [crs] <;> ring

theorem actives_lt {i : ℕ} (hi : i ∈ actives) : i < 20 := by
  revert i; decide
theorem hors_lt {i : ℕ} (hi : i ∈ hors) : i < 20 := by
  revert i; decide

end FifteenActive
