import EvenBases.Statement
import EvenBases.Star

/-!
# No further right angle in any placement of the pattern (057zzan, section 3)

READ THIS.  `noFurther`: if 27 different real rays have the 54 right angles of the 18 triples, they have no other.  No computer result is used.

The proof is shorter than in the text.  Two rays with a common neighbour are never at a right angle (`two_apart`).  For the others the nine turns of the pattern leave 21 pairs (`turns`).  With the
base `(A_0, B_0, C_0)` as axes, `B_2 = (0, a, 1)`, `C_4 = (b, 0, 1)`, `A_2 = (c, -1, a)`, signs so that `a, b > 0`, and `d = c - a b`, each further ray is a cross product (`Placed.step`); the one
right angle `B_8 C_8` that is left gives a cubic equation for `d`, which has no root `d ≤ 0` (`d_pos`).  And for `a, b, d > 0` the 21 dots are visibly not zero.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays NoSquare noSquare)

namespace EvenBases

/-- Coordinates of the 27 rays. -/
structure Placed (X Y Z : Label → ℝ) : Prop where
  ne : ∀ p q, p ≠ q → ¬ (Y p * Z q - Z p * Y q = 0 ∧ Z p * X q - X p * Z q = 0 ∧ X p * Y q - Y p * X q = 0)
  dot : ∀ p q, Joined p q → X p * X q + Y p * Y q + Z p * Z q = 0

/-- The ray `p` is on the line of `(u, v, w)`. -/
def On (X Y Z : Label → ℝ) (p : Label) (u v w : ℝ) : Prop := ∃ r : ℝ, r ≠ 0 ∧ X p = r * u ∧ Y p = r * v ∧ Z p = r * w

variable {X Y Z : Label → ℝ}

/-- A ray at right angles to two known rays is on the line of the cross product. -/
theorem Placed.step (H : Placed X Y Z) {p q r : Label} {q1 q2 q3 r1 r2 r3 : ℝ} (hq : On X Y Z q q1 q2 q3) (hr : On X Y Z r r1 r2 r3) (qr : q ≠ r) (pq : Joined p q) (pr : Joined p r) (u v w s : ℝ)
    (e1 : q2 * r3 - q3 * r2 = s * u) (e2 : q3 * r1 - q1 * r3 = s * v) (e3 : q1 * r2 - q2 * r1 = s * w) : On X Y Z p u v w := by
  obtain ⟨a, a0, x1, y1, z1⟩ := hq; obtain ⟨b, b0, x2, y2, z2⟩ := hr
  have n := H.ne q r qr
  have d1 := H.dot p q pq; have d2 := H.dot p r pr
  have np := H.ne p q pq.1
  rw [x1, y1, z1] at d1 n np; rw [x2, y2, z2] at d2 n
  have d1' : X p * q1 + Y p * q2 + Z p * q3 = 0 := (mul_eq_zero.1 (by linear_combination d1 : a * (X p * q1 + Y p * q2 + Z p * q3) = 0)).resolve_left a0
  have d2' : X p * r1 + Y p * r2 + Z p * r3 = 0 := (mul_eq_zero.1 (by linear_combination d2 : b * (X p * r1 + Y p * r2 + Z p * r3) = 0)).resolve_left b0
  -- the cross product `(k1, k2, k3)` is not zero
  have s0 : s * u ≠ 0 ∨ s * v ≠ 0 ∨ s * w ≠ 0 := by
    by_contra k; push Not at k
    exact n ⟨by linear_combination a * b * (e1 + k.1), by linear_combination a * b * (e2 + k.2.1), by linear_combination a * b * (e3 + k.2.2)⟩
  have m1 : Y p * (s * w) = Z p * (s * v) := by rw [← e2, ← e3]; linear_combination -r1 * d1' + q1 * d2'
  have m2 : Z p * (s * u) = X p * (s * w) := by rw [← e1, ← e3]; linear_combination -r2 * d1' + q2 * d2'
  have m3 : X p * (s * v) = Y p * (s * u) := by rw [← e1, ← e2]; linear_combination -r3 * d1' + q3 * d2'
  have p0 : ¬ (X p = 0 ∧ Y p = 0 ∧ Z p = 0) := fun ⟨k1, k2, k3⟩ => np ⟨by rw [k2, k3]; ring, by rw [k1, k3]; ring, by rw [k1, k2]; ring⟩
  have fin : ∀ t : ℝ, X p = t * (s * u) → Y p = t * (s * v) → Z p = t * (s * w) → On X Y Z p u v w := fun t h1 h2 h3 => by
    refine ⟨t * s, fun k => p0 ⟨?_, ?_, ?_⟩, by rw [h1]; ring, by rw [h2]; ring, by rw [h3]; ring⟩
    · rw [h1]; linear_combination u * k
    · rw [h2]; linear_combination v * k
    · rw [h3]; linear_combination w * k
  rcases s0 with k | k | k
  · exact fin (X p / (s * u)) (div_mul_cancel₀ _ k).symm (by rw [div_mul_eq_mul_div, eq_div_iff k]; exact m3.symm) (by rw [div_mul_eq_mul_div, eq_div_iff k]; exact m2)
  · exact fin (Y p / (s * v)) (by rw [div_mul_eq_mul_div, eq_div_iff k]; exact m3) (div_mul_cancel₀ _ k).symm (by rw [div_mul_eq_mul_div, eq_div_iff k]; exact m1.symm)
  · exact fin (Z p / (s * w)) (by rw [div_mul_eq_mul_div, eq_div_iff k]; exact m2.symm) (by rw [div_mul_eq_mul_div, eq_div_iff k]; exact m1) (div_mul_cancel₀ _ k).symm

theorem On.ne_zero {p q : Label} {a b c a' b' c' : ℝ} (hp : On X Y Z p a b c) (hq : On X Y Z q a' b' c') (e : ℝ) (h : a * a' + b * b' + c * c' = e) (e0 : e ≠ 0) :
    X p * X q + Y p * Y q + Z p * Z q ≠ 0 := by
  obtain ⟨r, r0, x1, y1, z1⟩ := hp; obtain ⟨s, s0, x2, y2, z2⟩ := hq
  rw [x1, y1, z1, x2, y2, z2, show r * a * (s * a') + r * b * (s * b') + r * c * (s * c') = r * s * (a * a' + b * b' + c * c') by ring, h]
  exact mul_ne_zero (mul_ne_zero r0 s0) e0

theorem On.zero {p q : Label} {a b c a' b' c' : ℝ} (hp : On X Y Z p a b c) (hq : On X Y Z q a' b' c') (h : X p * X q + Y p * Y q + Z p * Z q = 0) : a * a' + b * b' + c * c' = 0 := by
  by_contra k; exact hp.ne_zero hq _ rfl k h

/-- The cubic equation of the pattern has no root `c ≤ a b`. -/
theorem d_pos {a b d : ℝ} (a0 : 0 < a) (b0 : 0 < b)
    (F : (1 + a ^ 2) * b * (b - a * d) * d + (1 + a ^ 2) ^ 2 * d ^ 3 + a * (1 + a ^ 2 + a * b * (a * b + d)) * (a + b * (a * b + d)) * d -
      b * (1 + a ^ 2 + a * b * (a * b + d)) * (a + b * (a * b + d)) = 0) : 0 < d := by
  by_contra k; push Not at k
  obtain ⟨e, rfl⟩ : ∃ e, d = -e := ⟨-d, by ring⟩
  have e0 : 0 ≤ e := by linarith
  have t : 0 < a ^ 3 * b + a * b ^ 3 + a * b + 2 * a ^ 3 * b ^ 3 := by positivity
  have t1 : 0 ≤ a ^ 4 * e + a ^ 2 * e + a ^ 4 * e ^ 3 + e ^ 3 := by positivity
  have t2 : 0 ≤ a ^ 2 * b ^ 2 * e * (a * b - e) ^ 2 := by positivity
  have t3 : 0 ≤ a ^ 2 * e * ((e - a * b / 2) ^ 2 + e ^ 2 + 7 / 4 * (a ^ 2 * b ^ 2)) := by positivity
  have t4 : 0 ≤ a * b ^ 3 * (a * b - e) ^ 2 := by positivity
  linarith

/-- The 21 pairs. -/
def pairs : List (Label × Label) := [((2, 1), (7, 0)), ((0, 1), (2, 0)), ((7, 0), (2, 0)), ((0, 2), (6, 0)), ((0, 2), (2, 0)), ((3, 0), (6, 1)), ((0, 2), (4, 0)), ((6, 2), (7, 0)), ((7, 0), (6, 1)), ((7, 0), (6, 0)), ((4, 2), (3, 0)), ((2, 1), (4, 2)), ((0, 1), (6, 1)), ((0, 2), (6, 1)), ((0, 2), (4, 1)), ((6, 2), (7, 1)), ((7, 1), (6, 1)), ((6, 1), (7, 2)), ((6, 2), (4, 2)), ((0, 2), (8, 2)), ((3, 0), (4, 1))]

/-- **The placement in coordinates**: the first base along the axes and the free coordinates positive. -/
theorem Placed.pairs_ne (H : Placed X Y Z) (g0 : X (2, 0) * X (4, 2) + Y (2, 0) * Y (4, 2) + Z (2, 0) * Z (4, 2) ≠ 0) (c0 : X (2, 0) * X (0, 0) + Y (2, 0) * Y (0, 0) + Z (2, 0) * Z (0, 0) ≠ 0)
    (h0 : On X Y Z (0, 0) 1 0 0) (h1 : On X Y Z (0, 1) 0 1 0) (h2 : On X Y Z (0, 2) 0 0 1) {a b d : ℝ} (a0 : 0 < a) (b0 : 0 < b)
    (h3 : On X Y Z (2, 1) 0 a 1) (h5 : On X Y Z (4, 2) b 0 1) (h9 : On X Y Z (2, 0) (a * b + d) (-1) a) : ∀ e ∈ pairs, X e.1 * X e.2 + Y e.1 * Y e.2 + Z e.1 * Z e.2 ≠ 0 := by
  have h4 := H.step (p := (6, 2)) h0 h3 (by decide) (by decide +kernel) (by decide +kernel) (0) (-1) (a) (1) (by ring) (by ring) (by ring)
  have h6 := H.step (p := (7, 0)) h1 h5 (by decide) (by decide +kernel) (by decide +kernel) (1) (0) (-b) (1) (by ring) (by ring) (by ring)
  have h10 := H.step (p := (4, 1)) h5 h9 (by decide) (by decide +kernel) (by decide +kernel) (1) (d) (-b) (1) (by ring) (by ring) (by ring)
  have h11 := H.step (p := (2, 2)) h3 h9 (by decide) (by decide +kernel) (by decide +kernel) ((1 + a ^ 2)) ((a * b + d)) ((-(a * (a * b + d)))) (1) (by ring) (by ring) (by ring)
  have h12 := H.step (p := (7, 1)) h6 h11 (by decide) (by decide +kernel) (by decide +kernel) ((b * (a * b + d))) ((-(b - a * d))) ((a * b + d)) (1) (by ring) (by ring) (by ring)
  have h15 := H.step (p := (4, 0)) h5 h10 (by decide) (by decide +kernel) (by decide +kernel) ((-d)) ((1 + b ^ 2)) ((b * d)) (1) (by ring) (by ring) (by ring)
  have h14 := H.step (p := (6, 1)) h4 h15 (by decide) (by decide +kernel) (by decide +kernel) ((a + b * (a * b + d))) ((a * d)) (d) ((-1)) (by ring) (by ring) (by ring)
  have h16 := H.step (p := (6, 0)) h4 h14 (by decide) (by decide +kernel) (by decide +kernel) (((1 + a ^ 2) * d)) ((-(a * (a + b * (a * b + d))))) ((-(a + b * (a * b + d)))) ((-1)) (by ring) (by ring) (by ring)
  have h13 := H.step (p := (5, 0)) h11 h12 (by decide) (by decide +kernel) (by decide +kernel) (((1 + a ^ 2) * (a * b + d) * d)) ((-((a * b + d) * (1 + a ^ 2 + a * b * (a * b + d))))) ((-((1 + a ^ 2) * (b - a * d) + b * (a * b + d) ^ 2))) (1) (by ring) (by ring) (by ring)
  have h7 := H.step (p := (5, 1)) h2 h13 (by decide) (by decide +kernel) (by decide +kernel) ((1 + a ^ 2 + a * b * (a * b + d))) (((1 + a ^ 2) * d)) (0) ((a * b + d)) (by ring) (by ring) (by ring)
  have h8 := H.step (p := (3, 0)) h2 h7 (by decide) (by decide +kernel) (by decide +kernel) ((-((1 + a ^ 2) * d))) ((1 + a ^ 2 + a * b * (a * b + d))) (0) (1) (by ring) (by ring) (by ring)
  have h17 := H.step (p := (3, 2)) h8 h16 (by decide) (by decide +kernel) (by decide +kernel) (((1 + a ^ 2 + a * b * (a * b + d)) * (a + b * (a * b + d)))) (((1 + a ^ 2) * d * (a + b * (a * b + d)))) (((1 + a ^ 2) * d)) ((-1)) (by ring) (by ring) (by ring)
  have h18 := H.step (p := (7, 2)) h6 h12 (by decide) (by decide +kernel) (by decide +kernel) ((-(b * (b - a * d)))) ((-((a * b + d) * (1 + b ^ 2)))) ((-(b - a * d))) (1) (by ring) (by ring) (by ring)
  have h21 := H.step (p := (8, 2)) h9 h10 (by decide) (by decide +kernel) (by decide +kernel) ((b - a * d)) ((a + b * (a * b + d))) ((1 + (a * b + d) * d)) (1) (by ring) (by ring) (by ring)
  have h22 := H.step (p := (8, 1)) h16 h17 (by decide) (by decide +kernel) (by decide +kernel) (((1 + a ^ 2) * d * (a + b * (a * b + d)) * (b * (a * b + d)))) ((-((1 + a ^ 2 + a * b * (a * b + d)) * (a + b * (a * b + d)) ^ 2 + (1 + a ^ 2) ^ 2 * d ^ 2))) (((a + b * (a * b + d)) * ((1 + a ^ 2) ^ 2 * d ^ 2 + a * (1 + a ^ 2 + a * b * (a * b + d)) * (a + b * (a * b + d))))) (1) (by ring) (by ring) (by ring)
  have g1 : (a + b * (a * b + d)) ≠ 0 := fun k => g0 (by
    obtain ⟨r, r0, x1, y1, z1⟩ := h9; obtain ⟨s, s0, x2, y2, z2⟩ := h5
    rw [x1, y1, z1, x2, y2, z2]; linear_combination r * s * k)
  have c1 : (a * b + d) ≠ 0 := fun k => c0 (by
    obtain ⟨r, r0, x1, y1, z1⟩ := h9; obtain ⟨s, s0, x2, y2, z2⟩ := h0
    rw [x1, y1, z1, x2, y2, z2]; linear_combination r * s * k)
  have last := h21.zero h22 (H.dot _ _ (by decide +kernel))
  have d0 : 0 < d := d_pos a0 b0 ((mul_eq_zero.1 ((mul_eq_zero.1 (by linear_combination last : (a + b * (a * b + d)) * ((a * b + d) * ((1 + a ^ 2) * b * (b - a * d) * d + (1 + a ^ 2) ^ 2 * d ^ 3 + a * (1 + a ^ 2 + a * b * (a * b + d)) * (a + b * (a * b + d)) * d -
      b * (1 + a ^ 2 + a * b * (a * b + d)) * (a + b * (a * b + d)))) = 0)).resolve_left g1)).resolve_left c1)
  intro e he
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h3.ne_zero h6 (-(b)) (by ring) (neg_ne_zero.2 (by positivity))
  · exact h1.ne_zero h9 (-(1)) (by ring) (neg_ne_zero.2 (by positivity))
  · exact h6.ne_zero h9 (d) (by ring) (by positivity)
  · exact h2.ne_zero h16 (-((a + b * (a * b + d)))) (by ring) (neg_ne_zero.2 (by positivity))
  · exact h2.ne_zero h9 (a) (by ring) (by positivity)
  · exact h8.ne_zero h14 (-((b * d * (a * b + d)))) (by ring) (neg_ne_zero.2 (by positivity))
  · exact h2.ne_zero h15 (b * d) (by ring) (by positivity)
  · exact h4.ne_zero h6 (-((a * b))) (by ring) (neg_ne_zero.2 (by positivity))
  · exact h6.ne_zero h14 (a * (1 + b ^ 2)) (by ring) (by positivity)
  · exact h6.ne_zero h16 ((1 + a ^ 2) * d + b * (a + b * (a * b + d))) (by ring) (by positivity)
  · exact h5.ne_zero h8 (-((b * (1 + a ^ 2) * d))) (by ring) (neg_ne_zero.2 (by positivity))
  · exact h3.ne_zero h5 (1) (by ring) (by positivity)
  · exact h1.ne_zero h14 (a * d) (by ring) (by positivity)
  · exact h2.ne_zero h14 (d) (by ring) (by positivity)
  · exact h2.ne_zero h10 (-(b)) (by ring) (neg_ne_zero.2 (by positivity))
  · exact h4.ne_zero h12 (b * (1 + a ^ 2)) (by ring) (by positivity)
  · exact h12.ne_zero h14 (b ^ 2 * (a * b + d) ^ 2 + a ^ 2 * b ^ 2 + a ^ 2 * d ^ 2 + (a * b + d) * d) (by ring) (by positivity)
  · exact h14.ne_zero h18 (-((b * (a * b + d) * (1 + b ^ 2)))) (by ring) (neg_ne_zero.2 (by positivity))
  · exact h4.ne_zero h5 (a) (by ring) (by positivity)
  · exact h2.ne_zero h21 (1 + (a * b + d) * d) (by ring) (by positivity)
  · exact h8.ne_zero h10 (a * b * (a * b + d) * d) (by ring) (by positivity)

/-! ### From rays to coordinates -/

theorem joined_two : ∀ p q : Label, p ≠ q → ¬ Joined p q → (∃ r, Joined p r ∧ Joined r q) → ∃ r s, Joined p r ∧ Joined p s ∧ Joined r s ∧ Joined r q ∧ s ≠ q := by decide +kernel
set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
/-- **The nine turns** leave 21 pairs of rays without a common neighbour. -/
theorem turns : ∀ p q : Label, p ≠ q → ¬ Joined p q → ¬ (∃ r, Joined p r ∧ Joined r q) → ∃ k : Fin 9, ∃ e ∈ pairs, ((e.1.1 + k, e.1.2) = p ∧ (e.2.1 + k, e.2.2) = q) ∨ ((e.1.1 + k, e.1.2) = q ∧ (e.2.1 + k, e.2.2) = p) := by
  decide +kernel
theorem joined_turn : ∀ (k : Fin 9) (p q : Label), Joined p q → Joined (p.1 + k, p.2) (q.1 + k, q.2) := by decide +kernel

variable {V : Type} {x : V → E}

/-- Two rays with a common neighbour are not at a right angle. -/
theorem two_apart (sq : NoSquare (orthGraph x)) {f : Label → V} (inj : Function.Injective f) (h : ∀ p q, Joined p q → (orthGraph x).Adj (f p) (f q)) {p q : Label} (pq : p ≠ q) (n : ¬ Joined p q)
    (r : ∃ r, Joined p r ∧ Joined r q) : ¬ (orthGraph x).Adj (f p) (f q) := fun a => by
  obtain ⟨r, s, pr, ps, rs, rq, sq'⟩ := joined_two p q pq n r
  exact sq' (inj (sq (f p) (f r) (f s) (f q) (h p r pr).1 (h p s ps) (h r s rs) a (h r q rq)))

/-- Signs and scale: from three axes to `Placed.pairs_ne`. -/
theorem Placed.pairs_ne' (H : Placed X Y Z) (g0 : X (2, 0) * X (4, 2) + Y (2, 0) * Y (4, 2) + Z (2, 0) * Z (4, 2) ≠ 0) (c0 : X (2, 0) * X (0, 0) + Y (2, 0) * Y (0, 0) + Z (2, 0) * Z (0, 0) ≠ 0)
    (h0 : On X Y Z (0, 0) 1 0 0) (h1 : On X Y Z (0, 1) 0 1 0) (h2 : On X Y Z (0, 2) 0 0 1) : ∀ e ∈ pairs, X e.1 * X e.2 + Y e.1 * Y e.2 + Z e.1 * Z e.2 ≠ 0 := by
  obtain ⟨r0, r0', x0, y0, z0⟩ := h0; obtain ⟨r1, r1', x1, y1, z1⟩ := h1; obtain ⟨r2, r2', x2, y2, z2⟩ := h2
  simp only [mul_one, mul_zero] at x0 y0 z0 x1 y1 z1 x2 y2 z2
  have x3 : X (2, 1) = 0 := by have := H.dot (2, 1) (0, 0) (by decide +kernel); rw [x0, y0, z0] at this; simpa [r0'] using this
  have y5 : Y (4, 2) = 0 := by have := H.dot (4, 2) (0, 1) (by decide +kernel); rw [x1, y1, z1] at this; simpa [r1'] using this
  have y3 : Y (2, 1) ≠ 0 := fun k => H.ne (2, 1) (0, 2) (by decide) (by rw [x3, k, x2, y2]; simp)
  have z3 : Z (2, 1) ≠ 0 := fun k => H.ne (2, 1) (0, 1) (by decide) (by rw [x3, k, x1, z1]; simp)
  have x5 : X (4, 2) ≠ 0 := fun k => H.ne (4, 2) (0, 2) (by decide) (by rw [y5, k, x2, y2]; simp)
  have z5 : Z (4, 2) ≠ 0 := fun k => H.ne (4, 2) (0, 0) (by decide) (by rw [y5, k, z0, y0]; simp)
  have p9 := H.dot (2, 0) (2, 1) (by decide +kernel)
  rw [x3, mul_zero, zero_add] at p9
  have y9 : Y (2, 0) ≠ 0 := fun k => H.ne (2, 0) (0, 0) (by decide) (by
    have : Z (2, 0) = 0 := by rw [k] at p9; simpa [z3] using p9
    rw [k, this, y0, z0]; simp)
  -- the signs
  obtain ⟨s, s1, sa⟩ : ∃ s : ℝ, s * s = 1 ∧ 0 < s * (Y (2, 1) / Z (2, 1)) := by
    rcases lt_or_gt_of_ne (div_ne_zero y3 z3) with k | k
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  obtain ⟨t, t1, tb⟩ : ∃ t : ℝ, t * t = 1 ∧ 0 < t * (X (4, 2) / Z (4, 2)) := by
    rcases lt_or_gt_of_ne (div_ne_zero x5 z5) with k | k
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have s0 : s ≠ 0 := fun k => by rw [k] at s1; norm_num at s1
  have t0 : t ≠ 0 := fun k => by rw [k] at t1; norm_num at t1
  have same : ∀ p q, t * X p * (t * X q) + s * Y p * (s * Y q) + Z p * Z q = X p * X q + Y p * Y q + Z p * Z q := fun p q => by
    linear_combination (X p * X q) * t1 + (Y p * Y q) * s1
  have H' : Placed (fun p => t * X p) (fun p => s * Y p) Z := ⟨fun p q pq ⟨k1, k2, k3⟩ => H.ne p q pq
    ⟨(mul_eq_zero.1 (by linear_combination k1 : s * _ = 0)).resolve_left s0, (mul_eq_zero.1 (by linear_combination k2 : t * _ = 0)).resolve_left t0,
      (mul_eq_zero.1 (by linear_combination k3 : (s * t) * _ = 0)).resolve_left (mul_ne_zero s0 t0)⟩, fun p q pq => (same p q).trans (H.dot p q pq)⟩
  have z9 : Z (2, 0) = -(Y (2, 0)) * (Y (2, 1) / Z (2, 1)) := by field_simp; linear_combination p9
  have := H'.pairs_ne (by rw [same]; exact g0) (by rw [same]; exact c0) ⟨t * r0, mul_ne_zero t0 r0', by simp only [x0]; ring, by simp only [y0]; ring, by rw [z0]; ring⟩
    ⟨s * r1, mul_ne_zero s0 r1', by simp only [x1]; ring, by simp only [y1]; ring, by rw [z1]; ring⟩ ⟨r2, r2', by simp only [x2]; ring, by simp only [y2]; ring, by rw [z2]; ring⟩ sa tb
    ⟨Z (2, 1), z3, by simp only [x3]; ring, by field_simp, by ring⟩ ⟨Z (4, 2), z5, by field_simp, by simp only [y5]; ring, by ring⟩
    (d := -(s * t * X (2, 0) / Y (2, 0)) - s * (Y (2, 1) / Z (2, 1)) * (t * (X (4, 2) / Z (4, 2))))
    ⟨-(s * Y (2, 0)), neg_ne_zero.2 (mul_ne_zero s0 y9), by
      rw [add_sub_cancel]; have : s ^ 2 = 1 := by rw [sq, s1]
      field_simp; linear_combination (-(X (2, 0))) * this, by ring, by rw [z9]; linear_combination (Y (2, 0) * (Y (2, 1) / Z (2, 1))) * s1⟩
  intro e he
  rw [← same]; exact this e he

/-- The coordinates of unit rays along the first base. -/
theorem placed_pairs {f : Label → V} (inj : Function.Injective f) (one : ∀ v, ‖x v‖ = 1) (lines : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (h : ∀ p q, Joined p q → ⟪x (f p), x (f q)⟫_ℝ = 0) :
    ∀ e ∈ pairs, ⟪x (f e.1), x (f e.2)⟫_ℝ ≠ 0 := by
  have ss : ∀ v, ⟪x v, x v⟫_ℝ = 1 := fun v => by rw [real_inner_self_eq_norm_sq, one, one_pow]
  have n0 : ∀ v, x v ≠ 0 := fun v e => by have := one v; rw [e, norm_zero] at this; exact zero_ne_one this
  have adj : ∀ p q, Joined p q → (orthGraph x).Adj (f p) (f q) := fun p q pq => ⟨fun e => pq.1 (inj e), h p q pq⟩
  have o1 := h (0, 0) (0, 1) (by decide +kernel); have o2 := h (0, 0) (0, 2) (by decide +kernel); have o3 := h (0, 1) (0, 2) (by decide +kernel)
  let X : Label → ℝ := fun p => ⟪x (f p), x (f (0, 0))⟫_ℝ
  let Y : Label → ℝ := fun p => ⟪x (f p), x (f (0, 1))⟫_ℝ
  let Z : Label → ℝ := fun p => ⟪x (f p), x (f (0, 2))⟫_ℝ
  have co : ∀ p q, ⟪x (f p), x (f q)⟫_ℝ = X p * X q + Y p * Y q + Z p * Z q := fun p q => by
    have := OneFailure.parseval (n0 (f (0, 0))) (n0 (f (0, 1))) (n0 (f (0, 2))) o1 o2 o3 (x (f p)) (x (f q))
    rw [ss, ss, ss, div_one, div_one, div_one, real_inner_comm (x (f q)) (x (f (0, 0))), real_inner_comm (x (f q)) (x (f (0, 1))), real_inner_comm (x (f q)) (x (f (0, 2)))] at this
    exact this
  have H : Placed X Y Z := by
    refine ⟨fun p q pq ⟨k1, k2, k3⟩ => ?_, fun p q pq => by rw [← co]; exact h p q pq⟩
    have pp := (co p p).symm.trans (ss _); have qq := (co q q).symm.trans (ss _)
    have lag : ⟪x (f p), x (f q)⟫_ℝ ^ 2 = 1 := by
      rw [co]
      linear_combination (X q * X q + Y q * Y q + Z q * Z q) * pp + qq - (Y p * Z q - Z p * Y q) * k1 - (Z p * X q - X p * Z q) * k2 - (X p * Y q - Y p * X q) * k3
    refine lines (f p) (f q) (fun e => pq (inj e)) ⟪x (f p), x (f q)⟫_ℝ (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_))
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, ss, ss, real_inner_comm (x (f p)) (x (f q))]
    linear_combination -lag
  have ap : ∀ p q, p ≠ q → ¬ Joined p q → (∃ r, Joined p r ∧ Joined r q) → X p * X q + Y p * Y q + Z p * Z q ≠ 0 := fun p q pq n r k =>
    two_apart (noSquare n0 lines) inj adj pq n r ⟨fun e => pq (inj e), (co p q).trans k⟩
  intro e he
  rw [co]
  refine H.pairs_ne' (ap _ _ (by decide) (by decide +kernel) (by decide +kernel)) (ap _ _ (by decide) (by decide +kernel) (by decide +kernel)) ⟨1, one_ne_zero, ?_, ?_, ?_⟩ ⟨1, one_ne_zero, ?_, ?_, ?_⟩ ⟨1, one_ne_zero, ?_, ?_, ?_⟩ e he
  · exact (ss _).trans (one_mul 1).symm
  · simpa using o1
  · simpa using o2
  · simpa using (real_inner_comm _ _).trans o1
  · exact (ss _).trans (one_mul 1).symm
  · simpa using o3
  · simpa using (real_inner_comm _ _).trans o2
  · simpa using (real_inner_comm _ _).trans o3
  · exact (ss _).trans (one_mul 1).symm

/-- **057zzan, section 3.** -/
theorem noFurther : NoFurther := fun V _ x f hx inj h p q => by
  obtain ⟨y, y1, y2, e⟩ := exists_unit hx
  have adj : ∀ p q, Joined p q → (orthGraph x).Adj (f p) (f q) := fun p q pq => ⟨fun e => pq.1 (inj e), h p q pq⟩
  refine ⟨fun a => ?_, adj p q⟩
  by_contra n
  have pq : p ≠ q := fun e => a.1 (by rw [e])
  by_cases r : ∃ r, Joined p r ∧ Joined r q
  · exact two_apart (noSquare hx.1 hx.2) inj adj pq n r a
  · obtain ⟨k, c, hc, d⟩ := turns p q pq n r
    have := placed_pairs (x := y) (f := fun p => f (p.1 + k, p.2)) (fun u v uv => by
      have := inj uv; rw [Prod.mk.injEq] at this; exact Prod.ext (add_right_cancel this.1) this.2) y1 y2.2 (fun u v uv => by
      have := adj _ _ (joined_turn k u v uv); rw [← e] at this; exact this.2) c hc
    rw [← e] at a
    rcases d with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · exact this (by simp only [d1, d2]; exact a.2)
    · exact this (by simp only [d1, d2]; exact a.symm.2)

end EvenBases
