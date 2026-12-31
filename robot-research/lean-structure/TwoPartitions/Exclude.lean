import TwoPartitions.Statement
import EvenBases.Star

/-!
# Candidates without a placement (057zzas, section 2; 057zzau, section 4)

READ THIS.  `excluded`: the candidates 1, 2, 4 have no real placement; `lastExcluded`: nor has the last candidate of 057zzau.  Further right angles are allowed.  No computer result is assumed; the chains
of cross products are written by search/gen_exclude.py and checked by `ring`.
As in the text, but each cross product is divided by its common factors (`Placed.step`; the factor `s` is not zero, since different rays are not parallel), and the last right angle is another one.
-/

open scoped InnerProductSpace
open TriangleRules
open SevenAndThree (RealRays)

namespace TwoPartitions

/-- Coordinates of 30 rays with the right angles `R`. -/
structure Placed (R : Fin 30 → Fin 30 → Prop) (X Y Z : Fin 30 → ℝ) : Prop where
  ne : ∀ p q, p ≠ q → ¬ (Y p * Z q - Z p * Y q = 0 ∧ Z p * X q - X p * Z q = 0 ∧ X p * Y q - Y p * X q = 0)
  dot : ∀ p q, R p q → X p * X q + Y p * Y q + Z p * Z q = 0

/-- The ray `p` is on the line of `(u, v, w)`. -/
def On (X Y Z : Fin 30 → ℝ) (p : Fin 30) (u v w : ℝ) : Prop := ∃ r : ℝ, r ≠ 0 ∧ X p = r * u ∧ Y p = r * v ∧ Z p = r * w

variable {X Y Z : Fin 30 → ℝ} {R : Fin 30 → Fin 30 → Prop}

/-- A ray at right angles to two known rays is on the line of the cross product; the common factor `s` is not zero. -/
theorem Placed.step (H : Placed R X Y Z) {p q r : Fin 30} {q1 q2 q3 r1 r2 r3 : ℝ} (hq : On X Y Z q q1 q2 q3) (hr : On X Y Z r r1 r2 r3) (qr : q ≠ r) (pq : p ≠ q ∧ R p q) (pr : R p r) (u v w s : ℝ)
    (e1 : q2 * r3 - q3 * r2 = s * u) (e2 : q3 * r1 - q1 * r3 = s * v) (e3 : q1 * r2 - q2 * r1 = s * w) : On X Y Z p u v w ∧ s ≠ 0 := by
  obtain ⟨a, a0, x1, y1, z1⟩ := hq; obtain ⟨b, b0, x2, y2, z2⟩ := hr
  have n := H.ne q r qr
  have d1 := H.dot p q pq.2; have d2 := H.dot p r pr
  have np := H.ne p q pq.1
  rw [x1, y1, z1] at d1 n np; rw [x2, y2, z2] at d2 n
  have d1' : X p * q1 + Y p * q2 + Z p * q3 = 0 := (mul_eq_zero.1 (by linear_combination d1 : a * (X p * q1 + Y p * q2 + Z p * q3) = 0)).resolve_left a0
  have d2' : X p * r1 + Y p * r2 + Z p * r3 = 0 := (mul_eq_zero.1 (by linear_combination d2 : b * (X p * r1 + Y p * r2 + Z p * r3) = 0)).resolve_left b0
  have s0 : s * u ≠ 0 ∨ s * v ≠ 0 ∨ s * w ≠ 0 := by
    by_contra k; push Not at k
    exact n ⟨by linear_combination a * b * (e1 + k.1), by linear_combination a * b * (e2 + k.2.1), by linear_combination a * b * (e3 + k.2.2)⟩
  refine ⟨?_, fun k => by simp [k] at s0⟩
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

theorem On.zero {p q : Fin 30} {a b c a' b' c' : ℝ} (hp : On X Y Z p a b c) (hq : On X Y Z q a' b' c') (h : X p * X q + Y p * Y q + Z p * Z q = 0) : a * a' + b * b' + c * c' = 0 := by
  obtain ⟨r, r0, x1, y1, z1⟩ := hp; obtain ⟨s, s0, x2, y2, z2⟩ := hq
  rw [x1, y1, z1, x2, y2, z2] at h
  exact (mul_eq_zero.1 (by linear_combination h : r * s * (a * a' + b * b' + c * c') = 0)).resolve_left (mul_ne_zero r0 s0)

theorem On.cross_zero {p q : Fin 30} {a b c a' b' c' : ℝ} (hp : On X Y Z p a b c) (hq : On X Y Z q a' b' c') (h1 : b * c' - c * b' = 0) (h2 : c * a' - a * c' = 0) (h3 : a * b' - b * a' = 0) :
    Y p * Z q - Z p * Y q = 0 ∧ Z p * X q - X p * Z q = 0 ∧ X p * Y q - Y p * X q = 0 := by
  obtain ⟨r, r0, x1, y1, z1⟩ := hp; obtain ⟨s, s0, x2, y2, z2⟩ := hq
  rw [x1, y1, z1, x2, y2, z2]
  exact ⟨by linear_combination r * s * h1, by linear_combination r * s * h2, by linear_combination r * s * h3⟩

/-- The specified right angles of a candidate. -/
def Edge (k : Fin 6) (p q : Fin 30) : Prop := ∃ s i a b, a ≠ b ∧ six k s i a = p ∧ six k s i b = q
instance (k : Fin 6) : DecidableRel (Edge k) := fun p q => inferInstanceAs (Decidable (∃ s i a b, a ≠ b ∧ six k s i a = p ∧ six k s i b = q))
def EdgeLast (p q : Fin 30) : Prop := ∃ i a b, a ≠ b ∧ lastOne i a = p ∧ lastOne i b = q
instance : DecidableRel EdgeLast := fun p q => inferInstanceAs (Decidable (∃ i a b, a ≠ b ∧ lastOne i a = p ∧ lastOne i b = q))

/-- `Q` of the text. -/
def quad (a b c : ℝ) : ℝ := (a ^ 2 * b - a * c + b) ^ 2 + a ^ 2 + b ^ 2 * c ^ 2 + c ^ 2

set_option maxHeartbeats 2000000

theorem one {X Y Z : Fin 30 → ℝ} (H : Placed (Edge 0) X Y Z) {a b c : ℝ} (a0 : 0 < a) (b0 : 0 < b) (h0 : On X Y Z 0 1 0 0) (h1 : On X Y Z 1 0 1 0) (h3 : On X Y Z 3 0 a 1) (h5 : On X Y Z 5 b 0 1)
    (h9 : On X Y Z 9 c (-1) a) : False := by
  obtain ⟨h2, s2⟩ := H.step (p := 2) h0 h1 (by decide) (by decide +kernel) (by decide +kernel) (0) (0) (1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h4, s4⟩ := H.step (p := 4) h0 h3 (by decide) (by decide +kernel) (by decide +kernel) (0) (-1) (a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h6, s6⟩ := H.step (p := 6) h1 h5 (by decide) (by decide +kernel) (by decide +kernel) (1) (0) (-b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h10, s10⟩ := H.step (p := 10) h5 h9 (by decide) (by decide +kernel) (by decide +kernel) (1) (-a * b + c) (-b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h12, s12⟩ := H.step (p := 12) h3 h9 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 2 + 1) (c) (-a * c) (1) (by ring) (by ring) (by ring)
  obtain ⟨h13, s13⟩ := H.step (p := 13) h6 h12 (by decide) (by decide +kernel) (by decide +kernel) (b * c) (-a ^ 2 * b + a * c - b) (c) (1) (by ring) (by ring) (by ring)
  obtain ⟨h15, s15⟩ := H.step (p := 15) h5 h10 (by decide) (by decide +kernel) (by decide +kernel) (a * b - c) (b ^ 2 + 1) (-a * b ^ 2 + b * c) (1) (by ring) (by ring) (by ring)
  obtain ⟨h14, s14⟩ := H.step (p := 14) h4 h15 (by decide) (by decide +kernel) (by decide +kernel) (-b * c - a) (a ^ 2 * b - a * c) (a * b - c) (1) (by ring) (by ring) (by ring)
  obtain ⟨h11, s11⟩ := H.step (p := 11) h9 h10 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 2 * b - a * c + b) (b * c + a) (-a * b * c + c ^ 2 + 1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h7, s7⟩ := H.step (p := 7) h2 h11 (by decide) (by decide +kernel) (by decide +kernel) (-b * c - a) (a ^ 2 * b - a * c + b) (0) (1) (by ring) (by ring) (by ring)
  obtain ⟨h8, s8⟩ := H.step (p := 8) h2 h7 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 2 * b + a * c - b) (-b * c - a) (0) (1) (by ring) (by ring) (by ring)
  obtain ⟨h16, s16⟩ := H.step (p := 16) h4 h14 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 3 * b + a ^ 2 * c - a * b + c) (-a * b * c - a ^ 2) (-b * c - a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h17, s17⟩ := H.step (p := 17) h8 h16 (by decide) (by decide +kernel) (by decide +kernel) (b * c + a) (-a ^ 2 * b + a * c - b) (c) ((a + b * c)) (by ring) (by ring) (by ring)
  obtain ⟨h18, s18⟩ := H.step (p := 18) h6 h13 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 2 * b ^ 2 + a * b * c - b ^ 2) (-b ^ 2 * c - c) (-a ^ 2 * b + a * c - b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h24, s24⟩ := H.step (p := 24) h14 h15 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 3 * b ^ 3 + 2 * a ^ 2 * b ^ 2 * c - a * b * c ^ 2 - a * b ^ 3 + b ^ 2 * c - a * b + c) (-a * b ^ 3 * c + b ^ 2 * c ^ 2 - a * b * c + c ^ 2) (-a ^ 3 * b ^ 2 - b ^ 3 * c + 2 * a ^ 2 * b * c - a * c ^ 2 - a * b ^ 2 - b * c - a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h25, s25⟩ := H.step (p := 25) h18 h24 (by decide) (by decide +kernel) (by decide +kernel) (b ^ 3 * c + 2 * b * c + a) (-a ^ 2 * b ^ 3 + a * b ^ 2 * c - b ^ 3 - a ^ 2 * b + a * c - b) (-a * b + c) (c * (b ^ 2 + 1)) (by ring) (by ring) (by ring)
  obtain ⟨h27, s27⟩ := H.step (p := 27) h16 h17 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 2 * b ^ 2 * c - a ^ 3 * b - b ^ 2 * c - a * b) (a ^ 3 * b * c - b ^ 2 * c ^ 2 - a ^ 2 * c ^ 2 - a * b * c - c ^ 2 - a ^ 2) (a ^ 5 * b ^ 2 - 2 * a ^ 4 * b * c + a * b ^ 2 * c ^ 2 + a ^ 3 * c ^ 2 + 2 * a ^ 3 * b ^ 2 - a ^ 2 * b * c + a * c ^ 2 + a * b ^ 2 + a ^ 3 - b * c) (1) (by ring) (by ring) (by ring)
  obtain ⟨h28, s28⟩ := H.step (p := 28) h18 h25 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 4 * b ^ 2 + 2 * a ^ 3 * b * c - a ^ 2 * c ^ 2 - 2 * a ^ 2 * b ^ 2 + 3 * a * b * c - c ^ 2 - b ^ 2) (-a ^ 2 * b ^ 2 * c + a * b * c ^ 2 - a ^ 3 * b - b ^ 2 * c + a ^ 2 * c - a * b) (a ^ 4 * b ^ 3 - 2 * a ^ 3 * b ^ 2 * c + b ^ 3 * c ^ 2 + a ^ 2 * b * c ^ 2 + 2 * a ^ 2 * b ^ 3 - 2 * a * b ^ 2 * c + 2 * b * c ^ 2 + b ^ 3 + a * c) ((b ^ 2 + 1)) (by ring) (by ring) (by ring)
  have last := h27.zero h28 (H.dot 27 28 (by decide +kernel))
  have c0 : c ≠ 0 := fun k => H.ne 9 4 (by decide) (h9.cross_zero h4 (by ring) (by rw [k]; ring) (by rw [k]; ring))
  have f0 : a ^ 8 * b ^ 4 - 4 * a ^ 7 * b ^ 3 * c + 2 * a ^ 4 * b ^ 4 * c ^ 2 + 6 * a ^ 6 * b ^ 2 * c ^ 2 + 4 * a ^ 6 * b ^ 4 - 4 * a ^ 3 * b ^ 3 * c ^ 3 - 4 * a ^ 5 * b * c ^ 3 - 10 * a ^ 5 * b ^ 3 * c + b ^ 4 * c ^ 4 + 2 * a ^ 2 * b ^ 2 * c ^ 4 + 4 * a ^ 2 * b ^ 4 * c ^ 2 + a ^ 4 * c ^ 4 + 10 * a ^ 4 * b ^ 2 * c ^ 2 + 6 * a ^ 4 * b ^ 4 + 2 * a ^ 6 * b ^ 2 - 2 * a * b ^ 3 * c ^ 3 - 6 * a ^ 3 * b * c ^ 3 - 8 * a ^ 3 * b ^ 3 * c - 4 * a ^ 5 * b * c + 2 * b ^ 2 * c ^ 4 + 2 * b ^ 4 * c ^ 2 + 2 * a ^ 2 * c ^ 4 + 9 * a ^ 2 * b ^ 2 * c ^ 2 + 4 * a ^ 2 * b ^ 4 + 2 * a ^ 4 * c ^ 2 + 5 * a ^ 4 * b ^ 2 - 2 * a * b * c ^ 3 - 2 * a * b ^ 3 * c - 4 * a ^ 3 * b * c + c ^ 4 + 4 * b ^ 2 * c ^ 2 + b ^ 4 + 3 * a ^ 2 * c ^ 2 + 4 * a ^ 2 * b ^ 2 + a ^ 4 + c ^ 2 + b ^ 2 + a ^ 2 = 0 := (mul_eq_zero.1 (by linear_combination last : (a * b) * (a ^ 8 * b ^ 4 - 4 * a ^ 7 * b ^ 3 * c + 2 * a ^ 4 * b ^ 4 * c ^ 2 + 6 * a ^ 6 * b ^ 2 * c ^ 2 + 4 * a ^ 6 * b ^ 4 - 4 * a ^ 3 * b ^ 3 * c ^ 3 - 4 * a ^ 5 * b * c ^ 3 - 10 * a ^ 5 * b ^ 3 * c + b ^ 4 * c ^ 4 + 2 * a ^ 2 * b ^ 2 * c ^ 4 + 4 * a ^ 2 * b ^ 4 * c ^ 2 + a ^ 4 * c ^ 4 + 10 * a ^ 4 * b ^ 2 * c ^ 2 + 6 * a ^ 4 * b ^ 4 + 2 * a ^ 6 * b ^ 2 - 2 * a * b ^ 3 * c ^ 3 - 6 * a ^ 3 * b * c ^ 3 - 8 * a ^ 3 * b ^ 3 * c - 4 * a ^ 5 * b * c + 2 * b ^ 2 * c ^ 4 + 2 * b ^ 4 * c ^ 2 + 2 * a ^ 2 * c ^ 4 + 9 * a ^ 2 * b ^ 2 * c ^ 2 + 4 * a ^ 2 * b ^ 4 + 2 * a ^ 4 * c ^ 2 + 5 * a ^ 4 * b ^ 2 - 2 * a * b * c ^ 3 - 2 * a * b ^ 3 * c - 4 * a ^ 3 * b * c + c ^ 4 + 4 * b ^ 2 * c ^ 2 + b ^ 4 + 3 * a ^ 2 * c ^ 2 + 4 * a ^ 2 * b ^ 2 + a ^ 4 + c ^ 2 + b ^ 2 + a ^ 2) = 0)).resolve_left (mul_pos a0 b0).ne'
  rcases lt_or_gt_of_ne c0 with k | k
  · obtain ⟨t, rfl⟩ : ∃ t, c = -t := ⟨-c, by ring⟩
    have t0 : 0 < t := by linarith
    have : 0 < a ^ 8 * b ^ 4 + 4 * a ^ 7 * b ^ 3 * t + 2 * a ^ 4 * b ^ 4 * t ^ 2 + 6 * a ^ 6 * b ^ 2 * t ^ 2 + 4 * a ^ 6 * b ^ 4 + 4 * a ^ 3 * b ^ 3 * t ^ 3 + 4 * a ^ 5 * b * t ^ 3 + 10 * a ^ 5 * b ^ 3 * t + b ^ 4 * t ^ 4 + 2 * a ^ 2 * b ^ 2 * t ^ 4 + 4 * a ^ 2 * b ^ 4 * t ^ 2 + a ^ 4 * t ^ 4 + 10 * a ^ 4 * b ^ 2 * t ^ 2 + 6 * a ^ 4 * b ^ 4 + 2 * a ^ 6 * b ^ 2 + 2 * a * b ^ 3 * t ^ 3 + 6 * a ^ 3 * b * t ^ 3 + 8 * a ^ 3 * b ^ 3 * t + 4 * a ^ 5 * b * t + 2 * b ^ 2 * t ^ 4 + 2 * b ^ 4 * t ^ 2 + 2 * a ^ 2 * t ^ 4 + 9 * a ^ 2 * b ^ 2 * t ^ 2 + 4 * a ^ 2 * b ^ 4 + 2 * a ^ 4 * t ^ 2 + 5 * a ^ 4 * b ^ 2 + 2 * a * b * t ^ 3 + 2 * a * b ^ 3 * t + 4 * a ^ 3 * b * t + t ^ 4 + 4 * b ^ 2 * t ^ 2 + b ^ 4 + 3 * a ^ 2 * t ^ 2 + 4 * a ^ 2 * b ^ 2 + a ^ 4 + t ^ 2 + b ^ 2 + a ^ 2 := by positivity
    linarith
  rcases lt_or_ge c (a * b) with l | l
  · obtain ⟨t, t0, e⟩ : ∃ t, 0 < t ∧ c * (1 + t) = a * b * t := ⟨c / (a * b - c), div_pos k (sub_pos.2 l), by have := (sub_pos.2 l).ne'; field_simp; ring⟩
    have e' : c = a * b * t / (1 + t) := by rw [eq_div_iff (by positivity)]; exact e
    have : 0 < a ^ 4 * b ^ 8 * t ^ 4 + 4 * a ^ 4 * b ^ 6 * t ^ 4 + 2 * a ^ 6 * b ^ 6 * t ^ 2 + 6 * a ^ 4 * b ^ 6 * t ^ 3 + 2 * a ^ 2 * b ^ 6 * t ^ 4 + 6 * a ^ 4 * b ^ 4 * t ^ 4 + 4 * a ^ 4 * b ^ 6 * t ^ 2 + 4 * a ^ 6 * b ^ 4 * t ^ 2 + a ^ 8 * b ^ 4 + 4 * a ^ 2 * b ^ 6 * t ^ 3 + 16 * a ^ 4 * b ^ 4 * t ^ 3 + 6 * a ^ 6 * b ^ 4 * t + 6 * a ^ 2 * b ^ 4 * t ^ 4 + 2 * a ^ 2 * b ^ 6 * t ^ 2 + 4 * a ^ 4 * b ^ 2 * t ^ 4 + 21 * a ^ 4 * b ^ 4 * t ^ 2 + 2 * a ^ 6 * b ^ 2 * t ^ 2 + 4 * a ^ 6 * b ^ 4 + 18 * a ^ 2 * b ^ 4 * t ^ 3 + 14 * a ^ 4 * b ^ 2 * t ^ 3 + 16 * a ^ 4 * b ^ 4 * t + 4 * a ^ 6 * b ^ 2 * t + b ^ 4 * t ^ 4 + 5 * a ^ 2 * b ^ 2 * t ^ 4 + 22 * a ^ 2 * b ^ 4 * t ^ 2 + a ^ 4 * t ^ 4 + 21 * a ^ 4 * b ^ 2 * t ^ 2 + 6 * a ^ 4 * b ^ 4 + 2 * a ^ 6 * b ^ 2 + 4 * b ^ 4 * t ^ 3 + 18 * a ^ 2 * b ^ 2 * t ^ 3 + 14 * a ^ 2 * b ^ 4 * t + 4 * a ^ 4 * t ^ 3 + 16 * a ^ 4 * b ^ 2 * t + b ^ 2 * t ^ 4 + 6 * b ^ 4 * t ^ 2 + a ^ 2 * t ^ 4 + 25 * a ^ 2 * b ^ 2 * t ^ 2 + 4 * a ^ 2 * b ^ 4 + 6 * a ^ 4 * t ^ 2 + 5 * a ^ 4 * b ^ 2 + 4 * b ^ 2 * t ^ 3 + 4 * b ^ 4 * t + 4 * a ^ 2 * t ^ 3 + 16 * a ^ 2 * b ^ 2 * t + 4 * a ^ 4 * t + 6 * b ^ 2 * t ^ 2 + b ^ 4 + 6 * a ^ 2 * t ^ 2 + 4 * a ^ 2 * b ^ 2 + a ^ 4 + 4 * b ^ 2 * t + 4 * a ^ 2 * t + b ^ 2 + a ^ 2 := by positivity
    have z : a ^ 4 * b ^ 8 * t ^ 4 + 4 * a ^ 4 * b ^ 6 * t ^ 4 + 2 * a ^ 6 * b ^ 6 * t ^ 2 + 6 * a ^ 4 * b ^ 6 * t ^ 3 + 2 * a ^ 2 * b ^ 6 * t ^ 4 + 6 * a ^ 4 * b ^ 4 * t ^ 4 + 4 * a ^ 4 * b ^ 6 * t ^ 2 + 4 * a ^ 6 * b ^ 4 * t ^ 2 + a ^ 8 * b ^ 4 + 4 * a ^ 2 * b ^ 6 * t ^ 3 + 16 * a ^ 4 * b ^ 4 * t ^ 3 + 6 * a ^ 6 * b ^ 4 * t + 6 * a ^ 2 * b ^ 4 * t ^ 4 + 2 * a ^ 2 * b ^ 6 * t ^ 2 + 4 * a ^ 4 * b ^ 2 * t ^ 4 + 21 * a ^ 4 * b ^ 4 * t ^ 2 + 2 * a ^ 6 * b ^ 2 * t ^ 2 + 4 * a ^ 6 * b ^ 4 + 18 * a ^ 2 * b ^ 4 * t ^ 3 + 14 * a ^ 4 * b ^ 2 * t ^ 3 + 16 * a ^ 4 * b ^ 4 * t + 4 * a ^ 6 * b ^ 2 * t + b ^ 4 * t ^ 4 + 5 * a ^ 2 * b ^ 2 * t ^ 4 + 22 * a ^ 2 * b ^ 4 * t ^ 2 + a ^ 4 * t ^ 4 + 21 * a ^ 4 * b ^ 2 * t ^ 2 + 6 * a ^ 4 * b ^ 4 + 2 * a ^ 6 * b ^ 2 + 4 * b ^ 4 * t ^ 3 + 18 * a ^ 2 * b ^ 2 * t ^ 3 + 14 * a ^ 2 * b ^ 4 * t + 4 * a ^ 4 * t ^ 3 + 16 * a ^ 4 * b ^ 2 * t + b ^ 2 * t ^ 4 + 6 * b ^ 4 * t ^ 2 + a ^ 2 * t ^ 4 + 25 * a ^ 2 * b ^ 2 * t ^ 2 + 4 * a ^ 2 * b ^ 4 + 6 * a ^ 4 * t ^ 2 + 5 * a ^ 4 * b ^ 2 + 4 * b ^ 2 * t ^ 3 + 4 * b ^ 4 * t + 4 * a ^ 2 * t ^ 3 + 16 * a ^ 2 * b ^ 2 * t + 4 * a ^ 4 * t + 6 * b ^ 2 * t ^ 2 + b ^ 4 + 6 * a ^ 2 * t ^ 2 + 4 * a ^ 2 * b ^ 2 + a ^ 4 + 4 * b ^ 2 * t + 4 * a ^ 2 * t + b ^ 2 + a ^ 2 = (a ^ 8 * b ^ 4 - 4 * a ^ 7 * b ^ 3 * c + 2 * a ^ 4 * b ^ 4 * c ^ 2 + 6 * a ^ 6 * b ^ 2 * c ^ 2 + 4 * a ^ 6 * b ^ 4 - 4 * a ^ 3 * b ^ 3 * c ^ 3 - 4 * a ^ 5 * b * c ^ 3 - 10 * a ^ 5 * b ^ 3 * c + b ^ 4 * c ^ 4 + 2 * a ^ 2 * b ^ 2 * c ^ 4 + 4 * a ^ 2 * b ^ 4 * c ^ 2 + a ^ 4 * c ^ 4 + 10 * a ^ 4 * b ^ 2 * c ^ 2 + 6 * a ^ 4 * b ^ 4 + 2 * a ^ 6 * b ^ 2 - 2 * a * b ^ 3 * c ^ 3 - 6 * a ^ 3 * b * c ^ 3 - 8 * a ^ 3 * b ^ 3 * c - 4 * a ^ 5 * b * c + 2 * b ^ 2 * c ^ 4 + 2 * b ^ 4 * c ^ 2 + 2 * a ^ 2 * c ^ 4 + 9 * a ^ 2 * b ^ 2 * c ^ 2 + 4 * a ^ 2 * b ^ 4 + 2 * a ^ 4 * c ^ 2 + 5 * a ^ 4 * b ^ 2 - 2 * a * b * c ^ 3 - 2 * a * b ^ 3 * c - 4 * a ^ 3 * b * c + c ^ 4 + 4 * b ^ 2 * c ^ 2 + b ^ 4 + 3 * a ^ 2 * c ^ 2 + 4 * a ^ 2 * b ^ 2 + a ^ 4 + c ^ 2 + b ^ 2 + a ^ 2) * (1 + t) ^ 4 := by rw [e']; field_simp; ring
    rw [f0, zero_mul] at z; linarith
  · obtain ⟨t, rfl⟩ : ∃ t, c = a * b + t := ⟨c - a * b, by ring⟩
    have t0 : 0 ≤ t := by linarith
    have : 0 < a ^ 4 * b ^ 8 + 4 * a ^ 3 * b ^ 7 * t + 6 * a ^ 2 * b ^ 6 * t ^ 2 + 2 * a ^ 4 * b ^ 4 * t ^ 2 + 4 * a ^ 4 * b ^ 6 + 4 * a * b ^ 5 * t ^ 3 + 4 * a ^ 3 * b ^ 3 * t ^ 3 + 10 * a ^ 3 * b ^ 5 * t + b ^ 4 * t ^ 4 + 2 * a ^ 2 * b ^ 2 * t ^ 4 + 10 * a ^ 2 * b ^ 4 * t ^ 2 + 2 * a ^ 2 * b ^ 6 + a ^ 4 * t ^ 4 + 4 * a ^ 4 * b ^ 2 * t ^ 2 + 6 * a ^ 4 * b ^ 4 + 6 * a * b ^ 3 * t ^ 3 + 4 * a * b ^ 5 * t + 2 * a ^ 3 * b * t ^ 3 + 8 * a ^ 3 * b ^ 3 * t + 2 * b ^ 2 * t ^ 4 + 2 * b ^ 4 * t ^ 2 + 2 * a ^ 2 * t ^ 4 + 9 * a ^ 2 * b ^ 2 * t ^ 2 + 6 * a ^ 2 * b ^ 4 + 2 * a ^ 4 * t ^ 2 + 4 * a ^ 4 * b ^ 2 + 2 * a * b * t ^ 3 + 6 * a * b ^ 3 * t + 2 * a ^ 3 * b * t + t ^ 4 + 4 * b ^ 2 * t ^ 2 + b ^ 4 + 3 * a ^ 2 * t ^ 2 + 5 * a ^ 2 * b ^ 2 + a ^ 4 + 2 * a * b * t + t ^ 2 + b ^ 2 + a ^ 2 := by positivity
    linarith

theorem two {X Y Z : Fin 30 → ℝ} (H : Placed (Edge 1) X Y Z) {a b c : ℝ} (a0 : 0 < a) (b0 : 0 < b) (h0 : On X Y Z 0 1 0 0) (h1 : On X Y Z 1 0 1 0) (h3 : On X Y Z 3 0 a 1) (h5 : On X Y Z 5 b 0 1)
    (h9 : On X Y Z 9 c (-1) a) : False := by
  obtain ⟨h2, s2⟩ := H.step (p := 2) h0 h1 (by decide) (by decide +kernel) (by decide +kernel) (0) (0) (1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h4, s4⟩ := H.step (p := 4) h0 h3 (by decide) (by decide +kernel) (by decide +kernel) (0) (-1) (a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h6, s6⟩ := H.step (p := 6) h1 h5 (by decide) (by decide +kernel) (by decide +kernel) (1) (0) (-b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h10, s10⟩ := H.step (p := 10) h5 h9 (by decide) (by decide +kernel) (by decide +kernel) (1) (-a * b + c) (-b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h11, s11⟩ := H.step (p := 11) h3 h9 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 2 + 1) (c) (-a * c) (1) (by ring) (by ring) (by ring)
  obtain ⟨h12, s12⟩ := H.step (p := 12) h6 h11 (by decide) (by decide +kernel) (by decide +kernel) (b * c) (-a ^ 2 * b + a * c - b) (c) (1) (by ring) (by ring) (by ring)
  obtain ⟨h15, s15⟩ := H.step (p := 15) h5 h10 (by decide) (by decide +kernel) (by decide +kernel) (a * b - c) (b ^ 2 + 1) (-a * b ^ 2 + b * c) (1) (by ring) (by ring) (by ring)
  obtain ⟨h14, s14⟩ := H.step (p := 14) h4 h15 (by decide) (by decide +kernel) (by decide +kernel) (-b * c - a) (a ^ 2 * b - a * c) (a * b - c) (1) (by ring) (by ring) (by ring)
  obtain ⟨h18, s18⟩ := H.step (p := 18) h6 h12 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 2 * b ^ 2 + a * b * c - b ^ 2) (-b ^ 2 * c - c) (-a ^ 2 * b + a * c - b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h21, s21⟩ := H.step (p := 21) h9 h10 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 2 * b - a * c + b) (b * c + a) (-a * b * c + c ^ 2 + 1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h13, s13⟩ := H.step (p := 13) h11 h12 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 3 * b * c + a ^ 2 * c ^ 2 - a * b * c + c ^ 2) (-a * b * c ^ 2 - a ^ 2 * c - c) (-a ^ 4 * b + a ^ 3 * c - b * c ^ 2 - 2 * a ^ 2 * b + a * c - b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h7, s7⟩ := H.step (p := 7) h2 h13 (by decide) (by decide +kernel) (by decide +kernel) (a * b * c + a ^ 2 + 1) (-a ^ 3 * b + a ^ 2 * c - a * b + c) (0) (c) (by ring) (by ring) (by ring)
  obtain ⟨h24, s24⟩ := H.step (p := 24) h14 h15 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 3 * b ^ 3 + 2 * a ^ 2 * b ^ 2 * c - a * b * c ^ 2 - a * b ^ 3 + b ^ 2 * c - a * b + c) (-a * b ^ 3 * c + b ^ 2 * c ^ 2 - a * b * c + c ^ 2) (-a ^ 3 * b ^ 2 - b ^ 3 * c + 2 * a ^ 2 * b * c - a * c ^ 2 - a * b ^ 2 - b * c - a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h25, s25⟩ := H.step (p := 25) h18 h24 (by decide) (by decide +kernel) (by decide +kernel) (b ^ 3 * c + 2 * b * c + a) (-a ^ 2 * b ^ 3 + a * b ^ 2 * c - b ^ 3 - a ^ 2 * b + a * c - b) (-a * b + c) (c * (b ^ 2 + 1)) (by ring) (by ring) (by ring)
  obtain ⟨h28, s28⟩ := H.step (p := 28) h18 h25 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 4 * b ^ 2 + 2 * a ^ 3 * b * c - a ^ 2 * c ^ 2 - 2 * a ^ 2 * b ^ 2 + 3 * a * b * c - c ^ 2 - b ^ 2) (-a ^ 2 * b ^ 2 * c + a * b * c ^ 2 - a ^ 3 * b - b ^ 2 * c + a ^ 2 * c - a * b) (a ^ 4 * b ^ 3 - 2 * a ^ 3 * b ^ 2 * c + b ^ 3 * c ^ 2 + a ^ 2 * b * c ^ 2 + 2 * a ^ 2 * b ^ 3 - 2 * a * b ^ 2 * c + 2 * b * c ^ 2 + b ^ 3 + a * c) ((b ^ 2 + 1)) (by ring) (by ring) (by ring)
  obtain ⟨h19, s19⟩ := H.step (p := 19) h7 h13 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 7 * b ^ 2 - 2 * a ^ 6 * b * c + a ^ 3 * b ^ 2 * c ^ 2 + a ^ 5 * c ^ 2 + 3 * a ^ 5 * b ^ 2 - a ^ 2 * b * c ^ 3 - 5 * a ^ 4 * b * c + a * b ^ 2 * c ^ 2 + 2 * a ^ 3 * c ^ 2 + 3 * a ^ 3 * b ^ 2 - b * c ^ 3 - 4 * a ^ 2 * b * c + a * c ^ 2 + a * b ^ 2 - b * c) (a ^ 5 * b ^ 2 * c - a ^ 4 * b * c ^ 2 + a ^ 6 * b + a * b ^ 2 * c ^ 3 + 2 * a ^ 3 * b ^ 2 * c - a ^ 5 * c + 3 * a ^ 4 * b + a * b ^ 2 * c - 2 * a ^ 3 * c + b * c ^ 2 + 3 * a ^ 2 * b - a * c + b) (-a ^ 6 * b ^ 2 * c + 2 * a ^ 5 * b * c ^ 2 - a ^ 2 * b ^ 2 * c ^ 3 - a ^ 4 * c ^ 3 - 2 * a ^ 4 * b ^ 2 * c + 2 * a ^ 3 * b * c ^ 2 - 2 * a ^ 2 * c ^ 3 - a ^ 2 * b ^ 2 * c - a ^ 4 * c - c ^ 3 - 2 * a ^ 2 * c - c) (1) (by ring) (by ring) (by ring)
  obtain ⟨h22, s22⟩ := H.step (p := 22) h19 h21 (by decide) (by decide +kernel) (by decide +kernel) (a * b * c ^ 3 + 2 * a ^ 2 * c ^ 2 + a ^ 4 + 2 * c ^ 2 + 2 * a ^ 2 + 1) (-a ^ 3 * b * c ^ 2 - a ^ 5 * b + a ^ 2 * c ^ 3 + a ^ 4 * c - 2 * a * b * c ^ 2 - 2 * a ^ 3 * b + c ^ 3 + a ^ 2 * c - a * b) (-a ^ 4 * b + a ^ 3 * c - b * c ^ 2 - 2 * a ^ 2 * b + a * c - b) (b * (a ^ 2 + c ^ 2 + 1)) (by ring) (by ring) (by ring)
  obtain ⟨h29, s29⟩ := H.step (p := 29) h19 h28 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 5 * b ^ 3 * c - 2 * a ^ 4 * b ^ 2 * c ^ 2 + a ^ 6 * b ^ 2 + a * b ^ 3 * c ^ 3 + a ^ 3 * b * c ^ 3 + 2 * a ^ 3 * b ^ 3 * c - 2 * a ^ 5 * b * c - a ^ 2 * b ^ 2 * c ^ 2 + a ^ 4 * c ^ 2 + 3 * a ^ 4 * b ^ 2 + a * b * c ^ 3 + a * b ^ 3 * c - 3 * a ^ 3 * b * c + b ^ 2 * c ^ 2 + a ^ 2 * c ^ 2 + 3 * a ^ 2 * b ^ 2 - a * b * c + b ^ 2) (-a ^ 7 * b ^ 3 + 3 * a ^ 6 * b ^ 2 * c - a ^ 3 * b ^ 3 * c ^ 2 - 3 * a ^ 5 * b * c ^ 2 - 3 * a ^ 5 * b ^ 3 + a ^ 2 * b ^ 2 * c ^ 3 + a ^ 4 * c ^ 3 + 7 * a ^ 4 * b ^ 2 * c - a * b ^ 3 * c ^ 2 - 6 * a ^ 3 * b * c ^ 2 - 3 * a ^ 3 * b ^ 3 + b ^ 2 * c ^ 3 + 2 * a ^ 2 * c ^ 3 + 5 * a ^ 2 * b ^ 2 * c - 2 * a * b * c ^ 2 - a * b ^ 3 + c ^ 3 + b ^ 2 * c + a ^ 2 * c + c) (a ^ 4 * b - a ^ 3 * c + b * c ^ 2 + 2 * a ^ 2 * b - a * c + b) ((quad a b c - a ^ 2)) (by simp only [quad]; ring) (by simp only [quad]; ring) (by simp only [quad]; ring)
  have last := h22.zero h29 (H.dot 22 29 (by decide +kernel))
  have c0 : c ≠ 0 := fun k => H.ne 9 4 (by decide) (h9.cross_zero h4 (by ring) (by rw [k]; ring) (by rw [k]; ring))
  have c2 : 0 < c ^ 2 := by positivity
  have q0 : 0 < quad a b c - a ^ 2 := by
    have : quad a b c - a ^ 2 = (a ^ 2 * b - a * c + b) ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 := by simp only [quad]; ring
    rw [this]; positivity
  have : 0 < (a ^ 2 + c ^ 2 + 1) * (quad a b c - a ^ 2) * (a ^ 2 * ((a ^ 2 * b - a * c + b) ^ 2 + a ^ 2 + b ^ 2 * c ^ 2 + c ^ 2) + a ^ 2 * c ^ 2 + a ^ 2 + c ^ 2) := by positivity
  simp only [quad] at this
  linarith

theorem four {X Y Z : Fin 30 → ℝ} (H : Placed (Edge 3) X Y Z) {a b c : ℝ} (a0 : 0 < a) (b0 : 0 < b) (h0 : On X Y Z 0 1 0 0) (h1 : On X Y Z 1 0 1 0) (h3 : On X Y Z 3 0 a 1) (h5 : On X Y Z 5 b 0 1)
    (h9 : On X Y Z 9 c (-1) a) : False := by
  obtain ⟨h2, s2⟩ := H.step (p := 2) h0 h1 (by decide) (by decide +kernel) (by decide +kernel) (0) (0) (1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h4, s4⟩ := H.step (p := 4) h0 h3 (by decide) (by decide +kernel) (by decide +kernel) (0) (-1) (a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h6, s6⟩ := H.step (p := 6) h1 h5 (by decide) (by decide +kernel) (by decide +kernel) (1) (0) (-b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h10, s10⟩ := H.step (p := 10) h5 h9 (by decide) (by decide +kernel) (by decide +kernel) (1) (-a * b + c) (-b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h11, s11⟩ := H.step (p := 11) h3 h9 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 2 + 1) (c) (-a * c) (1) (by ring) (by ring) (by ring)
  obtain ⟨h12, s12⟩ := H.step (p := 12) h6 h11 (by decide) (by decide +kernel) (by decide +kernel) (b * c) (-a ^ 2 * b + a * c - b) (c) (1) (by ring) (by ring) (by ring)
  obtain ⟨h14, s14⟩ := H.step (p := 14) h5 h10 (by decide) (by decide +kernel) (by decide +kernel) (a * b - c) (b ^ 2 + 1) (-a * b ^ 2 + b * c) (1) (by ring) (by ring) (by ring)
  obtain ⟨h13, s13⟩ := H.step (p := 13) h4 h14 (by decide) (by decide +kernel) (by decide +kernel) (-b * c - a) (a ^ 2 * b - a * c) (a * b - c) (1) (by ring) (by ring) (by ring)
  obtain ⟨h15, s15⟩ := H.step (p := 15) h4 h13 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 3 * b + a ^ 2 * c - a * b + c) (-a * b * c - a ^ 2) (-b * c - a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h17, s17⟩ := H.step (p := 17) h6 h12 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 2 * b ^ 2 + a * b * c - b ^ 2) (-b ^ 2 * c - c) (-a ^ 2 * b + a * c - b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h21, s21⟩ := H.step (p := 21) h9 h10 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 2 * b - a * c + b) (b * c + a) (-a * b * c + c ^ 2 + 1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h24, s24⟩ := H.step (p := 24) h11 h12 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 3 * b * c + a ^ 2 * c ^ 2 - a * b * c + c ^ 2) (-a * b * c ^ 2 - a ^ 2 * c - c) (-a ^ 4 * b + a ^ 3 * c - b * c ^ 2 - 2 * a ^ 2 * b + a * c - b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h25, s25⟩ := H.step (p := 25) h15 h24 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 2 * b * c + a ^ 3 + b * c + a) (-a ^ 4 * b + a ^ 3 * c - 2 * a ^ 2 * b + 2 * a * c - b) (c) ((a * b - c) * (a ^ 2 + 1)) (by ring) (by ring) (by ring)
  obtain ⟨h16, s16⟩ := H.step (p := 16) h15 h25 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 2 * b ^ 2 * c + a * b * c ^ 2 - a ^ 3 * b - b ^ 2 * c + a ^ 2 * c - a * b) (-b ^ 2 * c ^ 2 - a * b * c - c ^ 2 - a ^ 2) (a ^ 5 * b ^ 2 - 2 * a ^ 4 * b * c + a * b ^ 2 * c ^ 2 + a ^ 3 * c ^ 2 + 2 * a ^ 3 * b ^ 2 - 2 * a ^ 2 * b * c + 2 * a * c ^ 2 + a * b ^ 2 + a ^ 3 - b * c) ((a ^ 2 + 1)) (by ring) (by ring) (by ring)
  obtain ⟨h7, s7⟩ := H.step (p := 7) h2 h16 (by decide) (by decide +kernel) (by decide +kernel) (b ^ 2 * c ^ 2 + a * b * c + c ^ 2 + a ^ 2) (-a ^ 2 * b ^ 2 * c + a * b * c ^ 2 - a ^ 3 * b - b ^ 2 * c + a ^ 2 * c - a * b) (0) (1) (by ring) (by ring) (by ring)
  obtain ⟨h8, s8⟩ := H.step (p := 8) h2 h7 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 2 * b ^ 2 * c - a * b * c ^ 2 + a ^ 3 * b + b ^ 2 * c - a ^ 2 * c + a * b) (b ^ 2 * c ^ 2 + a * b * c + c ^ 2 + a ^ 2) (0) (1) (by ring) (by ring) (by ring)
  obtain ⟨h18, s18⟩ := H.step (p := 18) h8 h17 (by decide) (by decide +kernel) (by decide +kernel) (-b ^ 2 * c ^ 2 - a * b * c - c ^ 2 - a ^ 2) (a ^ 2 * b ^ 2 * c - a * b * c ^ 2 + a ^ 3 * b + b ^ 2 * c - a ^ 2 * c + a * b) (a ^ 2 * b - a * c) ((a ^ 2 * b - a * c + b)) (by ring) (by ring) (by ring)
  obtain ⟨h26, s26⟩ := H.step (p := 26) h24 h25 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 6 * b ^ 2 + 2 * a ^ 5 * b * c - a ^ 2 * b ^ 2 * c ^ 2 - a ^ 4 * c ^ 2 - 3 * a ^ 4 * b ^ 2 + a * b * c ^ 3 + 5 * a ^ 3 * b * c - b ^ 2 * c ^ 2 - 2 * a ^ 2 * c ^ 2 - 3 * a ^ 2 * b ^ 2 + 3 * a * b * c - c ^ 2 - b ^ 2) (-a ^ 4 * b ^ 2 * c + a ^ 3 * b * c ^ 2 - a ^ 5 * b - b ^ 2 * c ^ 3 - 2 * a ^ 2 * b ^ 2 * c + a ^ 4 * c + a * b * c ^ 2 - 2 * a ^ 3 * b - c ^ 3 - b ^ 2 * c + a ^ 2 * c - a * b) (a ^ 5 * b ^ 2 * c - 2 * a ^ 4 * b * c ^ 2 + a * b ^ 2 * c ^ 3 + a ^ 3 * c ^ 3 + 2 * a ^ 3 * b ^ 2 * c - 2 * a ^ 2 * b * c ^ 2 + 2 * a * c ^ 3 + a * b ^ 2 * c + a ^ 3 * c + a * c) ((a ^ 2 + 1)) (by ring) (by ring) (by ring)
  obtain ⟨h23, s23⟩ := H.step (p := 23) h21 h26 (by decide) (by decide +kernel) (by decide +kernel) (b ^ 2 * c ^ 3 + a ^ 2 * b ^ 2 * c + a ^ 3 * b + c ^ 3 + b ^ 2 * c + a * b) (-a ^ 2 * b ^ 2 * c ^ 2 - a ^ 4 * b ^ 2 + a * b * c ^ 3 + a ^ 3 * b * c - b ^ 2 * c ^ 2 - 2 * a ^ 2 * b ^ 2 + 2 * a * b * c - c ^ 2 - b ^ 2) (-a ^ 2 * b * c + a * c ^ 2) ((a ^ 2 + c ^ 2 + 1)) (by ring) (by ring) (by ring)
  obtain ⟨h20, s20⟩ := H.step (p := 20) h18 h23 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 5 * b ^ 2 - 2 * a ^ 4 * b * c + a ^ 3 * c ^ 2 + 2 * a ^ 3 * b ^ 2 - 3 * a ^ 2 * b * c + a * c ^ 2 + a * b ^ 2) (a ^ 3 * b ^ 2 * c - a ^ 2 * b * c ^ 2 + a ^ 4 * b + a * b ^ 2 * c - a ^ 3 * c + a ^ 2 * b) (-a ^ 4 * b ^ 2 * c + 2 * a ^ 3 * b * c ^ 2 - b ^ 2 * c ^ 3 - a ^ 2 * c ^ 3 - 2 * a ^ 2 * b ^ 2 * c + a * b * c ^ 2 - c ^ 3 - b ^ 2 * c - a ^ 2 * c) ((a * b - c)) (by ring) (by ring) (by ring)
  have last := h8.zero h20 (H.dot 8 20 (by decide +kernel))
  have g0 : a + b * c ≠ 0 := fun k => H.ne 9 14 (by decide) (h9.cross_zero h14 (by linear_combination (-1) * k) (by linear_combination (a * b - c) * k) (by linear_combination (b) * k))
  have q0 : 0 < quad a b c + c ^ 2 := by simp only [quad]; positivity
  have : a * (a + b * c) * (a ^ 2 * b - a * c + b) * (quad a b c + c ^ 2) = 0 := by simp only [quad]; linear_combination last
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero a0.ne' g0) s18) q0.ne' this

theorem fifth {X Y Z : Fin 30 → ℝ} (H : Placed (EdgeLast) X Y Z) {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (h0 : On X Y Z 0 1 0 0) (h1 : On X Y Z 1 0 1 0) (h3 : On X Y Z 3 0 a 1) (h5 : On X Y Z 5 b 0 1)
    : False := by
  obtain ⟨h2, s2⟩ := H.step (p := 2) h0 h1 (by decide) (by decide +kernel) (by decide +kernel) (0) (0) (1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h4, s4⟩ := H.step (p := 4) h0 h3 (by decide) (by decide +kernel) (by decide +kernel) (0) (-1) (a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h7, s7⟩ := H.step (p := 7) h1 h5 (by decide) (by decide +kernel) (by decide +kernel) (1) (0) (-b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h6, s6⟩ := H.step (p := 6) h3 h5 (by decide) (by decide +kernel) (by decide +kernel) (a) (b) (-a * b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h8, s8⟩ := H.step (p := 8) h4 h7 (by decide) (by decide +kernel) (by decide +kernel) (b) (a) (1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h10, s10⟩ := H.step (p := 10) h3 h6 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 2 * b - b) (a) (-a ^ 2) (1) (by ring) (by ring) (by ring)
  obtain ⟨h9, s9⟩ := H.step (p := 9) h2 h10 (by decide) (by decide +kernel) (by decide +kernel) (-a) (-a ^ 2 * b - b) (0) (1) (by ring) (by ring) (by ring)
  obtain ⟨h11, s11⟩ := H.step (p := 11) h2 h9 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 2 * b + b) (-a) (0) (1) (by ring) (by ring) (by ring)
  obtain ⟨h12, s12⟩ := H.step (p := 12) h4 h8 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 2 - 1) (a * b) (b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h13, s13⟩ := H.step (p := 13) h5 h6 (by decide) (by decide +kernel) (by decide +kernel) (-b) (a * b ^ 2 + a) (b ^ 2) (1) (by ring) (by ring) (by ring)
  obtain ⟨h14, s14⟩ := H.step (p := 14) h7 h8 (by decide) (by decide +kernel) (by decide +kernel) (a * b) (-b ^ 2 - 1) (a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h15, s15⟩ := H.step (p := 15) h11 h14 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 2) (-a ^ 3 * b - a * b) (-a ^ 2 * b ^ 3 - b ^ 3 - b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h16, s16⟩ := H.step (p := 16) h9 h10 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 4 * b + a ^ 2 * b) (-a ^ 3) (-a ^ 4 * b ^ 2 - 2 * a ^ 2 * b ^ 2 - b ^ 2 - a ^ 2) (1) (by ring) (by ring) (by ring)
  obtain ⟨h17, s17⟩ := H.step (p := 17) h11 h15 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 3 * b ^ 3 + a * b ^ 3 + a * b) (a ^ 4 * b ^ 4 + 2 * a ^ 2 * b ^ 4 + b ^ 4 + a ^ 2 * b ^ 2 + b ^ 2) (-a ^ 5 * b ^ 2 - 2 * a ^ 3 * b ^ 2 - a * b ^ 2 - a ^ 3) (1) (by ring) (by ring) (by ring)
  obtain ⟨h21, s21⟩ := H.step (p := 21) h14 h15 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 2 * b ^ 5 + b ^ 5 + a ^ 2 * b ^ 3 + a ^ 4 * b + 2 * b ^ 3 + a ^ 2 * b + b) (a ^ 3 * b ^ 4 + a * b ^ 4 + a * b ^ 2 - a ^ 3) (-a ^ 4 * b ^ 2 - 2 * a ^ 2 * b ^ 2 - a ^ 2) (1) (by ring) (by ring) (by ring)
  obtain ⟨h20, s20⟩ := H.step (p := 20) h13 h21 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 3 * b ^ 4 - a ^ 5 * b ^ 2 - a * b ^ 4 - a ^ 3 * b ^ 2 - a ^ 3) (a ^ 2 * b ^ 5 + b ^ 5 + b ^ 3 - a ^ 2 * b) (-a ^ 3 * b ^ 5 - a * b ^ 5 - 2 * a ^ 3 * b ^ 3 - a ^ 5 * b - 3 * a * b ^ 3 - a * b) ((b ^ 2 + 1)) (by ring) (by ring) (by ring)
  obtain ⟨h22, s22⟩ := H.step (p := 22) h13 h20 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 4 * b ^ 5 - 2 * a ^ 2 * b ^ 5 - 2 * a ^ 4 * b ^ 3 - a ^ 6 * b - b ^ 5 - 2 * a ^ 2 * b ^ 3 - a ^ 2 * b) (-2 * a ^ 3 * b ^ 4 - a ^ 5 * b ^ 2 - 2 * a * b ^ 4 - a ^ 3 * b ^ 2 - a * b ^ 2) (a ^ 4 * b ^ 4 + a ^ 6 * b ^ 2 + a ^ 4 * b ^ 2 - b ^ 4 + a ^ 2 * b ^ 2 + a ^ 4) ((b ^ 2 + 1)) (by ring) (by ring) (by ring)
  obtain ⟨h23, s23⟩ := H.step (p := 23) h16 h22 (by decide) (by decide +kernel) (by decide +kernel) (-2 * a ^ 5 * b ^ 4 - a ^ 7 * b ^ 2 - 4 * a ^ 3 * b ^ 4 - a ^ 5 * b ^ 2 - 2 * a * b ^ 4 - a ^ 3 * b ^ 2 - a ^ 5 - a * b ^ 2) (a ^ 6 * b ^ 5 + 3 * a ^ 4 * b ^ 5 + 3 * a ^ 2 * b ^ 5 + 3 * a ^ 4 * b ^ 3 + b ^ 5 + 3 * a ^ 2 * b ^ 3 - a ^ 4 * b + a ^ 2 * b) (-3 * a ^ 5 * b ^ 3 - a ^ 7 * b - 3 * a ^ 3 * b ^ 3 - a ^ 3 * b) ((a ^ 2 * b ^ 2 + a ^ 2 + b ^ 2)) (by ring) (by ring) (by ring)
  obtain ⟨h18, s18⟩ := H.step (p := 18) h12 h17 (by decide) (by decide +kernel) (by decide +kernel) (-a ^ 4 * b ^ 5 - a ^ 6 * b ^ 3 - 2 * a ^ 2 * b ^ 5 - 2 * a ^ 4 * b ^ 3 - b ^ 5 - 2 * a ^ 2 * b ^ 3 - a ^ 4 * b - b ^ 3) (-a ^ 7 * b ^ 2 + a ^ 3 * b ^ 4 - 3 * a ^ 5 * b ^ 2 + a * b ^ 4 - 3 * a ^ 3 * b ^ 2 - a ^ 5 - a ^ 3) (-a ^ 6 * b ^ 4 - 4 * a ^ 4 * b ^ 4 - 4 * a ^ 2 * b ^ 4 - a ^ 4 * b ^ 2 - b ^ 4 - 3 * a ^ 2 * b ^ 2 - b ^ 2) (1) (by ring) (by ring) (by ring)
  obtain ⟨h25, s25⟩ := H.step (p := 25) h16 h23 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 8 * b ^ 5 + 4 * a ^ 6 * b ^ 5 - a ^ 8 * b ^ 3 + 6 * a ^ 4 * b ^ 5 + a ^ 6 * b ^ 3 + a ^ 8 * b + 4 * a ^ 2 * b ^ 5 + 5 * a ^ 4 * b ^ 3 + b ^ 5 + 3 * a ^ 2 * b ^ 3 + a ^ 2 * b) (2 * a ^ 7 * b ^ 4 + a ^ 9 * b ^ 2 + 6 * a ^ 5 * b ^ 4 + 3 * a ^ 7 * b ^ 2 + 6 * a ^ 3 * b ^ 4 + 3 * a ^ 5 * b ^ 2 + 2 * a * b ^ 4 + 2 * a ^ 3 * b ^ 2 + a ^ 5 + a * b ^ 2) (a ^ 8 * b ^ 4 + 3 * a ^ 6 * b ^ 4 - a ^ 8 * b ^ 2 + 3 * a ^ 4 * b ^ 4 - a ^ 6 * b ^ 2 + a ^ 2 * b ^ 4 - a ^ 6) ((a ^ 2 * b ^ 2 + a ^ 2 + b ^ 2)) (by ring) (by ring) (by ring)
  obtain ⟨h26, s26⟩ := H.step (p := 26) h17 h25 (by decide) (by decide +kernel) (by decide +kernel) (a ^ 8 * b ^ 6 + 3 * a ^ 6 * b ^ 6 + a ^ 8 * b ^ 4 + a ^ 10 * b ^ 2 + 3 * a ^ 4 * b ^ 6 + 5 * a ^ 6 * b ^ 4 + 3 * a ^ 8 * b ^ 2 + a ^ 2 * b ^ 6 + 7 * a ^ 4 * b ^ 4 + 2 * a ^ 6 * b ^ 2 + 3 * a ^ 2 * b ^ 4 + a ^ 4 * b ^ 2 + a ^ 6 + a ^ 2 * b ^ 2) (-a ^ 9 * b ^ 5 - 5 * a ^ 7 * b ^ 5 + a ^ 9 * b ^ 3 - 8 * a ^ 5 * b ^ 5 - a ^ 9 * b - 5 * a ^ 3 * b ^ 5 - 5 * a ^ 5 * b ^ 3 - a * b ^ 5 - 4 * a ^ 3 * b ^ 3 + a ^ 5 * b - a ^ 3 * b) (-a ^ 8 * b ^ 7 - 4 * a ^ 6 * b ^ 7 + a ^ 8 * b ^ 5 - 6 * a ^ 4 * b ^ 7 + a ^ 6 * b ^ 5 - 4 * a ^ 2 * b ^ 7 - 2 * a ^ 4 * b ^ 5 + 2 * a ^ 6 * b ^ 3 - b ^ 7 - 3 * a ^ 2 * b ^ 5 + 2 * a ^ 4 * b ^ 3 - b ^ 5 + a ^ 4 * b) ((a ^ 4 * b ^ 2 + 2 * a ^ 2 * b ^ 2 + a ^ 2 + b ^ 2)) (by ring) (by ring) (by ring)
  have last := h18.zero h26 (H.dot 18 26 (by decide +kernel))
  have g0 : a ^ 2 * b ^ 2 - a ^ 2 + b ^ 2 ≠ 0 := fun k => H.ne 8 15 (by decide) (h8.cross_zero h15 (by linear_combination (-a * b) * k) (by linear_combination (b ^ 2 + 1) * k) (by linear_combination (-a) * k))
  have t0 : 0 < a ^ 4 * b ^ 2 + 2 * a ^ 2 * b ^ 2 + b ^ 2 + a ^ 2 := by positivity
  have z0 : 0 < (a ^ 4 - 1) ^ 2 + a ^ 6 + (a ^ 2 + 1) ^ 3 * b ^ 4 + 2 * (a ^ 2 + 1) * b ^ 2 := by positivity
  have : b * (a ^ 2 * b ^ 2 - a ^ 2 + b ^ 2) ^ 2 * (a ^ 4 * b ^ 2 + 2 * a ^ 2 * b ^ 2 + b ^ 2 + a ^ 2) * ((a ^ 4 - 1) ^ 2 + a ^ 6 + (a ^ 2 + 1) ^ 3 * b ^ 4 + 2 * (a ^ 2 + 1) * b ^ 2) = 0 := by linear_combination last
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero b0.ne' (pow_ne_zero 2 g0)) t0.ne') z0.ne' this

set_option maxHeartbeats 200000

/-- **The normal form**: `0, 1, 2` along the axes, `3 = (0, a, 1)`, `5 = (b, 0, 1)` with `a, b > 0` after reflections. -/
theorem normal (x : Fin 30 → E) (hx : RealRays x) (o1 : ⟪x 0, x 1⟫_ℝ = 0) (o2 : ⟪x 0, x 2⟫_ℝ = 0) (o3 : ⟪x 1, x 2⟫_ℝ = 0) (o4 : ⟪x 0, x 3⟫_ℝ = 0) (o5 : ⟪x 1, x 5⟫_ℝ = 0) :
    ∃ (X Y Z : Fin 30 → ℝ) (a b : ℝ), Placed (fun p q => ⟪x p, x q⟫_ℝ = 0) X Y Z ∧ 0 < a ∧ 0 < b ∧ On X Y Z 0 1 0 0 ∧ On X Y Z 1 0 1 0 ∧ On X Y Z 3 0 a 1 ∧ On X Y Z 5 b 0 1 := by
  obtain ⟨y, one, y2, eg⟩ := EvenBases.exists_unit hx
  have ss : ∀ v, ⟪y v, y v⟫_ℝ = 1 := fun v => by rw [real_inner_self_eq_norm_sq, one, one_pow]
  have tr : ∀ p q, p ≠ q → ⟪x p, x q⟫_ℝ = 0 → ⟪y p, y q⟫_ℝ = 0 := fun p q pq h => by
    have : (orthGraph x).Adj p q := ⟨pq, h⟩
    rw [← eg] at this; exact this.2
  have p1 := tr 0 1 (by decide) o1; have p2 := tr 0 2 (by decide) o2; have p3 := tr 1 2 (by decide) o3; have p4 := tr 0 3 (by decide) o4; have p5 := tr 1 5 (by decide) o5
  have co : ∀ p q, ⟪y p, y q⟫_ℝ = ⟪y p, y 0⟫_ℝ * ⟪y q, y 0⟫_ℝ + ⟪y p, y 1⟫_ℝ * ⟪y q, y 1⟫_ℝ + ⟪y p, y 2⟫_ℝ * ⟪y q, y 2⟫_ℝ := fun p q => by
    have := OneFailure.parseval (y2.1 0) (y2.1 1) (y2.1 2) p1 p2 p3 (y p) (y q)
    rwa [ss, ss, ss, div_one, div_one, div_one, real_inner_comm (y q) (y 0), real_inner_comm (y q) (y 1), real_inner_comm (y q) (y 2)] at this
  have p1' := (real_inner_comm (y 0) (y 1)).trans p1; have p2' := (real_inner_comm (y 0) (y 2)).trans p2; have p3' := (real_inner_comm (y 1) (y 2)).trans p3
  have x3 := (real_inner_comm (y 0) (y 3)).trans p4; have y5 := (real_inner_comm (y 1) (y 5)).trans p5
  have par : ∀ p q, p ≠ q → ¬ (⟪y p, y 1⟫_ℝ * ⟪y q, y 2⟫_ℝ - ⟪y p, y 2⟫_ℝ * ⟪y q, y 1⟫_ℝ = 0 ∧ ⟪y p, y 2⟫_ℝ * ⟪y q, y 0⟫_ℝ - ⟪y p, y 0⟫_ℝ * ⟪y q, y 2⟫_ℝ = 0 ∧
      ⟪y p, y 0⟫_ℝ * ⟪y q, y 1⟫_ℝ - ⟪y p, y 1⟫_ℝ * ⟪y q, y 0⟫_ℝ = 0) := fun p q pq ⟨k1, k2, k3⟩ => by
    have pp := (co p p).symm.trans (ss _); have qq := (co q q).symm.trans (ss _)
    have lag : ⟪y p, y q⟫_ℝ ^ 2 = 1 := by
      rw [co]
      generalize ⟪y p, y 0⟫_ℝ = p0 at *; generalize ⟪y p, y 1⟫_ℝ = p1 at *; generalize ⟪y p, y 2⟫_ℝ = p2 at *; generalize ⟪y q, y 0⟫_ℝ = q0 at *; generalize ⟪y q, y 1⟫_ℝ = q1 at *; generalize ⟪y q, y 2⟫_ℝ = q2 at *
      linear_combination (q0 * q0 + q1 * q1 + q2 * q2) * pp + qq - (p1 * q2 - p2 * q1) * k1 - (p2 * q0 - p0 * q2) * k2 - (p0 * q1 - p1 * q0) * k3
    refine y2.2 p q pq ⟪y p, y q⟫_ℝ (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_))
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, ss, ss, real_inner_comm (y p) (y q)]
    linear_combination -lag
  have y3 : ⟪y 3, y 1⟫_ℝ ≠ 0 := fun k => par 3 2 (by decide) (by rw [x3, k, p2', p3']; simp)
  have z3 : ⟪y 3, y 2⟫_ℝ ≠ 0 := fun k => par 3 1 (by decide) (by rw [x3, k, p1', p3]; simp)
  have x5 : ⟪y 5, y 0⟫_ℝ ≠ 0 := fun k => par 5 2 (by decide) (by rw [y5, k, p2', p3']; simp)
  have z5 : ⟪y 5, y 2⟫_ℝ ≠ 0 := fun k => par 5 0 (by decide) (by rw [y5, k, p1, p2]; simp)
  have sign : ∀ r : ℝ, r ≠ 0 → ∃ s : ℝ, s * s = 1 ∧ 0 < s * r := fun r r0 => by
    rcases lt_or_gt_of_ne r0 with k | k
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  obtain ⟨s, s1, sa⟩ := sign _ (div_ne_zero y3 z3); obtain ⟨t, t1, tb⟩ := sign _ (div_ne_zero x5 z5)
  have s0 : s ≠ 0 := fun k => by rw [k] at s1; norm_num at s1
  have t0 : t ≠ 0 := fun k => by rw [k] at t1; norm_num at t1
  refine ⟨fun p => t * ⟪y p, y 0⟫_ℝ, fun p => s * ⟪y p, y 1⟫_ℝ, fun p => ⟪y p, y 2⟫_ℝ, _, _, ⟨fun p q pq ⟨k1, k2, k3⟩ => par p q pq
    ⟨(mul_eq_zero.1 (by linear_combination k1 : s * _ = 0)).resolve_left s0, (mul_eq_zero.1 (by linear_combination k2 : t * _ = 0)).resolve_left t0,
      (mul_eq_zero.1 (by linear_combination k3 : (s * t) * _ = 0)).resolve_left (mul_ne_zero s0 t0)⟩, fun p q h => ?_⟩, sa, tb,
    ⟨t, t0, by simp only [ss], by simp only [p1]; ring, by simp only [p2]; ring⟩, ⟨s, s0, by simp only [p1']; ring, by simp only [ss], by simp only [p3]; ring⟩,
    ⟨⟪y 3, y 2⟫_ℝ, z3, by simp only [x3]; ring, by field_simp, by ring⟩, ⟨⟪y 5, y 2⟫_ℝ, z5, by field_simp, by simp only [y5]; ring, by ring⟩⟩
  have pq : p ≠ q := fun e => by rw [e] at h; exact hx.1 q (inner_self_eq_zero.1 h)
  have := tr p q pq h; rw [co] at this
  linear_combination this + (⟪y p, y 0⟫_ℝ * ⟪y q, y 0⟫_ℝ) * t1 + (⟪y p, y 1⟫_ℝ * ⟪y q, y 1⟫_ℝ) * s1

/-- A ray at a right angle to `(0, a, 1)` and not along the first axis is `(c, -1, a)`. -/
theorem Placed.ninth (H : Placed R X Y Z) {a : ℝ} (h0 : On X Y Z 0 1 0 0) (h3 : On X Y Z 3 0 a 1) (d : R 9 3) : ∃ c, On X Y Z 9 c (-1) a := by
  have k := H.dot 9 3 d
  obtain ⟨r, r0, x3, y3, z3⟩ := h3; obtain ⟨s, s0, x0, y0, z0⟩ := h0
  rw [x3, y3, z3] at k
  have k' : Y 9 * a + Z 9 = 0 := (mul_eq_zero.1 (by linear_combination k : r * (Y 9 * a + Z 9) = 0)).resolve_left r0
  have y9 : Y 9 ≠ 0 := fun e => H.ne 9 0 (by decide) (by
    have : Z 9 = 0 := by rw [e] at k'; linarith
    rw [e, this, y0, z0]; simp)
  exact ⟨-(X 9 / Y 9), -Y 9, neg_ne_zero.2 y9, by field_simp, by ring, by linarith⟩

theorem Placed.mono {R' : Fin 30 → Fin 30 → Prop} (H : Placed R X Y Z) (h : ∀ p q, R' p q → R p q) : Placed R' X Y Z := ⟨H.ne, fun p q k => H.dot p q (h p q k)⟩

/-- **057zzas, section 2.** -/
theorem excluded : Excluded := by
  intro k hk x hx h
  have ed : ∀ p q, Edge k p q → ⟪x p, x q⟫_ℝ = 0 := fun p q ⟨s, i, a, b, ab, e1, e2⟩ => by rw [← e1, ← e2]; exact h s i a b ab
  have first : Edge k 0 1 ∧ Edge k 0 2 ∧ Edge k 1 2 ∧ Edge k 0 3 ∧ Edge k 1 5 ∧ Edge k 9 3 := by rcases hk with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := first
  obtain ⟨X, Y, Z, a, b, H, a0, b0, h0, h1, h3, h5⟩ := normal x hx (ed _ _ e1) (ed _ _ e2) (ed _ _ e3) (ed _ _ e4) (ed _ _ e5)
  have H' : Placed (Edge k) X Y Z := H.mono ed
  obtain ⟨c, h9⟩ := H'.ninth h0 h3 e6
  rcases hk with rfl | rfl | rfl
  · exact one H' a0 b0 h0 h1 h3 h5 h9
  · exact two H' a0 b0 h0 h1 h3 h5 h9
  · exact four H' a0 b0 h0 h1 h3 h5 h9

/-- **057zzau, section 4.** -/
theorem lastExcluded : LastExcluded := by
  intro x hx h
  have ed : ∀ p q, EdgeLast p q → ⟪x p, x q⟫_ℝ = 0 := fun p q ⟨i, a, b, ab, e1, e2⟩ => by rw [← e1, ← e2]; exact h i a b ab
  obtain ⟨X, Y, Z, a, b, H, a0, b0, h0, h1, h3, h5⟩ := normal x hx (ed _ _ (by decide +kernel)) (ed _ _ (by decide +kernel)) (ed _ _ (by decide +kernel)) (ed _ _ (by decide +kernel)) (ed _ _ (by decide +kernel))
  exact fifth (H.mono ed) a0 b0 h0 h1 h3 h5

end TwoPartitions
