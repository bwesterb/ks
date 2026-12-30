import OneGenerator.Statement
import OneGenerator.Trinomial

/-! # A colouring if (1) fails (049, section 2)

The set of the 1s is given by an explicit formula (`Sel`) for *all* vectors of space.  It never
contains two orthogonal vectors whose interior members lie in `X(t)`, and it meets every base whose
interior rays lie in `X(t)`. -/

open scoped InnerProductSpace
open TriangleRules

namespace OneGenerator

/-- A solution `(a,b)` of `t^a + t^b = 1` with `0 < a < b`. -/
def Sol (t : ℝ) (a b : ℕ) : Prop := 0 < a ∧ a < b ∧ t ^ a + t ^ b = 1

/-- `|p i|` is a constant times `t^(m i)`. -/
def Expo (t : ℝ) (p : Fin 3 → ℝ) (m : Fin 3 → ℤ) : Prop := ∃ α : ℝ, 0 < α ∧ ∀ i, |p i| = α * t ^ m i

def dot (p q : Fin 3 → ℝ) : ℝ := p 0 * q 0 + p 1 * q 1 + p 2 * q 2

/-- In a plane: the first coordinate is the larger one; for equal coordinates the sign decides. -/
def Dom (x y : ℝ) : Prop := |y| < |x| ∨ (|y| = |x| ∧ 0 < x * y)

/-- The 1s: the first axis; in a plane through it the ray of a pair of mates that is nearer to it;
interior rays with absolute coordinates `1, t^(b-a), t^b` or `1, t^b, t^(b-a)`. -/
def Sel (t : ℝ) (p : Fin 3 → ℝ) : Prop :=
  p 0 ≠ 0 ∧ ((p 1 = 0 ∧ p 2 = 0) ∨ (p 1 ≠ 0 ∧ p 2 = 0 ∧ Dom (p 0) (p 1)) ∨
    (p 1 = 0 ∧ p 2 ≠ 0 ∧ Dom (p 0) (p 2)) ∨
    (p 1 ≠ 0 ∧ p 2 ≠ 0 ∧ ∃ a b, Sol t a b ∧ ∃ m, Expo t p m ∧
      ((m 1 - m 0 = b - a ∧ m 2 - m 0 = b) ∨ (m 1 - m 0 = b ∧ m 2 - m 0 = b - a))))

variable {t : ℝ}

theorem dot_comm (p q : Fin 3 → ℝ) : dot p q = dot q p := by unfold dot; ring

section
variable (h0 : 0 < t) (h1 : t < 1) (hS : ¬SameParity t)
include h0 h1 hS

omit h0 h1 in
theorem Sol.odd {a b : ℕ} (h : Sol t a b) : (a + b) % 2 = 1 := by
  by_contra o
  exact hS ⟨a, b, h.1, h.1.trans h.2.1, by omega, h.2.2⟩

theorem Sol.unique {a b a' b' : ℕ} (h : Sol t a b) (h' : Sol t a' b') : a = a' ∧ b = b' :=
  pair_unique h0 h1 h.1 h.2.1 h'.1 h'.2.1 h.2.2 h'.2.2 (h.odd hS) (h'.odd hS)

/-- Two integers with `t^i + t^j = 1` are a solution up to order. -/
theorem sol_of_int {i j : ℤ} (h : t ^ i + t ^ j = 1) :
    ∃ a b, Sol t a b ∧ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
  have pos : ∀ i j : ℤ, t ^ i + t ^ j = 1 → 0 < i := by
    intro i j h
    by_contra hi
    have : 1 ≤ t ^ i := one_le_zpow_of_nonpos₀ h0 h1.le (by omega)
    have := zpow_pos h0 j
    linarith
  have hi := pos i j h
  have hj := pos j i (by linarith)
  lift i to ℕ using hi.le
  lift j to ℕ using hj.le
  rw [zpow_natCast, zpow_natCast] at h
  rcases lt_trichotomy i j with l | l | l
  · exact ⟨i, j, ⟨by omega, l, h⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd ⟨i, j, by omega, by omega, by rw [l], h⟩ hS
  · exact ⟨j, i, ⟨by omega, l, by linarith⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem label_aux {A B C k : ℝ} {i j l : ℤ} (hk : 0 < k) (hA : |A| = k * t ^ i)
    (hB : |B| = k * t ^ j) (hC : |C| = k * t ^ l) (e : A + B + C = 0) (s : 0 < B * C) :
    A * B < 0 ∧ A * C < 0 ∧ ∃ a b, Sol t a b ∧
      ((j - i = a ∧ l - i = b) ∨ (j - i = b ∧ l - i = a)) := by
  have e' : A = -(B + C) := by linarith
  have sB : 0 < B * B := mul_self_pos.2 (left_ne_zero_of_mul s.ne')
  have sC : 0 < C * C := mul_self_pos.2 (right_ne_zero_of_mul s.ne')
  refine ⟨by rw [e']; nlinarith, by rw [e']; nlinarith, sol_of_int h0 h1 hS ?_⟩
  have : |A| = |B| + |C| := by
    rw [e', abs_neg]
    exact abs_add_eq_add_abs_iff _ _ |>.2 (by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos s with h | h
      · exact Or.inl ⟨h.1.le, h.2.le⟩
      · exact Or.inr ⟨h.1.le, h.2.le⟩)
  rw [hA, hB, hC, ← mul_add] at this
  have := mul_left_cancel₀ hk.ne' this
  rw [zpow_sub₀ h0.ne', zpow_sub₀ h0.ne', ← add_div, ← this, div_self (zpow_ne_zero _ h0.ne')]

/-- **Section 1.**  Two orthogonal interior rays: one of the three products has the sign opposite
to the other two (its place is the label), and the exponents add up to `0, a, b` with 0 at the label. -/
theorem label {p q : Fin 3 → ℝ} {m n : Fin 3 → ℤ} (hp : Expo t p m) (hq : Expo t q n)
    (o : dot p q = 0) : ∃ a b, Sol t a b ∧ ∃ i j k : Fin 3,
      ((i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 2 ∧ j = 0 ∧ k = 1)) ∧
      (p i * q i) * (p j * q j) < 0 ∧ (p i * q i) * (p k * q k) < 0 ∧
      ((m j + n j - (m i + n i) = a ∧ m k + n k - (m i + n i) = b) ∨
       (m j + n j - (m i + n i) = b ∧ m k + n k - (m i + n i) = a)) := by
  obtain ⟨α, hα, hp⟩ := hp
  obtain ⟨β, hβ, hq⟩ := hq
  have ab : ∀ i, |p i * q i| = α * β * t ^ (m i + n i) := fun i => by
    rw [abs_mul, hp, hq, zpow_add₀ h0.ne']; ring
  have ne : ∀ i, p i * q i ≠ 0 := fun i => by
    rw [← abs_pos, ab]; have := zpow_pos h0 (m i + n i); positivity
  have k0 := mul_pos hα hβ
  have key : ∀ i j k : Fin 3, p i * q i + p j * q j + p k * q k = 0 → 0 < (p j * q j) * (p k * q k) →
      (p i * q i) * (p j * q j) < 0 ∧ (p i * q i) * (p k * q k) < 0 ∧ ∃ a b, Sol t a b ∧
      ((m j + n j - (m i + n i) = a ∧ m k + n k - (m i + n i) = b) ∨
       (m j + n j - (m i + n i) = b ∧ m k + n k - (m i + n i) = a)) := fun i j k e s =>
    label_aux h0 h1 hS k0 (ab i) (ab j) (ab k) e s
  unfold dot at o
  by_cases s0 : 0 < (p 1 * q 1) * (p 2 * q 2)
  · obtain ⟨x, y, a, b, s, r⟩ := key 0 1 2 o s0
    exact ⟨a, b, s, 0, 1, 2, by simp, x, y, r⟩
  by_cases s1 : 0 < (p 0 * q 0) * (p 2 * q 2)
  · obtain ⟨x, y, a, b, s, r⟩ := key 1 0 2 (by linarith) s1
    exact ⟨a, b, s, 1, 0, 2, by simp, x, y, r⟩
  · have s2 : 0 < (p 0 * q 0) * (p 1 * q 1) := by
      have a1 := lt_of_le_of_ne (not_lt.1 s0) (mul_ne_zero (ne 1) (ne 2))
      have a2 := lt_of_le_of_ne (not_lt.1 s1) (mul_ne_zero (ne 0) (ne 2))
      have := mul_pos_of_neg_of_neg a1 a2
      have c := mul_self_pos.2 (ne 2)
      by_contra hc
      nlinarith [mul_nonneg c.le (sub_nonneg.2 (not_lt.1 hc))]
    obtain ⟨x, y, a, b, s, r⟩ := key 2 0 1 (by linarith) s2
    exact ⟨a, b, s, 2, 0, 1, by simp, x, y, r⟩

omit h0 h1 hS in
/-- Two edges of a triple do not have the same label: the two far ends would lie in one octant. -/
theorem label_ne {p q r : Fin 3 → ℝ} (i j k : Fin 3)
    (o : q i * r i + q j * r j + q k * r k = 0)
    (a : (p i * q i) * (p j * q j) < 0) (b : (p i * q i) * (p k * q k) < 0)
    (c : (p i * r i) * (p j * r j) < 0) (d : (p i * r i) * (p k * r k) < 0) : False := by
  have e1 : 0 < (p i * p j) ^ 2 * ((q i * r i) * (q j * r j)) := by nlinarith [mul_pos_of_neg_of_neg a c]
  have e2 : 0 < (p i * p k) ^ 2 * ((q i * r i) * (q k * r k)) := by nlinarith [mul_pos_of_neg_of_neg b d]
  have f1 := pos_of_mul_pos_right e1 (sq_nonneg _)
  have f2 := pos_of_mul_pos_right e2 (sq_nonneg _)
  have e : (q i * r i) ^ 2 + (q i * r i) * (q j * r j) + (q i * r i) * (q k * r k) = 0 := by
    linear_combination (q i * r i) * o
  linarith [sq_nonneg (q i * r i)]

set_option maxHeartbeats 1000000 in
/-- **Three orthogonal interior rays**: one of them has its largest coordinate in the first place,
and its exponents are `0, b-a, b` or `0, b, b-a`. -/
theorem triple {p q r : Fin 3 → ℝ} {m n l : Fin 3 → ℤ} (hp : Expo t p m) (hq : Expo t q n)
    (hr : Expo t r l) (o1 : dot p q = 0) (o2 : dot p r = 0) (o3 : dot q r = 0) :
    ∃ a b, Sol t a b ∧
      (((m 1 - m 0 = b - a ∧ m 2 - m 0 = b) ∨ (m 1 - m 0 = b ∧ m 2 - m 0 = b - a)) ∨
       ((n 1 - n 0 = b - a ∧ n 2 - n 0 = b) ∨ (n 1 - n 0 = b ∧ n 2 - n 0 = b - a)) ∨
       ((l 1 - l 0 = b - a ∧ l 2 - l 0 = b) ∨ (l 1 - l 0 = b ∧ l 2 - l 0 = b - a))) := by
  obtain ⟨a, b, s, i, j, k, hi, x1, y1, e1⟩ := label h0 h1 hS hp hq o1
  obtain ⟨a', b', s', i', j', k', hi', x2, y2, e2⟩ := label h0 h1 hS hp hr o2
  obtain ⟨a'', b'', s'', i'', j'', k'', hi'', x3, y3, e3⟩ := label h0 h1 hS hq hr o3
  obtain ⟨rfl, rfl⟩ := s.unique h0 h1 hS s'
  obtain ⟨rfl, rfl⟩ := s.unique h0 h1 hS s''
  have od := s.odd hS
  have hb := s.2.1
  refine ⟨a, b, s, ?_⟩
  unfold dot at o1 o2 o3
  have n1 : i ≠ i' := by
    rintro rfl
    have : j = j' ∧ k = k' := by omega
    obtain ⟨rfl, rfl⟩ := this
    refine label_ne i j k ?_ x1 y1 x2 y2
    rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
  have n2 : i ≠ i'' := by
    rintro rfl
    have : j = j'' ∧ k = k'' := by omega
    obtain ⟨rfl, rfl⟩ := this
    refine label_ne (p := q) (q := p) (r := r) i j k ?_ (by linarith) (by linarith) x3 y3
    rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
  have n3 : i' ≠ i'' := by
    rintro rfl
    have : j' = j'' ∧ k' = k'' := by omega
    obtain ⟨rfl, rfl⟩ := this
    refine label_ne (p := r) (q := p) (r := q) i' j' k' ?_ (by linarith) (by linarith)
      (by linarith) (by linarith)
    rcases hi' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith
  clear x1 x2 x3 y1 y2 y3 o1 o2 o3 s s' s'' hp hq hr hS h0 h1
  rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hi' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  first
  | exact absurd rfl n1
  | (rcases hi'' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first
      | exact absurd rfl n2
      | exact absurd rfl n3
      | (rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;> omega))

/-- No side base: two orthogonal interior rays have no common orthogonal ray in a coordinate plane. -/
theorem no_side {p q r : Fin 3 → ℝ} {m n : Fin 3 → ℤ} (hp : Expo t p m) (hq : Expo t q n)
    (hr : r ≠ 0) (o1 : dot p q = 0) (o2 : dot p r = 0) (o3 : dot q r = 0) (hz : ∃ i, r i = 0) :
    False := by
  have key : ∀ i j k : Fin 3,
      ((i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 2 ∧ j = 0 ∧ k = 1)) →
      r i = 0 → False := by
    intro i j k hi z
    have ne : ∀ {p : Fin 3 → ℝ} {m}, Expo t p m → ∀ i, p i ≠ 0 := by
      rintro p m ⟨α, hα, h⟩ i
      rw [← abs_pos, h]; exact mul_pos hα (zpow_pos h0 _)
    have a1 : p j * r j + p k * r k = 0 := by
      unfold dot at o2
      rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rw [z] at o2 <;> linarith
    have a2 : q j * r j + q k * r k = 0 := by
      unfold dot at o3
      rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rw [z] at o3 <;> linarith
    have rk : r k ≠ 0 := by
      intro z'
      have z'' : r j = 0 := by
        rw [z', mul_zero, add_zero] at a1
        exact (mul_eq_zero.1 a1).resolve_left (ne hp j)
      apply hr; funext x
      have : x = i ∨ x = j ∨ x = k := by omega
      rcases this with rfl | rfl | rfl <;> assumption
    have c : p j * q k = p k * q j := by
      apply mul_right_cancel₀ rk
      linear_combination p j * a2 - q j * a1
    -- the exponents
    have ex : m j - m k = n j - n k := by
      obtain ⟨α, hα, hp⟩ := hp
      obtain ⟨β, hβ, hq⟩ := hq
      have c' := congrArg abs c
      rw [abs_mul, abs_mul, hp, hp, hq, hq] at c'
      have : t ^ (m j + n k) = t ^ (m k + n j) := by
        rw [zpow_add₀ h0.ne', zpow_add₀ h0.ne']
        apply mul_left_cancel₀ (mul_pos hα hβ).ne'
        linear_combination c'
      have := zpow_right_injective₀ h0 h1.ne this
      omega
    have sg : 0 < (p j * q j) * (p k * q k) := by
      have : (p j * q j) * (p k * q k) = (p j * q k) ^ 2 := by linear_combination -(p j * q k) * c
      rw [this]; have := mul_ne_zero (ne hp j) (ne hq k); positivity
    obtain ⟨a, b, s, i', j', k', hi', x, y, e⟩ := label h0 h1 hS hp hq o1
    have od := s.odd hS
    have : i = i' := by
      by_contra hn
      have : (j = i' ∧ (k = j' ∨ k = k')) ∨ (k = i' ∧ (j = j' ∨ j = k')) := by omega
      rcases this with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> linarith
    have : j = j' ∧ k = k' := by omega
    obtain ⟨rfl, rfl⟩ := this
    omega
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  exacts [key 0 1 2 (by simp) hi, key 1 0 2 (by simp) hi, key 2 0 1 (by simp) hi]

/-- **The 1s are pairwise not orthogonal.** -/
theorem sel_orth {p q : Fin 3 → ℝ} (hp : Sel t p) (hq : Sel t q) : dot p q ≠ 0 := by
  intro o
  -- interior 1s
  have dom : ∀ {p : Fin 3 → ℝ}, p 1 ≠ 0 → p 2 ≠ 0 → Sel t p → |p 1| < |p 0| ∧ |p 2| < |p 0| := by
    intro p n1 n2 h
    rcases h.2 with h | h | h | ⟨-, -, a, b, s, m, ⟨α, hα, hm⟩, h⟩
    · exact absurd h.1 n1
    · exact absurd h.2.1 n2
    · exact absurd h.1 n1
    · have lt : ∀ i, m 0 < m i → |p i| < |p 0| := fun i hi => by
        rw [hm, hm]; exact mul_lt_mul_of_pos_left (zpow_lt_zpow_right_of_lt_one₀ h0 h1 hi) hα
      have := s.1; have := s.2.1
      exact ⟨lt 1 (by omega), lt 2 (by omega)⟩
  -- interior and plane
  have mix : ∀ {x y u v : ℝ}, x ≠ 0 → Dom x y → |v| < |u| → x * u + y * v = 0 → False := by
    intro x y u v hx d hv e
    have e' : |x| * |u| = |y| * |v| := by rw [← abs_mul, ← abs_mul, ← abs_neg (y * v)]; congr 1; linarith
    have d' : |y| ≤ |x| := by rcases d with d | d; exacts [d.le, d.1.le]
    have := abs_pos.2 hx
    nlinarith [abs_nonneg v, abs_nonneg y]
  have two : ∀ {x y u v : ℝ}, x ≠ 0 → u ≠ 0 → Dom x y → Dom u v → x * u + y * v = 0 → False := by
    intro x y u v hx hu d d' e
    have e' : |x| * |u| = |y| * |v| := by rw [← abs_mul, ← abs_mul, ← abs_neg (y * v)]; congr 1; linarith
    have := abs_pos.2 hx
    have := abs_pos.2 hu
    rcases d with d | d
    · have : |v| ≤ |u| := by rcases d' with d | d; exacts [d.le, d.1.le]
      nlinarith [abs_nonneg v, abs_nonneg y]
    rcases d' with d' | d'
    · nlinarith [abs_nonneg v, abs_nonneg y, d.1]
    · have := mul_pos d.2 d'.2
      have : (x * u) * (y * v) = -(x * u) ^ 2 := by linear_combination (x * u) * e
      nlinarith [sq_nonneg (x * u)]
  have hp' := hp
  have hq' := hq
  obtain ⟨p0, hp⟩ := hp
  obtain ⟨q0, hq⟩ := hq
  unfold dot at o
  have m0 := mul_ne_zero p0 q0
  by_cases I : p 1 ≠ 0 ∧ p 2 ≠ 0 <;> by_cases J : q 1 ≠ 0 ∧ q 2 ≠ 0
  · rcases hp with h | h | h | ⟨-, -, a, b, s, m, hm, h⟩
    · exact I.1 h.1
    · exact I.2 h.2.1
    · exact I.1 h.1
    rcases hq with h' | h' | h' | ⟨-, -, a', b', s', n, hn, h'⟩
    · exact J.1 h'.1
    · exact J.2 h'.2.1
    · exact J.1 h'.1
    obtain ⟨rfl, rfl⟩ := s.unique h0 h1 hS s'
    obtain ⟨a', b', s', i, j, k, hi, -, -, e⟩ := label h0 h1 hS hm hn o
    obtain ⟨rfl, rfl⟩ := s.unique h0 h1 hS s'
    have od := s.odd hS
    have := s.1; have := s.2.1
    clear s s' hm hn o dom mix two hp' hq'
    rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  · obtain ⟨d1, d2⟩ := dom I.1 I.2 hp'
    rcases hq with h | h | h | h
    · rw [h.1, h.2] at o; exact m0 (by linarith)
    · rw [h.2.1] at o; exact mix q0 h.2.2 d1 (by linarith)
    · rw [h.1] at o; exact mix q0 h.2.2 d2 (by linarith)
    · exact J ⟨h.1, h.2.1⟩
  · obtain ⟨d1, d2⟩ := dom J.1 J.2 hq'
    rcases hp with h | h | h | h
    · rw [h.1, h.2] at o; exact m0 (by linarith)
    · rw [h.2.1] at o; exact mix p0 h.2.2 d1 (by linarith)
    · rw [h.1] at o; exact mix p0 h.2.2 d2 (by linarith)
    · exact I ⟨h.1, h.2.1⟩
  · rcases hp with h | h | h | h
    · rw [h.1, h.2] at o; exact m0 (by linarith)
    · rcases hq with g | g | g | g
      · rw [g.1, g.2] at o; exact m0 (by linarith)
      · rw [g.2.1] at o; exact two p0 q0 h.2.2 g.2.2 (by linarith)
      · rw [g.1, h.2.1] at o; exact m0 (by linarith)
      · exact J ⟨g.1, g.2.1⟩
    · rcases hq with g | g | g | g
      · rw [g.1, g.2] at o; exact m0 (by linarith)
      · rw [g.2.1, h.1] at o; exact m0 (by linarith)
      · rw [g.1] at o; exact two p0 q0 h.2.2 g.2.2 (by linarith)
      · exact J ⟨g.1, g.2.1⟩
    · exact I ⟨h.1, h.2.1⟩

end

/-- Of two orthogonal vectors in a plane one is nearer to the first axis. -/
theorem dom_or {x y u v : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (e : x * u + y * v = 0) : Dom x y ∨ Dom u v := by
  have e' : |x| * |u| = |y| * |v| := by rw [← abs_mul, ← abs_mul, ← abs_neg (y * v)]; congr 1; linarith
  have h1 := abs_pos.2 hx
  have h2 := abs_pos.2 hy
  have h3 := abs_pos.2 hu
  have h4 := abs_pos.2 hv
  rcases lt_trichotomy |y| |x| with l | l | l
  · exact Or.inl (Or.inl l)
  · have l' : |v| = |u| := by rw [l] at e'; exact (mul_left_cancel₀ h1.ne' e').symm
    by_cases s : 0 < x * y
    · exact Or.inl (Or.inr ⟨l, s⟩)
    · refine Or.inr (Or.inr ⟨l', ?_⟩)
      have s' := lt_of_le_of_ne (not_lt.1 s) (mul_ne_zero hx hy)
      have : (x * y) * (u * v) = -(x * u) ^ 2 := by linear_combination (x * u) * e
      have h5 : 0 < (x * u) ^ 2 := by have := mul_ne_zero hx hu; positivity
      by_contra hc
      nlinarith [mul_nonneg_of_nonpos_of_nonpos s'.le (not_lt.1 hc)]
  · refine Or.inr (Or.inl ?_)
    by_contra hc
    nlinarith [not_lt.1 hc]

/-- A base with an axis is met. -/
theorem sel_axis {p q r : Fin 3 → ℝ} (hq : q ≠ 0) (hr : r ≠ 0) (k : Fin 3) (hk : p k ≠ 0)
    (hp : ∀ i, i ≠ k → p i = 0) (o1 : dot p q = 0) (o2 : dot p r = 0) (o3 : dot q r = 0) :
    Sel t p ∨ Sel t q ∨ Sel t r := by
  unfold dot at o1 o2 o3
  have nz : ∀ {q : Fin 3 → ℝ}, q ≠ 0 → q 0 = 0 → q 1 = 0 → q 2 = 0 → False := by
    intro q h a b c; apply h; funext i; fin_cases i <;> assumption
  fin_cases k
  · exact Or.inl ⟨hk, Or.inl ⟨hp 1 (by decide), hp 2 (by decide)⟩⟩
  · have p0 := hp 0 (by decide)
    have p2 := hp 2 (by decide)
    simp only [Fin.mk_one] at hk
    rw [p0, p2] at o1 o2
    have q1 : q 1 = 0 := by simpa [hk] using o1
    have r1 : r 1 = 0 := by simpa [hk] using o2
    rw [q1] at o3
    right
    by_cases q0 : q 0 = 0
    · have q2 : q 2 ≠ 0 := fun h => nz hq q0 q1 h
      have r2 : r 2 = 0 := by simpa [q0, q2] using o3
      exact Or.inr ⟨fun h => nz hr h r1 r2, Or.inl ⟨r1, r2⟩⟩
    by_cases q2 : q 2 = 0
    · exact Or.inl ⟨q0, Or.inl ⟨q1, q2⟩⟩
    have r0 : r 0 ≠ 0 := fun h => nz hr h r1 (by simpa [h, q2] using o3)
    have r2 : r 2 ≠ 0 := fun h => r0 (by simpa [h, q0] using o3)
    rcases dom_or q0 q2 r0 r2 (by linarith) with d | d
    · exact Or.inl ⟨q0, Or.inr (Or.inr (Or.inl ⟨q1, q2, d⟩))⟩
    · exact Or.inr ⟨r0, Or.inr (Or.inr (Or.inl ⟨r1, r2, d⟩))⟩
  · have p0 := hp 0 (by decide)
    have p1 := hp 1 (by decide)
    simp only [Fin.reduceFinMk] at hk
    rw [p0, p1] at o1 o2
    have q1 : q 2 = 0 := by simpa [hk] using o1
    have r1 : r 2 = 0 := by simpa [hk] using o2
    rw [q1] at o3
    right
    by_cases q0 : q 0 = 0
    · have q2 : q 1 ≠ 0 := fun h => nz hq q0 h q1
      have r2 : r 1 = 0 := by simpa [q0, q2] using o3
      exact Or.inr ⟨fun h => nz hr h r2 r1, Or.inl ⟨r2, r1⟩⟩
    by_cases q2 : q 1 = 0
    · exact Or.inl ⟨q0, Or.inl ⟨q2, q1⟩⟩
    have r0 : r 0 ≠ 0 := fun h => nz hr h (by simpa [h, q2] using o3) r1
    have r2 : r 1 ≠ 0 := fun h => r0 (by simpa [h, q0] using o3)
    rcases dom_or q0 q2 r0 r2 (by linarith) with d | d
    · exact Or.inl ⟨q0, Or.inr (Or.inl ⟨q2, q1, d⟩)⟩
    · exact Or.inr ⟨r0, Or.inr (Or.inl ⟨r2, r1, d⟩)⟩

/-- A base in which two rays have a coordinate 0 contains an axis. -/
theorem axis_of_two {p q r : Fin 3 → ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (zp : ∃ i, p i = 0) (zq : ∃ i, q i = 0)
    (o1 : dot p q = 0) (o2 : dot p r = 0) (o3 : dot q r = 0) :
    Sel t p ∨ Sel t q ∨ Sel t r := by
  by_cases A : ∃ k, ∀ i, i ≠ k → p i = 0
  · obtain ⟨k, hk⟩ := A
    refine sel_axis hq hr k (fun h => hp (funext fun i => ?_)) hk o1 o2 o3
    by_cases e : i = k
    · rw [e]; exact h
    · exact hk i e
  by_cases B : ∃ k, ∀ i, i ≠ k → q i = 0
  · obtain ⟨k, hk⟩ := B
    have := sel_axis (t := t) hp hr k (fun h => hq (funext fun i => ?_)) hk (dot_comm p q ▸ o1) o3 o2
    · tauto
    by_cases e : i = k
    · rw [e]; exact h
    · exact hk i e
  -- both in a plane and no axis: the same plane
  have key : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → (∀ x : Fin 3, x = i ∨ x = j ∨ x = k) →
      (∀ p q : Fin 3 → ℝ, dot p q = p i * q i + p j * q j + p k * q k) → p i = 0 →
      Sel t p ∨ Sel t q ∨ Sel t r := by
    intro i j k ij ik jk all d z
    have pj : p j ≠ 0 := fun h => A ⟨k, fun x hx => by
      rcases all x with rfl | rfl | rfl; exacts [z, h, absurd rfl hx]⟩
    have pk : p k ≠ 0 := fun h => A ⟨j, fun x hx => by
      rcases all x with rfl | rfl | rfl; exacts [z, absurd rfl hx, h]⟩
    rw [d] at o1 o2 o3
    rw [z] at o1 o2
    have qi : q i = 0 := by
      by_contra qi
      obtain ⟨x, hx⟩ := zq
      rcases all x with rfl | rfl | rfl
      · exact qi hx
      · have : q k = 0 := by simpa [hx, pk] using o1
        exact B ⟨i, fun y hy => by rcases all y with rfl | rfl | rfl; exacts [absurd rfl hy, hx, this]⟩
      · have : q j = 0 := by simpa [hx, pj] using o1
        exact B ⟨i, fun y hy => by rcases all y with rfl | rfl | rfl; exacts [absurd rfl hy, this, hx]⟩
    have qk : q k ≠ 0 := fun h => B ⟨j, fun x hx => by
      rcases all x with rfl | rfl | rfl; exacts [qi, absurd rfl hx, h]⟩
    rw [qi] at o3
    have pos : 0 < p j ^ 2 + p k ^ 2 := by positivity
    have rk : r k = 0 := by
      have : r k * (q k * (p j ^ 2 + p k ^ 2)) = 0 := by
        linear_combination p j ^ 2 * o3 - p j * q j * o2 + p k * r k * o1
      exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero qk pos.ne')
    have rj : r j = 0 := by
      rw [rk] at o2; simpa [pj] using o2
    have r0 : ∀ x, x ≠ i → r x = 0 := fun x hx => by
      rcases all x with rfl | rfl | rfl; exacts [absurd rfl hx, rj, rk]
    have := sel_axis (t := t) hp hq i (fun h => hr (funext fun x => ?_)) r0
      (by rw [d, z, rj, rk]; ring) (by rw [d, qi, rj, rk]; ring) (by rw [d, z]; linarith)
    · tauto
    by_cases e : x = i
    · rw [e]; exact h
    · exact r0 x e
  obtain ⟨i, hi⟩ := zp
  fin_cases i
  · exact key 0 1 2 (by decide) (by decide) (by decide) (by decide) (fun p q => rfl) hi
  · exact key 1 0 2 (by decide) (by decide) (by decide) (by decide) (fun p q => by unfold dot; ring) hi
  · exact key 2 0 1 (by decide) (by decide) (by decide) (by decide) (fun p q => by unfold dot; ring) hi

/-- **Every base whose interior rays lie in `X(t)` is met.** -/
theorem sel_base (h0 : 0 < t) (h1 : t < 1) (hS : ¬SameParity t) {p q r : Fin 3 → ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (ep : (∀ i, p i ≠ 0) → ∃ m, Expo t p m) (eq : (∀ i, q i ≠ 0) → ∃ m, Expo t q m)
    (er : (∀ i, r i ≠ 0) → ∃ m, Expo t r m)
    (o1 : dot p q = 0) (o2 : dot p r = 0) (o3 : dot q r = 0) :
    Sel t p ∨ Sel t q ∨ Sel t r := by
  have o1' := dot_comm p q ▸ o1
  have o2' := dot_comm p r ▸ o2
  have o3' := dot_comm q r ▸ o3
  by_cases P : ∃ i, p i = 0 <;> by_cases Q : ∃ i, q i = 0 <;> by_cases R : ∃ i, r i = 0
  · exact axis_of_two hp hq hr P Q o1 o2 o3
  · exact axis_of_two hp hq hr P Q o1 o2 o3
  · have := axis_of_two (t := t) hp hr hq P R o2 o1 o3'; tauto
  · push Not at Q R
    obtain ⟨m, hm⟩ := eq Q; obtain ⟨n, hn⟩ := er R
    exact (no_side h0 h1 hS hm hn hp o3 o1' o2' P).elim
  · have := axis_of_two (t := t) hq hr hp Q R o3 o1' o2'; tauto
  · push Not at P R
    obtain ⟨m, hm⟩ := ep P; obtain ⟨n, hn⟩ := er R
    exact (no_side h0 h1 hS hm hn hq o2 o1 o3' Q).elim
  · push Not at P Q
    obtain ⟨m, hm⟩ := ep P; obtain ⟨n, hn⟩ := eq Q
    exact (no_side h0 h1 hS hm hn hr o1 o2 o3 R).elim
  · push Not at P Q R
    obtain ⟨m, hm⟩ := ep P; obtain ⟨n, hn⟩ := eq Q; obtain ⟨l, hl⟩ := er R
    obtain ⟨a, b, s, h⟩ := triple h0 h1 hS hm hn hl o1 o2 o3
    rcases h with h | h | h
    · exact Or.inl ⟨P 0, Or.inr (Or.inr (Or.inr ⟨P 1, P 2, a, b, s, m, hm, h⟩))⟩
    · exact Or.inr (Or.inl ⟨Q 0, Or.inr (Or.inr (Or.inr ⟨Q 1, Q 2, a, b, s, n, hn, h⟩))⟩)
    · exact Or.inr (Or.inr ⟨R 0, Or.inr (Or.inr (Or.inr ⟨R 1, R 2, a, b, s, l, hl, h⟩))⟩)

end OneGenerator
