import NineTriples.Statement

/-! # Numbers `c₀ + c₁ v + … + c₄ v⁴` for a root `v` of a quintic -/

namespace NineTriples

/-- Five whole-number coefficients. -/
structure Quint where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  deriving DecidableEq

namespace Quint

noncomputable def val (v : ℝ) (p : Quint) : ℝ := p.a + p.b * v + p.c * v ^ 2 + p.d * v ^ 3 + p.e * v ^ 4

def add (p q : Quint) : Quint := ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d, p.e + q.e⟩
def scale (n : ℤ) (p : Quint) : Quint := ⟨n * p.a, n * p.b, n * p.c, n * p.d, n * p.e⟩

/-- Times `v`, with `v⁵ = r₀ + … + r₄ v⁴`. -/
def shift (r p : Quint) : Quint := ⟨p.e * r.a, p.a + p.e * r.b, p.b + p.e * r.c, p.c + p.e * r.d, p.d + p.e * r.e⟩

def mul (r p q : Quint) : Quint :=
  add (scale p.a q) (shift r (add (scale p.b q) (shift r (add (scale p.c q) (shift r (add (scale p.d q) (shift r (scale p.e q))))))))

variable {v : ℝ} {r : Quint}

lemma val_add (p q : Quint) : (add p q).val v = p.val v + q.val v := by simp only [val, add]; push_cast; ring
lemma val_scale (n : ℤ) (p : Quint) : (scale n p).val v = n * p.val v := by simp only [val, scale]; push_cast; ring
lemma val_shift (h : v ^ 5 = r.val v) (p : Quint) : (shift r p).val v = v * p.val v := by
  simp only [val, shift] at h ⊢; push_cast; linear_combination -(p.e : ℝ) * h
lemma val_mul (h : v ^ 5 = r.val v) (p q : Quint) : (mul r p q).val v = p.val v * q.val v := by
  simp only [mul, val_add, val_scale, val_shift h]
  simp only [val]; ring

/-- `2⁸⁰`. -/
def N : ℤ := 2 ^ 80

/-- A lower bound of `N⁴ · p(v)` for `l < N v < l + 1`: negative coefficients at the upper end. -/
def low (l : ℤ) (p : Quint) : ℤ :=
  let t (c : ℤ) (k : ℕ) : ℤ := (if 0 ≤ c then c * l ^ k else c * (l + 1) ^ k) * N ^ (4 - k)
  t p.a 0 + t p.b 1 + t p.c 2 + t p.d 3 + t p.e 4

/-- Positive on the whole interval. -/
def isPos (l : ℕ) (p : Quint) : Bool := decide (0 < low l p)
def isNonzero (l : ℕ) (p : Quint) : Bool := isPos l p || isPos l (scale (-1) p)

lemma term (l : ℕ) {w : ℝ} (h1 : (l : ℝ) ≤ w) (h2 : w ≤ l + 1) (c : ℤ) (k : ℕ) :
    ((if 0 ≤ c then c * (l : ℤ) ^ k else c * ((l : ℤ) + 1) ^ k : ℤ) : ℝ) ≤ c * w ^ k := by
  have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  split_ifs with h
  · push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0 h1 k) (by exact_mod_cast h)
  · push_cast
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (l0.trans h1) h2 k) (by exact_mod_cast (not_le.1 h).le)

lemma val_pos {l : ℕ} (h1 : (l : ℝ) < N * v) (h2 : N * v < l + 1) {p : Quint} (hp : isPos l p = true) : 0 < p.val v := by
  have hp := of_decide_eq_true hp
  have hp' : (0 : ℝ) < (low l p : ℤ) := by exact_mod_cast hp
  have n0 : (0 : ℝ) < (N : ℤ) := by exact_mod_cast (by decide : 0 < N)
  have t := term l h1.le h2.le
  have key : ((low l p : ℤ) : ℝ) ≤ (N : ℝ) ^ 4 * p.val v := by
    have e : (N : ℝ) ^ 4 * p.val v = p.a * (N * v) ^ 0 * N ^ 4 + p.b * (N * v) ^ 1 * N ^ 3 + p.c * (N * v) ^ 2 * N ^ 2 + p.d * (N * v) ^ 3 * N ^ 1 +
        p.e * (N * v) ^ 4 * N ^ 0 := by simp only [val]; ring
    rw [e]
    simp only [low, Int.cast_add, Int.cast_mul _ (_ ^ _), Int.cast_pow]
    have q := fun (c : ℤ) (k j : ℕ) => mul_le_mul_of_nonneg_right (t c k) (pow_nonneg n0.le j)
    exact add_le_add (add_le_add (add_le_add (add_le_add (q _ 0 4) (q _ 1 3)) (q _ 2 2)) (q _ 3 1)) (q _ 4 0)
  exact pos_of_mul_pos_right (hp'.trans_le key) (by positivity)

lemma val_ne {l : ℕ} (h1 : (l : ℝ) < N * v) (h2 : N * v < l + 1) {p : Quint} (hp : isNonzero l p = true) : p.val v ≠ 0 := by
  rcases Bool.or_eq_true_iff.1 hp with h | h
  · exact (val_pos h1 h2 h).ne'
  · have := val_pos h1 h2 h
    rw [val_scale] at this
    intro e; rw [e] at this; simp at this

end Quint

end NineTriples
