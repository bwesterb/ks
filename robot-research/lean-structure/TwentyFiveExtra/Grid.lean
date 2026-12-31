import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The grid over the two free parameters of the ring

`c i > 0` with `c i ^ 2 + (c (i+2) * c (i+3)) ^ 2 = 1`.  With `a = (c 2 c 3)²`, `b = (c 3 c 4)²` everything is a function of `(a, b)` in the unit square.
`grid`: `4 ∑ c i c (i+1) ≤ ∑ c i + ∑ c (i-1) c i c (i+1) + 6.0367`.  The square is cut into four, again and again, until on each small square the bounds
of the ends suffice; whole numbers only, checked by the kernel.
-/

namespace TwentyFiveExtra

/-! ### The program -/

/-- `f a`; the kernel computes `a` first. -/
def fc {α : Type} (a : Nat) (f : Nat → α) : α := Nat.casesOn a (f 0) fun b => f (Nat.succ b)

@[simp] lemma fc_eq {α : Type} (a : Nat) (f : Nat → α) : fc a f = f a := by cases a <;> rfl

/-- A square root, by Newton's method (its result is checked where it is used). -/
def isq (n : Nat) : Nat :=
  let s := fun x => (x + n / x) / 2
  fc (2 ^ (Nat.log2 n / 2 + 1)) fun x => fc (s x) fun x => fc (s x) fun x => fc (s x) fun x => fc (s x) fun x => fc (s x) s

/-- `lo p q / 2^20 ≤ √(p/q)`. -/
def lo (p q : Nat) : Nat := fc (p * 2 ^ 40 / q) fun n => fc (isq n - 1) fun r => cond (Nat.ble (r * r) n) r 0

/-- `√(p/q) ≤ up p q / 2^20`, if `p ≤ q`. -/
def up (p q : Nat) : Nat := fc (p * 2 ^ 40 / q + 1) fun n => fc (isq n + 1) fun r => cond (Nat.ble n (r * r)) r (2 ^ 20)

/-- One small square: `a` in `[i, i+1]/M`, `b` in `[j, j+1]/M`.  Skipped if `a` cannot be the largest of the five. -/
def leaf (M i j : Nat) : Bool :=
  fc (M * (i + (j + 1)) - i * (j + 1)) fun e => fc (M * (i + 1 + j) - (i + 1) * j) fun f =>
  or (Nat.blt (i + 1) j) <| or (Nat.blt ((i + 1) * M) ((M - (i + 1)) * (M - (j + 1)))) <| or (Nat.blt ((i + 1) * f) (j * (M - (i + 1)) * M)) <|
  or (Nat.blt ((i + 1) * e) (i * (M - (j + 1)) * M)) <|
  fc (lo (M - (i + 1)) M) fun c0 => fc (lo (M - (j + 1)) M) fun c1 => fc (lo (M * i) e) fun c2 =>
  fc (lo (M * M - (M - i) * (M - j)) (M * M)) fun c3 => fc (lo (M * j) f) fun c4 =>
  Nat.ble (4 * (up (i + 1) M + up (j + 1) M + up ((j + 1) * (M - i)) e + up ((M - i) * (M - j)) (M * M) + up ((i + 1) * (M - j)) f) * 2 ^ 40)
    ((c0 + c1 + c2 + c3 + c4) * 2 ^ 40 + (c4 * c0 * c1 + c0 * c1 * c2 + c1 * c2 * c3 + c2 * c3 * c4 + c3 * c4 * c0) + 60367 * 2 ^ 60 / 10000)

/-- Cut into four, at most `k` times. -/
def chk : Nat → Nat → Nat → Nat → Bool
  | 0, M, i, j => leaf M i j
  | k + 1, M, i, j => or (leaf M i j) (fc (2 * M) fun M => fc (2 * i) fun i => fc (2 * j) fun j =>
      and (chk k M i j) (and (chk k M i (j + 1)) (and (chk k M (i + 1) j) (chk k M (i + 1) (j + 1)))))

set_option maxRecDepth 100000 in
theorem chk_ok : chk 9 1 0 0 = true := by decide +kernel

/-! ### Soundness -/

attribute [irreducible] isq

lemma sq_le {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

lemma cond_of (r n s : Nat) (b : Nat) : (r ≤ b ∧ cond (Nat.ble r b) n s = n) ∨ cond (Nat.ble r b) n s = s := by
  cases h : Nat.ble r b
  · exact Or.inr rfl
  · exact Or.inl ⟨Nat.le_of_ble_eq_true h, rfl⟩

lemma lo_nat (p q : Nat) : lo p q = 0 ∨ lo p q * lo p q ≤ p * 2 ^ 40 / q := by
  simp only [lo, fc_eq]
  generalize isq (p * 2 ^ 40 / q) - 1 = r
  generalize p * 2 ^ 40 / q = n
  rcases cond_of (r * r) r 0 n with ⟨h, e⟩ | e
  · rw [e]; exact Or.inr h
  · exact Or.inl e

lemma up_nat (p q : Nat) : up p q = 2 ^ 20 ∨ p * 2 ^ 40 / q + 1 ≤ up p q * up p q := by
  simp only [up, fc_eq]
  generalize isq (p * 2 ^ 40 / q + 1) + 1 = r
  generalize p * 2 ^ 40 / q + 1 = n
  rcases cond_of n r (2 ^ 20) (r * r) with ⟨h, e⟩ | e
  · rw [e]; exact Or.inr h
  · exact Or.inl e

lemma lo_le {p q : Nat} {x : ℝ} (hx : 0 ≤ x) (h : (p : ℝ) ≤ x ^ 2 * q) : (lo p q : ℝ) ≤ x * 2 ^ 20 := by
  rcases lo_nat p q with e | h1
  · rw [e, Nat.cast_zero]; positivity
  generalize lo p q = r at *
  rcases Nat.eq_zero_or_pos q with q0 | q0
  · subst q0; rw [Nat.div_zero, Nat.le_zero, mul_self_eq_zero] at h1; rw [h1, Nat.cast_zero]; positivity
  have h2 := (Nat.le_div_iff_mul_le q0).1 h1
  have h3 : (r : ℝ) * r * q ≤ p * 2 ^ 40 := by exact_mod_cast h2
  have q1 : (0 : ℝ) < q := by exact_mod_cast q0
  refine sq_le (le_of_mul_le_mul_right (a := (q : ℝ)) ?_ q1) (by positivity)
  calc (r : ℝ) ^ 2 * (q : ℝ) = (r : ℝ) * r * q := by ring
    _ ≤ (p : ℝ) * 2 ^ 40 := h3
    _ ≤ x ^ 2 * q * 2 ^ 40 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

lemma le_up {p q : Nat} {x : ℝ} (hx : x ≤ 1) (q0 : 0 < q) (h : x ^ 2 * q ≤ p) : x * 2 ^ 20 ≤ up p q := by
  rcases up_nat p q with e | h1
  · rw [e, Nat.cast_pow, Nat.cast_ofNat]; linarith
  generalize up p q = r at *
  have h2 : p * 2 ^ 40 < (p * 2 ^ 40 / q + 1) * q := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add q0
  have h3 : (p : ℝ) * 2 ^ 40 < (r * r) * q := by exact_mod_cast h2.trans_le (Nat.mul_le_mul_right q h1)
  have q1 : (0 : ℝ) < q := by exact_mod_cast q0
  refine sq_le (le_of_mul_le_mul_right (a := (q : ℝ)) ?_ q1) (Nat.cast_nonneg r)
  calc (x * 2 ^ 20) ^ 2 * (q : ℝ) = x ^ 2 * q * 2 ^ 40 := by ring
    _ ≤ (p : ℝ) * 2 ^ 40 := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ (r : ℝ) * r * q := h3.le
    _ = _ := by ring

attribute [irreducible] lo up

/-- The five numbers, given by `a`, `b`. -/
structure Five (c0 c1 c2 c3 c4 a b : ℝ) : Prop where
  h0 : 0 < c0
  h1 : 0 < c1
  h2 : 0 < c2
  h3 : 0 < c3
  h4 : 0 < c4
  a0 : 0 ≤ a
  a1 : a ≤ 1
  b0 : 0 ≤ b
  b1 : b ≤ 1
  e0 : c0 ^ 2 = 1 - a
  e1 : c1 ^ 2 = 1 - b
  e2 : c2 ^ 2 * (a + b - a * b) = a
  e3 : c3 ^ 2 = a + b - a * b
  e4 : c4 ^ 2 * (a + b - a * b) = b

/-- The aim. -/
def Goal (c0 c1 c2 c3 c4 : ℝ) : Prop :=
  4 * (c2 * c3 + c3 * c4 + c4 * c0 + c0 * c1 + c1 * c2) ≤ (c0 + c1 + c2 + c3 + c4) + (c4 * c0 * c1 + c0 * c1 * c2 + c1 * c2 * c3 + c2 * c3 * c4 + c3 * c4 * c0) + 6.0367

/-- The fraction `c² = a / (a + b - a b)` lies between its values at the corners. -/
lemma frac {M i j a b c : ℝ} (M0 : 0 < M) (i0 : 0 ≤ i) (j0 : 0 ≤ j) (hi : i + 1 ≤ M) (hj : j + 1 ≤ M) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (a1 : a ≤ 1) (b1 : b ≤ 1)
    (ha : i ≤ a * M) (ha' : a * M ≤ i + 1) (hb : j ≤ b * M) (hb' : b * M ≤ j + 1) (d0 : 0 < a + b - a * b) (e : c ^ 2 * (a + b - a * b) = a) :
    M * i ≤ c ^ 2 * (M * (i + (j + 1)) - i * (j + 1)) ∧ c ^ 2 * (M * (i + 1 + j) - (i + 1) * j) ≤ M * (i + 1) := by
  have s1 : 0 ≤ M * (1 - a) := mul_nonneg M0.le (by linarith)
  constructor
  · have x1 : i * (b * M) ≤ (a * M) * (j + 1) := mul_le_mul ha hb' (by positivity) (by positivity)
    have x2 : i * (b * M) * (M * (1 - a)) ≤ (a * M) * (j + 1) * (M - i) := mul_le_mul x1 (by linarith) s1 (by positivity)
    have y : i * b * (M * (1 - a)) ≤ a * (j + 1) * (M - i) := le_of_mul_le_mul_left (by linarith) M0
    refine le_of_mul_le_mul_right ?_ d0
    calc M * i * (a + b - a * b) ≤ a * (M * (i + (j + 1)) - i * (j + 1)) := by linarith
      _ = (c ^ 2 * (a + b - a * b)) * (M * (i + (j + 1)) - i * (j + 1)) := by rw [e]
      _ = _ := by ring
  · have x1 : j * (a * M) ≤ (b * M) * (i + 1) := mul_le_mul hb ha' (by positivity) (by positivity)
    have x2 : j * (a * M) * (M - (i + 1)) ≤ (b * M) * (i + 1) * (M * (1 - a)) := mul_le_mul x1 (by linarith) (by linarith) (by positivity)
    have y : j * a * (M - (i + 1)) ≤ b * (i + 1) * (M * (1 - a)) := le_of_mul_le_mul_left (by linarith) M0
    refine le_of_mul_le_mul_right ?_ d0
    calc c ^ 2 * (M * (i + 1 + j) - (i + 1) * j) * (a + b - a * b) = (c ^ 2 * (a + b - a * b)) * (M * (i + 1 + j) - (i + 1) * j) := by ring
      _ = a * (M * (i + 1 + j) - (i + 1) * j) := by rw [e]
      _ ≤ _ := by linarith

/-- A square that is skipped because another number would be larger than `a`. -/
lemma skip {M i a c g h : ℝ} (M0 : 0 < M) (hi : a * M ≤ i + 1) (g0 : 0 ≤ g) (e : c ^ 2 * g ≤ M * h) (m : 1 - c ^ 2 ≤ a) : ¬(i + 1) * g < (g - M * h) * M := by
  intro H
  have h1 : (1 - a) * g ≤ M * h := (mul_le_mul_of_nonneg_right (by linarith) g0).trans e
  have h2 := mul_le_mul_of_nonneg_left h1 M0.le
  have h3 := mul_le_mul_of_nonneg_right hi g0
  linarith

lemma prod3 {p q r : ℕ} {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : (p : ℝ) ≤ x * 2 ^ 20) (h2 : (q : ℝ) ≤ y * 2 ^ 20) (h3 : (r : ℝ) ≤ z * 2 ^ 20) :
    (p : ℝ) * q * r ≤ x * y * z * 2 ^ 60 := by
  have a1 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  have a2 := mul_le_mul a1 h3 (Nat.cast_nonneg _) (by positivity)
  exact a2.trans (le_of_eq (by ring))

/-- From whole numbers to the aim. -/
lemma finish {c0 c1 c2 c3 c4 : ℝ} (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) (h3 : 0 < c3) (h4 : 0 < c4) {l0 l1 l2 l3 l4 u0 u1 u2 u3 u4 k : ℕ}
    (L0 : (l0 : ℝ) ≤ c0 * 2 ^ 20) (L1 : (l1 : ℝ) ≤ c1 * 2 ^ 20) (L2 : (l2 : ℝ) ≤ c2 * 2 ^ 20) (L3 : (l3 : ℝ) ≤ c3 * 2 ^ 20) (L4 : (l4 : ℝ) ≤ c4 * 2 ^ 20)
    (U0 : c2 * c3 * 2 ^ 20 ≤ u0) (U1 : c3 * c4 * 2 ^ 20 ≤ u1) (U2 : c4 * c0 * 2 ^ 20 ≤ u2) (U3 : c0 * c1 * 2 ^ 20 ≤ u3) (U4 : c1 * c2 * 2 ^ 20 ≤ u4)
    (K : (k : ℝ) ≤ 6.0367 * 2 ^ 60)
    (H : 4 * (u0 + u1 + u2 + u3 + u4) * 2 ^ 40 ≤
      (l0 + l1 + l2 + l3 + l4) * 2 ^ 40 + (l4 * l0 * l1 + l0 * l1 * l2 + l1 * l2 * l3 + l2 * l3 * l4 + l3 * l4 * l0) + k) : Goal c0 c1 c2 c3 c4 := by
  have t0 := prod3 h4.le h0.le L4 L0 L1
  have t1 := prod3 h0.le h1.le L0 L1 L2
  have t2 := prod3 h1.le h2.le L1 L2 L3
  have t3 := prod3 h2.le h3.le L2 L3 L4
  have t4 := prod3 h3.le h4.le L3 L4 L0
  have H' : (4 * (u0 + u1 + u2 + u3 + u4) * 2 ^ 40 : ℝ) ≤
      (l0 + l1 + l2 + l3 + l4) * 2 ^ 40 + (l4 * l0 * l1 + l0 * l1 * l2 + l1 * l2 * l3 + l2 * l3 * l4 + l3 * l4 * l0) + k := by exact_mod_cast H
  unfold Goal
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 60)
  have e60 : (2 : ℝ) ^ 60 = 2 ^ 20 * 2 ^ 40 := by norm_num
  linarith

lemma const_le : ((60367 * 2 ^ 60 / 10000 : ℕ) : ℝ) ≤ 6.0367 * 2 ^ 60 := by
  refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast; norm_num

set_option maxHeartbeats 1000000 in
lemma leaf_ok {c0 c1 c2 c3 c4 a b : ℝ} (F : Five c0 c1 c2 c3 c4 a b) (m1 : b ≤ a) (m2 : (c4 * c0) ^ 2 ≤ a) (m3 : (c0 * c1) ^ 2 ≤ a) (m4 : (c1 * c2) ^ 2 ≤ a)
    {M i j : Nat} (hi : i + 1 ≤ M) (hj : j + 1 ≤ M) (ha : (i : ℝ) ≤ a * M) (ha' : a * M ≤ i + 1) (hb : (j : ℝ) ≤ b * M) (hb' : b * M ≤ j + 1)
    (h : leaf M i j = true) : Goal c0 c1 c2 c3 c4 := by
  obtain ⟨h0, h1, h2, h3, h4, a0, a1, b0, b1, e0, e1, e2, e3, e4⟩ := F
  have M0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have d0 : 0 < a + b - a * b := by rw [← e3]; positivity
  have hiR : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
  have hjR : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have ne : i * (j + 1) ≤ M * (i + (j + 1)) := (Nat.mul_le_mul_left i hj).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left M (by omega))
  have nf : (i + 1) * j ≤ M * (i + 1 + j) := Nat.mul_le_mul hi (by omega)
  have ce : ((M * (i + (j + 1)) - i * (j + 1) : ℕ) : ℝ) = M * (i + (j + 1)) - i * (j + 1) := by rw [Nat.cast_sub ne]; push_cast; ring
  have cf : ((M * (i + 1 + j) - (i + 1) * j : ℕ) : ℝ) = M * (i + 1 + j) - (i + 1) * j := by rw [Nat.cast_sub nf]; push_cast; ring
  have c1' : ((M - (i + 1) : ℕ) : ℝ) = M - (i + 1) := by rw [Nat.cast_sub hi]; push_cast; ring
  have c2' : ((M - (j + 1) : ℕ) : ℝ) = M - (j + 1) := by rw [Nat.cast_sub hj]; push_cast; ring
  have c3' : ((M - i : ℕ) : ℝ) = M - i := by rw [Nat.cast_sub (by omega)]
  have c4' : ((M - j : ℕ) : ℝ) = M - j := by rw [Nat.cast_sub (by omega)]
  obtain ⟨E2, E2'⟩ := frac M0 i0 j0 hiR hjR a0 b0 a1 b1 ha ha' hb hb' d0 e2
  obtain ⟨E4, E4'⟩ := frac M0 j0 i0 hjR hiR b0 a0 b1 a1 hb hb' ha ha' (by linarith) (by rw [add_comm b a, mul_comm b a]; exact e4)
  have fe : (M : ℝ) * (j + 1 + i) - (j + 1) * i = M * (i + (j + 1)) - i * (j + 1) := by ring
  have ff : (M : ℝ) * (j + (i + 1)) - j * (i + 1) = M * (i + 1 + j) - (i + 1) * j := by ring
  rw [fe] at E4'
  rw [ff] at E4
  have r2 : (c4 * c0) ^ 2 = 1 - c2 ^ 2 := by
    have : ((c4 * c0) ^ 2 - (1 - c2 ^ 2)) * (a + b - a * b) = 0 := by rw [mul_pow, e0]; linear_combination (1 - a) * e4 + e2
    linarith [(mul_eq_zero.1 this).resolve_right d0.ne']
  have r4 : (c1 * c2) ^ 2 = 1 - c4 ^ 2 := by
    have : ((c1 * c2) ^ 2 - (1 - c4 ^ 2)) * (a + b - a * b) = 0 := by rw [mul_pow, e1]; linear_combination (1 - b) * e2 + e4
    linarith [(mul_eq_zero.1 this).resolve_right d0.ne']
  have r0 : (c2 * c3) ^ 2 = a := by rw [mul_pow, e3, e2]
  have r1 : (c3 * c4) ^ 2 = b := by rw [mul_pow, e3, mul_comm, e4]
  have r3 : (c0 * c1) ^ 2 = (1 - a) * (1 - b) := by rw [mul_pow, e0, e1]
  have ep : 0 < (M : ℝ) * (i + (j + 1)) - i * (j + 1) := by
    have := mul_nonneg i0 (by linarith : (0 : ℝ) ≤ M - (j + 1))
    have := mul_pos M0 (by linarith : (0 : ℝ) < j + 1)
    linarith
  have fp : 0 < (M : ℝ) * (i + 1 + j) - (i + 1) * j := by
    have := mul_nonneg j0 (by linarith : (0 : ℝ) ≤ M - (i + 1))
    have := mul_pos M0 (by linarith : (0 : ℝ) < i + 1)
    linarith
  have ep' : 0 < M * (i + (j + 1)) - i * (j + 1) := by have := ep; rw [← ce] at this; exact_mod_cast this
  have fp' : 0 < M * (i + 1 + j) - (i + 1) * j := by have := fp; rw [← cf] at this; exact_mod_cast this
  simp only [leaf, fc_eq, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h
  · exfalso
    have k : (i : ℝ) + 1 < j := by exact_mod_cast Nat.le_of_ble_eq_true h
    linarith [mul_le_mul_of_nonneg_right m1 M0.le]
  · exfalso
    have k : (((i + 1) * M : ℕ) : ℝ) < (((M - (i + 1)) * (M - (j + 1)) : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h
    rw [Nat.cast_mul, Nat.cast_mul, c1', c2', Nat.cast_add, Nat.cast_one] at k
    have k2 := mul_le_mul (by linarith : (M : ℝ) - (i + 1) ≤ M * (1 - a)) (by linarith : (M : ℝ) - (j + 1) ≤ M * (1 - b)) (by linarith)
      (mul_nonneg M0.le (by linarith))
    rw [r3] at m3
    have k3 := mul_le_mul_of_nonneg_left m3 (mul_pos M0 M0).le
    have k4 := mul_le_mul_of_nonneg_right ha' M0.le
    linarith
  · have k : (((i + 1) * (M * (i + 1 + j) - (i + 1) * j) : ℕ) : ℝ) < ((j * (M - (i + 1)) * M : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h
    rw [Nat.cast_mul, cf, Nat.cast_mul, Nat.cast_mul, c1', Nat.cast_add, Nat.cast_one] at k
    rw [r2] at m2
    exact absurd (k.trans_eq (by ring)) (skip M0 ha' fp.le E2' m2)
  · have k : (((i + 1) * (M * (i + (j + 1)) - i * (j + 1)) : ℕ) : ℝ) < ((i * (M - (j + 1)) * M : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true h
    rw [Nat.cast_mul, ce, Nat.cast_mul, Nat.cast_mul, c2', Nat.cast_add, Nat.cast_one] at k
    rw [r4] at m4
    exact absurd (k.trans_eq (by ring)) (skip M0 ha' ep.le E4' m4)
  · have H := Nat.le_of_ble_eq_true h
    have le1 : ∀ x : ℝ, x ^ 2 ≤ 1 → x ≤ 1 := fun x hx => sq_le (by rw [one_pow]; exact hx) zero_le_one
    have ij : ((M : ℝ) * (1 - a)) * (M * (1 - b)) ≤ (M - i) * (M - j) :=
      mul_le_mul (by linarith) (by linarith) (mul_nonneg M0.le (by linarith)) (by linarith)
    have nn : (M - i) * (M - j) ≤ M * M := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    refine finish h0 h1 h2 h3 h4 (lo_le h0.le ?_) (lo_le h1.le ?_) (lo_le h2.le ?_) (lo_le h3.le ?_) (lo_le h4.le ?_) (le_up (le1 _ ?_) ?_ ?_) (le_up (le1 _ ?_) ?_ ?_)
      (le_up (le1 _ ?_) ep' ?_) (le_up (le1 _ ?_) ?_ ?_) (le_up (le1 _ ?_) fp' ?_) const_le H
    · rw [c1', e0]; linarith
    · rw [c2', e1]; linarith
    · rw [ce, Nat.cast_mul]; exact E2
    · rw [Nat.cast_sub nn, e3, Nat.cast_mul, Nat.cast_mul, c3', c4']; linarith
    · rw [cf, Nat.cast_mul]; exact E4
    · rw [r0]; exact a1
    · omega
    · rw [r0, Nat.cast_add, Nat.cast_one]; exact ha'
    · rw [r1]; exact b1
    · omega
    · rw [r1, Nat.cast_add, Nat.cast_one]; exact hb'
    · rw [r2]; linarith [sq_nonneg c2]
    · rw [r2, ce, Nat.cast_mul, c3', Nat.cast_add, Nat.cast_one]; linarith
    · rw [r3]; exact mul_le_one₀ (by linarith) (by linarith) (by linarith)
    · exact Nat.mul_pos (by omega) (by omega)
    · rw [r3, Nat.cast_mul, Nat.cast_mul, c3', c4']; linarith
    · rw [r4]; linarith [sq_nonneg c4]
    · rw [r4, cf, Nat.cast_mul, c4', Nat.cast_add, Nat.cast_one]; linarith

lemma chk_sound {c0 c1 c2 c3 c4 a b : ℝ} (F : Five c0 c1 c2 c3 c4 a b) (m1 : b ≤ a) (m2 : (c4 * c0) ^ 2 ≤ a) (m3 : (c0 * c1) ^ 2 ≤ a) (m4 : (c1 * c2) ^ 2 ≤ a) :
    ∀ (k : Nat) {M i j : Nat}, i + 1 ≤ M → j + 1 ≤ M → (i : ℝ) ≤ a * M → a * M ≤ i + 1 → (j : ℝ) ≤ b * M → b * M ≤ j + 1 → chk k M i j = true →
      Goal c0 c1 c2 c3 c4
  | 0, _, _, _, h1, h2, h3, h4, h5, h6, h => leaf_ok F m1 m2 m3 m4 h1 h2 h3 h4 h5 h6 h
  | k + 1, M, i, j, h1, h2, h3, h4, h5, h6, h => by
    simp only [chk, fc_eq, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨p1, p2, p3, p4⟩
    · exact leaf_ok F m1 m2 m3 m4 h1 h2 h3 h4 h5 h6 h
    have R := fun {i j : Nat} => chk_sound F m1 m2 m3 m4 k (M := 2 * M) (i := i) (j := j)
    rcases le_total (a * M) (i + 1 / 2) with ca | ca <;> rcases le_total (b * M) (j + 1 / 2) with cb | cb
    · exact R (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) p1
    · exact R (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) p2
    · exact R (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) p3
    · exact R (by omega) (by omega) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) p4

/-- **The grid inequality.** -/
theorem grid {c : Fin 5 → ℝ} (pos : ∀ i, 0 < c i) (rel : ∀ i, c i ^ 2 + (c (i + 2) * c (i + 3)) ^ 2 = 1) :
    4 * ∑ i, c i * c (i + 1) ≤ ∑ i, c i + ∑ i, c (i - 1) * c i * c (i + 1) + 6.0367 := by
  obtain ⟨n, -, hn⟩ := Finset.exists_max_image Finset.univ (fun i => (c (i + 2) * c (i + 3)) ^ 2) ⟨0, Finset.mem_univ _⟩
  -- turn the ring
  let d : Fin 5 → ℝ := fun i => c (i + n)
  have sh : ∀ f : Fin 5 → ℝ, ∑ i, f (i + n) = ∑ i, f i := fun f => Equiv.sum_comp (Equiv.addRight n) f
  have s1 : ∑ i, d i * d (i + 1) = ∑ i, c i * c (i + 1) := by
    rw [← sh fun i => c i * c (i + 1)]; exact Finset.sum_congr rfl fun i _ => by simp only [d, add_right_comm]
  have s2 : ∑ i, d i = ∑ i, c i := sh c
  have s3 : ∑ i, d (i - 1) * d i * d (i + 1) = ∑ i, c (i - 1) * c i * c (i + 1) := by
    rw [← sh fun i => c (i - 1) * c i * c (i + 1)]; exact Finset.sum_congr rfl fun i _ => by simp only [d, add_right_comm, sub_add_eq_add_sub]
  have rd : ∀ i, d i ^ 2 + (d (i + 2) * d (i + 3)) ^ 2 = 1 := fun i => by
    have := rel (i + n); simp only [d]; rwa [add_right_comm i 2, add_right_comm i 3]
  have md : ∀ i, (d (i + 2) * d (i + 3)) ^ 2 ≤ (d 2 * d 3) ^ 2 := fun i => by
    have := hn (i + n) (Finset.mem_univ _); simp only [d]; rwa [add_right_comm i 2, add_right_comm i 3, add_comm 2 n, add_comm 3 n]
  have pd : ∀ i, 0 < d i := fun i => pos _
  rw [← s1, ← s2, ← s3]
  have r0 : d 0 ^ 2 + (d 2 * d 3) ^ 2 = 1 := rd 0
  have r1 : d 1 ^ 2 + (d 3 * d 4) ^ 2 = 1 := rd 1
  have r2 : d 2 ^ 2 + (d 4 * d 0) ^ 2 = 1 := rd 2
  have r3 : d 3 ^ 2 + (d 0 * d 1) ^ 2 = 1 := rd 3
  have r4 : d 4 ^ 2 + (d 1 * d 2) ^ 2 = 1 := rd 4
  have q3 : d 3 ^ 2 = (d 2 * d 3) ^ 2 + (d 3 * d 4) ^ 2 - (d 2 * d 3) ^ 2 * (d 3 * d 4) ^ 2 := by
    have : (d 0 * d 1) ^ 2 = (1 - (d 2 * d 3) ^ 2) * (1 - (d 3 * d 4) ^ 2) := by rw [mul_pow]; congr 1 <;> linarith
    linarith
  have F : Five (d 0) (d 1) (d 2) (d 3) (d 4) ((d 2 * d 3) ^ 2) ((d 3 * d 4) ^ 2) :=
    ⟨pd 0, pd 1, pd 2, pd 3, pd 4, by positivity, by nlinarith [sq_nonneg (d 0)], by positivity, by nlinarith [sq_nonneg (d 1)], by linarith, by linarith,
      by rw [← q3]; ring, q3, by rw [← q3]; ring⟩
  have G := chk_sound F (md 1) (md 2) (md 3) (md 4) 9 (M := 1) (i := 0) (j := 0) le_rfl le_rfl (by simpa using F.a0) (by simpa using F.a1)
    (by simpa using F.b0) (by simpa using F.b1) chk_ok
  unfold Goal at G
  simp only [Fin.sum_univ_five]
  show 4 * (d 0 * d 1 + d 1 * d 2 + d 2 * d 3 + d 3 * d 4 + d 4 * d 0) ≤ d 0 + d 1 + d 2 + d 3 + d 4 +
    (d 4 * d 0 * d 1 + d 0 * d 1 * d 2 + d 1 * d 2 * d 3 + d 2 * d 3 * d 4 + d 3 * d 4 * d 0) + 6.0367
  linarith

end TwentyFiveExtra
