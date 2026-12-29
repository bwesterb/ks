import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Polynomials in three variables, for kernel computation

A polynomial in `x, y, z` with whole coefficients is a list of lists of lists: the coefficient of
`x ^ i * y ^ j * z ^ k` is entry `k` of entry `j` of entry `i`.  `ev3 p x y z` is its value.
Addition, multiplication, substitution and tests for "zero" and "positive", each proved sound.
Used for graph 0, where `ring` and `positivity` are too slow.
-/

namespace FourGraphs.Poly

section one
variable {A : Type}

/-- Value at `x` of a polynomial with coefficients in `A`, whose values are given by `φ`. -/
def ev (φ : A → ℝ) (x : ℝ) : List A → ℝ
  | [] => 0
  | a :: p => φ a + x * ev φ x p

def add (f : A → A → A) : List A → List A → List A
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => f a b :: add f p q

def mul (f g : A → A → A) (o : A) : List A → List A → List A
  | [], _ => []
  | a :: p, q => add f (q.map (g a)) (o :: mul f g o p q)

variable {φ : A → ℝ} {x : ℝ}

theorem ev_add {f : A → A → A} (hf : ∀ a b, φ (f a b) = φ a + φ b) :
    ∀ p q, ev φ x (add f p q) = ev φ x p + ev φ x q
  | [], q => by simp [add, ev]
  | a :: p, [] => by simp [add, ev]
  | a :: p, b :: q => by simp only [add, ev, hf, ev_add hf p q]; ring

theorem ev_map {g : A → A} {c : ℝ} (hg : ∀ b, φ (g b) = c * φ b) :
    ∀ q, ev φ x (q.map g) = c * ev φ x q
  | [] => by simp [ev]
  | b :: q => by simp only [List.map, ev, hg, ev_map hg q]; ring

theorem ev_mul {f g : A → A → A} {o : A} (hf : ∀ a b, φ (f a b) = φ a + φ b)
    (hg : ∀ a b, φ (g a b) = φ a * φ b) (ho : φ o = 0) :
    ∀ p q, ev φ x (mul f g o p q) = ev φ x p * ev φ x q
  | [], q => by simp [mul, ev]
  | a :: p, q => by
    simp only [mul, ev, ev_add hf, ev_map (hg a), ho, ev_mul hf hg ho p q]; ring

theorem ev_zero : ∀ p : List A, (∀ a ∈ p, φ a = 0) → ev φ x p = 0
  | [], _ => rfl
  | a :: p, h => by
    simp only [ev, h a (by simp), ev_zero p fun b hb => h b (by simp [hb])]; ring

theorem ev_nonneg (hx : 0 ≤ x) : ∀ p : List A, (∀ a ∈ p, 0 ≤ φ a) → 0 ≤ ev φ x p
  | [], _ => le_rfl
  | a :: p, h => add_nonneg (h a (by simp))
      (mul_nonneg hx (ev_nonneg hx p fun b hb => h b (by simp [hb])))

theorem ev_pos (hx : 0 < x) : ∀ p : List A, (∀ a ∈ p, 0 ≤ φ a) → (∃ a ∈ p, 0 < φ a) → 0 < ev φ x p
  | [], _, h => by simp at h
  | a :: p, h, h' => by
    have hp : ∀ b ∈ p, 0 ≤ φ b := fun b hb => h b (by simp [hb])
    obtain ⟨b, hb, hb'⟩ := h'
    rcases List.mem_cons.1 hb with rfl | hb
    · exact add_pos_of_pos_of_nonneg hb' (mul_nonneg hx.le (ev_nonneg hx.le p hp))
    · exact add_pos_of_nonneg_of_pos (h a (by simp)) (mul_pos hx (ev_pos hx p hp ⟨b, hb, hb'⟩))

/-- Positive for `x ≥ 0`: the constant coefficient is positive. -/
theorem ev_pos_head (hx : 0 ≤ x) {a : A} {p : List A} (ha : 0 < φ a) (h : ∀ a ∈ p, 0 ≤ φ a) :
    0 < ev φ x (a :: p) := add_pos_of_pos_of_nonneg ha (mul_nonneg hx (ev_nonneg hx p h))
end one

abbrev L1 := List ℤ
abbrev L2 := List L1
abbrev L3 := List L2

noncomputable def ev1 (z : ℝ) : L1 → ℝ := ev (fun n : ℤ => (n : ℝ)) z
noncomputable def ev2 (y z : ℝ) : L2 → ℝ := ev (ev1 z) y
/-- The value of a polynomial at `x, y, z`. -/
noncomputable def ev3 (p : L3) (x y z : ℝ) : ℝ := ev (ev2 y z) x p

def add1 : L1 → L1 → L1 := add (· + ·)
def add2 : L2 → L2 → L2 := add add1
def add3 : L3 → L3 → L3 := add add2
def mul1 : L1 → L1 → L1 := mul (· + ·) (· * ·) 0
def mul2 : L2 → L2 → L2 := mul add1 mul1 []
def mul3 : L3 → L3 → L3 := mul add2 mul2 []

variable {x y z : ℝ}

theorem ev1_add (p q) : ev1 z (add1 p q) = ev1 z p + ev1 z q := ev_add (by simp) p q
theorem ev2_add (p q) : ev2 y z (add2 p q) = ev2 y z p + ev2 y z q := ev_add ev1_add p q
theorem ev3_add (p q) : ev3 (add3 p q) x y z = ev3 p x y z + ev3 q x y z := ev_add ev2_add p q
theorem ev1_mul (p q) : ev1 z (mul1 p q) = ev1 z p * ev1 z q :=
  ev_mul (by simp) (by simp) (by simp) p q
theorem ev2_mul (p q) : ev2 y z (mul2 p q) = ev2 y z p * ev2 y z q :=
  ev_mul ev1_add ev1_mul rfl p q
theorem ev3_mul (p q) : ev3 (mul3 p q) x y z = ev3 p x y z * ev3 q x y z :=
  ev_mul ev2_add ev2_mul rfl p q

/-- The constant `n`. -/
def C (n : ℤ) : L3 := [[[n]]]
theorem ev3_C (n : ℤ) : ev3 (C n) x y z = n := by simp [ev3, ev2, ev1, ev, C]

/-- Substitution of `X` for the variable of a polynomial, with `s` on the coefficients. -/
def sb {A : Type} (s : A → L3) (X : L3) : List A → L3
  | [] => []
  | a :: p => add3 (s a) (mul3 X (sb s X p))

theorem ev_sb {A : Type} {s : A → L3} {φ : A → ℝ} {X : L3} (h : ∀ a, ev3 (s a) x y z = φ a) :
    ∀ p, ev3 (sb s X p) x y z = ev φ (ev3 X x y z) p
  | [] => rfl
  | a :: p => by simp only [sb, ev3_add, ev3_mul, h, ev_sb h p, ev]

/-- `p(X, Y, Z)`. -/
def sub3 (p X Y Z : L3) : L3 := sb (sb (sb C Z) Y) X p

theorem ev3_sub (p X Y Z : L3) : ev3 (sub3 p X Y Z) x y z =
    ev3 p (ev3 X x y z) (ev3 Y x y z) (ev3 Z x y z) :=
  ev_sb (ev_sb (ev_sb fun n => ev3_C n)) p

/-- All coefficients are 0. -/
def isZero (p : L3) : Bool := p.all fun q => q.all fun r => r.all fun n => n == 0

theorem eq_zero_of_isZero {p : L3} (h : isZero p = true) (x y z : ℝ) : ev3 p x y z = 0 := by
  simp only [isZero, List.all_eq_true, beq_iff_eq] at h
  exact ev_zero _ fun q hq => ev_zero _ fun r hr => ev_zero _ fun n hn => by simp [h q hq r hr n hn]

/-- `p` and `q` are the same polynomial. -/
def same (p q : L3) : Bool := isZero (add3 p (mul3 (C (-1)) q))

theorem eq_of_same {p q : L3} (h : same p q = true) (x y z : ℝ) : ev3 p x y z = ev3 q x y z := by
  have := eq_zero_of_isZero h x y z
  rw [ev3_add, ev3_mul, ev3_C] at this
  push_cast at this
  linarith

def nn1 (r : L1) : Bool := r.all fun n => decide (0 ≤ n)
def nn2 (q : L2) : Bool := q.all nn1
def nn3 (p : L3) : Bool := p.all nn2
/-- Coefficients `≥ 0`, one of them positive. -/
def pos1 (r : L1) : Bool := nn1 r && r.any fun n => decide (0 < n)
def pos2 (q : L2) : Bool := nn2 q && q.any pos1

theorem nn1_sound (hz : 0 ≤ z) {r : L1} (h : nn1 r = true) : 0 ≤ ev1 z r := by
  simp only [nn1, List.all_eq_true, decide_eq_true_eq] at h
  exact ev_nonneg hz _ fun n hn => by exact_mod_cast h n hn
theorem nn2_sound (hy : 0 ≤ y) (hz : 0 ≤ z) {q : L2} (h : nn2 q = true) : 0 ≤ ev2 y z q := by
  simp only [nn2, List.all_eq_true] at h
  exact ev_nonneg hy _ fun n hn => nn1_sound hz (h n hn)
theorem nn3_sound (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) {p : L3} (h : nn3 p = true) :
    0 ≤ ev3 p x y z := by
  simp only [nn3, List.all_eq_true] at h
  exact ev_nonneg hx _ fun n hn => nn2_sound hy hz (h n hn)
theorem pos1_sound (hz : 0 < z) {r : L1} (h : pos1 r = true) : 0 < ev1 z r := by
  simp only [pos1, nn1, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  exact ev_pos hz _ (fun n hn => by exact_mod_cast h.1 n hn)
    (h.2.imp fun n hn => ⟨hn.1, by exact_mod_cast hn.2⟩)
theorem pos2_sound (hy : 0 < y) (hz : 0 < z) {q : L2} (h : pos2 q = true) : 0 < ev2 y z q := by
  simp only [pos2, nn2, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  exact ev_pos hy _ (fun n hn => nn1_sound hz.le (h.1 n hn))
    (h.2.imp fun n hn => ⟨hn.1, pos1_sound hz hn.2⟩)

/-- Positive for `x ≥ 0`, `y > 0`, `z > 0`. -/
def posA : L3 → Bool
  | [] => false
  | q :: p => pos2 q && nn3 p
theorem posA_sound (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) :
    ∀ {p : L3}, posA p = true → 0 < ev3 p x y z
  | [], h => by simp [posA] at h
  | q :: p, h => by
    simp only [posA, nn3, Bool.and_eq_true, List.all_eq_true] at h
    exact ev_pos_head hx (pos2_sound hy hz h.1) fun r hr => nn2_sound hy.le hz.le (h.2 r hr)

/-- Positive for `x ≥ 0`, `y ≥ 0`, `z > 0`. -/
def posB : L3 → Bool
  | (r :: q) :: p => pos1 r && nn2 q && nn3 p
  | _ => false
theorem posB_sound (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) :
    ∀ {p : L3}, posB p = true → 0 < ev3 p x y z
  | [], h => by simp [posB] at h
  | [] :: _, h => by simp [posB] at h
  | (r :: q) :: p, h => by
    simp only [posB, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    simp only [nn2, List.all_eq_true] at h2
    simp only [nn3, List.all_eq_true] at h3
    exact ev_pos_head hx (ev_pos_head hy (pos1_sound hz h1) fun r hr => nn1_sound hz.le (h2 r hr))
      fun r hr => nn2_sound hy hz.le (h3 r hr)

end FourGraphs.Poly
