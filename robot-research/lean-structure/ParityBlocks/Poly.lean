import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Polynomials as lists of whole numbers, constant term first (as in `TwoPartitions/Place.lean`) -/

namespace ParityBlocks

/-- The value of a polynomial. -/
noncomputable def ev (c : ℝ) (l : List ℤ) : ℝ := l.foldr (fun (a : ℤ) (r : ℝ) => (a : ℝ) + c * r) 0

def addP : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q
def scale (a : ℤ) (p : List ℤ) : List ℤ := p.map (a * ·)
def mulP : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => addP (scale a q) (0 :: mulP p q)
def powP (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => mulP p (powP p k)
/-- The two polynomials are equal. -/
def sameP (p q : List ℤ) : Bool := (addP p (scale (-1) q)).all (· == 0)

variable (c : ℝ)
theorem ev_cons (a : ℤ) (p : List ℤ) : ev c (a :: p) = a + c * ev c p := rfl
theorem ev_nil : ev c [] = 0 := rfl
theorem ev_add : ∀ p q, ev c (addP p q) = ev c p + ev c q
  | [], q => by simp [addP, ev_nil]
  | a :: p, [] => by simp [addP, ev_nil]
  | a :: p, b :: q => by rw [addP, ev_cons, ev_cons, ev_cons, ev_add p q]; push_cast; ring
theorem ev_scale (a : ℤ) : ∀ p, ev c (scale a p) = a * ev c p
  | [] => by simp [scale, ev_nil]
  | b :: p => by have := ev_scale a p; simp only [scale, List.map_cons, ev_cons] at this ⊢; rw [this]; push_cast; ring
theorem ev_mul : ∀ p q, ev c (mulP p q) = ev c p * ev c q
  | [], q => by simp [mulP, ev_nil]
  | a :: p, q => by rw [mulP, ev_add, ev_scale, ev_cons, ev_cons, ev_mul p q]; push_cast; ring
theorem ev_pow (p : List ℤ) : ∀ k, ev c (powP p k) = ev c p ^ k
  | 0 => by simp [powP, ev_cons, ev_nil]
  | k + 1 => by rw [powP, ev_mul, ev_pow p k, pow_succ, mul_comm]

variable {c}
theorem ev_zero : ∀ {p : List ℤ}, p.all (· == 0) = true → ev c p = 0
  | [], _ => rfl
  | a :: p, h => by
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [ev_cons, h.1, ev_zero h.2]; simp
theorem ev_same {p q : List ℤ} (h : sameP p q = true) : ev c p = ev c q := by
  have := ev_zero (c := c) h
  rw [ev_add, ev_scale] at this; push_cast at this; linarith

end ParityBlocks
