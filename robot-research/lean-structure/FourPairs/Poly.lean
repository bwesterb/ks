import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

/-!
# Polynomials in three positive numbers, with whole coefficients, for the kernel

A polynomial is a list of terms `((i, j, k), c)`, meaning `c A^i B^j C^k`.  A sum of terms with positive coefficients is positive at positive `A`, `B`, `C`.
-/

namespace FourPairs

abbrev Mon := ℕ × ℕ × ℕ
abbrev Poly := List (Mon × ℤ)

variable (A B C : ℝ)

/-- The value of a monomial. -/
def mev (m : Mon) : ℝ := A ^ m.1 * B ^ m.2.1 * C ^ m.2.2

/-- The value of a polynomial. -/
def ev : Poly → ℝ
  | [] => 0
  | t :: p => (t.2 : ℝ) * mev A B C t.1 + ev p

def Mon.same (m n : Mon) : Bool := m.1 == n.1 && m.2.1 == n.2.1 && m.2.2 == n.2.2

/-- Some order on monomials; its properties do not matter for the proofs. -/
def Mon.before (m n : Mon) : Bool := Nat.blt (m.1 + 64 * m.2.1 + 4096 * m.2.2) (n.1 + 64 * n.2.1 + 4096 * n.2.2)

/-- The sum, by merging; the first argument is fuel. -/
def merge : ℕ → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | n + 1, s :: p, t :: q => bif s.1.same t.1 then (bif s.2 + t.2 == 0 then merge n p q else (s.1, s.2 + t.2) :: merge n p q)
      else bif s.1.before t.1 then s :: merge n p (t :: q) else t :: merge n (s :: p) q

def add (p q : Poly) : Poly := merge (p.length + q.length) p q

/-- A term times a polynomial. -/
def scale (s : Mon × ℤ) (p : Poly) : Poly := p.map fun t => ((s.1.1 + t.1.1, s.1.2.1 + t.1.2.1, s.1.2.2 + t.1.2.2), s.2 * t.2)

def mul : Poly → Poly → Poly
  | [], _ => []
  | s :: p, q => add (scale s q) (mul p q)

def neg (p : Poly) : Poly := scale ((0, 0, 0), -1) p

/-- All coefficients are positive, and there is one. -/
def allPos (p : Poly) : Bool := !p.isEmpty && p.all fun t => decide (0 < t.2)

theorem ev_append (p q : Poly) : ev A B C (p ++ q) = ev A B C p + ev A B C q := by
  induction p with
  | nil => simp [ev]
  | cons t p ih => simp only [List.cons_append, ev, ih]; ring

theorem same_eq {m n : Mon} (h : m.same n = true) : m = n := by
  simp only [Mon.same, Bool.and_eq_true, beq_iff_eq] at h
  exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)

theorem ev_merge : ∀ n p q, ev A B C (merge n p q) = ev A B C p + ev A B C q
  | 0, p, q => ev_append A B C p q
  | n + 1, [], q => by simp [merge, ev]
  | n + 1, s :: p, [] => by simp [merge, ev]
  | n + 1, s :: p, t :: q => by
    rw [merge]
    cases h1 : s.1.same t.1
    · cases h2 : s.1.before t.1
      · simp only [Bool.cond_false, ev, ev_merge n]; ring
      · simp only [Bool.cond_false, Bool.cond_true, ev, ev_merge n]; ring
    · have e := same_eq h1
      cases h2 : s.2 + t.2 == 0
      · simp only [Bool.cond_false, Bool.cond_true, ev, ev_merge n, e]; push_cast; ring
      · have h2 : ((s.2 : ℝ) + t.2) = 0 := by exact_mod_cast eq_of_beq h2
        simp only [Bool.cond_true, ev, ev_merge n, e]
        linear_combination -mev A B C t.1 * h2

theorem ev_add (p q : Poly) : ev A B C (add p q) = ev A B C p + ev A B C q := ev_merge A B C _ p q

theorem ev_scale (s : Mon × ℤ) (p : Poly) : ev A B C (scale s p) = s.2 * mev A B C s.1 * ev A B C p := by
  induction p with
  | nil => simp [scale, ev]
  | cons t p ih =>
    have : scale s (t :: p) = ((s.1.1 + t.1.1, s.1.2.1 + t.1.2.1, s.1.2.2 + t.1.2.2), s.2 * t.2) :: scale s p := rfl
    rw [this, ev, ev, ih]
    simp only [mev, pow_add]; push_cast; ring

theorem ev_mul (p q : Poly) : ev A B C (mul p q) = ev A B C p * ev A B C q := by
  induction p with
  | nil => simp [mul, ev]
  | cons s p ih => rw [mul, ev_add, ev_scale, ih, ev]; ring

theorem ev_neg (p : Poly) : ev A B C (neg p) = -ev A B C p := by
  rw [neg, ev_scale]; simp [mev]

variable {A B C}

theorem ev_pos (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) {p : Poly} (h : allPos p = true) : 0 < ev A B C p := by
  simp only [allPos, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have nn : ∀ q : Poly, (∀ t ∈ q, 0 < t.2) → 0 ≤ ev A B C q := by
    intro q hq
    induction q with
    | nil => exact le_rfl
    | cons t q ih =>
      have := ih fun t ht => hq t (List.mem_cons_of_mem _ ht)
      have k : (0 : ℝ) < t.2 := by exact_mod_cast hq t List.mem_cons_self
      have : 0 < mev A B C t.1 := by unfold mev; positivity
      unfold ev; positivity
  cases p with
  | nil => simp at h1
  | cons t p =>
    have := nn p fun t ht => h2 t (List.mem_cons_of_mem _ ht)
    have k : (0 : ℝ) < t.2 := by exact_mod_cast h2 t List.mem_cons_self
    have : 0 < mev A B C t.1 := by unfold mev; positivity
    unfold ev; positivity

end FourPairs
