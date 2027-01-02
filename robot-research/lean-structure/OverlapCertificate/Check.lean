import OverlapCertificate.Data
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! The finite checks, by the kernel. -/

open Finset
namespace OverlapCertificate

/-- The entry number `j` of row `i`. -/
def ent (i j : ℕ) : ℕ := (DATA >>> (40 * (i * i - 1 + j))) % 1099511627776
/-- The mass of row `i`. -/
def mass (i : ℕ) : ℕ := (MASS >>> (40 * (i - 1))) % 1099511627776
def qt (k : ℕ) : ℕ := (QTAB >>> (40 * k)) % 1099511627776
def wt (k : ℕ) : ℕ := (WTAB >>> (40 * k)) % 1099511627776

def sumTo (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun n s => s + f n) n
def allTo (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun n b => and (p n) b) n

theorem sumTo_eq (f : ℕ → ℕ) (n : ℕ) : sumTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem allTo_spec {p : ℕ → Bool} {n : ℕ} (h : allTo p n = true) : ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h : (p n && allTo p n) = true := h
    rw [Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with k | rfl
    exacts [ih h.2 i k, h.1]

/-- Twice the loss of a row, in units `10^-12`, for the sum `b` of two entries, the mass `m` and the distance `q`. -/
def term (b m q : ℕ) : ℕ := (b * 1000000000000 - m * q) + ((2 * b - 2 * m) * 1000000000000 - (b * 1000000000000 - m * q))

/-- Row `i + 1` at the corner `(T - 60, U - 60)`. -/
def cell (T U i : ℕ) : ℕ := cond (Nat.ble 60 (T + (i + 1)) && Nat.ble 60 (U + (i + 1))) (term (ent (i + 1) (T + (i + 1) - 60) + ent (i + 1) (U + (i + 1) - 60)) (mass (i + 1)) (qt (120 - (T + U)))) 0

/-- `2 * 10^12 * 100000000028 * 527 / 10^6` -/
def bound : ℕ := 105400000029512000000

def pairs : Bool := allTo (fun T => allTo (fun U => cond (Nat.ble T U && Nat.ble (T + U) 120) (Nat.ble (sumTo (cell T U) 60) bound) true) 121) 61

set_option maxRecDepth 100000 in
theorem pairs_ok : pairs = true := by decide +kernel

/-! ### The rows -/

def rows : Bool := allTo (fun i => Nat.ble 1 (mass (i + 1)) && (Nat.beq (ent (i + 1) 0) 0 && allTo (fun j => Nat.ble (ent (i + 1) j) (mass (i + 1))) (2 * (i + 1) + 1))) 60

set_option maxRecDepth 100000 in
theorem rows_ok : rows = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem mass_sum : sumTo (fun i => mass (i + 1)) 60 = 99825583915 := by decide +kernel

/-! ### The chance of a single ray -/

/-- The value of row `i` at the grid point `T - 60`. -/
def node (i T : ℕ) : ℕ := cond (Nat.ble 60 (T + i)) (cond (Nat.ble T (60 + i)) (ent i (T + i - 60)) (mass i)) 0

/-- Four times the sum over all rows. -/
def tot4 (T : ℕ) : ℕ := 174416113 + 4 * sumTo (fun i => node (i + 1) T) 60

/-- A point to the right of the centre, with the loss `h ^ 2 / 16` of a chord. -/
def right (t : ℕ) : Bool := Nat.ble (871729 * 400000000112 * (1440000 * 1000000000000 ^ (4 * t) + 361 * (1000000000000 ^ (4 * t) + 968829471418 ^ (4 * t))))
  (1440000000000 * tot4 (60 + t) * (1000000000000 ^ (4 * t) + 968829471418 ^ (4 * t)))
/-- A point to the left. -/
def left (s : ℕ) : Bool := Nat.ble (871729 * 400000000112 * 968829471420 ^ (4 * s)) (1000000 * tot4 (60 - s) * (1000000000000 ^ (4 * s) + 968829471420 ^ (4 * s)))

set_option maxRecDepth 100000 in
theorem right_ok : allTo right 61 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem left_ok : allTo left 61 = true := by decide +kernel

/-! ### The tangents -/

/-- Upper terms of the series of the arc tangent, rounded down. -/
def up (a j : ℕ) : ℕ := 1000000000000 * a ^ (4 * j + 1) / (1000000000000 ^ (4 * j + 1) * (4 * j + 1))
/-- Negative terms, rounded up. -/
def dn (a j : ℕ) : ℕ := 1000000000000 * a ^ (4 * j + 3) / (1000000000000 ^ (4 * j + 3) * (4 * j + 3)) + 1

def tang (k : ℕ) : Bool :=
  (Nat.ble 1 (wt k) && Nat.ble (38 * wt k * 1000000000000 + 600 * wt k ^ 2) (600 * 1000000000000 ^ 2)) &&
  (Nat.ble (2 * wt k * 1000000000000 * 1000000000000 ^ (2 * k + 1)) ((1000000000000 ^ 2 + wt k ^ 2) * 968829471418 ^ (2 * k + 1)) &&
  (Nat.ble ((qt (k + 1) * 3141593 + 2 * sumTo (dn (wt k)) 20 * 1000000) * 600 * (1000000000000 ^ 2 - wt k ^ 2) + 38 * wt k * 1000000000000 ^ 2 * 1000000)
    ((1200000000 * sumTo (up (wt k)) 20 + 500000000000 * 3141593 * 600) * (1000000000000 ^ 2 - wt k ^ 2)) &&
   Nat.ble ((qt k * 3141593 + 2 * sumTo (dn (wt k)) 20 * 1000000) * 600 * (1000000000000 ^ 2 - wt k ^ 2))
    ((1200000000 * sumTo (up (wt k)) 20 + 500000000000 * 3141593 * 600) * (1000000000000 ^ 2 - wt k ^ 2) + 38 * wt k * 1000000000000 ^ 2 * 1000000)))

set_option maxRecDepth 100000 in
theorem tang_ok : allTo tang 120 = true := by decide +kernel

end OverlapCertificate
