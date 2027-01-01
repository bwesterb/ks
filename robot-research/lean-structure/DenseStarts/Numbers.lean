import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The numbers of 034g: one component of the boundary

`c` vertices with `f` pairs inside, `x` pairs to the far vertices, `l` far vertices that touch it; `J` is the
sum of `a(a-1)` over the far vertices with `a` contacts, `W` the sum of `d(d-1)` over the degrees inside,
`P` the sum of `e(e-1)` over the numbers of far neighbours of its vertices.
-/

namespace DenseStarts

/-- What double counting gives. -/
structure Comp (c f x l J W P : ℕ) : Prop where
  pos : 1 ≤ c
  four : c ≤ 4
  fc : f ≤ c
  ff : 2 * f ≤ c * (c - 1)
  common : J + W ≤ c * (c - 1)
  j1 : 2 * x ≤ J + 2 * l
  j2 : 6 * x ≤ J + 12 * l
  w : 4 * f ≤ W + 2 * c
  p1 : 2 * x ≤ P + 2 * c
  p2 : 4 * x ≤ P + 6 * c
  one : c = 1 → P = x * (x - 1)

variable {c f x l J W P : ℕ}

theorem one_poly (x l : ℕ) (h : x ≤ l) : 8 * x ≤ 6 + 4 * l + x * (x - 1) := by
  rcases Nat.lt_or_ge x 8 with h8 | h8
  · interval_cases x <;> omega
  · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h8
    have : (8 + y) * (8 + y - 1) = (8 + y) * (7 + y) := by rw [show 8 + y - 1 = 7 + y by omega]
    rw [this]; nlinarith

/-- **(3)**, doubled. -/
theorem Comp.three (h : Comp c f x l J W P) : 8 * (f + x) ≤ 8 * c + 4 * (c * l) + P := by
  obtain ⟨h1, h4, h5, h6, h7, j1, j2, w, p1, p2, o⟩ := h
  interval_cases c
  · have := one_poly x l (by omega); rw [o rfl]; omega
  all_goals interval_cases f <;> omega

/-- At most one far vertex: 3, 4, 6 pairs. -/
theorem Comp.few (h : Comp c f x l J W P) (hl : l ≤ 1) : (c = 2 → f + x ≤ 3) ∧ (c = 3 → f + x ≤ 4) ∧
    (c = 4 → f + x ≤ 6) := by
  obtain ⟨h1, h4, h5, h6, h7, j1, j2, w, p1, p2, o⟩ := h
  interval_cases c
  · omega
  all_goals interval_cases f <;> omega

/-- **(7)**, doubled: a component with a cycle counts one less. -/
theorem Comp.seven (h : Comp c f x l J W P) {q : ℕ} (hq : q = if f = c then c - 1 else c)
    (hx : c = 4 → x = l) : 8 * (f + x) ≤ 8 * c + 4 * (q * l) + P := by
  by_cases e : f = c
  · rw [if_pos e] at hq; subst hq
    obtain ⟨h1, h4, h5, h6, h7, j1, j2, w, p1, p2, o⟩ := h
    subst e
    interval_cases f
    · omega
    · omega
    · omega
    · have := hx rfl; omega
  · rw [if_neg e] at hq; subst hq; exact h.three

/-- **Section 5**: with at least `3c` pairs. -/
theorem Comp.last (h : Comp c f x l J W P) {q : ℕ} (hq : q = if f = c then c - 1 else c)
    (hx : c = 4 → x = l ∧ f = 4) (h3 : 3 * c ≤ f + x) : 8 * (f + x) ≤ 6 * c + 4 * (q * l) + P := by
  by_cases e : f = c
  · rw [if_pos e] at hq; subst hq
    obtain ⟨h1, h4, h5, h6, h7, j1, j2, w, p1, p2, o⟩ := h
    subst e
    interval_cases f
    · omega
    · omega
    · omega
    · have := (hx rfl).1; omega
  · rw [if_neg e] at hq; subst hq
    obtain ⟨h1, h4, h5, h6, h7, j1, j2, w, p1, p2, o⟩ := h
    interval_cases q
    · have := one_poly x l (by omega); rw [o rfl]; omega
    · interval_cases f <;> omega
    · interval_cases f <;> omega
    · exact absurd (hx rfl).2 e

/-! ### The conditions on a row of the table -/

/-- All that is checked by arithmetic for `n` rays, `m` right angles, `s0` rays to start with and `h` as in
the table, when `j` rays have at most `U j` right angles. -/
structure RowOK (U : ℕ → ℕ) (n m s0 h : ℕ) : Prop where
  hn : h + 3 ≤ n
  start : 1 ≤ s0
  le : s0 ≤ h + 1
  /-- (1) -/
  closed : ∀ s < n - 2, s0 ≤ s → m ≤ U s + U (n - s) + (n - s) → s ≤ h
  two : 2 * h < n + s0
  /-- (2) -/
  step : ∀ s < h + 1, s0 ≤ s → ∀ t < h - s + 1, 5 ≤ t → U s + U (n - s - t) + (n - s) + U t ≤ m ∨
    (t = 5 ∧ s = s0 ∧ U s + U (n - s - t) + (n - s) + 4 ≤ m)
  /-- (5) above `s0` -/
  above : ∀ s < h + 1, s0 < s → ∀ k < n, 1 ≤ k → m + k ≤ U s + U (n - s) + (n - s) →
    8 * U s + 16 * (n - s) + k * (k + 1) < 8 * m
  /-- (5) at `s0`, few far vertices -/
  low : ∀ k < 10, 1 ≤ k → 8 * U s0 + 16 * (n - s0) + k * (k + 5) < 8 * m
  /-- (6) at `s0` -/
  six : ∀ k < n, 10 ≤ k → m + k ≤ U s0 + U (n - s0) + (n - s0) → ∀ c < 5, 2 ≤ c →
    U s0 + (n - s0 - k) + U (n - s0 - c) + (if c = 2 then 3 else if c = 3 then 4 else 6) < m
  /-- (5) with the corrections of sections 4 and 5 -/
  high : ∀ k < n, 10 ≤ k → m + k ≤ U s0 + U (n - s0) + (n - s0) →
    8 * U s0 + 16 * (n - s0) + k * (k + 1) < 8 * m ∨
    ((∀ c < 5, 1 ≤ c → U s0 + (n - s0 - k) + U (n - s0 - c) + 3 * c ≤ m) ∧
      8 * U s0 + 16 * (n - s0) + k * (k + 1) < 8 * m + 2 * (n - s0 - k))

/-- The bounds of 034g §1: by hand, and with `T j` at 10 to 18. -/
def small : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 7 | 7 => 9 | 8 => 11 | _ => 13

def Uhand (j : ℕ) : ℕ := if j ≤ 9 then small j else (11 * j ^ 2 + 469 * j - 250) / 312

/-- The values of 104f at 10 to 18. -/
def table104f : ℕ → ℕ
  | 10 => 16 | 11 => 18 | 12 => 21 | 13 => 24 | 14 => 26 | 15 => 28 | 16 => 31 | 17 => 33 | _ => 36

def Udense (j : ℕ) : ℕ := if 10 ≤ j ∧ j ≤ 18 then table104f j else Uhand j

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2000 in
theorem hand1 : RowOK Uhand 29 70 7 15 := by constructor <;> decide +kernel
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2000 in
theorem hand2 : RowOK Uhand 30 72 8 16 := by constructor <;> decide +kernel
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2000 in
theorem hand3 : RowOK Uhand 30 73 7 16 := by constructor <;> decide +kernel
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2000 in
theorem hand4 : RowOK Uhand 31 76 8 16 := by constructor <;> decide +kernel
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2000 in
theorem dense1 : RowOK Udense 29 69 7 14 := by constructor <;> decide +kernel
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2000 in
theorem dense2 : RowOK Udense 30 72 7 14 := by constructor <;> decide +kernel
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2000 in
theorem dense3 : RowOK Udense 30 75 6 12 := by constructor <;> decide +kernel
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2000 in
theorem dense4 : RowOK Udense 31 75 8 15 := by constructor <;> decide +kernel

end DenseStarts
