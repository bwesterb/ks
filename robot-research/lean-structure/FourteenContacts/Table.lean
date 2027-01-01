import Mathlib

/-! The counting table of sections 1, 2 and 4: all marked graphs on at most five centres.  Indices are the numbers below 5.
`m i j = 1`: right angle outside the bases, `2`: right angle in a base, `0`: none; `r i`: multiplicity (`1`: no centre). -/

namespace FourteenContacts

abbrev Mat := ℕ → ℕ → ℕ

/-- Number of common neighbours. -/
def cn (m : Mat) (i j : ℕ) : ℕ :=
  let g := fun k => cond (Nat.beq (m i k) 0 || Nat.beq (m j k) 0) 0 1
  g 0 + g 1 + g 2 + g 3 + g 4

/-- Cost of a pair of centres: repeated witnesses on it, or the private charge. -/
def cost (r : ℕ → ℕ) (m : Mat) (i j : ℕ) : ℕ :=
  cond (Nat.beq (m i j) 1) (r i * r j - 1) (cond (Nat.beq (m i j) 0 && Nat.ble 2 (r i) && Nat.ble 2 (r j) && Nat.beq (cn m i j) 0) (max (r i) (r j) - 1) 0)

/-- The pairs in a list. -/
def pl : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
def five : List ℕ := [0, 1, 2, 3, 4]

/-- Two centres can be used together at a loose basis: never adjacent, or adjacent outside the bases and in no triangle. -/
def ind (m : Mat) (i j : ℕ) : Bool := Nat.beq (m i j) 0
def adm (m : Mat) (i j : ℕ) : Bool := Nat.beq (m i j) 0 || (Nat.beq (m i j) 1 && Nat.beq (cn m i j) 0)

/-- Largest weight of a set taken from the list, compatible with itself and with `S`. -/
def go (w : ℕ → ℕ) (ok : ℕ → ℕ → Bool) : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | i :: l, S => cond (S.all (ok i)) (max (go w ok l S) (w i + go w ok l (i :: S))) (go w ok l S)

def best (r : ℕ → ℕ) (ok : ℕ → ℕ → Bool) : ℕ := go (fun i => r i - 1) ok five []

/-- The sum over a list. -/
def su {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: l => f a + su f l

/-- The right angles in the bases. -/
def inner (m : Mat) : ℕ := su (fun p => cond (Nat.beq (m p.1 p.2) 2) 1 0) pl
/-- The right angles that can be used together, once each. -/
def once (m : Mat) : ℕ := su (fun p => cond (Nat.beq (m p.1 p.2) 1 && Nat.beq (cn m p.1 p.2) 0) 1 0) pl
/-- The bases met by centres, at least (without the double counts). -/
def met (r : ℕ → ℕ) : ℕ := su (fun i => cond (Nat.ble 2 (r i)) (r i) 0) five

/-- The bound (1). -/
def bound (r : ℕ → ℕ) (m : Mat) (L : ℕ) : ℕ := su (fun p => cost r m p.1 p.2) pl + L * best r (ind m) + min L (once m) * (best r (adm m) - best r (ind m))

def quick (r : ℕ → ℕ) (m : Mat) : Bool :=
  pl.all fun p => Nat.ble (cn m p.1 p.2) 1 && (Nat.beq (m p.1 p.2) 0 || (Nat.ble 2 (r p.1) && Nat.ble 2 (r p.2))) &&
    (!Nat.beq (m p.1 p.2) 2 || (Nat.beq (r p.1) 2 && Nat.beq (r p.2) 2 && Nat.beq (cn m p.1 p.2) 0))

/-- The one exception: a threefold centre and two others, right angles outside the bases, at least two of them. -/
def exc (r : ℕ → ℕ) (m : Mat) : Bool := Nat.beq (r 0) 1 && Nat.beq (r 1) 1 && Nat.beq (r 2) 2 && Nat.beq (r 3) 2 && Nat.beq (r 4) 3 && Nat.beq (inner m) 0 && Nat.ble 2 (m 2 3 + m 2 4 + m 3 4)

def good (r : ℕ → ℕ) (m : Mat) : Bool := cond (quick r m) (cond (Nat.ble (met r) (9 + inner m)) (Nat.ble (bound r m (9 + inner m - met r)) 15 || exc r m) true) true

/-! ### Coded matrices -/

/-- Evaluate a number before it is used. -/
def force (N : ℕ) (f : ℕ → Bool) : Bool := Nat.casesOn (motive := fun _ => Bool) N (f 0) fun n => f (Nat.succ n)
theorem force_eq (N : ℕ) (f : ℕ → Bool) : force N f = f N := by cases N <;> rfl

/-- The entry `i, j` of a coded matrix (base 4). -/
def dec (N : ℕ) : Mat := fun i j => Nat.land (Nat.shiftRight N (Nat.mul 2 (Nat.add (Nat.mul 5 i) j))) 3
/-- The entry `i` of a coded list. -/
def decr (N : ℕ) : ℕ → ℕ := fun i => Nat.land (Nat.shiftRight N (Nat.mul 2 i)) 3

/-- The weight of the entry `i, j`. -/
def K (i j : ℕ) : ℕ := 4 ^ (5 * i + j) + 4 ^ (5 * j + i)

def all3 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2
theorem all3_of {f : ℕ → Bool} (h : all3 f = true) {n : ℕ} (hn : n ≤ 2) : f n = true := by
  unfold all3 at h; simp only [Bool.and_eq_true] at h; interval_cases n <;> tauto

/-- All ways to add entries at the positions of a list, dropping those with two common neighbours on the way. -/
def run (r : ℕ → ℕ) : List ℕ → ℕ → Bool
  | [], N => good r (dec N)
  | k :: l, N => all3 fun v => force (N + v * k) fun M => run r l M

theorem run_of {r : ℕ → ℕ} : ∀ {l : List ℕ} {N : ℕ}, run r l N = true → ∀ v : List ℕ, v.length = l.length → (∀ a ∈ v, a ≤ 2) → good r (dec (N + (List.zipWith (· * ·) v l).sum)) = true
  | [], N, h, v, hv, _ => by
    obtain rfl := List.length_eq_zero_iff.1 hv; simpa [run] using h
  | k :: l, N, h, [], hv, _ => by simp at hv
  | k :: l, N, h, a :: v, hv, h2 => by
    have h' := all3_of h (h2 a (by simp))
    rw [force_eq] at h'
    have := run_of h' v (by simpa using hv) (fun b hb => h2 b (by simp [hb]))
    simpa [Nat.add_assoc] using this

set_option maxRecDepth 100000 in
theorem small : ∀ r ∈ [341, 597, 661, 677, 853, 917, 933], run (decr r) [17246978048, 17592454479872, 70643622084608] 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem middle : run (decr 681) [4210688, 4295032832, 17246978048, 4398046773248, 17592454479872, 70643622084608] 0 = true := by decide +kernel

end FourteenContacts
