import Mathlib.Tactic
import Mathlib.Data.Nat.Bitwise

/-! # Small matrices of zeros and ones with two ones in every row and column and no rectangle

The rows are numbers in binary.  The lists give for each such matrix an order of the rows and one of the columns that makes it the matrix of a six-cycle, an eight-cycle, or three paths of
length three with common ends. -/

namespace FourGapGraphs

/-- Two ones in every row and every column, and no rectangle. -/
def Mat (m : ℕ) (M : Fin m → Fin m → Bool) : Prop := (∀ i, ∃ j j', j ≠ j' ∧ M i j ∧ M i j') ∧ (∀ j, ∃ i i', i ≠ i' ∧ M i j ∧ M i' j) ∧ ∀ i i' j j', i ≠ i' → j ≠ j' → M i j → M i j' → M i' j → ¬M i' j'

/-- rows, order of the rows, order of the columns -/
abbrev Entry := List ℕ × List ℕ × List ℕ

def l6 : List Entry := [([3, 5, 6], [0, 1, 2], [1, 0, 2]), ([3, 6, 5], [0, 1, 2], [0, 1, 2]), ([5, 3, 6], [0, 1, 2], [2, 0, 1]), ([5, 6, 3], [0, 1, 2], [0, 2, 1]), ([6, 3, 5], [0, 1, 2], [2, 1, 0]), ([6, 
  5, 3], [0, 1, 2], [1, 2, 0])] 

def l8 : List Entry := [([3, 5, 10, 12], [0, 1, 3, 2], [1, 0, 2, 3]), ([3, 5, 12, 10], [0, 1, 2, 3], [1, 0, 2, 3]), ([3, 6, 9, 12], [0, 1, 3, 2], [0, 1, 2, 3]), ([3, 6, 12, 9], [0, 1, 2, 3], [0, 1, 2, 
  3]), ([3, 9, 6, 12], [0, 1, 3, 2], [1, 0, 3, 2]), ([3, 9, 12, 6], [0, 1, 2, 3], [1, 0, 3, 2]), ([3, 10, 5, 12], [0, 1, 3, 2], [0, 1, 3, 2]), ([3, 10, 12, 5], [0, 1, 2, 3], [0, 1, 
  3, 2]), ([3, 12, 5, 10], [0, 2, 1, 3], [1, 0, 2, 3]), ([3, 12, 6, 9], [0, 2, 1, 3], [0, 1, 2, 3]), ([3, 12, 9, 6], [0, 2, 1, 3], [1, 0, 3, 2]), ([3, 12, 10, 5], [0, 2, 1, 3], [0, 
  1, 3, 2]), ([5, 3, 10, 12], [0, 1, 2, 3], [2, 0, 1, 3]), ([5, 3, 12, 10], [0, 1, 3, 2], [2, 0, 1, 3]), ([5, 6, 9, 10], [0, 1, 3, 2], [0, 2, 1, 3]), ([5, 6, 10, 9], [0, 1, 2, 3], 
  [0, 2, 1, 3]), ([5, 9, 6, 10], [0, 1, 3, 2], [2, 0, 3, 1]), ([5, 9, 10, 6], [0, 1, 2, 3], [2, 0, 3, 1]), ([5, 10, 3, 12], [0, 2, 1, 3], [2, 0, 1, 3]), ([5, 10, 6, 9], [0, 2, 1, 
  3], [0, 2, 1, 3]), ([5, 10, 9, 6], [0, 2, 1, 3], [2, 0, 3, 1]), ([5, 10, 12, 3], [0, 2, 1, 3], [0, 2, 3, 1]), ([5, 12, 3, 10], [0, 1, 3, 2], [0, 2, 3, 1]), ([5, 12, 10, 3], [0, 
  1, 2, 3], [0, 2, 3, 1]), ([6, 3, 9, 12], [0, 1, 2, 3], [2, 1, 0, 3]), ([6, 3, 12, 9], [0, 1, 3, 2], [2, 1, 0, 3]), ([6, 5, 9, 10], [0, 1, 2, 3], [1, 2, 0, 3]), ([6, 5, 10, 9], 
  [0, 1, 3, 2], [1, 2, 0, 3]), ([6, 9, 3, 12], [0, 2, 1, 3], [2, 1, 0, 3]), ([6, 9, 5, 10], [0, 2, 1, 3], [1, 2, 0, 3]), ([6, 9, 10, 5], [0, 2, 1, 3], [2, 1, 3, 0]), ([6, 9, 12, 
  3], [0, 2, 1, 3], [1, 2, 3, 0]), ([6, 10, 5, 9], [0, 1, 3, 2], [2, 1, 3, 0]), ([6, 10, 9, 5], [0, 1, 2, 3], [2, 1, 3, 0]), ([6, 12, 3, 9], [0, 1, 3, 2], [1, 2, 3, 0]), ([6, 12, 
  9, 3], [0, 1, 2, 3], [1, 2, 3, 0]), ([9, 3, 6, 12], [0, 1, 2, 3], [3, 0, 1, 2]), ([9, 3, 12, 6], [0, 1, 3, 2], [3, 0, 1, 2]), ([9, 5, 6, 10], [0, 1, 2, 3], [3, 0, 2, 1]), ([9, 5, 
  10, 6], [0, 1, 3, 2], [3, 0, 2, 1]), ([9, 6, 3, 12], [0, 2, 1, 3], [3, 0, 1, 2]), ([9, 6, 5, 10], [0, 2, 1, 3], [3, 0, 2, 1]), ([9, 6, 10, 5], [0, 2, 1, 3], [0, 3, 1, 2]), ([9, 
  6, 12, 3], [0, 2, 1, 3], [0, 3, 2, 1]), ([9, 10, 5, 6], [0, 1, 3, 2], [0, 3, 1, 2]), ([9, 10, 6, 5], [0, 1, 2, 3], [0, 3, 1, 2]), ([9, 12, 3, 6], [0, 1, 3, 2], [0, 3, 2, 1]), 
  ([9, 12, 6, 3], [0, 1, 2, 3], [0, 3, 2, 1]), ([10, 3, 5, 12], [0, 1, 2, 3], [3, 1, 0, 2]), ([10, 3, 12, 5], [0, 1, 3, 2], [3, 1, 0, 2]), ([10, 5, 3, 12], [0, 2, 1, 3], [3, 1, 0, 
  2]), ([10, 5, 6, 9], [0, 2, 1, 3], [3, 1, 2, 0]), ([10, 5, 9, 6], [0, 2, 1, 3], [1, 3, 0, 2]), ([10, 5, 12, 3], [0, 2, 1, 3], [1, 3, 2, 0]), ([10, 6, 5, 9], [0, 1, 2, 3], [3, 1, 
  2, 0]), ([10, 6, 9, 5], [0, 1, 3, 2], [3, 1, 2, 0]), ([10, 9, 5, 6], [0, 1, 2, 3], [1, 3, 0, 2]), ([10, 9, 6, 5], [0, 1, 3, 2], [1, 3, 0, 2]), ([10, 12, 3, 5], [0, 1, 3, 2], [1, 
  3, 2, 0]), ([10, 12, 5, 3], [0, 1, 2, 3], [1, 3, 2, 0]), ([12, 3, 5, 10], [0, 2, 1, 3], [3, 2, 0, 1]), ([12, 3, 6, 9], [0, 2, 1, 3], [3, 2, 1, 0]), ([12, 3, 9, 6], [0, 2, 1, 3], 
  [2, 3, 0, 1]), ([12, 3, 10, 5], [0, 2, 1, 3], [2, 3, 1, 0]), ([12, 5, 3, 10], [0, 1, 2, 3], [3, 2, 0, 1]), ([12, 5, 10, 3], [0, 1, 3, 2], [3, 2, 0, 1]), ([12, 6, 3, 9], [0, 1, 2, 
  3], [3, 2, 1, 0]), ([12, 6, 9, 3], [0, 1, 3, 2], [3, 2, 1, 0]), ([12, 9, 3, 6], [0, 1, 2, 3], [2, 3, 0, 1]), ([12, 9, 6, 3], [0, 1, 3, 2], [2, 3, 0, 1]), ([12, 10, 3, 5], [0, 1, 
  2, 3], [2, 3, 1, 0]), ([12, 10, 5, 3], [0, 1, 3, 2], [2, 3, 1, 0])] 

def lt : List Entry := [([3, 5, 9, 14], [3, 0, 1, 2], [0, 1, 2, 3]), ([3, 5, 14, 9], [2, 0, 1, 3], [0, 1, 2, 3]), ([3, 6, 10, 13], [3, 0, 1, 2], [1, 0, 2, 3]), ([3, 6, 13, 10], [2, 0, 1, 3], [1, 0, 2, 
  3]), ([3, 9, 5, 14], [3, 0, 1, 2], [0, 1, 3, 2]), ([3, 9, 14, 5], [2, 0, 1, 3], [0, 1, 3, 2]), ([3, 10, 6, 13], [3, 0, 1, 2], [1, 0, 3, 2]), ([3, 10, 13, 6], [2, 0, 1, 3], [1, 0, 
  3, 2]), ([3, 13, 6, 10], [1, 0, 2, 3], [1, 0, 2, 3]), ([3, 13, 10, 6], [1, 0, 2, 3], [1, 0, 3, 2]), ([3, 14, 5, 9], [1, 0, 2, 3], [0, 1, 2, 3]), ([3, 14, 9, 5], [1, 0, 2, 3], [0, 
  1, 3, 2]), ([5, 3, 9, 14], [3, 0, 1, 2], [0, 2, 1, 3]), ([5, 3, 14, 9], [2, 0, 1, 3], [0, 2, 1, 3]), ([5, 6, 11, 12], [2, 0, 1, 3], [2, 0, 1, 3]), ([5, 6, 12, 11], [3, 0, 1, 2], 
  [2, 0, 1, 3]), ([5, 9, 3, 14], [3, 0, 1, 2], [0, 2, 3, 1]), ([5, 9, 14, 3], [2, 0, 1, 3], [0, 2, 3, 1]), ([5, 11, 6, 12], [1, 0, 2, 3], [2, 0, 1, 3]), ([5, 11, 12, 6], [1, 0, 2, 
  3], [2, 0, 3, 1]), ([5, 12, 6, 11], [3, 0, 1, 2], [2, 0, 3, 1]), ([5, 12, 11, 6], [2, 0, 1, 3], [2, 0, 3, 1]), ([5, 14, 3, 9], [1, 0, 2, 3], [0, 2, 1, 3]), ([5, 14, 9, 3], [1, 0, 
  2, 3], [0, 2, 3, 1]), ([6, 3, 10, 13], [3, 0, 1, 2], [1, 2, 0, 3]), ([6, 3, 13, 10], [2, 0, 1, 3], [1, 2, 0, 3]), ([6, 5, 11, 12], [2, 0, 1, 3], [2, 1, 0, 3]), ([6, 5, 12, 11], 
  [3, 0, 1, 2], [2, 1, 0, 3]), ([6, 10, 3, 13], [3, 0, 1, 2], [1, 2, 3, 0]), ([6, 10, 13, 3], [2, 0, 1, 3], [1, 2, 3, 0]), ([6, 11, 5, 12], [1, 0, 2, 3], [2, 1, 0, 3]), ([6, 11, 
  12, 5], [1, 0, 2, 3], [2, 1, 3, 0]), ([6, 12, 5, 11], [3, 0, 1, 2], [2, 1, 3, 0]), ([6, 12, 11, 5], [2, 0, 1, 3], [2, 1, 3, 0]), ([6, 13, 3, 10], [1, 0, 2, 3], [1, 2, 0, 3]), 
  ([6, 13, 10, 3], [1, 0, 2, 3], [1, 2, 3, 0]), ([7, 9, 10, 12], [0, 1, 2, 3], [3, 0, 1, 2]), ([7, 9, 12, 10], [0, 1, 2, 3], [3, 0, 2, 1]), ([7, 10, 9, 12], [0, 1, 2, 3], [3, 1, 0, 
  2]), ([7, 10, 12, 9], [0, 1, 2, 3], [3, 1, 2, 0]), ([7, 12, 9, 10], [0, 1, 2, 3], [3, 2, 0, 1]), ([7, 12, 10, 9], [0, 1, 2, 3], [3, 2, 1, 0]), ([9, 3, 5, 14], [3, 0, 1, 2], [0, 
  3, 1, 2]), ([9, 3, 14, 5], [2, 0, 1, 3], [0, 3, 1, 2]), ([9, 5, 3, 14], [3, 0, 1, 2], [0, 3, 2, 1]), ([9, 5, 14, 3], [2, 0, 1, 3], [0, 3, 2, 1]), ([9, 7, 10, 12], [1, 0, 2, 3], 
  [3, 0, 1, 2]), ([9, 7, 12, 10], [1, 0, 2, 3], [3, 0, 2, 1]), ([9, 10, 7, 12], [2, 0, 1, 3], [3, 0, 1, 2]), ([9, 10, 12, 7], [3, 0, 1, 2], [3, 0, 1, 2]), ([9, 12, 7, 10], [2, 0, 
  1, 3], [3, 0, 2, 1]), ([9, 12, 10, 7], [3, 0, 1, 2], [3, 0, 2, 1]), ([9, 14, 3, 5], [1, 0, 2, 3], [0, 3, 1, 2]), ([9, 14, 5, 3], [1, 0, 2, 3], [0, 3, 2, 1]), ([10, 3, 6, 13], [3, 
  0, 1, 2], [1, 3, 0, 2]), ([10, 3, 13, 6], [2, 0, 1, 3], [1, 3, 0, 2]), ([10, 6, 3, 13], [3, 0, 1, 2], [1, 3, 2, 0]), ([10, 6, 13, 3], [2, 0, 1, 3], [1, 3, 2, 0]), ([10, 7, 9, 
  12], [1, 0, 2, 3], [3, 1, 0, 2]), ([10, 7, 12, 9], [1, 0, 2, 3], [3, 1, 2, 0]), ([10, 9, 7, 12], [2, 0, 1, 3], [3, 1, 0, 2]), ([10, 9, 12, 7], [3, 0, 1, 2], [3, 1, 0, 2]), ([10, 
  12, 7, 9], [2, 0, 1, 3], [3, 1, 2, 0]), ([10, 12, 9, 7], [3, 0, 1, 2], [3, 1, 2, 0]), ([10, 13, 3, 6], [1, 0, 2, 3], [1, 3, 0, 2]), ([10, 13, 6, 3], [1, 0, 2, 3], [1, 3, 2, 0]), 
  ([11, 5, 6, 12], [0, 1, 2, 3], [2, 0, 1, 3]), ([11, 5, 12, 6], [0, 1, 2, 3], [2, 0, 3, 1]), ([11, 6, 5, 12], [0, 1, 2, 3], [2, 1, 0, 3]), ([11, 6, 12, 5], [0, 1, 2, 3], [2, 1, 3, 
  0]), ([11, 12, 5, 6], [0, 1, 2, 3], [2, 3, 0, 1]), ([11, 12, 6, 5], [0, 1, 2, 3], [2, 3, 1, 0]), ([12, 5, 6, 11], [3, 0, 1, 2], [2, 3, 0, 1]), ([12, 5, 11, 6], [2, 0, 1, 3], [2, 
  3, 0, 1]), ([12, 6, 5, 11], [3, 0, 1, 2], [2, 3, 1, 0]), ([12, 6, 11, 5], [2, 0, 1, 3], [2, 3, 1, 0]), ([12, 7, 9, 10], [1, 0, 2, 3], [3, 2, 0, 1]), ([12, 7, 10, 9], [1, 0, 2, 
  3], [3, 2, 1, 0]), ([12, 9, 7, 10], [2, 0, 1, 3], [3, 2, 0, 1]), ([12, 9, 10, 7], [3, 0, 1, 2], [3, 2, 0, 1]), ([12, 10, 7, 9], [2, 0, 1, 3], [3, 2, 1, 0]), ([12, 10, 9, 7], [3, 
  0, 1, 2], [3, 2, 1, 0]), ([12, 11, 5, 6], [1, 0, 2, 3], [2, 3, 0, 1]), ([12, 11, 6, 5], [1, 0, 2, 3], [2, 3, 1, 0]), ([13, 3, 6, 10], [0, 1, 2, 3], [1, 0, 2, 3]), ([13, 3, 10, 
  6], [0, 1, 2, 3], [1, 0, 3, 2]), ([13, 6, 3, 10], [0, 1, 2, 3], [1, 2, 0, 3]), ([13, 6, 10, 3], [0, 1, 2, 3], [1, 2, 3, 0]), ([13, 10, 3, 6], [0, 1, 2, 3], [1, 3, 0, 2]), ([13, 
  10, 6, 3], [0, 1, 2, 3], [1, 3, 2, 0]), ([14, 3, 5, 9], [0, 1, 2, 3], [0, 1, 2, 3]), ([14, 3, 9, 5], [0, 1, 2, 3], [0, 1, 3, 2]), ([14, 5, 3, 9], [0, 1, 2, 3], [0, 2, 1, 3]), 
  ([14, 5, 9, 3], [0, 1, 2, 3], [0, 2, 3, 1]), ([14, 9, 3, 5], [0, 1, 2, 3], [0, 3, 1, 2]), ([14, 9, 5, 3], [0, 1, 2, 3], [0, 3, 2, 1])] 

def bit (r : List ℕ) (i j : ℕ) : Bool := (r.getD i 0).testBit j

/-- The matrix of the entry has the form `p` after the two orders, which are orders of the numbers below `m`. -/
def ok (m : ℕ) (p : ℕ → ℕ → Bool) (e : Entry) : Bool :=
  (e.2.1.length == m && e.2.2.length == m) && ((List.range m).all (fun i => (e.2.1.contains i && e.2.2.contains i) && (decide (e.2.1.getD i 0 < m) && decide (e.2.2.getD i 0 < m))) &&
  (List.range m).all fun i => (List.range m).all fun j => bit e.1 (e.2.1.getD i 0) (e.2.2.getD j 0) == p i j)

def cyc (m i j : ℕ) : Bool := j == i || j == (i + 1) % m
def theta (i j : ℕ) : Bool := if i == 0 then j != 0 else j == 0 || i == j

theorem ok6 : l6.all (ok 3 (cyc 3)) = true := by decide +kernel
theorem ok8 : l8.all (ok 4 (cyc 4)) = true := by decide +kernel
theorem okt : lt.all (ok 4 theta) = true := by decide +kernel

/-- At least two ones. -/
def two (a : ℕ) : Bool := Nat.ble 2 ((a.testBit 0).toNat + (a.testBit 1).toNat + (a.testBit 2).toNat + (a.testBit 3).toNat)
def col (l : List ℕ) (j : ℕ) : Bool := Nat.ble 2 ((l.map fun a => (a.testBit j).toNat).sum)

theorem rows3 : ((List.range 8).all fun a => !two a || (List.range 8).all fun b => !two b || two (a &&& b) || (List.range 8).all fun c => !two c || two (a &&& c) || two (b &&& c) ||
    !((List.range 3).all (col [a, b, c])) || l6.any fun e => e.1 == [a, b, c]) = true := by decide +kernel

theorem rows4 : ((List.range 16).all fun a => !two a || (List.range 16).all fun b => !two b || two (a &&& b) || (List.range 16).all fun c => !two c || two (a &&& c) || two (b &&& c) ||
    (List.range 16).all fun d => !two d || two (a &&& d) || two (b &&& d) || two (c &&& d) || !((List.range 4).all (col [a, b, c, d])) || (l8.any fun e => e.1 == [a, b, c, d]) ||
      lt.any fun e => e.1 == [a, b, c, d]) = true := by decide +kernel

theorem two_of : ∀ a b c d : Bool, (a && b || a && c || a && d || b && c || b && d || c && d) = Nat.ble 2 (a.toNat + b.toNat + c.toNat + d.toNat) := by decide

/-- The orders of an entry. -/
theorem of_ok {m : ℕ} {p : ℕ → ℕ → Bool} {e : Entry} (h : ok m p e = true) {M : Fin m → Fin m → Bool} (b : ∀ i j : Fin m, bit e.1 i j = M i j) :
    ∃ s t : Equiv.Perm (Fin m), ∀ i j : Fin m, M (s i) (t j) = p i j := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨⟨l1, l2⟩, h1, h2⟩ := h
  have key : ∀ (l : List ℕ) (u : Fin m → Fin m), (∀ i : Fin m, (u i).val = l.getD i 0) → (∀ i < m, i ∈ l) → l.length = m → Function.Bijective u := fun l u hu hl len => by
    refine Finite.injective_iff_bijective.1 (Finite.injective_iff_surjective.2 fun i => ?_)
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem (hl i i.2)
    exact ⟨⟨k, len ▸ hk⟩, Fin.ext (by rw [hu]; simp [e, hk])⟩
  refine ⟨Equiv.ofBijective (fun i => ⟨e.2.1.getD i 0, (h1 i i.2).2.1⟩) (key e.2.1 _ (fun _ => rfl) (fun i hi => (h1 i hi).1.1) l1),
    Equiv.ofBijective (fun i => ⟨e.2.2.getD i 0, (h1 i i.2).2.2⟩) (key e.2.2 _ (fun _ => rfl) (fun i hi => (h1 i hi).1.2) l2), fun i j => ?_⟩
  rw [← h2 i i.2 j j.2, ← b]; rfl

/-- The number of a row. -/
def num {m : ℕ} (f : Fin m → Bool) : ℕ := Nat.ofBits f

theorem num_bit {m : ℕ} (f : Fin m → Bool) (j : Fin m) : (num f).testBit j = f j := Nat.testBit_ofBits_lt f j j.2

theorem three (M : Fin 3 → Fin 3 → Bool) (h : Mat 3 M) : ∃ s t : Equiv.Perm (Fin 3), ∀ i j : Fin 3, M (s i) (t j) = cyc 3 i j := by
  obtain ⟨h1, h2, h3⟩ := h
  have b0 : ∀ i, (num (M i)).testBit 0 = M i 0 := fun i => num_bit (M i) 0
  have b1 : ∀ i, (num (M i)).testBit 1 = M i 1 := fun i => num_bit (M i) 1
  have b2 : ∀ i, (num (M i)).testBit 2 = M i 2 := fun i => num_bit (M i) 2
  have b3 : ∀ i, (num (M i)).testBit 3 = false := fun i => Nat.testBit_ofBits_ge _ _ (by norm_num)
  have lt : ∀ i, num (M i) < 8 := fun i => Nat.ofBits_lt_two_pow (M i)
  have t : ∀ i, two (num (M i)) = true := fun i => by
    unfold two; rw [b0, b1, b2, b3, ← two_of]
    obtain ⟨j, j', n, a, b⟩ := h1 i
    fin_cases j <;> fin_cases j' <;> simp_all
  have nt : ∀ i i', i ≠ i' → two (num (M i) &&& num (M i')) = false := fun i i' n => by
    unfold two; simp only [Nat.testBit_land, b0, b1, b2, b3, ← two_of]
    have a := h3 i i' 0 1 n (by decide); have b := h3 i i' 0 2 n (by decide); have c := h3 i i' 1 2 n (by decide)
    revert a b c; cases M i 0 <;> cases M i 1 <;> cases M i 2 <;> cases M i' 0 <;> cases M i' 1 <;> cases M i' 2 <;> decide
  have cs : (List.range 3).all (col [num (M 0), num (M 1), num (M 2)]) = true := by
    rw [List.all_eq_true]; intro j hj
    have hj := List.mem_range.1 hj
    have bj : ∀ i, (num (M i)).testBit j = M i ⟨j, hj⟩ := fun i => num_bit (M i) ⟨j, hj⟩
    have e := two_of (M 0 ⟨j, hj⟩) (M 1 ⟨j, hj⟩) (M 2 ⟨j, hj⟩) false
    simp only [col, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bj]
    rw [show (M 0 ⟨j, hj⟩).toNat + ((M 1 ⟨j, hj⟩).toNat + ((M 2 ⟨j, hj⟩).toNat + 0)) = (M 0 ⟨j, hj⟩).toNat + (M 1 ⟨j, hj⟩).toNat + (M 2 ⟨j, hj⟩).toNat + false.toNat by simp [add_assoc], ← e]
    obtain ⟨i, i', n, a, b⟩ := h2 ⟨j, hj⟩
    fin_cases i <;> fin_cases i' <;> simp_all
  have r := rows3
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at r
  have r := ((r _ (lt 0)).resolve_left (by rw [t]; decide) _ (lt 1)).resolve_left (by rw [t, nt 0 1 (by decide)]; decide)
  have r := (r _ (lt 2)).resolve_left (by
    rw [t, nt 0 2 (by decide), nt 1 2 (by decide)]
    rintro ((k | k) | k)
    · simp at k
    · simp at k
    · rw [cs] at k; simp at k)
  obtain ⟨e, he, e1⟩ := r
  refine of_ok (List.all_eq_true.1 ok6 e he) fun i j => ?_
  rw [e1]; unfold bit
  fin_cases i <;> exact num_bit _ j

theorem four (M : Fin 4 → Fin 4 → Bool) (h : Mat 4 M) : (∃ s t : Equiv.Perm (Fin 4), ∀ i j : Fin 4, M (s i) (t j) = cyc 4 i j) ∨ ∃ s t : Equiv.Perm (Fin 4), ∀ i j : Fin 4, M (s i) (t j) = theta i j := by
  obtain ⟨h1, h2, h3⟩ := h
  have b0 : ∀ i, (num (M i)).testBit 0 = M i 0 := fun i => num_bit (M i) 0
  have b1 : ∀ i, (num (M i)).testBit 1 = M i 1 := fun i => num_bit (M i) 1
  have b2 : ∀ i, (num (M i)).testBit 2 = M i 2 := fun i => num_bit (M i) 2
  have b3 : ∀ i, (num (M i)).testBit 3 = M i 3 := fun i => num_bit (M i) 3
  have lt : ∀ i, num (M i) < 16 := fun i => Nat.ofBits_lt_two_pow (M i)
  have t : ∀ i, two (num (M i)) = true := fun i => by
    unfold two; rw [b0, b1, b2, b3, ← two_of]
    obtain ⟨j, j', n, a, b⟩ := h1 i
    fin_cases j <;> fin_cases j' <;> simp_all
  have nt : ∀ i i', i ≠ i' → two (num (M i) &&& num (M i')) = false := fun i i' n => by
    unfold two; simp only [Nat.testBit_land, b0, b1, b2, b3, ← two_of]
    have a := h3 i i' 0 1 n (by decide); have b := h3 i i' 0 2 n (by decide); have c := h3 i i' 1 2 n (by decide)
    have a' := h3 i i' 0 3 n (by decide); have b' := h3 i i' 1 3 n (by decide); have c' := h3 i i' 2 3 n (by decide)
    revert a b c a' b' c'; cases M i 0 <;> cases M i 1 <;> cases M i 2 <;> cases M i 3 <;> cases M i' 0 <;> cases M i' 1 <;> cases M i' 2 <;> cases M i' 3 <;> simp
  have cs : (List.range 4).all (col [num (M 0), num (M 1), num (M 2), num (M 3)]) = true := by
    rw [List.all_eq_true]; intro j hj
    have hj := List.mem_range.1 hj
    have bj : ∀ i, (num (M i)).testBit j = M i ⟨j, hj⟩ := fun i => num_bit (M i) ⟨j, hj⟩
    have e := two_of (M 0 ⟨j, hj⟩) (M 1 ⟨j, hj⟩) (M 2 ⟨j, hj⟩) (M 3 ⟨j, hj⟩)
    simp only [col, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bj]
    rw [show (M 0 ⟨j, hj⟩).toNat + ((M 1 ⟨j, hj⟩).toNat + ((M 2 ⟨j, hj⟩).toNat + ((M 3 ⟨j, hj⟩).toNat + 0))) = (M 0 ⟨j, hj⟩).toNat + (M 1 ⟨j, hj⟩).toNat + (M 2 ⟨j, hj⟩).toNat + (M 3 ⟨j, hj⟩).toNat by
      simp [add_assoc], ← e]
    obtain ⟨i, i', n, a, b⟩ := h2 ⟨j, hj⟩
    fin_cases i <;> fin_cases i' <;> simp_all
  have r := rows4
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at r
  have r := ((r _ (lt 0)).resolve_left (by rw [t]; decide) _ (lt 1)).resolve_left (by rw [t, nt 0 1 (by decide)]; decide)
  have r := (r _ (lt 2)).resolve_left (by rw [t, nt 0 2 (by decide), nt 1 2 (by decide)]; decide)
  have r := r _ (lt 3)
  rw [t, nt 0 3 (by decide), nt 1 3 (by decide), nt 2 3 (by decide), cs] at r
  rcases r with ((((((k | k) | k) | k) | k) | ⟨e, he, e1⟩) | ⟨e, he, e1⟩)
  any_goals simp at k
  · left
    refine of_ok (List.all_eq_true.1 ok8 e he) fun i j => ?_
    rw [e1]; unfold bit
    fin_cases i <;> exact num_bit _ j
  · right
    refine of_ok (List.all_eq_true.1 okt e he) fun i j => ?_
    rw [e1]; unfold bit
    fin_cases i <;> exact num_bit _ j

theorem cyc_iff3 : ∀ i j : Fin 3, cyc 3 i j = true ↔ (j = i ∨ j = i + 1) := by decide
theorem cyc_iff4 : ∀ i j : Fin 4, cyc 4 i j = true ↔ (j = i ∨ j = i + 1) := by decide
theorem theta_iff : ∀ i j : Fin 4, theta i j = true ↔ (if i = 0 then j ≠ 0 else j = 0 ∨ i = j) := by decide

end FourGapGraphs
