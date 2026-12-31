import TypeCosts.Table17
import TypeCosts.Finite

/-!
# The orthogonality graph of the 17 rays

Written by `dev/genfam2.py` from the table.  The four switches `e1 .. e4` stand for the four possible coincidences.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

set_option linter.unusedVariables false

namespace TypeCosts

variable {a b k a' b' k' t : ℝ}

/-- The pairs at a right angle: 18 in the six triples, the 10 contacts of the text, and the possible extra ones. -/
def edges (e1 e2 e3 e4 : Bool) : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (5, 7), (5, 9), (7, 9), (6, 8), (6, 10), (8, 10),
    (11, 13), (11, 15), (13, 15), (12, 14), (12, 16), (14, 16),
    (1, 5), (1, 6), (4, 7), (4, 8), (2, 11), (2, 12), (3, 13), (3, 14), (9, 10), (15, 16)] ++
  (if e1 then [(5, 16), (6, 15)] else []) ++ (if e2 then [(9, 11), (10, 12)] else []) ++
  (if e3 then [(7, 15), (8, 16)] else []) ++ if e4 then [(9, 14), (10, 13)] else []

/-- Membership in `edges`, in a form that computes. -/
def edge (e1 e2 e3 e4 : Bool) (i j : Fin 17) : Bool :=
  match (i : ℕ), (j : ℕ) with
  | 5, 16 | 6, 15 => e1
  | 9, 11 | 10, 12 => e2
  | 7, 15 | 8, 16 => e3
  | 9, 14 | 10, 13 => e4
  | i, j => (edges false false false false).contains (i, j)

/-- The graph with these edges. -/
def G17 (e1 e2 e3 e4 : Bool) : SimpleGraph (Fin 17) where
  Adj i j := i < j ∧ edge e1 e2 e3 e4 i j = true ∨ j < i ∧ edge e1 e2 e3 e4 j i = true
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact lt_irrefl _ h.1⟩

instance (e1 e2 e3 e4 : Bool) : DecidableRel (G17 e1 e2 e3 e4).Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem row0 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (0 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 0) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 0 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact h.p0_1.trans (iff_of_true trivial rfl)
  · exact h.p0_2.trans (iff_of_true trivial rfl)
  · exact h.p0_3.trans (iff_of_true trivial rfl)
  · exact h.p0_4.trans (iff_of_true trivial rfl)
  · exact h.p0_5.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p0_6.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p0_7.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p0_8.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p0_9.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p0_10.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p0_11.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p0_12.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p0_13.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p0_14.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p0_15.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p0_16.trans (iff_of_false id Bool.false_ne_true)

theorem row1 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (1 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 1) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 1 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p1_2.trans (iff_of_true trivial rfl)
  · exact h.p1_3.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p1_4.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p1_5.trans (iff_of_true trivial rfl)
  · exact h.p1_6.trans (iff_of_true trivial rfl)
  · exact h.p1_7.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p1_8.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p1_9.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p1_10.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p1_11.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p1_12.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p1_13.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p1_14.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p1_15.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p1_16.trans (iff_of_false id Bool.false_ne_true)

theorem row2 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (2 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 2) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 2 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p2_3.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p2_4.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p2_5.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p2_6.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p2_7.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p2_8.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p2_9.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p2_10.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p2_11.trans (iff_of_true trivial rfl)
  · exact h.p2_12.trans (iff_of_true trivial rfl)
  · exact h.p2_13.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p2_14.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p2_15.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p2_16.trans (iff_of_false id Bool.false_ne_true)

theorem row3 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (3 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 3) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 3 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p3_4.trans (iff_of_true trivial rfl)
  · exact h.p3_5.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p3_6.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p3_7.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p3_8.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p3_9.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p3_10.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p3_11.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p3_12.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p3_13.trans (iff_of_true trivial rfl)
  · exact h.p3_14.trans (iff_of_true trivial rfl)
  · exact h.p3_15.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p3_16.trans (iff_of_false id Bool.false_ne_true)

theorem row4 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (4 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 4) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 4 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p4_5.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p4_6.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p4_7.trans (iff_of_true trivial rfl)
  · exact h.p4_8.trans (iff_of_true trivial rfl)
  · exact h.p4_9.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p4_10.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p4_11.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p4_12.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p4_13.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p4_14.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p4_15.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p4_16.trans (iff_of_false id Bool.false_ne_true)

theorem row5 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (5 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 5) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 5 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p5_6.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p5_7.trans (iff_of_true trivial rfl)
  · exact h.p5_8.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p5_9.trans (iff_of_true trivial rfl)
  · exact h.p5_10.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p5_11.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p5_12.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p5_13.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p5_14.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p5_15.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p5_16.trans h1.symm

theorem row6 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (6 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 6) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 6 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p6_7.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p6_8.trans (iff_of_true trivial rfl)
  · exact h.p6_9.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p6_10.trans (iff_of_true trivial rfl)
  · exact h.p6_11.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p6_12.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p6_13.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p6_14.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p6_15.trans h1.symm
  · exact h.p6_16.trans (iff_of_false id Bool.false_ne_true)

theorem row7 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (7 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 7) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 7 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p7_8.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p7_9.trans (iff_of_true trivial rfl)
  · exact h.p7_10.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p7_11.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p7_12.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p7_13.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p7_14.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p7_15.trans h3.symm
  · exact h.p7_16.trans (iff_of_false id Bool.false_ne_true)

theorem row8 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (8 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 8) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 8 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p8_9.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p8_10.trans (iff_of_true trivial rfl)
  · exact h.p8_11.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p8_12.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p8_13.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p8_14.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p8_15.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p8_16.trans h3.symm

theorem row9 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (9 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 9) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 9 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p9_10.trans (iff_of_true trivial rfl)
  · exact h.p9_11.trans h2.symm
  · exact h.p9_12.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p9_13.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p9_14.trans h4.symm
  · exact h.p9_15.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p9_16.trans (iff_of_false id Bool.false_ne_true)

theorem row10 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (10 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 10) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 10 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p10_11.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p10_12.trans h2.symm
  · exact h.p10_13.trans h4.symm
  · exact h.p10_14.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p10_15.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p10_16.trans (iff_of_false id Bool.false_ne_true)

theorem row11 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (11 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 11) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 11 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p11_12.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p11_13.trans (iff_of_true trivial rfl)
  · exact h.p11_14.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p11_15.trans (iff_of_true trivial rfl)
  · exact h.p11_16.trans (iff_of_false id Bool.false_ne_true)

theorem row12 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (12 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 12) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 12 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p12_13.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p12_14.trans (iff_of_true trivial rfl)
  · exact h.p12_15.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p12_16.trans (iff_of_true trivial rfl)

theorem row13 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (13 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 13) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 13 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p13_14.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p13_15.trans (iff_of_true trivial rfl)
  · exact h.p13_16.trans (iff_of_false id Bool.false_ne_true)

theorem row14 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (14 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 14) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 14 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p14_15.trans (iff_of_false id Bool.false_ne_true)
  · exact h.p14_16.trans (iff_of_true trivial rfl)

theorem row15 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (15 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 15) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 15 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h.p15_16.trans (iff_of_true trivial rfl)

theorem row16 (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) (j : Fin 17) (hij : (16 : Fin 17) < j) :
    dot (vec a b k a' b' k' t 16) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 16 j = true := by
  fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)

theorem table_lt (h : T a b k a' b' k' t) (e1 e2 e3 e4 : Bool) (h1 : e1 = true ↔ b' = a) (h2 : e2 = true ↔ b = a') (h3 : e3 = true ↔ k = a' + t * b')
    (h4 : e4 = true ↔ k' = a + t * b) : ∀ i j : Fin 17, i < j → (dot (vec a b k a' b' k' t i) (vec a b k a' b' k' t j) = 0 ↔ edge e1 e2 e3 e4 i j = true) := by
  intro i j hij
  fin_cases i
  · exact row0 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row1 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row2 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row3 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row4 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row5 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row6 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row7 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row8 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row9 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row10 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row11 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row12 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row13 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row14 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row15 h e1 e2 e3 e4 h1 h2 h3 h4 j hij
  · exact row16 h e1 e2 e3 e4 h1 h2 h3 h4 j hij

end TypeCosts
