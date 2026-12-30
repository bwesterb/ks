import AtMost36.Data38

/-!
# Controls: kernel computations for `Examples.lean`
-/

namespace AtMost36

/-- `a` and `b` are different and in a common base of line `i`. -/
def adjB (i : ℕ) (a b : Fin 29) : Bool :=
  decide (a ≠ b) && (places i a).any fun u => (places i b).any fun w => u.1 = w.1

theorem adjB_symm : ∀ i < 7, ∀ a b, adjB i a b = true → adjB i b a = true := by decide +kernel

theorem adjB_square_all : ∀ i < 7, ((List.finRange 29).all fun a => (List.finRange 29).all fun c => !adjB i a c ||
    (List.finRange 29).all fun d => !(adjB i a d && decide (c ≠ d)) ||
      (List.finRange 29).all fun b => !(adjB i b c && adjB i b d) || decide (a = b)) = true := by decide +kernel

theorem adjB_square {i : ℕ} (hi : i < 7) {a b c d : Fin 29} (ac : adjB i a c = true) (ad : adjB i a d = true) (hcd : c ≠ d)
    (bc : adjB i b c = true) (bd : adjB i b d = true) : a = b := by
  have h := adjB_square_all i hi
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  have h1 := h a c
  rw [ac, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
  have h2 := h1 d (List.mem_finRange d)
  rw [ad, decide_eq_true hcd, Bool.and_self, Bool.not_true, Bool.false_or, List.all_eq_true] at h2
  have h3 := h2 b (List.mem_finRange b)
  rw [bc, bd, Bool.and_self, Bool.not_true, Bool.false_or] at h3
  exact of_decide_eq_true h3

theorem adjB_tri : ∀ i < 7, ∀ a b, adjB i a b = true → ∀ c, adjB i a c = true → adjB i b c = true →
    ((List.range 11).any fun j => (List.range 3).any (fun p => ray i j p = a) && (List.range 3).any (fun p => ray i j p = b) &&
      (List.range 3).any fun p => ray i j p = c) = true := by decide +kernel

theorem adjB_ray : ∀ i < 7, ∀ j < 11, adjB i (ray i j 0) (ray i j 1) = true ∧ adjB i (ray i j 0) (ray i j 2) = true ∧
    adjB i (ray i j 1) (ray i j 2) = true := by decide +kernel

theorem zn_small : ∀ i < 7, ∀ v, zn i v + (places i v).length ≤ 5 ∧ zn i v ≤ 3 := by decide +kernel

theorem zn_base : ∀ i < 7, ∀ j < 11, zn i (ray i j 0) + (zn i (ray i j 1) + zn i (ray i j 2)) ≤ 6 + dn i j := by decide +kernel

/-- The checks can fail: with the first bound `W` lowered by 1 the certificate of line 3 is refused. -/
theorem check_fails : ({ c3 with W := (c3.W.headD 0 - 1) :: c3.W.tail } : Data).checkBase freeEx (c3.cl.getD 0 0) = false := by
  decide +kernel

end AtMost36
