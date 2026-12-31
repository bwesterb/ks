import SwitchOffCap.Checker

/-! From a block to its members. -/

namespace SwitchOffCap

theorem all_iff {n : ℕ} {p : ℕ → Bool} : all n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [all]
  | succ n ih =>
    rw [all, Bool.cond_eq_ite]
    constructor
    · intro h i hi
      split_ifs at h with h1
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h2 | rfl
      exacts [ih.1 h i h2, h1]
    · intro h
      rw [ite_eq_left (h n (Nat.lt_succ_self n))]
      exact ih.2 fun i hi => h i (Nat.lt_succ_of_lt hi)

theorem any_iff {n : ℕ} {p : ℕ → Bool} : any n p = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero => simp [any]
  | succ n ih =>
    rw [any, Bool.cond_eq_ite]
    constructor
    · intro h
      split_ifs at h with h1
      · exact ⟨n, Nat.lt_succ_self n, h1⟩
      · obtain ⟨i, hi, h2⟩ := ih.1 h; exact ⟨i, Nat.lt_succ_of_lt hi, h2⟩
    · rintro ⟨i, hi, h⟩
      split_ifs with h1
      · rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h2 | rfl
        exacts [ih.2 ⟨i, h2, h⟩, absurd h h1]

theorem lvl_one {n N : ℕ} {L' L : List ℕ} {C : List (List ℕ)} {a m : ℕ} (h : lvl n N L' L C a m = true) {i : ℕ} (h1 : a ≤ i) (h2 : i < a + m) :
    lvl n N L' L C i 1 = true := by
  have := all_iff.1 h (i - a) (by omega)
  refine all_iff.2 fun j hj => ?_
  obtain rfl : j = 0 := by omega
  simpa [Nat.add_sub_cancel' h1] using this

theorem ref_one {n b : ℕ} {L : List ℕ} {C : List (List ℕ)} {a m : ℕ} (h : ref n b L C a m = true) {i : ℕ} (h1 : a ≤ i) (h2 : i < a + m) :
    ref n b L C i 1 = true := by
  have := all_iff.1 h (i - a) (by omega)
  refine all_iff.2 fun j hj => ?_
  obtain rfl : j = 0 := by omega
  simpa [Nat.add_sub_cancel' h1] using this

end SwitchOffCap
