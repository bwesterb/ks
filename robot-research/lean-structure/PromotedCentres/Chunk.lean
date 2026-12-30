import PromotedCentres.Check

/-! A long check of `singles` in pieces, to keep the memory of the kernel small. -/

namespace PromotedCentres

open WeightedWinners

lemma singles_append {n K : ℕ} {L : List ℕ} : ∀ (q r l : List ℕ), singles n K L l q = true →
    singles n K L (l.drop q.length) r = true → singles n K L l (q ++ r) = true
  | [], r, l, _, h => by simpa using h
  | q :: qs, r, [], h, _ => by simp [singles] at h
  | q :: qs, r, x :: l, h, h' => by
      simp only [singles, Bool.and_eq_true, List.cons_append] at h ⊢
      exact ⟨h.1, singles_append qs r l h.2 (by simpa using h')⟩

lemma singles_nil {n K : ℕ} {L l : List ℕ} : singles n K L l [] = true := by cases l <;> rfl

theorem singles_chunks {n K g : ℕ} {L : List ℕ} : ∀ (m : ℕ) (l qs : List ℕ), qs.length ≤ g * m →
    (∀ c < m, singles n K L (l.drop (g * c)) ((qs.drop (g * c)).take g) = true) → singles n K L l qs = true
  | 0, l, qs, hl, _ => by
      obtain rfl : qs = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      exact singles_nil
  | m + 1, l, qs, hl, h => by
      have h0 := h 0 (by omega)
      simp only [Nat.mul_zero, List.drop_zero] at h0
      rw [← List.take_append_drop g qs]
      refine singles_append _ _ _ h0 ?_
      rcases le_total qs.length g with hg | hg
      · rw [List.drop_eq_nil_of_le hg]; exact singles_nil
      · rw [List.length_take, min_eq_left hg]
        refine singles_chunks (g := g) m _ _ (by rw [List.length_drop]; rw [Nat.mul_succ] at hl; omega) fun c hc => ?_
        have := h (c + 1) (by omega)
        rw [List.drop_drop, List.drop_drop, show g + g * c = g * (c + 1) by ring]
        exact this

theorem tails_chunks {R g : ℕ} {W : List ℕ} : ∀ (m k : ℕ) (l : List ℕ), k = g * m →
    (∀ c < m, tails R W g (l.drop (g * c)) = true) → tails R W k l = true
  | 0, k, l, hk, _ => by obtain rfl : k = 0 := by simpa using hk
                         rfl
  | m + 1, k, l, hk, h => by
      have h0 := h 0 (by omega)
      simp only [Nat.mul_zero, List.drop_zero] at h0
      have ih := tails_chunks (g := g) m (g * m) (l.drop g) rfl fun c hc => by
        have := h (c + 1) (by omega)
        rw [List.drop_drop, show g + g * c = g * (c + 1) by ring]
        exact this
      have app : ∀ (a b : ℕ) (l : List ℕ), tails R W a l = true → tails R W b (l.drop a) = true → tails R W (a + b) l = true := by
        intro a
        induction a with
        | zero => intro b l _ h; simpa using h
        | succ a ia =>
          intro b l h h'
          cases l with
          | nil => simp [tails] at h
          | cons x l =>
            rw [show a + 1 + b = (a + b) + 1 by ring]
            simp only [tails, Bool.and_eq_true] at h ⊢
            exact ⟨h.1, ia b l h.2 (by simpa using h')⟩
      rw [hk, Nat.mul_succ, Nat.add_comm]
      exact app _ _ _ h0 ih

end PromotedCentres
