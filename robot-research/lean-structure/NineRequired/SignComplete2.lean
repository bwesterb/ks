import NineRequired.SignComplete
import Mathlib

/-! # The tables of `SignTables.lean` are complete, by kernel computation (second part) -/

namespace NineRequired

/-- One zero, a plus in every row and column, rows orthogonal and columns orthogonal. -/
def full33 (a b c : ℕ) : Bool :=
  (List.range 3).any (fun s => (List.range 3).any fun t => (List.range 3).all fun s' => (List.range 3).all fun t' =>
    Nat.beq (dgt ([a, b, c].getD s' 0) t') 0 == (Nat.beq s' s && Nat.beq t' t)) &&
  ((bal 0 (orD a b) && (bal 0 (orD a c) && bal 0 (orD b c))) &&
  (((List.range 3).any (fun t => Nat.beq (dgt a t) 1) && ((List.range 3).any (fun t => Nat.beq (dgt b t) 1) &&
    (List.range 3).any (fun t => Nat.beq (dgt c t) 1))) &&
  ((List.range 3).all fun t => Nat.beq (dgt a t) 1 || (Nat.beq (dgt b t) 1 || Nat.beq (dgt c t) 1))))

def ex33 (a b c : ℕ) : Bool := (List.range 126).any fun k => (Nat.beq (row33 k 0) a && (Nat.beq (row33 k 1) b && Nat.beq (row33 k 2) c)) &&
  (Nat.beq (col33 k 0) (cd (dgt a 0) (dgt b 0) (dgt c 0)) && (Nat.beq (col33 k 1) (cd (dgt a 1) (dgt b 1) (dgt c 1)) &&
    Nat.beq (col33 k 2) (cd (dgt a 2) (dgt b 2) (dgt c 2))))

set_option maxRecDepth 100000 in
theorem T33_c0 : ∀ a < 3, ∀ b < 27, ∀ c < 27, full33 (0 + a) b c = true → ex33 (0 + a) b c = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem T33_c1 : ∀ a < 3, ∀ b < 27, ∀ c < 27, full33 (3 + a) b c = true → ex33 (3 + a) b c = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem T33_c2 : ∀ a < 3, ∀ b < 27, ∀ c < 27, full33 (6 + a) b c = true → ex33 (6 + a) b c = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem T33_c3 : ∀ a < 3, ∀ b < 27, ∀ c < 27, full33 (9 + a) b c = true → ex33 (9 + a) b c = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem T33_c4 : ∀ a < 3, ∀ b < 27, ∀ c < 27, full33 (12 + a) b c = true → ex33 (12 + a) b c = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem T33_c5 : ∀ a < 3, ∀ b < 27, ∀ c < 27, full33 (15 + a) b c = true → ex33 (15 + a) b c = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem T33_c6 : ∀ a < 3, ∀ b < 27, ∀ c < 27, full33 (18 + a) b c = true → ex33 (18 + a) b c = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem T33_c7 : ∀ a < 3, ∀ b < 27, ∀ c < 27, full33 (21 + a) b c = true → ex33 (21 + a) b c = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem T33_c8 : ∀ a < 3, ∀ b < 27, ∀ c < 27, full33 (24 + a) b c = true → ex33 (24 + a) b c = true := by decide +kernel

theorem T33_kernel : ∀ a < 27, ∀ b < 27, ∀ c < 27, full33 a b c = true → ex33 a b c = true := by
  intro a ha b hb c hc h
  obtain ⟨q, r, hq, hr, rfl⟩ : ∃ q r, q < 9 ∧ r < 3 ∧ a = 3 * q + r := ⟨a / 3, a % 3, by omega, by omega, by omega⟩
  interval_cases q
  · exact T33_c0 r hr b hb c hc h
  · exact T33_c1 r hr b hb c hc h
  · exact T33_c2 r hr b hb c hc h
  · exact T33_c3 r hr b hb c hc h
  · exact T33_c4 r hr b hb c hc h
  · exact T33_c5 r hr b hb c hc h
  · exact T33_c6 r hr b hb c hc h
  · exact T33_c7 r hr b hb c hc h
  · exact T33_c8 r hr b hb c hc h

theorem T33_complete {a b c : ℕ} (ha : a < 27) (hb : b < 27) (hc : c < 27) (h : full33 a b c = true) :
    ∃ k < 126, row33 k 0 = a ∧ row33 k 1 = b ∧ row33 k 2 = c ∧ ∀ t < 3, col33 k t = cd (dgt a t) (dgt b t) (dgt c t) := by
  have := T33_kernel a ha b hb c hc h
  unfold ex33 at this
  rw [List.any_eq_true] at this
  obtain ⟨k, hk, h⟩ := this
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
  refine ⟨k, List.mem_range.1 hk, h1, h2, h3, fun t ht => ?_⟩
  interval_cases t
  · exact h4
  · exact h5
  · exact h6

/-- One zero, at `(s, t)`; a plus in every row and column; rows orthogonal. -/
def full23 (a b s t : ℕ) : Bool :=
  ((List.range 2).all fun s' => (List.range 3).all fun t' => Nat.beq (dgt ([a, b].getD s' 0) t') 0 == (Nat.beq s' s && Nat.beq t' t)) &&
  (bal 0 (orD a b) && (((List.range 3).any (fun t => Nat.beq (dgt a t) 1) && (List.range 3).any (fun t => Nat.beq (dgt b t) 1)) &&
  ((List.range 3).all fun t => Nat.beq (dgt a t) 1 || Nat.beq (dgt b t) 1)))

def ex23 (a b s t : ℕ) : Bool := L23.any fun x => Nat.beq (r0 x) a && (Nat.beq (r1 x) b && (Nat.beq (slot x) s && Nat.beq (colm x) t))

set_option maxRecDepth 100000 in
theorem L23_kernel : ∀ a < 27, ∀ b < 27, ∀ s < 2, ∀ t < 3, full23 a b s t = true → ex23 a b s t = true := by decide +kernel

theorem L23_complete {a b s t : ℕ} (ha : a < 27) (hb : b < 27) (hs : s < 2) (ht : t < 3) (h : full23 a b s t = true) :
    ∃ x ∈ L23, r0 x = a ∧ r1 x = b ∧ slot x = s ∧ colm x = t := by
  have := L23_kernel a ha b hb s hs t ht h
  unfold ex23 at this
  rw [List.any_eq_true] at this
  obtain ⟨x, hx, h⟩ := this
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨x, hx, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

set_option maxRecDepth 100000 in
theorem TP_complete : ∀ m < 9, ∀ x ∈ L23, ∀ y ∈ L23, bal (dig m 0 0) (orD (r0 x) (r0 y)) = true → bal (dig m 0 1) (orD (r0 x) (r1 y)) = true →
    bal (dig m 1 0) (orD (r1 x) (r0 y)) = true → bal (dig m 1 1) (orD (r1 x) (r1 y)) = true → tpb m x y = true := by decide +kernel

end NineRequired
