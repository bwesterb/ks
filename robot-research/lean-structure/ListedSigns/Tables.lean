import PathSigns.Sound

/-!
# Glue for the tables made by `tables.py`
-/

namespace ListedSigns

open PathSigns

/-- What a table file proves for its list. -/
structure Part (n m : ℕ) (l : List ℕ) : Prop where
  small : ∀ b ∈ l, b < 64 ^ m
  no : ∀ b ∈ l, ThreeSquares.NotEmbeddable (g6Of n m b)

theorem all_small {m : ℕ} {l : List ℕ} (h : (l.all fun b => Nat.blt b (64 ^ m)) = true) : ∀ b ∈ l, b < 64 ^ m :=
  fun b hb => Nat.le_of_ble_eq_true (List.all_eq_true.1 h b hb)

/-- Parity certificates. -/
theorem part_parity {n m : ℕ} (hn : 0 < n) (h62 : n ≤ 62) {l cs : List ℕ} (small : (l.all fun b => Nat.blt b (64 ^ m)) = true)
    (h : parityAll n (6 * m) l cs = true) : Part n m l := ⟨all_small small, parityAll_sound hn h62 h small⟩

/-- Certificates of any kind. -/
theorem part_check {n m : ℕ} (hn : 0 < n) (h32 : n ≤ 32) {l : List ℕ} {cs : List Cert} (small : (l.all fun b => Nat.blt b (64 ^ m)) = true)
    (h : checkAll n (6 * m) l cs = true) : Part n m l := ⟨all_small small, checkAll_sound hn h32 h small⟩

end ListedSigns
