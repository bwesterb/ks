import NoFullBases.Statement

/-! # The fifteen diagrams as numbers (no classical decisions here, so that the kernel can compute) -/

namespace NoFullBases

/-- The conditions on the three orders and the cycle length. -/
def Cond (a b c d : ℕ) : Prop := (a + b + c + d = 13 ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c) ∧ ¬(a = 1 ∧ b = 1 ∧ c = 1) ∧ (d = 0 ∨ 5 ≤ d) ∧ 3 ≤ a % 2 + b % 2 + c % 2 + d % 2

instance (a b c d : ℕ) : Decidable (Cond a b c d) := by unfold Cond; infer_instance

/-- It is a row of the table. -/
def InRows (a b c d : ℕ) : Prop := ∃ s ∈ rows, ({a, b, c} : Multiset ℕ) = {s.1.1, s.1.2.1, s.1.2.2} ∧ d = s.2.1

instance (a b c d : ℕ) : Decidable (InRows a b c d) := by unfold InRows; infer_instance

/-- The numbers: three positive orders, not all 1, a cycle length 0 or 5 to 9, sum 13, at least three of them odd: only the rows of the table. -/
theorem numbers : ∀ a < 14, ∀ b < 14, ∀ c < 14, ∀ d < 10, Cond a b c d → InRows a b c d := by decide +kernel

/-- Conversely each row satisfies the conditions, and the rows are different. -/
theorem rows_ok : (∀ s ∈ rows, Cond s.1.1 s.1.2.1 s.1.2.2 s.2.1) ∧ rows.length = 15 ∧ (rows.map fun s => (s.1, s.2.1)).Nodup := by decide +kernel

end NoFullBases
