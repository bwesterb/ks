import FiveIndependent.Table

/-! # Section 3: the 29 patterns without a full base -/

namespace NoSharedExtra.Table
open PendantPairs.Table

/-- The number of components of odd order. -/
def odd (s : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ) : ℕ := s.1.1 % 2 + s.2.1.1 % 2 + s.2.2.1.1 % 2 + s.2.2.2 % 2

/-- **The count**: of the 29 patterns fourteen have six disjoint edges and one odd component; fifteen have three odd components, five disjoint edges and not six. -/
theorem table : (codes.filter fun s => full s = 0).length = 29 ∧
    (codes.filter fun s => full s = 0 ∧ odd s = 1 ∧ 0 < FiveIndependent.Table.six s).length = 14 ∧
    (codes.filter fun s => full s = 0 ∧ odd s = 3 ∧ best (edges s) [] = 5).length = 15 := by decide +kernel

end NoSharedExtra.Table
