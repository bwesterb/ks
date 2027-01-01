import ExtraPairThirty.Main

/-! # Controls -/

namespace ExtraPairThirty.Examples

/-- **The six side counts**: `1 ≤ s₁ ≤ s₂ ≤ 2`, `s₃ ≤ 2`, at most four in all. -/
theorem counts : ((Finset.Icc 1 2 ×ˢ Finset.Icc 1 2 ×ˢ Finset.Icc 0 2).filter fun q : ℕ × ℕ × ℕ => q.1 ≤ q.2.1 ∧ q.1 + q.2.1 + q.2.2 ≤ 4) =
    {(1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 0), (1, 2, 1), (2, 2, 0)} := by decide

/-- The sums of the record counts in the table of section 3: the seven entries add up to 299,024 (`large`) + 330,329 (`small`). -/
theorem records : 128536 + 138548 + 43918 + 19327 + 167958 + 100296 + 30770 = 299024 + 330329 := by decide

end ExtraPairThirty.Examples
