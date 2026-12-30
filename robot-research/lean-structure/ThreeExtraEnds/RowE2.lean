import ThreeExtraEnds.RowE2Check1

/-! # Row RowE2, proved (written by search/rows.py) -/

namespace ThreeExtraEnds.Rows.RowE2

theorem small : shape.n ≤ 32 := by decide
theorem caps : ∀ m ∈ shape.X, m.2 ≤ shape.n := by decide

theorem all_hold : ∀ i < 414, Holds shape db i := by
  have h0 : ∀ i < 0, Holds shape db i := fun i h => absurd h (Nat.not_lt_zero i)
  have h250 : ∀ i < 250, Holds shape db i := by
    have := chunk_sound small sym caps ok0 h0; rwa [len0] at this
  have h414 : ∀ i < 414, Holds shape db i := by
    have := chunk_sound small sym caps ok250 h250; rwa [len250] at this
  exact h414

theorem root : digits 24 (db 413) = [] := by decide +kernel

/-- **The row.** -/
theorem choice {g : ℕ → ℕ → Prop} (hg : Gr shape g) : Sol shape g :=
  all_hold 413 (by norm_num) g hg (by rw [root]; simp)

end ThreeExtraEnds.Rows.RowE2
