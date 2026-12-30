import ThreeExtraEnds.RowTCheck1

/-! # Row RowT, proved (written by search/rows.py) -/

namespace ThreeExtraEnds.Rows.RowT

theorem small : shape.n ≤ 32 := by decide
theorem caps : ∀ m ∈ shape.X, m.2 ≤ shape.n := by decide

theorem all_hold : ∀ i < 2519, Holds shape db i := by
  have h0 : ∀ i < 0, Holds shape db i := fun i h => absurd h (Nat.not_lt_zero i)
  have h250 : ∀ i < 250, Holds shape db i := by
    have := chunk_sound small sym caps ok0 h0; rwa [len0] at this
  have h500 : ∀ i < 500, Holds shape db i := by
    have := chunk_sound small sym caps ok250 h250; rwa [len250] at this
  have h750 : ∀ i < 750, Holds shape db i := by
    have := chunk_sound small sym caps ok500 h500; rwa [len500] at this
  have h1000 : ∀ i < 1000, Holds shape db i := by
    have := chunk_sound small sym caps ok750 h750; rwa [len750] at this
  have h1250 : ∀ i < 1250, Holds shape db i := by
    have := chunk_sound small sym caps ok1000 h1000; rwa [len1000] at this
  have h1500 : ∀ i < 1500, Holds shape db i := by
    have := chunk_sound small sym caps ok1250 h1250; rwa [len1250] at this
  have h1750 : ∀ i < 1750, Holds shape db i := by
    have := chunk_sound small sym caps ok1500 h1500; rwa [len1500] at this
  have h2000 : ∀ i < 2000, Holds shape db i := by
    have := chunk_sound small sym caps ok1750 h1750; rwa [len1750] at this
  have h2250 : ∀ i < 2250, Holds shape db i := by
    have := chunk_sound small sym caps ok2000 h2000; rwa [len2000] at this
  have h2500 : ∀ i < 2500, Holds shape db i := by
    have := chunk_sound small sym caps ok2250 h2250; rwa [len2250] at this
  have h2519 : ∀ i < 2519, Holds shape db i := by
    have := chunk_sound small sym caps ok2500 h2500; rwa [len2500] at this
  exact h2519

theorem root : digits 24 (db 2518) = [] := by decide +kernel

/-- **The row.** -/
theorem choice {g : ℕ → ℕ → Prop} (hg : Gr shape g) : Sol shape g :=
  all_hold 2518 (by norm_num) g hg (by rw [root]; simp)

end ThreeExtraEnds.Rows.RowT
