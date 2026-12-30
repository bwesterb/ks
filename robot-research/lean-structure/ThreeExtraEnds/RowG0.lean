import ThreeExtraEnds.RowG0Check1
import ThreeExtraEnds.RowG0Check2
import ThreeExtraEnds.RowG0Check3

/-! # Row RowG0, proved (written by search/rows.py) -/

namespace ThreeExtraEnds.Rows.RowG0

theorem small : shape.n ≤ 32 := by decide
theorem caps : ∀ m ∈ shape.X, m.2 ≤ shape.n := by decide

theorem all_hold : ∀ i < 6278, Holds shape db i := by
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
  have h2600 : ∀ i < 2600, Holds shape db i := by
    have := chunk_sound small sym caps ok2500 h2500; rwa [len2500] at this
  have h2850 : ∀ i < 2850, Holds shape db i := by
    have := chunk_sound small sym caps ok2600 h2600; rwa [len2600] at this
  have h3100 : ∀ i < 3100, Holds shape db i := by
    have := chunk_sound small sym caps ok2850 h2850; rwa [len2850] at this
  have h3350 : ∀ i < 3350, Holds shape db i := by
    have := chunk_sound small sym caps ok3100 h3100; rwa [len3100] at this
  have h3600 : ∀ i < 3600, Holds shape db i := by
    have := chunk_sound small sym caps ok3350 h3350; rwa [len3350] at this
  have h3850 : ∀ i < 3850, Holds shape db i := by
    have := chunk_sound small sym caps ok3600 h3600; rwa [len3600] at this
  have h4100 : ∀ i < 4100, Holds shape db i := by
    have := chunk_sound small sym caps ok3850 h3850; rwa [len3850] at this
  have h4350 : ∀ i < 4350, Holds shape db i := by
    have := chunk_sound small sym caps ok4100 h4100; rwa [len4100] at this
  have h4600 : ∀ i < 4600, Holds shape db i := by
    have := chunk_sound small sym caps ok4350 h4350; rwa [len4350] at this
  have h4850 : ∀ i < 4850, Holds shape db i := by
    have := chunk_sound small sym caps ok4600 h4600; rwa [len4600] at this
  have h5100 : ∀ i < 5100, Holds shape db i := by
    have := chunk_sound small sym caps ok4850 h4850; rwa [len4850] at this
  have h5200 : ∀ i < 5200, Holds shape db i := by
    have := chunk_sound small sym caps ok5100 h5100; rwa [len5100] at this
  have h5450 : ∀ i < 5450, Holds shape db i := by
    have := chunk_sound small sym caps ok5200 h5200; rwa [len5200] at this
  have h5700 : ∀ i < 5700, Holds shape db i := by
    have := chunk_sound small sym caps ok5450 h5450; rwa [len5450] at this
  have h5950 : ∀ i < 5950, Holds shape db i := by
    have := chunk_sound small sym caps ok5700 h5700; rwa [len5700] at this
  have h6200 : ∀ i < 6200, Holds shape db i := by
    have := chunk_sound small sym caps ok5950 h5950; rwa [len5950] at this
  have h6278 : ∀ i < 6278, Holds shape db i := by
    have := chunk_sound small sym caps ok6200 h6200; rwa [len6200] at this
  exact h6278

theorem root : digits 24 (db 6277) = [] := by decide +kernel

/-- **The row.** -/
theorem choice {g : ℕ → ℕ → Prop} (hg : Gr shape g) : Sol shape g :=
  all_hold 6277 (by norm_num) g hg (by rw [root]; simp)

end ThreeExtraEnds.Rows.RowG0
