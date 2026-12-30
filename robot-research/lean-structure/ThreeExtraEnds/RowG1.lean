import ThreeExtraEnds.RowG1Check1
import ThreeExtraEnds.RowG1Check2
import ThreeExtraEnds.RowG1Check3
import ThreeExtraEnds.RowG1Check4

/-! # Row RowG1, proved (written by search/rows.py) -/

namespace ThreeExtraEnds.Rows.RowG1

theorem small : shape.n ≤ 32 := by decide
theorem caps : ∀ m ∈ shape.X, m.2 ≤ shape.n := by decide

theorem all_hold : ∀ i < 8554, Holds shape db i := by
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
  have h6450 : ∀ i < 6450, Holds shape db i := by
    have := chunk_sound small sym caps ok6200 h6200; rwa [len6200] at this
  have h6700 : ∀ i < 6700, Holds shape db i := by
    have := chunk_sound small sym caps ok6450 h6450; rwa [len6450] at this
  have h6950 : ∀ i < 6950, Holds shape db i := by
    have := chunk_sound small sym caps ok6700 h6700; rwa [len6700] at this
  have h7200 : ∀ i < 7200, Holds shape db i := by
    have := chunk_sound small sym caps ok6950 h6950; rwa [len6950] at this
  have h7450 : ∀ i < 7450, Holds shape db i := by
    have := chunk_sound small sym caps ok7200 h7200; rwa [len7200] at this
  have h7700 : ∀ i < 7700, Holds shape db i := by
    have := chunk_sound small sym caps ok7450 h7450; rwa [len7450] at this
  have h7800 : ∀ i < 7800, Holds shape db i := by
    have := chunk_sound small sym caps ok7700 h7700; rwa [len7700] at this
  have h8050 : ∀ i < 8050, Holds shape db i := by
    have := chunk_sound small sym caps ok7800 h7800; rwa [len7800] at this
  have h8300 : ∀ i < 8300, Holds shape db i := by
    have := chunk_sound small sym caps ok8050 h8050; rwa [len8050] at this
  have h8550 : ∀ i < 8550, Holds shape db i := by
    have := chunk_sound small sym caps ok8300 h8300; rwa [len8300] at this
  have h8554 : ∀ i < 8554, Holds shape db i := by
    have := chunk_sound small sym caps ok8550 h8550; rwa [len8550] at this
  exact h8554

theorem root : digits 24 (db 8553) = [] := by decide +kernel

/-- **The row.** -/
theorem choice {g : ℕ → ℕ → Prop} (hg : Gr shape g) : Sol shape g :=
  all_hold 8553 (by norm_num) g hg (by rw [root]; simp)

end ThreeExtraEnds.Rows.RowG1
