import ThreeExtraEnds.RowBCheck1
import ThreeExtraEnds.RowBCheck2
import ThreeExtraEnds.RowBCheck3
import ThreeExtraEnds.RowBCheck4
import ThreeExtraEnds.RowBCheck5
import ThreeExtraEnds.RowBCheck6

/-! # Row RowB, proved (written by search/rows.py) -/

namespace ThreeExtraEnds.Rows.RowB

theorem small : shape.n ≤ 32 := by decide
theorem caps : ∀ m ∈ shape.X, m.2 ≤ shape.n := by decide

theorem all_hold : ∀ i < 11893, Holds shape db i := by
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
  have h2750 : ∀ i < 2750, Holds shape db i := by
    have := chunk_sound small sym caps ok2500 h2500; rwa [len2500] at this
  have h3000 : ∀ i < 3000, Holds shape db i := by
    have := chunk_sound small sym caps ok2750 h2750; rwa [len2750] at this
  have h3250 : ∀ i < 3250, Holds shape db i := by
    have := chunk_sound small sym caps ok3000 h3000; rwa [len3000] at this
  have h3500 : ∀ i < 3500, Holds shape db i := by
    have := chunk_sound small sym caps ok3250 h3250; rwa [len3250] at this
  have h3750 : ∀ i < 3750, Holds shape db i := by
    have := chunk_sound small sym caps ok3500 h3500; rwa [len3500] at this
  have h4000 : ∀ i < 4000, Holds shape db i := by
    have := chunk_sound small sym caps ok3750 h3750; rwa [len3750] at this
  have h4250 : ∀ i < 4250, Holds shape db i := by
    have := chunk_sound small sym caps ok4000 h4000; rwa [len4000] at this
  have h4500 : ∀ i < 4500, Holds shape db i := by
    have := chunk_sound small sym caps ok4250 h4250; rwa [len4250] at this
  have h4750 : ∀ i < 4750, Holds shape db i := by
    have := chunk_sound small sym caps ok4500 h4500; rwa [len4500] at this
  have h5000 : ∀ i < 5000, Holds shape db i := by
    have := chunk_sound small sym caps ok4750 h4750; rwa [len4750] at this
  have h5250 : ∀ i < 5250, Holds shape db i := by
    have := chunk_sound small sym caps ok5000 h5000; rwa [len5000] at this
  have h5500 : ∀ i < 5500, Holds shape db i := by
    have := chunk_sound small sym caps ok5250 h5250; rwa [len5250] at this
  have h5750 : ∀ i < 5750, Holds shape db i := by
    have := chunk_sound small sym caps ok5500 h5500; rwa [len5500] at this
  have h6000 : ∀ i < 6000, Holds shape db i := by
    have := chunk_sound small sym caps ok5750 h5750; rwa [len5750] at this
  have h6250 : ∀ i < 6250, Holds shape db i := by
    have := chunk_sound small sym caps ok6000 h6000; rwa [len6000] at this
  have h6500 : ∀ i < 6500, Holds shape db i := by
    have := chunk_sound small sym caps ok6250 h6250; rwa [len6250] at this
  have h6750 : ∀ i < 6750, Holds shape db i := by
    have := chunk_sound small sym caps ok6500 h6500; rwa [len6500] at this
  have h7000 : ∀ i < 7000, Holds shape db i := by
    have := chunk_sound small sym caps ok6750 h6750; rwa [len6750] at this
  have h7250 : ∀ i < 7250, Holds shape db i := by
    have := chunk_sound small sym caps ok7000 h7000; rwa [len7000] at this
  have h7500 : ∀ i < 7500, Holds shape db i := by
    have := chunk_sound small sym caps ok7250 h7250; rwa [len7250] at this
  have h7750 : ∀ i < 7750, Holds shape db i := by
    have := chunk_sound small sym caps ok7500 h7500; rwa [len7500] at this
  have h8000 : ∀ i < 8000, Holds shape db i := by
    have := chunk_sound small sym caps ok7750 h7750; rwa [len7750] at this
  have h8250 : ∀ i < 8250, Holds shape db i := by
    have := chunk_sound small sym caps ok8000 h8000; rwa [len8000] at this
  have h8500 : ∀ i < 8500, Holds shape db i := by
    have := chunk_sound small sym caps ok8250 h8250; rwa [len8250] at this
  have h8750 : ∀ i < 8750, Holds shape db i := by
    have := chunk_sound small sym caps ok8500 h8500; rwa [len8500] at this
  have h9000 : ∀ i < 9000, Holds shape db i := by
    have := chunk_sound small sym caps ok8750 h8750; rwa [len8750] at this
  have h9250 : ∀ i < 9250, Holds shape db i := by
    have := chunk_sound small sym caps ok9000 h9000; rwa [len9000] at this
  have h9500 : ∀ i < 9500, Holds shape db i := by
    have := chunk_sound small sym caps ok9250 h9250; rwa [len9250] at this
  have h9750 : ∀ i < 9750, Holds shape db i := by
    have := chunk_sound small sym caps ok9500 h9500; rwa [len9500] at this
  have h10000 : ∀ i < 10000, Holds shape db i := by
    have := chunk_sound small sym caps ok9750 h9750; rwa [len9750] at this
  have h10250 : ∀ i < 10250, Holds shape db i := by
    have := chunk_sound small sym caps ok10000 h10000; rwa [len10000] at this
  have h10500 : ∀ i < 10500, Holds shape db i := by
    have := chunk_sound small sym caps ok10250 h10250; rwa [len10250] at this
  have h10750 : ∀ i < 10750, Holds shape db i := by
    have := chunk_sound small sym caps ok10500 h10500; rwa [len10500] at this
  have h11000 : ∀ i < 11000, Holds shape db i := by
    have := chunk_sound small sym caps ok10750 h10750; rwa [len10750] at this
  have h11250 : ∀ i < 11250, Holds shape db i := by
    have := chunk_sound small sym caps ok11000 h11000; rwa [len11000] at this
  have h11500 : ∀ i < 11500, Holds shape db i := by
    have := chunk_sound small sym caps ok11250 h11250; rwa [len11250] at this
  have h11750 : ∀ i < 11750, Holds shape db i := by
    have := chunk_sound small sym caps ok11500 h11500; rwa [len11500] at this
  have h11893 : ∀ i < 11893, Holds shape db i := by
    have := chunk_sound small sym caps ok11750 h11750; rwa [len11750] at this
  exact h11893

theorem root : digits 24 (db 11892) = [] := by decide +kernel

/-- **The row.** -/
theorem choice {g : ℕ → ℕ → Prop} (hg : Gr shape g) : Sol shape g :=
  all_hold 11892 (by norm_num) g hg (by rw [root]; simp)

end ThreeExtraEnds.Rows.RowB
