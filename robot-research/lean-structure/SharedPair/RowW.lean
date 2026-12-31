import SharedPair.RowWCheck1
import SharedPair.RowWCheck2

/-! # Row RowW, proved (written by search/rows.py) -/

namespace ThreeExtraEnds.Rows.RowW

theorem small : shape.n ≤ 32 := by decide
theorem caps : ∀ m ∈ shape.X, m.2 ≤ shape.n := by decide

theorem all_hold : ∀ i < 3765, Holds2 shape fams db i := by
  have h0 : ∀ i < 0, Holds2 shape fams db i := fun i h => absurd h (Nat.not_lt_zero i)
  have h250 : ∀ i < 250, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok0 h0; rwa [len0] at this
  have h500 : ∀ i < 500, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok250 h250; rwa [len250] at this
  have h750 : ∀ i < 750, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok500 h500; rwa [len500] at this
  have h1000 : ∀ i < 1000, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok750 h750; rwa [len750] at this
  have h1250 : ∀ i < 1250, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok1000 h1000; rwa [len1000] at this
  have h1500 : ∀ i < 1500, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok1250 h1250; rwa [len1250] at this
  have h1750 : ∀ i < 1750, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok1500 h1500; rwa [len1500] at this
  have h2000 : ∀ i < 2000, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok1750 h1750; rwa [len1750] at this
  have h2250 : ∀ i < 2250, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok2000 h2000; rwa [len2000] at this
  have h2500 : ∀ i < 2500, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok2250 h2250; rwa [len2250] at this
  have h2750 : ∀ i < 2750, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok2500 h2500; rwa [len2500] at this
  have h3000 : ∀ i < 3000, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok2750 h2750; rwa [len2750] at this
  have h3250 : ∀ i < 3250, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok3000 h3000; rwa [len3000] at this
  have h3500 : ∀ i < 3500, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok3250 h3250; rwa [len3250] at this
  have h3750 : ∀ i < 3750, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok3500 h3500; rwa [len3500] at this
  have h3765 : ∀ i < 3765, Holds2 shape fams db i := by
    have := chunk2_sound small sym caps ok3750 h3750; rwa [len3750] at this
  exact h3765

theorem root : digits 24 (db 3764) = [] := by decide +kernel

/-- **The row.** -/
theorem choice {g : ℕ → ℕ → Prop} (hg : Gr shape g) : Sol2 fams g :=
  all_hold 3764 (by norm_num) g hg (by rw [root]; simp)

end ThreeExtraEnds.Rows.RowW
