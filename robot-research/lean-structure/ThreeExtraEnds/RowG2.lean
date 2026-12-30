import ThreeExtraEnds.RowG2Check1
import ThreeExtraEnds.RowG2Check2
import ThreeExtraEnds.RowG2Check3
import ThreeExtraEnds.RowG2Check4
import ThreeExtraEnds.RowG2Check5
import ThreeExtraEnds.RowG2Check6

/-! # Row RowG2, proved (written by search/rows.py) -/

namespace ThreeExtraEnds.Rows.RowG2

theorem small : shape.n ≤ 32 := by decide
theorem caps : ∀ m ∈ shape.X, m.2 ≤ shape.n := by decide

theorem all_hold : ∀ i < 15546, Holds shape db i := by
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
  have h8800 : ∀ i < 8800, Holds shape db i := by
    have := chunk_sound small sym caps ok8550 h8550; rwa [len8550] at this
  have h9050 : ∀ i < 9050, Holds shape db i := by
    have := chunk_sound small sym caps ok8800 h8800; rwa [len8800] at this
  have h9300 : ∀ i < 9300, Holds shape db i := by
    have := chunk_sound small sym caps ok9050 h9050; rwa [len9050] at this
  have h9550 : ∀ i < 9550, Holds shape db i := by
    have := chunk_sound small sym caps ok9300 h9300; rwa [len9300] at this
  have h9800 : ∀ i < 9800, Holds shape db i := by
    have := chunk_sound small sym caps ok9550 h9550; rwa [len9550] at this
  have h10050 : ∀ i < 10050, Holds shape db i := by
    have := chunk_sound small sym caps ok9800 h9800; rwa [len9800] at this
  have h10300 : ∀ i < 10300, Holds shape db i := by
    have := chunk_sound small sym caps ok10050 h10050; rwa [len10050] at this
  have h10400 : ∀ i < 10400, Holds shape db i := by
    have := chunk_sound small sym caps ok10300 h10300; rwa [len10300] at this
  have h10650 : ∀ i < 10650, Holds shape db i := by
    have := chunk_sound small sym caps ok10400 h10400; rwa [len10400] at this
  have h10900 : ∀ i < 10900, Holds shape db i := by
    have := chunk_sound small sym caps ok10650 h10650; rwa [len10650] at this
  have h11150 : ∀ i < 11150, Holds shape db i := by
    have := chunk_sound small sym caps ok10900 h10900; rwa [len10900] at this
  have h11400 : ∀ i < 11400, Holds shape db i := by
    have := chunk_sound small sym caps ok11150 h11150; rwa [len11150] at this
  have h11650 : ∀ i < 11650, Holds shape db i := by
    have := chunk_sound small sym caps ok11400 h11400; rwa [len11400] at this
  have h11900 : ∀ i < 11900, Holds shape db i := by
    have := chunk_sound small sym caps ok11650 h11650; rwa [len11650] at this
  have h12150 : ∀ i < 12150, Holds shape db i := by
    have := chunk_sound small sym caps ok11900 h11900; rwa [len11900] at this
  have h12400 : ∀ i < 12400, Holds shape db i := by
    have := chunk_sound small sym caps ok12150 h12150; rwa [len12150] at this
  have h12650 : ∀ i < 12650, Holds shape db i := by
    have := chunk_sound small sym caps ok12400 h12400; rwa [len12400] at this
  have h12900 : ∀ i < 12900, Holds shape db i := by
    have := chunk_sound small sym caps ok12650 h12650; rwa [len12650] at this
  have h13000 : ∀ i < 13000, Holds shape db i := by
    have := chunk_sound small sym caps ok12900 h12900; rwa [len12900] at this
  have h13250 : ∀ i < 13250, Holds shape db i := by
    have := chunk_sound small sym caps ok13000 h13000; rwa [len13000] at this
  have h13500 : ∀ i < 13500, Holds shape db i := by
    have := chunk_sound small sym caps ok13250 h13250; rwa [len13250] at this
  have h13750 : ∀ i < 13750, Holds shape db i := by
    have := chunk_sound small sym caps ok13500 h13500; rwa [len13500] at this
  have h14000 : ∀ i < 14000, Holds shape db i := by
    have := chunk_sound small sym caps ok13750 h13750; rwa [len13750] at this
  have h14250 : ∀ i < 14250, Holds shape db i := by
    have := chunk_sound small sym caps ok14000 h14000; rwa [len14000] at this
  have h14500 : ∀ i < 14500, Holds shape db i := by
    have := chunk_sound small sym caps ok14250 h14250; rwa [len14250] at this
  have h14750 : ∀ i < 14750, Holds shape db i := by
    have := chunk_sound small sym caps ok14500 h14500; rwa [len14500] at this
  have h15000 : ∀ i < 15000, Holds shape db i := by
    have := chunk_sound small sym caps ok14750 h14750; rwa [len14750] at this
  have h15250 : ∀ i < 15250, Holds shape db i := by
    have := chunk_sound small sym caps ok15000 h15000; rwa [len15000] at this
  have h15500 : ∀ i < 15500, Holds shape db i := by
    have := chunk_sound small sym caps ok15250 h15250; rwa [len15250] at this
  have h15546 : ∀ i < 15546, Holds shape db i := by
    have := chunk_sound small sym caps ok15500 h15500; rwa [len15500] at this
  exact h15546

theorem root : digits 24 (db 15545) = [] := by decide +kernel

/-- **The row.** -/
theorem choice {g : ℕ → ℕ → Prop} (hg : Gr shape g) : Sol shape g :=
  all_hold 15545 (by norm_num) g hg (by rw [root]; simp)

end ThreeExtraEnds.Rows.RowG2
