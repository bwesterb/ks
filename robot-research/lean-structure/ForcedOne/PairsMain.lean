import ForcedOne.PairsCheck1
import ForcedOne.PairsCheck2
import ForcedOne.PairsCheck3
import ForcedOne.PairsCheck4
import ForcedOne.PairsCheck5
import ForcedOne.PairsCheck6
import ForcedOne.PairsCheck7
import ForcedOne.PairsCheck8
import ForcedOne.Statement

/-! # The graph statement at five mistakes, proved -/

namespace ForcedOne

open Pairs

theorem all_hold : ∀ i < 21466, Holds db i := by
  have h0 : ∀ i < 0, Holds db i := fun i h => absurd h (Nat.not_lt_zero i)
  have h300 : ∀ i < 300, Holds db i := by
    have := chunk_sound ok0 h0; rwa [len0] at this
  have h600 : ∀ i < 600, Holds db i := by
    have := chunk_sound ok300 h300; rwa [len300] at this
  have h900 : ∀ i < 900, Holds db i := by
    have := chunk_sound ok600 h600; rwa [len600] at this
  have h1200 : ∀ i < 1200, Holds db i := by
    have := chunk_sound ok900 h900; rwa [len900] at this
  have h1500 : ∀ i < 1500, Holds db i := by
    have := chunk_sound ok1200 h1200; rwa [len1200] at this
  have h1800 : ∀ i < 1800, Holds db i := by
    have := chunk_sound ok1500 h1500; rwa [len1500] at this
  have h2100 : ∀ i < 2100, Holds db i := by
    have := chunk_sound ok1800 h1800; rwa [len1800] at this
  have h2400 : ∀ i < 2400, Holds db i := by
    have := chunk_sound ok2100 h2100; rwa [len2100] at this
  have h2700 : ∀ i < 2700, Holds db i := by
    have := chunk_sound ok2400 h2400; rwa [len2400] at this
  have h3000 : ∀ i < 3000, Holds db i := by
    have := chunk_sound ok2700 h2700; rwa [len2700] at this
  have h3300 : ∀ i < 3300, Holds db i := by
    have := chunk_sound ok3000 h3000; rwa [len3000] at this
  have h3600 : ∀ i < 3600, Holds db i := by
    have := chunk_sound ok3300 h3300; rwa [len3300] at this
  have h3900 : ∀ i < 3900, Holds db i := by
    have := chunk_sound ok3600 h3600; rwa [len3600] at this
  have h4200 : ∀ i < 4200, Holds db i := by
    have := chunk_sound ok3900 h3900; rwa [len3900] at this
  have h4500 : ∀ i < 4500, Holds db i := by
    have := chunk_sound ok4200 h4200; rwa [len4200] at this
  have h4800 : ∀ i < 4800, Holds db i := by
    have := chunk_sound ok4500 h4500; rwa [len4500] at this
  have h5100 : ∀ i < 5100, Holds db i := by
    have := chunk_sound ok4800 h4800; rwa [len4800] at this
  have h5400 : ∀ i < 5400, Holds db i := by
    have := chunk_sound ok5100 h5100; rwa [len5100] at this
  have h5700 : ∀ i < 5700, Holds db i := by
    have := chunk_sound ok5400 h5400; rwa [len5400] at this
  have h6000 : ∀ i < 6000, Holds db i := by
    have := chunk_sound ok5700 h5700; rwa [len5700] at this
  have h6300 : ∀ i < 6300, Holds db i := by
    have := chunk_sound ok6000 h6000; rwa [len6000] at this
  have h6600 : ∀ i < 6600, Holds db i := by
    have := chunk_sound ok6300 h6300; rwa [len6300] at this
  have h6900 : ∀ i < 6900, Holds db i := by
    have := chunk_sound ok6600 h6600; rwa [len6600] at this
  have h7200 : ∀ i < 7200, Holds db i := by
    have := chunk_sound ok6900 h6900; rwa [len6900] at this
  have h7500 : ∀ i < 7500, Holds db i := by
    have := chunk_sound ok7200 h7200; rwa [len7200] at this
  have h7800 : ∀ i < 7800, Holds db i := by
    have := chunk_sound ok7500 h7500; rwa [len7500] at this
  have h8100 : ∀ i < 8100, Holds db i := by
    have := chunk_sound ok7800 h7800; rwa [len7800] at this
  have h8400 : ∀ i < 8400, Holds db i := by
    have := chunk_sound ok8100 h8100; rwa [len8100] at this
  have h8700 : ∀ i < 8700, Holds db i := by
    have := chunk_sound ok8400 h8400; rwa [len8400] at this
  have h9000 : ∀ i < 9000, Holds db i := by
    have := chunk_sound ok8700 h8700; rwa [len8700] at this
  have h9300 : ∀ i < 9300, Holds db i := by
    have := chunk_sound ok9000 h9000; rwa [len9000] at this
  have h9600 : ∀ i < 9600, Holds db i := by
    have := chunk_sound ok9300 h9300; rwa [len9300] at this
  have h9900 : ∀ i < 9900, Holds db i := by
    have := chunk_sound ok9600 h9600; rwa [len9600] at this
  have h10200 : ∀ i < 10200, Holds db i := by
    have := chunk_sound ok9900 h9900; rwa [len9900] at this
  have h10500 : ∀ i < 10500, Holds db i := by
    have := chunk_sound ok10200 h10200; rwa [len10200] at this
  have h10800 : ∀ i < 10800, Holds db i := by
    have := chunk_sound ok10500 h10500; rwa [len10500] at this
  have h11100 : ∀ i < 11100, Holds db i := by
    have := chunk_sound ok10800 h10800; rwa [len10800] at this
  have h11400 : ∀ i < 11400, Holds db i := by
    have := chunk_sound ok11100 h11100; rwa [len11100] at this
  have h11700 : ∀ i < 11700, Holds db i := by
    have := chunk_sound ok11400 h11400; rwa [len11400] at this
  have h12000 : ∀ i < 12000, Holds db i := by
    have := chunk_sound ok11700 h11700; rwa [len11700] at this
  have h12300 : ∀ i < 12300, Holds db i := by
    have := chunk_sound ok12000 h12000; rwa [len12000] at this
  have h12600 : ∀ i < 12600, Holds db i := by
    have := chunk_sound ok12300 h12300; rwa [len12300] at this
  have h12900 : ∀ i < 12900, Holds db i := by
    have := chunk_sound ok12600 h12600; rwa [len12600] at this
  have h13200 : ∀ i < 13200, Holds db i := by
    have := chunk_sound ok12900 h12900; rwa [len12900] at this
  have h13500 : ∀ i < 13500, Holds db i := by
    have := chunk_sound ok13200 h13200; rwa [len13200] at this
  have h13800 : ∀ i < 13800, Holds db i := by
    have := chunk_sound ok13500 h13500; rwa [len13500] at this
  have h14100 : ∀ i < 14100, Holds db i := by
    have := chunk_sound ok13800 h13800; rwa [len13800] at this
  have h14400 : ∀ i < 14400, Holds db i := by
    have := chunk_sound ok14100 h14100; rwa [len14100] at this
  have h14700 : ∀ i < 14700, Holds db i := by
    have := chunk_sound ok14400 h14400; rwa [len14400] at this
  have h15000 : ∀ i < 15000, Holds db i := by
    have := chunk_sound ok14700 h14700; rwa [len14700] at this
  have h15300 : ∀ i < 15300, Holds db i := by
    have := chunk_sound ok15000 h15000; rwa [len15000] at this
  have h15600 : ∀ i < 15600, Holds db i := by
    have := chunk_sound ok15300 h15300; rwa [len15300] at this
  have h15900 : ∀ i < 15900, Holds db i := by
    have := chunk_sound ok15600 h15600; rwa [len15600] at this
  have h16200 : ∀ i < 16200, Holds db i := by
    have := chunk_sound ok15900 h15900; rwa [len15900] at this
  have h16500 : ∀ i < 16500, Holds db i := by
    have := chunk_sound ok16200 h16200; rwa [len16200] at this
  have h16800 : ∀ i < 16800, Holds db i := by
    have := chunk_sound ok16500 h16500; rwa [len16500] at this
  have h17100 : ∀ i < 17100, Holds db i := by
    have := chunk_sound ok16800 h16800; rwa [len16800] at this
  have h17400 : ∀ i < 17400, Holds db i := by
    have := chunk_sound ok17100 h17100; rwa [len17100] at this
  have h17700 : ∀ i < 17700, Holds db i := by
    have := chunk_sound ok17400 h17400; rwa [len17400] at this
  have h18000 : ∀ i < 18000, Holds db i := by
    have := chunk_sound ok17700 h17700; rwa [len17700] at this
  have h18300 : ∀ i < 18300, Holds db i := by
    have := chunk_sound ok18000 h18000; rwa [len18000] at this
  have h18600 : ∀ i < 18600, Holds db i := by
    have := chunk_sound ok18300 h18300; rwa [len18300] at this
  have h18900 : ∀ i < 18900, Holds db i := by
    have := chunk_sound ok18600 h18600; rwa [len18600] at this
  have h19200 : ∀ i < 19200, Holds db i := by
    have := chunk_sound ok18900 h18900; rwa [len18900] at this
  have h19500 : ∀ i < 19500, Holds db i := by
    have := chunk_sound ok19200 h19200; rwa [len19200] at this
  have h19800 : ∀ i < 19800, Holds db i := by
    have := chunk_sound ok19500 h19500; rwa [len19500] at this
  have h20100 : ∀ i < 20100, Holds db i := by
    have := chunk_sound ok19800 h19800; rwa [len19800] at this
  have h20400 : ∀ i < 20400, Holds db i := by
    have := chunk_sound ok20100 h20100; rwa [len20100] at this
  have h20700 : ∀ i < 20700, Holds db i := by
    have := chunk_sound ok20400 h20400; rwa [len20400] at this
  have h21000 : ∀ i < 21000, Holds db i := by
    have := chunk_sound ok20700 h20700; rwa [len20700] at this
  have h21300 : ∀ i < 21300, Holds db i := by
    have := chunk_sound ok21000 h21000; rwa [len21000] at this
  have h21466 : ∀ i < 21466, Holds db i := by
    have := chunk_sound ok21300 h21300; rwa [len21300] at this
  exact h21466

/-- **Five mistakes**, without a search as hypothesis. -/
theorem fivePairs : FivePairs := by
  intro G hsq hcov
  let g : ℕ → ℕ → Prop := fun a b => ∃ (ha : a < 11) (hb : b < 11), G.Adj ⟨a, ha⟩ ⟨b, hb⟩
  have hg : Gr g := by
    refine ⟨?_, ?_, fun a b h => h.1, ?_, ?_⟩
    · rintro a b ⟨ha, hb, h⟩; exact ⟨hb, ha, h.symm⟩
    · rintro a ⟨ha, hb, h⟩; exact G.loopless.irrefl _ h
    · rintro a b c d hac hbd ⟨ha, hb, h1⟩ ⟨_, hc, h2⟩ ⟨_, hd, h3⟩ ⟨_, _, h4⟩
      exact hsq _ _ _ _ (fun e => hac (Fin.mk.inj_iff.1 e)) (fun e => hbd (Fin.mk.inj_iff.1 e)) h1 h2 h3 h4
    · intro a ha
      obtain ⟨b, c, h1, h2, h3⟩ := hcov ⟨a, by omega⟩ ha
      exact ⟨b, c, ⟨by omega, b.2, h1⟩, ⟨b.2, c.2, h2⟩, ⟨by omega, c.2, h3⟩⟩
  obtain ⟨s, s1, s2, s3⟩ := all_hold (21466 - 1) (by norm_num) g hg (by
    have : digits 18 (db (21466 - 1)) = [] := by decide +kernel
    rw [this]; simp)
  classical
  refine ⟨Finset.univ.filter fun a => s a, ?_, ?_, ?_⟩
  · intro a ha b hb h
    exact s1 a b (by simpa using ha) (by simpa using hb) ⟨a.2, b.2, h⟩
  · intro a b c h1 h2 h3
    simpa using s2 a b c ⟨a.2, b.2, h1⟩ ⟨b.2, c.2, h2⟩ ⟨a.2, c.2, h3⟩
  · intro a ha b hb hab la lb e
    have ha : s a := by simpa using ha
    have hb : s b := by simpa using hb
    have hab : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
    rcases lt_or_gt_of_ne hab with l | l
    · exact s3 (a / 2) (by omega) ⟨by rwa [show 2 * ((a : ℕ) / 2) = a by omega],
        by rwa [show 2 * ((a : ℕ) / 2) + 1 = b by omega]⟩
    · exact s3 (a / 2) (by omega) ⟨by rwa [show 2 * ((a : ℕ) / 2) = b by omega],
        by rwa [show 2 * ((a : ℕ) / 2) + 1 = a by omega]⟩

end ForcedOne
