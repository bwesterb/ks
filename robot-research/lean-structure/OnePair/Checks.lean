import OnePair.Few
import OnePair.Big146
import OnePair.Big207
import OnePair.Big212
import OnePair.Big278

/-! Written by `num/dat.py`: all graphs of the lists pass. -/

namespace OnePair.Mach
open OneSide.Machine

theorem all1 (k : ℕ) (h : k < 1) : Pass 1 (entry (gD 1) k) := by
  by_cases h0 : k < 1
  · exact pass_of_okR r1_0 k (by omega) (by omega)
  omega
theorem all2 (k : ℕ) (h : k < 2) : Pass 2 (entry (gD 2) k) := by
  by_cases h0 : k < 2
  · exact pass_of_okR r2_0 k (by omega) (by omega)
  omega
theorem all3 (k : ℕ) (h : k < 4) : Pass 3 (entry (gD 3) k) := by
  by_cases h0 : k < 4
  · exact pass_of_okR r3_0 k (by omega) (by omega)
  omega
theorem all4 (k : ℕ) (h : k < 8) : Pass 4 (entry (gD 4) k) := by
  by_cases h0 : k < 8
  · exact pass_of_okR r4_0 k (by omega) (by omega)
  omega
theorem all5 (k : ℕ) (h : k < 18) : Pass 5 (entry (gD 5) k) := by
  by_cases h0 : k < 18
  · exact pass_of_okR r5_0 k (by omega) (by omega)
  omega
theorem all6 (k : ℕ) (h : k < 44) : Pass 6 (entry (gD 6) k) := by
  by_cases h0 : k < 44
  · exact pass_of_okR r6_0 k (by omega) (by omega)
  omega
theorem all7 (k : ℕ) (h : k < 117) : Pass 7 (entry (gD 7) k) := by
  by_cases h0 : k < 60
  · exact pass_of_okR r7_0 k (by omega) (by omega)
  by_cases h60 : k < 117
  · exact pass_of_okR r7_60 k (by omega) (by omega)
  omega
theorem all8 (k : ℕ) (h : k < 351) : Pass 8 (entry (gD 8) k) := by
  by_cases h0 : k < 60
  · exact pass_of_okR r8_0 k (by omega) (by omega)
  by_cases h60 : k < 67
  · exact pass_of_okR r8_60 k (by omega) (by omega)
  by_cases h67 : k < 73
  · exact pass_of_okR r8_67 k (by omega) (by omega)
  by_cases h73 : k < 124
  · exact pass_of_okR r8_73 k (by omega) (by omega)
  by_cases h124 : k < 146
  · exact pass_of_okR r8_124 k (by omega) (by omega)
  by_cases h146 : k < 147
  · obtain rfl : k = 146 := by omega
    exact H146
  by_cases h147 : k < 159
  · exact pass_of_okR r8_147 k (by omega) (by omega)
  by_cases h159 : k < 207
  · exact pass_of_okR r8_159 k (by omega) (by omega)
  by_cases h207 : k < 208
  · obtain rfl : k = 207 := by omega
    exact H207
  by_cases h208 : k < 212
  · exact pass_of_okR r8_208 k (by omega) (by omega)
  by_cases h212 : k < 213
  · obtain rfl : k = 212 := by omega
    exact H212
  by_cases h213 : k < 273
  · exact pass_of_okR r8_213 k (by omega) (by omega)
  by_cases h273 : k < 278
  · exact pass_of_okR r8_273 k (by omega) (by omega)
  by_cases h278 : k < 279
  · obtain rfl : k = 278 := by omega
    exact H278
  by_cases h279 : k < 339
  · exact pass_of_okR r8_279 k (by omega) (by omega)
  by_cases h339 : k < 351
  · exact pass_of_okR r8_339 k (by omega) (by omega)
  omega

/-- **Every graph passes.** -/
theorem all_pass (n : ℕ) (h1 : 1 ≤ n) (h8 : n ≤ 8) (k : ℕ) (h : k < gC n) : Pass n (entry (gD n) k) := by
  interval_cases n
  · exact all1 k h
  · exact all2 k h
  · exact all3 k h
  · exact all4 k h
  · exact all5 k h
  · exact all6 k h
  · exact all7 k h
  · exact all8 k h

end OnePair.Mach
