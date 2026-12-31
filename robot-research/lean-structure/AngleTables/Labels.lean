import MarkedComparisons.Statement
import AngleTables.Tables
import AngleTables.Sound

/-!
# The tables: packed, and compared with the functions
-/

namespace AngleTables

open WeightedWinners Real
open Finset hiding fold
open TurnsHarmonic (F2 jc js)
open MarkedComparisons (pen)

set_option maxRecDepth 20000
set_option exponentiation.threshold 1000

/-! ### Labels of blockers -/

/-- The labels of 042c, section 5: `n, a, b, r, t, d` at a private ray; at a centre `n`: private, factor 1; `p`: private,
factor 20/21; `q`: a centre. -/
inductive Lab
  | n | a | b | r | t | d | p | q
  deriving DecidableEq

namespace Lab
/-- The factor of the blocker. -/
noncomputable def ratio : Lab → ℝ
  | .b => 21 / 20 | .r => 39 / 40 | .t => 40 / 39 | .p => 20 / 21 | _ => 1
/-- The number of bases through it. -/
def mu : Lab → ℕ
  | .a | .b | .q => 2 | _ => 1
/-- The reserve. -/
def res : Lab → ℕ
  | .d => 5700 | _ => 0
/-- The cost moved. -/
def mv : Lab → ℤ
  | .a => 3100 | .b => -43400 | .r => 20644 | .t => -20644 | _ => 0
def T : Lab → List ℕ
  | .b => tB | .r => tR | .t => tT | .p => tP | _ => tN
def F : Lab → List ℕ
  | .d => tG | _ => tF
end Lab

/-- 1536 entries, from 385 or from 193. -/
def dbl (H : List ℕ) : List ℕ := period H ++ period H
def qdl (H : List ℕ) : List ℕ := dbl H ++ dbl H

theorem tame_tab {m : ℕ} (hm : m = 768 ∨ m = 384) {H : List ℕ} {B : ℕ} (hB : 0 < B) (h : (H.all fun x => Nat.blt x B) = true) :
    Tame (tab m H) B := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rcases hm with rfl | rfl
    · exact tab_per 768 H k
    · rw [show k + 768 = k + (384 : ℕ) + (384 : ℕ) by push_cast; ring, tab_per, tab_per]
  · unfold tab fold; congr 1; rcases hm with rfl | rfl <;> omega
  · unfold tab
    by_cases hi : fold m k < H.length
    · rw [List.getD_eq_getElem _ _ hi]
      have := List.all_eq_true.1 h _ (List.getElem_mem hi)
      rwa [Nat.blt_eq] at this
    · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact hB

theorem pk_N : ofL (dbl tN) = pk2 (tab 768 tN) := by decide +kernel
theorem tm_N : Tame (tab 768 tN) 8388608 := tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)
theorem pk_B : ofL (dbl tB) = pk2 (tab 768 tB) := by decide +kernel
theorem tm_B : Tame (tab 768 tB) 8388608 := tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)
theorem pk_R : ofL (dbl tR) = pk2 (tab 768 tR) := by decide +kernel
theorem tm_R : Tame (tab 768 tR) 8388608 := tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)
theorem pk_T : ofL (dbl tT) = pk2 (tab 768 tT) := by decide +kernel
theorem tm_T : Tame (tab 768 tT) 8388608 := tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)
theorem pk_P : ofL (dbl tP) = pk2 (tab 768 tP) := by decide +kernel
theorem tm_P : Tame (tab 768 tP) 8388608 := tame_tab (Or.inl rfl) (by norm_num) (by decide +kernel)
theorem pk_F : ofL (qdl tF) = pk2 (tab 384 tF) := by decide +kernel
theorem tm_F : Tame (tab 384 tF) 65536 := tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel)
theorem pk_G : ofL (qdl tG) = pk2 (tab 384 tG) := by decide +kernel
theorem tm_G : Tame (tab 384 tG) 65536 := tame_tab (Or.inr rfl) (by norm_num) (by decide +kernel)

theorem sm_N : ∑ j ∈ Finset.range 768, (tab 768 tN j - 4194304) < 1800000000 := by
  rw [Finset.sum_range]; decide +kernel
theorem sm_B : ∑ j ∈ Finset.range 768, (tab 768 tB j - 4194304) < 1800000000 := by
  rw [Finset.sum_range]; decide +kernel
theorem sm_R : ∑ j ∈ Finset.range 768, (tab 768 tR j - 4194304) < 1800000000 := by
  rw [Finset.sum_range]; decide +kernel
theorem sm_T : ∑ j ∈ Finset.range 768, (tab 768 tT j - 4194304) < 1800000000 := by
  rw [Finset.sum_range]; decide +kernel
theorem sm_P : ∑ j ∈ Finset.range 768, (tab 768 tP j - 4194304) < 1800000000 := by
  rw [Finset.sum_range]; decide +kernel

theorem pack_T : ∀ l : Lab, ofL (dbl l.T) = pk2 (tab 768 l.T)
  | .n => pk_N
  | .a => pk_N
  | .b => pk_B
  | .r => pk_R
  | .t => pk_T
  | .d => pk_N
  | .p => pk_P
  | .q => pk_N
theorem tame_T : ∀ l : Lab, Tame (tab 768 l.T) 8388608
  | .n => tm_N
  | .a => tm_N
  | .b => tm_B
  | .r => tm_R
  | .t => tm_T
  | .d => tm_N
  | .p => tm_P
  | .q => tm_N
theorem sum_T : ∀ l : Lab, ∑ j ∈ Finset.range 768, (tab 768 l.T j - 4194304) < 1800000000
  | .n => sm_N
  | .a => sm_N
  | .b => sm_B
  | .r => sm_R
  | .t => sm_T
  | .d => sm_N
  | .p => sm_P
  | .q => sm_N
theorem pack_F : ∀ l : Lab, ofL (qdl l.F) = pk2 (tab 384 l.F)
  | .n => pk_F
  | .a => pk_F
  | .b => pk_F
  | .r => pk_F
  | .t => pk_F
  | .d => pk_G
  | .p => pk_F
  | .q => pk_F
theorem tame_F : ∀ l : Lab, Tame (tab 384 l.F) 65536
  | .n => tm_F
  | .a => tm_F
  | .b => tm_F
  | .r => tm_F
  | .t => tm_F
  | .d => tm_G
  | .p => tm_F
  | .q => tm_F

theorem pack_L : ofL (qdl tL) = pk2 (tab 384 tL) := by decide +kernel
theorem pack_J : ofL (qdl tJ) = pk2 (tab 384 tJ) := by decide +kernel
theorem pack_S : ofL (qdl tS) = pk2 (tab 384 tS) := by decide +kernel
theorem pack_X : ofL (dbl tX ++ dbl tX) = pk 3072 fun i => tab 768 tX i := by decide +kernel

/-! ### The tables and the functions -/

theorem uT_N : Up (fun x => 10 ^ 7 * |wave 1 (x * hh 768)|) (tab 768 tN) := by
  have := wave_tab (a := 1) (b := 1) (by norm_num) (by norm_num) (H := tN) (by decide +kernel) (by decide +kernel)
  simpa using this
theorem uT_B : Up (fun x => 10 ^ 7 * |wave (21 / 20) (x * hh 768)|) (tab 768 tB) := by
  exact_mod_cast wave_tab (a := 21) (b := 20) (by norm_num) (by norm_num) (H := tB) (by decide +kernel) (by decide +kernel)
theorem uT_R : Up (fun x => 10 ^ 7 * |wave (39 / 40) (x * hh 768)|) (tab 768 tR) := by
  exact_mod_cast wave_tab (a := 39) (b := 40) (by norm_num) (by norm_num) (H := tR) (by decide +kernel) (by decide +kernel)
theorem uT_T : Up (fun x => 10 ^ 7 * |wave (40 / 39) (x * hh 768)|) (tab 768 tT) := by
  exact_mod_cast wave_tab (a := 40) (b := 39) (by norm_num) (by norm_num) (H := tT) (by decide +kernel) (by decide +kernel)
theorem uT_P : Up (fun x => 10 ^ 7 * |wave (20 / 21) (x * hh 768)|) (tab 768 tP) := by
  exact_mod_cast wave_tab (a := 20) (b := 21) (by norm_num) (by norm_num) (H := tP) (by decide +kernel) (by decide +kernel)

theorem u_T : ∀ l : Lab, Up (fun x => 10 ^ 7 * |wave l.ratio (x * hh 768)|) (tab 768 l.T)
  | .n => uT_N
  | .a => uT_N
  | .b => uT_B
  | .r => uT_R
  | .t => uT_T
  | .d => uT_N
  | .p => uT_P
  | .q => uT_N

theorem d_L : Dn (fun x => 10 ^ 7 * low (x * hh 768)) (tab 384 tL) := low_tab (by decide +kernel) (by decide +kernel)

theorem uF_F : Up (fun x => max 0 (18000 * pen (x * hh 768) - (0 : ℕ))) (tab 384 tF) :=
  pen_tab (by decide +kernel) (by decide +kernel)
theorem uF_G : Up (fun x => max 0 (18000 * pen (x * hh 768) - (5700 : ℕ))) (tab 384 tG) :=
  pen_tab (by decide +kernel) (by decide +kernel)

theorem u_F : ∀ l : Lab, Up (fun x => max 0 (18000 * pen (x * hh 768) - l.res)) (tab 384 l.F)
  | .n => uF_F
  | .a => uF_F
  | .b => uF_F
  | .r => uF_F
  | .t => uF_F
  | .d => uF_G
  | .p => uF_F
  | .q => uF_F

theorem u_J : Up (fun x => 3000 * (jc (F2 (x * hh 768)) - jc 0)) (tab 384 tJ) := by
  have := pol_tab (p := 157500) (q := 26250) (e := 4) (s := 2) (m := 384) (by norm_num) (H := tJ.map (16 * ·)) (by decide +kernel)
    (by decide +kernel) (by norm_num)
  intro x
  have h := this x
  have e : ∀ k, tab 384 (tJ.map (16 * ·)) k = 16 * tab 384 tJ k := fun k => by
    unfold tab; rw [show (0 : ℕ) = 16 * 0 by norm_num, List.getD_map]
  simp only [lin, e] at h ⊢
  push_cast at h
  unfold F2 jc
  nlinarith

theorem u_S : Up (fun x => 3000 * js (F2 (x * hh 768))) (tab 384 tS) := by
  have := pol_tab (p := 13125) (q := 0) (e := 1) (s := 2) (m := 384) (by norm_num) (H := tS.map (· - 2625)) (by decide +kernel)
    (by decide +kernel) (by norm_num)
  intro x
  have h := this x
  have e : ∀ k, ((tab 384 (tS.map (· - 2625)) k : ℕ) : ℝ) = tab 384 tS k - 2625 := fun k => by
    unfold tab; rw [show (0 : ℕ) = 0 - 2625 by norm_num, List.getD_map, Nat.cast_sub]
    · norm_num
    · have i2 := fold_le (m := 384) k
      have hl : tS.length = 193 := by decide +kernel
      have hi : fold 384 k < tS.length := by omega
      rw [List.getD_eq_getElem _ _ hi]
      have := List.all_eq_true.1 (show (tS.all fun x => Nat.ble 2625 x) = true by decide +kernel) _ (List.getElem_mem hi)
      simpa using this
  simp only [lin, e] at h ⊢
  push_cast at h
  unfold F2 js
  nlinarith

theorem u_X : Up (fun x => 36000 * |cos (x * hh 768)|) (tab 768 tX) := cos_tab (by decide +kernel) (by decide +kernel)

end AngleTables
