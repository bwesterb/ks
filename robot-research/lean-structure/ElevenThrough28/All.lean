import ElevenThrough28.Ext0_0
import ElevenThrough28.Ext1_0
import ElevenThrough28.Ext2_0
import ElevenThrough28.Ext3_0
import ElevenThrough28.Ext4_0
import ElevenThrough28.Ext5_0
import ElevenThrough28.Ext6_0
import ElevenThrough28.Ext7_0
import ElevenThrough28.Ext8_0
import ElevenThrough28.Ext8_60
import ElevenThrough28.Ext9_0
import ElevenThrough28.Ext9_60
import ElevenThrough28.Ext9_120
import ElevenThrough28.Ext10_0
import ElevenThrough28.Ext10_60
import ElevenThrough28.Ext10_120
import ElevenThrough28.Ext10_180
import ElevenThrough28.Ext11_0
import ElevenThrough28.Ext11_60
import ElevenThrough28.Ext11_120
import ElevenThrough28.Ext11_180
import ElevenThrough28.Ext11_240
import ElevenThrough28.Ext12_0
import ElevenThrough28.Ext12_60
import ElevenThrough28.Ext12_120
import ElevenThrough28.Ext12_180
import ElevenThrough28.Ext13_0
import ElevenThrough28.Ext13_60
import ElevenThrough28.Ext13_120
import ElevenThrough28.Ext14_0
import ElevenThrough28.Ext15_0
import ElevenThrough28.Chk5
import ElevenThrough28.Chk6
import ElevenThrough28.Chk7
import ElevenThrough28.Chk8
import ElevenThrough28.Chk9
import ElevenThrough28.Chk10
import ElevenThrough28.Chk11
import ElevenThrough28.Chk12
import ElevenThrough28.Chk13
import ElevenThrough28.Chk14
import ElevenThrough28.Chk15
import ElevenThrough28.Chk16
import ElevenThrough28.Sound3

/-!
# All graphs

The levels of the enumeration are complete, and the only outputs of the search are those of `fins`.
-/

namespace ElevenThrough28

theorem gr_zero : ∀ i, gr lv0 i = 0 := by intro i; simp [gr, lv0]

theorem codes0 : codesOk lv0 0 1 = true := by decide +kernel
theorem codes1 : codesOk lv1 1 1 = true := by decide +kernel
theorem codes2 : codesOk lv2 2 2 = true := by decide +kernel
theorem codes3 : codesOk lv3 3 4 = true := by decide +kernel
theorem codes4 : codesOk lv4 4 7 = true := by decide +kernel
theorem codes5 : codesOk lv5 5 14 = true := by decide +kernel
theorem codes6 : codesOk lv6 6 27 = true := by decide +kernel
theorem codes7 : codesOk lv7 7 50 = true := by decide +kernel
theorem codes8 : codesOk lv8 8 91 = true := by decide +kernel
theorem codes9 : codesOk lv9 9 153 = true := by decide +kernel
theorem codes10 : codesOk lv10 10 218 = true := by decide +kernel
theorem codes11 : codesOk lv11 11 250 = true := by decide +kernel
theorem codes12 : codesOk lv12 12 217 = true := by decide +kernel
theorem codes13 : codesOk lv13 13 125 = true := by decide +kernel
theorem codes14 : codesOk lv14 14 42 = true := by decide +kernel
theorem codes15 : codesOk lv15 15 9 = true := by decide +kernel
theorem codes16 : codesOk lv16 16 1 = true := by decide +kernel

theorem comp0 : Complete lv0 1 0 := complete_zero

theorem comp1 : Complete lv1 1 1 := by
  refine level_complete (N0 := 1) (fun i hi => ?_) codes0 codes1 comp0
  exact levelOk_sound _ _ ext0_0 i (by omega) hi
theorem comp2 : Complete lv2 2 2 := by
  refine level_complete (N0 := 1) (fun i hi => ?_) codes1 codes2 comp1
  exact levelOk_sound _ _ ext1_0 i (by omega) hi
theorem comp3 : Complete lv3 4 3 := by
  refine level_complete (N0 := 2) (fun i hi => ?_) codes2 codes3 comp2
  exact levelOk_sound _ _ ext2_0 i (by omega) hi
theorem comp4 : Complete lv4 7 4 := by
  refine level_complete (N0 := 4) (fun i hi => ?_) codes3 codes4 comp3
  exact levelOk_sound _ _ ext3_0 i (by omega) hi
theorem comp5 : Complete lv5 14 5 := by
  refine level_complete (N0 := 7) (fun i hi => ?_) codes4 codes5 comp4
  exact levelOk_sound _ _ ext4_0 i (by omega) hi
theorem comp6 : Complete lv6 27 6 := by
  refine level_complete (N0 := 14) (fun i hi => ?_) codes5 codes6 comp5
  exact levelOk_sound _ _ ext5_0 i (by omega) hi
theorem comp7 : Complete lv7 50 7 := by
  refine level_complete (N0 := 27) (fun i hi => ?_) codes6 codes7 comp6
  exact levelOk_sound _ _ ext6_0 i (by omega) hi
theorem comp8 : Complete lv8 91 8 := by
  refine level_complete (N0 := 50) (fun i hi => ?_) codes7 codes8 comp7
  exact levelOk_sound _ _ ext7_0 i (by omega) hi
theorem comp9 : Complete lv9 153 9 := by
  refine level_complete (N0 := 91) (fun i hi => ?_) codes8 codes9 comp8
  by_cases h0 : i < 60
  · exact levelOk_sound _ _ ext8_0 i (by omega) h0
  exact levelOk_sound _ _ ext8_60 i (by omega) hi
theorem comp10 : Complete lv10 218 10 := by
  refine level_complete (N0 := 153) (fun i hi => ?_) codes9 codes10 comp9
  by_cases h0 : i < 60
  · exact levelOk_sound _ _ ext9_0 i (by omega) h0
  by_cases h1 : i < 120
  · exact levelOk_sound _ _ ext9_60 i (by omega) h1
  exact levelOk_sound _ _ ext9_120 i (by omega) hi
theorem comp11 : Complete lv11 250 11 := by
  refine level_complete (N0 := 218) (fun i hi => ?_) codes10 codes11 comp10
  by_cases h0 : i < 60
  · exact levelOk_sound _ _ ext10_0 i (by omega) h0
  by_cases h1 : i < 120
  · exact levelOk_sound _ _ ext10_60 i (by omega) h1
  by_cases h2 : i < 180
  · exact levelOk_sound _ _ ext10_120 i (by omega) h2
  exact levelOk_sound _ _ ext10_180 i (by omega) hi
theorem comp12 : Complete lv12 217 12 := by
  refine level_complete (N0 := 250) (fun i hi => ?_) codes11 codes12 comp11
  by_cases h0 : i < 60
  · exact levelOk_sound _ _ ext11_0 i (by omega) h0
  by_cases h1 : i < 120
  · exact levelOk_sound _ _ ext11_60 i (by omega) h1
  by_cases h2 : i < 180
  · exact levelOk_sound _ _ ext11_120 i (by omega) h2
  by_cases h3 : i < 240
  · exact levelOk_sound _ _ ext11_180 i (by omega) h3
  exact levelOk_sound _ _ ext11_240 i (by omega) hi
theorem comp13 : Complete lv13 125 13 := by
  refine level_complete (N0 := 217) (fun i hi => ?_) codes12 codes13 comp12
  by_cases h0 : i < 60
  · exact levelOk_sound _ _ ext12_0 i (by omega) h0
  by_cases h1 : i < 120
  · exact levelOk_sound _ _ ext12_60 i (by omega) h1
  by_cases h2 : i < 180
  · exact levelOk_sound _ _ ext12_120 i (by omega) h2
  exact levelOk_sound _ _ ext12_180 i (by omega) hi
theorem comp14 : Complete lv14 42 14 := by
  refine level_complete (N0 := 125) (fun i hi => ?_) codes13 codes14 comp13
  by_cases h0 : i < 60
  · exact levelOk_sound _ _ ext13_0 i (by omega) h0
  by_cases h1 : i < 120
  · exact levelOk_sound _ _ ext13_60 i (by omega) h1
  exact levelOk_sound _ _ ext13_120 i (by omega) hi
theorem comp15 : Complete lv15 9 15 := by
  refine level_complete (N0 := 42) (fun i hi => ?_) codes14 codes15 comp14
  exact levelOk_sound _ _ ext14_0 i (by omega) hi
theorem comp16 : Complete lv16 1 16 := by
  refine level_complete (N0 := 9) (fun i hi => ?_) codes15 codes16 comp15
  exact levelOk_sound _ _ ext15_0 i (by omega) hi

theorem len5 : ce5.length = 14 := by decide +kernel
theorem len6 : ce6.length = 27 := by decide +kernel
theorem len7 : ce7.length = 50 := by decide +kernel
theorem len8 : ce8.length = 91 := by decide +kernel
theorem len9 : ce9.length = 153 := by decide +kernel
theorem len10 : ce10.length = 218 := by decide +kernel
theorem len11 : ce11.length = 250 := by decide +kernel
theorem len12 : ce12.length = 217 := by decide +kernel
theorem len13 : ce13.length = 125 := by decide +kernel
theorem len14 : ce14.length = 42 := by decide +kernel
theorem len15 : ce15.length = 9 := by decide +kernel
theorem len16 : ce16.length = 1 := by decide +kernel

/-- The packed list of the graphs with `w` edges. -/
def lv : ℕ → ℕ
  | 0 => lv0
  | 1 => lv1
  | 2 => lv2
  | 3 => lv3
  | 4 => lv4
  | 5 => lv5
  | 6 => lv6
  | 7 => lv7
  | 8 => lv8
  | 9 => lv9
  | 10 => lv10
  | 11 => lv11
  | 12 => lv12
  | 13 => lv13
  | 14 => lv14
  | 15 => lv15
  | 16 => lv16
  | _ => 0

/-- **All graphs with `5 ≤ w ≤ 16` edges.** -/
theorem all_graphs {w : ℕ} (h5 : 5 ≤ w) (h16 : w ≤ 16) {G : SimpleGraph (Fin 11)} (hG : Sparse G)
    (hw : ends G = 2 * w) : ∃ i e, Codes (dec w (gr (lv w) i)) ∧ Rep G e (dec w (gr (lv w) i)) ∧
      ∃ c, graphOk (dec w (gr (lv w) i)) c (fins w i) = true := by
  interval_cases w
  · obtain ⟨i, hi, e, he⟩ := comp5 G hG hw
    exact ⟨i, e, codesOk_sound _ codes5 i hi, he, graphsOk_sound _ _ chk5 i (Nat.zero_le _) (by rw [len5]; omega)⟩
  · obtain ⟨i, hi, e, he⟩ := comp6 G hG hw
    exact ⟨i, e, codesOk_sound _ codes6 i hi, he, graphsOk_sound _ _ chk6 i (Nat.zero_le _) (by rw [len6]; omega)⟩
  · obtain ⟨i, hi, e, he⟩ := comp7 G hG hw
    exact ⟨i, e, codesOk_sound _ codes7 i hi, he, graphsOk_sound _ _ chk7 i (Nat.zero_le _) (by rw [len7]; omega)⟩
  · obtain ⟨i, hi, e, he⟩ := comp8 G hG hw
    exact ⟨i, e, codesOk_sound _ codes8 i hi, he, graphsOk_sound _ _ chk8 i (Nat.zero_le _) (by rw [len8]; omega)⟩
  · obtain ⟨i, hi, e, he⟩ := comp9 G hG hw
    exact ⟨i, e, codesOk_sound _ codes9 i hi, he, graphsOk_sound _ _ chk9 i (Nat.zero_le _) (by rw [len9]; omega)⟩
  · obtain ⟨i, hi, e, he⟩ := comp10 G hG hw
    exact ⟨i, e, codesOk_sound _ codes10 i hi, he, graphsOk_sound _ _ chk10 i (Nat.zero_le _) (by rw [len10]; omega)⟩
  · obtain ⟨i, hi, e, he⟩ := comp11 G hG hw
    exact ⟨i, e, codesOk_sound _ codes11 i hi, he, graphsOk_sound _ _ chk11 i (Nat.zero_le _) (by rw [len11]; omega)⟩
  · obtain ⟨i, hi, e, he⟩ := comp12 G hG hw
    exact ⟨i, e, codesOk_sound _ codes12 i hi, he, graphsOk_sound _ _ chk12 i (Nat.zero_le _) (by rw [len12]; omega)⟩
  · obtain ⟨i, hi, e, he⟩ := comp13 G hG hw
    exact ⟨i, e, codesOk_sound _ codes13 i hi, he, graphsOk_sound _ _ chk13 i (Nat.zero_le _) (by rw [len13]; omega)⟩
  · obtain ⟨i, hi, e, he⟩ := comp14 G hG hw
    exact ⟨i, e, codesOk_sound _ codes14 i hi, he, graphsOk_sound _ _ chk14 i (Nat.zero_le _) (by rw [len14]; omega)⟩
  · obtain ⟨i, hi, e, he⟩ := comp15 G hG hw
    exact ⟨i, e, codesOk_sound _ codes15 i hi, he, graphsOk_sound _ _ chk15 i (Nat.zero_le _) (by rw [len15]; omega)⟩
  · obtain ⟨i, hi, e, he⟩ := comp16 G hG hw
    exact ⟨i, e, codesOk_sound _ codes16 i hi, he, graphsOk_sound _ _ chk16 i (Nat.zero_le _) (by rw [len16]; omega)⟩

end ElevenThrough28
