import FourLoose.Cover
import FourLoose.Cert0_0
import FourLoose.Cert0_1
import FourLoose.Cert0_2
import FourLoose.Cert0_3
import FourLoose.Cert0_4
import FourLoose.Cert0_5
import FourLoose.Cert0_6
import FourLoose.Cert0_7
import FourLoose.Cert0_8
import FourLoose.Cert0_9
import FourLoose.Cert0_10
import FourLoose.Cert0_11
import FourLoose.Cert0_12
import FourLoose.Cert0_13
import FourLoose.Cert0_14
import FourLoose.Cert0_15
import FourLoose.Cert1_0
import FourLoose.Cert1_1
import FourLoose.Cert1_2
import FourLoose.Cert1_3
import FourLoose.Cert1_4
import FourLoose.Cert1_5
import FourLoose.Cert1_6
import FourLoose.Cert1_7
import FourLoose.Cert1_8
import FourLoose.Cert1_9
import FourLoose.Cert1_10
import FourLoose.Cert1_11
import FourLoose.Cert1_12
import FourLoose.Cert1_13
import FourLoose.Cert1_14
import FourLoose.Cert1_15

/-! All trees of part I together. -/

namespace FourLoose

theorem trees0 : AllTrees tt0 sel0.length := by
  have l : sel0.length = 15 := by decide +kernel
  rw [l]
  intro k hk
  interval_cases k
  · exact ⟨_, _, lv0_0_ok, cert0_0⟩
  · exact ⟨_, _, lv0_1_ok, cert0_1⟩
  · exact ⟨_, _, lv0_2_ok, cert0_2⟩
  · exact ⟨_, _, lv0_3_ok, cert0_3⟩
  · exact ⟨_, _, lv0_4_ok, cert0_4⟩
  · exact ⟨_, _, lv0_5_ok, cert0_5⟩
  · exact ⟨_, _, lv0_6_ok, cert0_6⟩
  · exact ⟨_, _, lv0_7_ok, cert0_7⟩
  · exact ⟨_, _, lv0_8_ok, cert0_8⟩
  · exact ⟨_, _, lv0_9_ok, cert0_9⟩
  · exact ⟨_, _, lv0_10_ok, cert0_10⟩
  · exact ⟨_, _, lv0_11_ok, cert0_11⟩
  · exact ⟨_, _, lv0_12_ok, cert0_12⟩
  · exact ⟨_, _, lv0_13_ok, cert0_13⟩
  · exact ⟨_, _, lv0_14_ok, cert0_14⟩
  · exact ⟨_, _, lv0_15_ok, cert0_15⟩

theorem trees1 : AllTrees tt1 sel1.length := by
  have l : sel1.length = 12 := by decide +kernel
  rw [l]
  intro k hk
  interval_cases k
  · exact ⟨_, _, lv1_0_ok, cert1_0⟩
  · exact ⟨_, _, lv1_1_ok, cert1_1⟩
  · exact ⟨_, _, lv1_2_ok, cert1_2⟩
  · exact ⟨_, _, lv1_3_ok, cert1_3⟩
  · exact ⟨_, _, lv1_4_ok, cert1_4⟩
  · exact ⟨_, _, lv1_5_ok, cert1_5⟩
  · exact ⟨_, _, lv1_6_ok, cert1_6⟩
  · exact ⟨_, _, lv1_7_ok, cert1_7⟩
  · exact ⟨_, _, lv1_8_ok, cert1_8⟩
  · exact ⟨_, _, lv1_9_ok, cert1_9⟩
  · exact ⟨_, _, lv1_10_ok, cert1_10⟩
  · exact ⟨_, _, lv1_11_ok, cert1_11⟩
  · exact ⟨_, _, lv1_12_ok, cert1_12⟩
  · exact ⟨_, _, lv1_13_ok, cert1_13⟩
  · exact ⟨_, _, lv1_14_ok, cert1_14⟩
  · exact ⟨_, _, lv1_15_ok, cert1_15⟩

end FourLoose
