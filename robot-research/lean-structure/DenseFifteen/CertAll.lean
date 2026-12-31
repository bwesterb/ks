import DenseFifteen.Cert0
import DenseFifteen.Cert1
import DenseFifteen.Cert2
import DenseFifteen.Cert3
import DenseFifteen.Cert4
import DenseFifteen.Cert5
import DenseFifteen.Cert6
import DenseFifteen.Cert7
import DenseFifteen.Cert8
import DenseFifteen.Cert9
import DenseFifteen.Cert10
import DenseFifteen.Cert11
import DenseFifteen.Cert12
import DenseFifteen.Cert13
import DenseFifteen.Cert14
import DenseFifteen.Cert15
import DenseFifteen.CertH0
import DenseFifteen.CertH1
import DenseFifteen.CertH2

/-! All trees and weights together. -/

namespace DenseFifteen

open FourLoose

theorem trees : AllTrees ttA 12 := by
  intro k hk
  interval_cases k
  · exact ⟨_, _, lv0_ok, cert0⟩
  · exact ⟨_, _, lv1_ok, cert1⟩
  · exact ⟨_, _, lv2_ok, cert2⟩
  · exact ⟨_, _, lv3_ok, cert3⟩
  · exact ⟨_, _, lv4_ok, cert4⟩
  · exact ⟨_, _, lv5_ok, cert5⟩
  · exact ⟨_, _, lv6_ok, cert6⟩
  · exact ⟨_, _, lv7_ok, cert7⟩
  · exact ⟨_, _, lv8_ok, cert8⟩
  · exact ⟨_, _, lv9_ok, cert9⟩
  · exact ⟨_, _, lv10_ok, cert10⟩
  · exact ⟨_, _, lv11_ok, cert11⟩
  · exact ⟨_, _, lv12_ok, cert12⟩
  · exact ⟨_, _, lv13_ok, cert13⟩
  · exact ⟨_, _, lv14_ok, cert14⟩
  · exact ⟨_, _, lv15_ok, cert15⟩

theorem heads0 : ∀ k < 8, Ref ttH0 8 (block3 k) (0, 0, 0, 0) := by
  intro k hk
  interval_cases k
  · exact ch0_0
  · exact ch0_1
  · exact ch0_2
  · exact ch0_3
  · exact ch0_4
  · exact ch0_5
  · exact ch0_6
  · exact ch0_7

theorem heads1 : ∀ k < 8, Ref ttH1 5 (block3 k) (0, 0, 0, 0) := by
  intro k hk
  interval_cases k
  · exact ch1_0
  · exact ch1_1
  · exact ch1_2
  · exact ch1_3
  · exact ch1_4
  · exact ch1_5
  · exact ch1_6
  · exact ch1_7

theorem heads2 : ∀ k < 8, Ref ttH2 6 (block3 k) (0, 0, 0, 0) := by
  intro k hk
  interval_cases k
  · exact ch2_0
  · exact ch2_1
  · exact ch2_2
  · exact ch2_3
  · exact ch2_4
  · exact ch2_5
  · exact ch2_6
  · exact ch2_7

end DenseFifteen
