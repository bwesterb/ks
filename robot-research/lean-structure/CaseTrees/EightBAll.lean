import CaseTrees.EightBCert0
import CaseTrees.EightBCert1
import CaseTrees.EightBCert2
import CaseTrees.EightBCert3
import CaseTrees.EightBCert4
import CaseTrees.EightBCert5
import CaseTrees.EightBCert6
import CaseTrees.EightBCert7
import CaseTrees.EightBCert8
import CaseTrees.EightBCert9
import CaseTrees.EightBCert10
import CaseTrees.Sound

/-! # EightB: all 3109 states together -/

open CaseTrees

namespace CaseTrees.EightB

theorem part0 : Part pat 5 states 0 300 :=
  ((((((checks_good (by decide) c0).trans (checks_good (by decide) c50)).trans (checks_good (by decide) c100)).trans (checks_good (by decide) c150)).trans (checks_good (by decide) c200)).trans (checks_good (by decide) c250))
theorem part1 : Part pat 5 states 300 600 :=
  ((((((checks_good (by decide) c300).trans (checks_good (by decide) c350)).trans (checks_good (by decide) c400)).trans (checks_good (by decide) c450)).trans (checks_good (by decide) c500)).trans (checks_good (by decide) c550))
theorem part2 : Part pat 5 states 600 900 :=
  ((((((checks_good (by decide) c600).trans (checks_good (by decide) c650)).trans (checks_good (by decide) c700)).trans (checks_good (by decide) c750)).trans (checks_good (by decide) c800)).trans (checks_good (by decide) c850))
theorem part3 : Part pat 5 states 900 1200 :=
  ((((((checks_good (by decide) c900).trans (checks_good (by decide) c950)).trans (checks_good (by decide) c1000)).trans (checks_good (by decide) c1050)).trans (checks_good (by decide) c1100)).trans (checks_good (by decide) c1150))
theorem part4 : Part pat 5 states 1200 1500 :=
  ((((((checks_good (by decide) c1200).trans (checks_good (by decide) c1250)).trans (checks_good (by decide) c1300)).trans (checks_good (by decide) c1350)).trans (checks_good (by decide) c1400)).trans (checks_good (by decide) c1450))
theorem part5 : Part pat 5 states 1500 1800 :=
  ((((((checks_good (by decide) c1500).trans (checks_good (by decide) c1550)).trans (checks_good (by decide) c1600)).trans (checks_good (by decide) c1650)).trans (checks_good (by decide) c1700)).trans (checks_good (by decide) c1750))
theorem part6 : Part pat 5 states 1800 2100 :=
  ((((((checks_good (by decide) c1800).trans (checks_good (by decide) c1850)).trans (checks_good (by decide) c1900)).trans (checks_good (by decide) c1950)).trans (checks_good (by decide) c2000)).trans (checks_good (by decide) c2050))
theorem part7 : Part pat 5 states 2100 2400 :=
  ((((((checks_good (by decide) c2100).trans (checks_good (by decide) c2150)).trans (checks_good (by decide) c2200)).trans (checks_good (by decide) c2250)).trans (checks_good (by decide) c2300)).trans (checks_good (by decide) c2350))
theorem part8 : Part pat 5 states 2400 2700 :=
  ((((((checks_good (by decide) c2400).trans (checks_good (by decide) c2450)).trans (checks_good (by decide) c2500)).trans (checks_good (by decide) c2550)).trans (checks_good (by decide) c2600)).trans (checks_good (by decide) c2650))
theorem part9 : Part pat 5 states 2700 3000 :=
  ((((((checks_good (by decide) c2700).trans (checks_good (by decide) c2750)).trans (checks_good (by decide) c2800)).trans (checks_good (by decide) c2850)).trans (checks_good (by decide) c2900)).trans (checks_good (by decide) c2950))
theorem part10 : Part pat 5 states 3000 3109 :=
  (((checks_good (by decide) c3000).trans (checks_good (by decide) c3050)).trans (checks_good (by decide) c3100))
/-- **Every state of the list is closed.** -/
theorem all : Part pat 5 states 0 3109 := ((((((((((part0.trans part1).trans part2).trans part3).trans part4).trans part5).trans part6).trans part7).trans part8).trans part9).trans part10)
theorem no_rays : (decode pat.w states 3108).o = [] ∧ (decode pat.w states 3108).M = [] := by decide +kernel

end CaseTrees.EightB
