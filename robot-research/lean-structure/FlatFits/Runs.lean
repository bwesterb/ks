import FlatFits.CheckLists
import FlatFits.Lists
import FlatFits.Positions
import FlatFits.Cores
import FlatFits.Bad

/-!
# Kernel computations with the proved checkers
-/

open TriangleRules SimpleGraph

namespace FlatFits

theorem run11 : checkAll 29 flat11 pos11 = true := by decide +kernel
theorem run12_0 : checkAll 29 ((flat12.drop (20 * 0)).take 20) ((pos12.drop (20 * 0)).take 20) = true := by
  decide +kernel
theorem run12_1 : checkAll 29 ((flat12.drop (20 * 1)).take 20) ((pos12.drop (20 * 1)).take 20) = true := by
  decide +kernel
theorem run12_2 : checkAll 29 ((flat12.drop (20 * 2)).take 20) ((pos12.drop (20 * 2)).take 20) = true := by
  decide +kernel
theorem run12 : ∀ j < 3, checkAll 29 ((flat12.drop (20 * j)).take 20) ((pos12.drop (20 * j)).take 20) = true := by
  intro j hj
  interval_cases j
  · exact run12_0
  · exact run12_1
  · exact run12_2
theorem run13a_0 : checkAll 29 ((flat13a.drop (20 * 0)).take 20) ((pos13a.drop (20 * 0)).take 20) = true := by
  decide +kernel
theorem run13a_1 : checkAll 29 ((flat13a.drop (20 * 1)).take 20) ((pos13a.drop (20 * 1)).take 20) = true := by
  decide +kernel
theorem run13a_2 : checkAll 29 ((flat13a.drop (20 * 2)).take 20) ((pos13a.drop (20 * 2)).take 20) = true := by
  decide +kernel
theorem run13a_3 : checkAll 29 ((flat13a.drop (20 * 3)).take 20) ((pos13a.drop (20 * 3)).take 20) = true := by
  decide +kernel
theorem run13a_4 : checkAll 29 ((flat13a.drop (20 * 4)).take 20) ((pos13a.drop (20 * 4)).take 20) = true := by
  decide +kernel
theorem run13a : ∀ j < 5, checkAll 29 ((flat13a.drop (20 * j)).take 20) ((pos13a.drop (20 * j)).take 20) = true := by
  intro j hj
  interval_cases j
  · exact run13a_0
  · exact run13a_1
  · exact run13a_2
  · exact run13a_3
  · exact run13a_4
theorem run13b_0 : checkAll 29 ((flat13b.drop (20 * 0)).take 20) ((pos13b.drop (20 * 0)).take 20) = true := by
  decide +kernel
theorem run13b_1 : checkAll 29 ((flat13b.drop (20 * 1)).take 20) ((pos13b.drop (20 * 1)).take 20) = true := by
  decide +kernel
theorem run13b_2 : checkAll 29 ((flat13b.drop (20 * 2)).take 20) ((pos13b.drop (20 * 2)).take 20) = true := by
  decide +kernel
theorem run13b_3 : checkAll 29 ((flat13b.drop (20 * 3)).take 20) ((pos13b.drop (20 * 3)).take 20) = true := by
  decide +kernel
theorem run13b_4 : checkAll 29 ((flat13b.drop (20 * 4)).take 20) ((pos13b.drop (20 * 4)).take 20) = true := by
  decide +kernel
theorem run13b_5 : checkAll 29 ((flat13b.drop (20 * 5)).take 20) ((pos13b.drop (20 * 5)).take 20) = true := by
  decide +kernel
theorem run13b_6 : checkAll 29 ((flat13b.drop (20 * 6)).take 20) ((pos13b.drop (20 * 6)).take 20) = true := by
  decide +kernel
theorem run13b_7 : checkAll 29 ((flat13b.drop (20 * 7)).take 20) ((pos13b.drop (20 * 7)).take 20) = true := by
  decide +kernel
theorem run13b_8 : checkAll 29 ((flat13b.drop (20 * 8)).take 20) ((pos13b.drop (20 * 8)).take 20) = true := by
  decide +kernel
theorem run13b_9 : checkAll 29 ((flat13b.drop (20 * 9)).take 20) ((pos13b.drop (20 * 9)).take 20) = true := by
  decide +kernel
theorem run13b_10 : checkAll 29 ((flat13b.drop (20 * 10)).take 20) ((pos13b.drop (20 * 10)).take 20) = true := by
  decide +kernel
theorem run13b_11 : checkAll 29 ((flat13b.drop (20 * 11)).take 20) ((pos13b.drop (20 * 11)).take 20) = true := by
  decide +kernel
theorem run13b_12 : checkAll 29 ((flat13b.drop (20 * 12)).take 20) ((pos13b.drop (20 * 12)).take 20) = true := by
  decide +kernel
theorem run13b_13 : checkAll 29 ((flat13b.drop (20 * 13)).take 20) ((pos13b.drop (20 * 13)).take 20) = true := by
  decide +kernel
theorem run13b_14 : checkAll 29 ((flat13b.drop (20 * 14)).take 20) ((pos13b.drop (20 * 14)).take 20) = true := by
  decide +kernel
theorem run13b_15 : checkAll 29 ((flat13b.drop (20 * 15)).take 20) ((pos13b.drop (20 * 15)).take 20) = true := by
  decide +kernel
theorem run13b_16 : checkAll 29 ((flat13b.drop (20 * 16)).take 20) ((pos13b.drop (20 * 16)).take 20) = true := by
  decide +kernel
theorem run13b : ∀ j < 17, checkAll 29 ((flat13b.drop (20 * j)).take 20) ((pos13b.drop (20 * j)).take 20) = true := by
  intro j hj
  interval_cases j
  · exact run13b_0
  · exact run13b_1
  · exact run13b_2
  · exact run13b_3
  · exact run13b_4
  · exact run13b_5
  · exact run13b_6
  · exact run13b_7
  · exact run13b_8
  · exact run13b_9
  · exact run13b_10
  · exact run13b_11
  · exact run13b_12
  · exact run13b_13
  · exact run13b_14
  · exact run13b_15
  · exact run13b_16
theorem run92 : (checkFlat 29 flat13line92 && checkObs 29 flat13line92 copy92) = true := by
  decide +kernel
theorem runBad29 : checkObsAll 29 bad29 copy29 = true := by decide +kernel
theorem runBad30 : checkObsAll 30 bad30 copy30 = true := by decide +kernel
theorem runCores : (cores.all fun c => (1).ble c.1 && checkOne c.1 c.2.1 c.2.2) = true := by
  decide +kernel
theorem runColumns : (columns.all fun c => (1).ble c.1 && checkOne c.1 c.2.1 c.2.2) = true := by
  decide +kernel
theorem runRoot : (rootPos.length == 18 && (checkFlat 18 rootCore && check rootOps rootCore rootPos)) = true := by
  decide +kernel

end FlatFits
