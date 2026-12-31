import WiderMargin.Data.T60E0
import WiderMargin.Data.T60E1
import WiderMargin.Data.T60E2
import WiderMargin.Data.T60E3
import WiderMargin.Data.T60E4
import WiderMargin.Data.T60E5
import WiderMargin.Data.T60E6

/-! `table60` passes the checker of `EightMargin`; written by `num/gen.py`. -/

namespace WiderMargin
open EightMargin

theorem table60_ok : OK 60 table60 87928395498 89388191941 406011902 := by
  refine ⟨table60_shape, table60_knots, fun i hi => ?_⟩
  interval_cases i
  · exact ⟨_, table60_edge0⟩
  · exact ⟨_, table60_edge1⟩
  · exact ⟨_, table60_edge2⟩
  · exact ⟨_, table60_edge3⟩
  · exact ⟨_, table60_edge4⟩
  · exact ⟨_, table60_edge5⟩
  · exact ⟨_, table60_edge6⟩
  · exact ⟨_, table60_edge7⟩
  · exact ⟨_, table60_edge8⟩
  · exact ⟨_, table60_edge9⟩
  · exact ⟨_, table60_edge10⟩
  · exact ⟨_, table60_edge11⟩
  · exact ⟨_, table60_edge12⟩
  · exact ⟨_, table60_edge13⟩
  · exact ⟨_, table60_edge14⟩
  · exact ⟨_, table60_edge15⟩
  · exact ⟨_, table60_edge16⟩
  · exact ⟨_, table60_edge17⟩
  · exact ⟨_, table60_edge18⟩
  · exact ⟨_, table60_edge19⟩
  · exact ⟨_, table60_edge20⟩
  · exact ⟨_, table60_edge21⟩
  · exact ⟨_, table60_edge22⟩
  · exact ⟨_, table60_edge23⟩
  · exact ⟨_, table60_edge24⟩
  · exact ⟨_, table60_edge25⟩
  · exact ⟨_, table60_edge26⟩
  · exact ⟨_, table60_edge27⟩
  · exact ⟨_, table60_edge28⟩
  · exact ⟨_, table60_edge29⟩
  · exact ⟨_, table60_edge30⟩
  · exact ⟨_, table60_edge31⟩
  · exact ⟨_, table60_edge32⟩
  · exact ⟨_, table60_edge33⟩
  · exact ⟨_, table60_edge34⟩
  · exact ⟨_, table60_edge35⟩
  · exact ⟨_, table60_edge36⟩
  · exact ⟨_, table60_edge37⟩
  · exact ⟨_, table60_edge38⟩
  · exact ⟨_, table60_edge39⟩
  · exact ⟨_, table60_edge40⟩
  · exact ⟨_, table60_edge41⟩
  · exact ⟨_, table60_edge42⟩
  · exact ⟨_, table60_edge43⟩
  · exact ⟨_, table60_edge44⟩
  · exact ⟨_, table60_edge45⟩
  · exact ⟨_, table60_edge46⟩
  · exact ⟨_, table60_edge47⟩
  · exact ⟨_, table60_edge48⟩
  · exact ⟨_, table60_edge49⟩
  · exact ⟨_, table60_edge50⟩
  · exact ⟨_, table60_edge51⟩
  · exact ⟨_, table60_edge52⟩
  · exact ⟨_, table60_edge53⟩
  · exact ⟨_, table60_edge54⟩
  · exact ⟨_, table60_edge55⟩
  · exact ⟨_, table60_edge56⟩
  · exact ⟨_, table60_edge57⟩
  · exact ⟨_, table60_edge58⟩
  · exact ⟨_, table60_edge59⟩

end WiderMargin
