import EightMargin.Data.T2E0
import EightMargin.Data.T2E1
import EightMargin.Data.T2E2
import EightMargin.Data.T2E3
import EightMargin.Data.T4E0
import EightMargin.Data.T4E1
import EightMargin.Data.T4E2
import EightMargin.Data.T4E3
import EightMargin.Data.T4E4
import EightMargin.Data.T4E5
import NineRequired.Count

/-!
# The three tables of 027d

`margin2`, `margin4` (new here) and `arcs5` (from 027b, proved in `NineRequired`), with the tilt `δ = 1/1764`.
-/

open NineRequired (Data)

namespace EightMargin

theorem table2_ok : OK 48 table2 89450912140 88002670599 450381120 := by
  refine ⟨table2_shape, table2_knots, fun i hi => ?_⟩
  interval_cases i
  · exact ⟨_, table2_edge0⟩
  · exact ⟨_, table2_edge1⟩
  · exact ⟨_, table2_edge2⟩
  · exact ⟨_, table2_edge3⟩
  · exact ⟨_, table2_edge4⟩
  · exact ⟨_, table2_edge5⟩
  · exact ⟨_, table2_edge6⟩
  · exact ⟨_, table2_edge7⟩
  · exact ⟨_, table2_edge8⟩
  · exact ⟨_, table2_edge9⟩
  · exact ⟨_, table2_edge10⟩
  · exact ⟨_, table2_edge11⟩
  · exact ⟨_, table2_edge12⟩
  · exact ⟨_, table2_edge13⟩
  · exact ⟨_, table2_edge14⟩
  · exact ⟨_, table2_edge15⟩
  · exact ⟨_, table2_edge16⟩
  · exact ⟨_, table2_edge17⟩
  · exact ⟨_, table2_edge18⟩
  · exact ⟨_, table2_edge19⟩
  · exact ⟨_, table2_edge20⟩
  · exact ⟨_, table2_edge21⟩
  · exact ⟨_, table2_edge22⟩
  · exact ⟨_, table2_edge23⟩
  · exact ⟨_, table2_edge24⟩
  · exact ⟨_, table2_edge25⟩
  · exact ⟨_, table2_edge26⟩
  · exact ⟨_, table2_edge27⟩
  · exact ⟨_, table2_edge28⟩
  · exact ⟨_, table2_edge29⟩
  · exact ⟨_, table2_edge30⟩
  · exact ⟨_, table2_edge31⟩
  · exact ⟨_, table2_edge32⟩
  · exact ⟨_, table2_edge33⟩
  · exact ⟨_, table2_edge34⟩
  · exact ⟨_, table2_edge35⟩
  · exact ⟨_, table2_edge36⟩
  · exact ⟨_, table2_edge37⟩
  · exact ⟨_, table2_edge38⟩
  · exact ⟨_, table2_edge39⟩
  · exact ⟨_, table2_edge40⟩
  · exact ⟨_, table2_edge41⟩
  · exact ⟨_, table2_edge42⟩
  · exact ⟨_, table2_edge43⟩
  · exact ⟨_, table2_edge44⟩
  · exact ⟨_, table2_edge45⟩
  · exact ⟨_, table2_edge46⟩
  · exact ⟨_, table2_edge47⟩

theorem table4_ok : OK 64 table4 89135922438 88783333833 451494004 := by
  refine ⟨table4_shape, table4_knots, fun i hi => ?_⟩
  interval_cases i
  · exact ⟨_, table4_edge0⟩
  · exact ⟨_, table4_edge1⟩
  · exact ⟨_, table4_edge2⟩
  · exact ⟨_, table4_edge3⟩
  · exact ⟨_, table4_edge4⟩
  · exact ⟨_, table4_edge5⟩
  · exact ⟨_, table4_edge6⟩
  · exact ⟨_, table4_edge7⟩
  · exact ⟨_, table4_edge8⟩
  · exact ⟨_, table4_edge9⟩
  · exact ⟨_, table4_edge10⟩
  · exact ⟨_, table4_edge11⟩
  · exact ⟨_, table4_edge12⟩
  · exact ⟨_, table4_edge13⟩
  · exact ⟨_, table4_edge14⟩
  · exact ⟨_, table4_edge15⟩
  · exact ⟨_, table4_edge16⟩
  · exact ⟨_, table4_edge17⟩
  · exact ⟨_, table4_edge18⟩
  · exact ⟨_, table4_edge19⟩
  · exact ⟨_, table4_edge20⟩
  · exact ⟨_, table4_edge21⟩
  · exact ⟨_, table4_edge22⟩
  · exact ⟨_, table4_edge23⟩
  · exact ⟨_, table4_edge24⟩
  · exact ⟨_, table4_edge25⟩
  · exact ⟨_, table4_edge26⟩
  · exact ⟨_, table4_edge27⟩
  · exact ⟨_, table4_edge28⟩
  · exact ⟨_, table4_edge29⟩
  · exact ⟨_, table4_edge30⟩
  · exact ⟨_, table4_edge31⟩
  · exact ⟨_, table4_edge32⟩
  · exact ⟨_, table4_edge33⟩
  · exact ⟨_, table4_edge34⟩
  · exact ⟨_, table4_edge35⟩
  · exact ⟨_, table4_edge36⟩
  · exact ⟨_, table4_edge37⟩
  · exact ⟨_, table4_edge38⟩
  · exact ⟨_, table4_edge39⟩
  · exact ⟨_, table4_edge40⟩
  · exact ⟨_, table4_edge41⟩
  · exact ⟨_, table4_edge42⟩
  · exact ⟨_, table4_edge43⟩
  · exact ⟨_, table4_edge44⟩
  · exact ⟨_, table4_edge45⟩
  · exact ⟨_, table4_edge46⟩
  · exact ⟨_, table4_edge47⟩
  · exact ⟨_, table4_edge48⟩
  · exact ⟨_, table4_edge49⟩
  · exact ⟨_, table4_edge50⟩
  · exact ⟨_, table4_edge51⟩
  · exact ⟨_, table4_edge52⟩
  · exact ⟨_, table4_edge53⟩
  · exact ⟨_, table4_edge54⟩
  · exact ⟨_, table4_edge55⟩
  · exact ⟨_, table4_edge56⟩
  · exact ⟨_, table4_edge57⟩
  · exact ⟨_, table4_edge58⟩
  · exact ⟨_, table4_edge59⟩
  · exact ⟨_, table4_edge60⟩
  · exact ⟨_, table4_edge61⟩
  · exact ⟨_, table4_edge62⟩
  · exact ⟨_, table4_edge63⟩

theorem table5_line : lineOK 48 NineRequired.table5 87170785999 = true := by decide +kernel

/-- `margin2`: `B - 48 δ (B - B₁)`, `B₁ = 86163196420`. -/
theorem tilt2 : Tilt (fun t : Fin table2.m => (table2.p t : ℝ)) (NineRequired.wid 48 fun (t : Fin table2.m) k => (table2.w t k : ℝ))
    (table2.P : ℝ) (89450912140 : ℕ) (450381120 : ℕ) (1 / 1764) ((88002670599 : ℕ) - (48 : ℕ) * (1 / 1764) * ((88002670599 : ℕ) - (86163196420 : ℕ))) := tilt (isGrid (by norm_num) table2_ok) table2_line (by norm_num) (δ := 1 / 1764) (by norm_num)

/-- `margin4`: `B - 64 δ (B - B₁)`, `B₁ = 86880975501`. -/
theorem tilt4 : Tilt (fun t : Fin table4.m => (table4.p t : ℝ)) (NineRequired.wid 64 fun (t : Fin table4.m) k => (table4.w t k : ℝ))
    (table4.P : ℝ) (89135922438 : ℕ) (451494004 : ℕ) (1 / 1764) ((88783333833 : ℕ) - (64 : ℕ) * (1 / 1764) * ((88783333833 : ℕ) - (86880975501 : ℕ))) := tilt (isGrid (by norm_num) table4_ok) table4_line (by norm_num) (δ := 1 / 1764) (by norm_num)

/-- `arcs5`: `B - 48 δ (B - B₁)`, `B₁ = 87170785999`. -/
theorem tilt5 : Tilt (fun t : Fin NineRequired.table5.m => (NineRequired.table5.p t : ℝ)) (NineRequired.wid 48 fun (t : Fin NineRequired.table5.m) k => (NineRequired.table5.w t k : ℝ))
    (NineRequired.table5.P : ℝ) (87405088695 : ℕ) (314758474 : ℕ) (1 / 1764) ((89216867955 : ℕ) - (48 : ℕ) * (1 / 1764) * ((89216867955 : ℕ) - (87170785999 : ℕ))) := tilt (SevenApart.isGrid NineRequired.table5_ok) table5_line (by norm_num) (δ := 1 / 1764) (by norm_num)

end EightMargin
