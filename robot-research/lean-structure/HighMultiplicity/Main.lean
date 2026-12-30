import HighMultiplicity.Joint
import HighMultiplicity.Rows
import HighMultiplicity.Table

/-!
# Main theorems (math-model 046f and 046g)

`raw_inequality`: (1) of 046f with the raw costs; `paid_inequality`: with the saving (3); `sharper_inequality`: with a better distribution, which replaces the
table `D` of 046f; `mates_theorem`, `path_theorem`, `six_bases`: the counts of 046g; `high_table`, `high_table_critical`: **the theorem of 046g**;
`more_rows`, `universal_bound`: not in the text.
`branching_charge`: section 4 of 046f; `joint_raw_inequality`, `joint_paid_inequality`, `joint_sharper_inequality`: inequality (2) of 046f with the raw costs,
with the saving (3), and with the better distribution.  (2) is not used for 046g.  Not proved: the values of the table `D`, `D'` of 046f, section 3.
-/

namespace HighMultiplicity

open TriangleRules FlatBudget

theorem raw_inequality : RawInequality := raw
theorem paid_inequality : PaidInequality := paid
theorem sharper_inequality : SharperInequality := sharper
theorem branching_charge : BranchingCharge := branching
theorem joint_raw_inequality : JointRaw := joint_raw
theorem joint_paid_inequality : JointPaid := joint_paid
theorem joint_sharper_inequality : JointSharper := joint_sharper
theorem mates_theorem : MateCount := mate_count
theorem path_theorem : PathCount := fun _ _ _ _ hx hT hS => paths hx hT hS
theorem six_bases : SixBases := fun _ _ _ hx hT ⟨h1, h2, h3, h4⟩ => no_six hx hT h1 h2 h3 h4
theorem universal_bound : Universal := universal

theorem high_table : HighTable := ⟨⟨row_29_11, row_29_12, row_29_13, row_29_14⟩, row_30_11, row_30_12, row_30_13, row_30_14⟩

theorem high_table_critical : HighTableCritical := by
  intro V _ x G T hx hT hG hc hE
  have hA := active hT hG hc
  exact ⟨fun h1 h2 => row_29_11 x G T hx hT hG hA h1 h2 hE, fun h1 h2 => row_29_12 x G T hx hT hG hA h1 h2 hE,
    fun h1 h2 => row_29_13 x G T hx hT hG hA h1 h2 hE, fun h1 h2 => row_29_14 x G T hx hT hG hA h1 h2 hE,
    fun h1 h2 => row_30_11 x G T hx hT hG hA h1 h2 hE, fun h1 h2 => row_30_12 x G T hx hT hG hA h1 h2 hE,
    fun h1 h2 => row_30_13 x G T hx hT hG hA h1 h2 hE, fun h1 h2 => row_30_14 x G T hx hT hG hA h1 h2 hE⟩

theorem more_rows : MoreRows :=
  ⟨⟨row_27_10, row_27_11, row_27_12, row_27_13, row_27_14⟩, ⟨row_28_10, row_28_11, row_28_12, row_28_13, row_28_14⟩, row_30_15,
    ⟨row_31_11, row_31_12, row_31_13, row_31_14, row_31_15⟩, ⟨row_32_12, row_32_13, row_32_14, row_32_15⟩,
    ⟨row_33_12, row_33_13, row_33_14, row_33_15, row_33_16⟩, row_34_12, row_34_13, row_34_14, row_34_15, row_34_16⟩

end HighMultiplicity
