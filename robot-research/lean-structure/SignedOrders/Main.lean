import SignedOrders.Check

/-!
# Orders of signed log ratios: the theorems (math-model 047d)

READ THIS.  The statements are in `Statement.lean`; nothing is assumed.
-/

namespace SignedOrders

/-- **The lemma.** -/
theorem same_order : SameOrder := sameOrder
theorem exp_sum : ExpSum := expSum
theorem octant_rule : OctantRule := octantRule
theorem rule_one : Rule1 := rule1
theorem rule_two : Rule2 := rule2
theorem rule_three : Rule3 := rule3
theorem rule_four : Rule4 := rule4
theorem rule_five : Rule5 := rule5
/-- Where the relations come from. -/
theorem normal_rule : NormalRule := normalRule
theorem side_rule : SideRule := sideRule
/-- **The checker is sound.** -/
theorem checker_sound : Sound := sound

end SignedOrders
