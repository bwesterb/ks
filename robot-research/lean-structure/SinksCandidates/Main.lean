import SinksCandidates.General

/-!
# Main theorems (math-model 046b)

No hypothesis is left open.  The statements are the `Prop`s of `Statement.lean`.
-/

namespace SinksCandidates

/-- math-model 046b, section 2: an uncolourable list has a member without a sink. -/
theorem main_orientation : OrientationRule := orientation_rule
/-- math-model 046b, (2). -/
theorem main_joint : JointInequality := joint_inequality
/-- math-model 046b, (1), and the same with sets of rays of odd cycles and a smaller coefficient. -/
theorem main_one : MainInequality ∧ MainInequalitySharper := ⟨main_inequality, main_sharper⟩
/-- math-model 046b, section 4. -/
theorem main_search : SearchInequalities := search_inequalities
/-- math-model 046b, (6) and the two impossible subgraphs. -/
theorem main_few : FewCentres := few_centres
/-- math-model 046b, section 3: at most eight odd rings with at most 13 centres. -/
theorem main_eight : EightRings := eight_rings
/-- math-model 046b, (5), with `17000`, and its replacement for `θ ≤ π/10`. -/
theorem main_mirror : MirrorEstimate := mirror_estimate
/-- **math-model 046b, the theorem**: the lower bounds for the number of extra pairs. -/
theorem main_table : TheTable := the_table
/-- math-model 046b, the theorem for ray-critical systems. -/
theorem main_critical : TheTableCritical := the_table_critical

end SinksCandidates
