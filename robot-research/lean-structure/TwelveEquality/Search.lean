import TwelveEquality.Search2244b
import TwelveEquality.Statement

/-! # The finite search: all cases together (math-model 047b, sections 1 to 3) -/

namespace TwelveEquality

open TwelveInterior (octs)

/-- The cases that are not proved. -/
def Missing : Prop := (∀ p, World (octs 2 3 3) p → Known p) ∧ (∀ p, World (octs 3 3 3) p → Known p)

/-- **The finite search** succeeds: each case is checked by the kernel. -/
theorem search (hM : Missing) : Search := by
  intro n₀ n₁ n₂ n₃ h1 h2 h3 h4 p
  have b0 : n₀ ≤ 3 := by omega
  have b1 : n₁ ≤ 6 := by omega
  have b2 : n₂ ≤ 6 := by omega
  have key : (n₀, n₁, n₂) ∈ [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (0, 0, 6), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 2, 2), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 3, 3), (0, 3, 4), (0, 4, 4), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 3, 3), (1, 3, 4), (2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 3, 3), (3, 3, 3)] := by
    interval_cases n₀ <;> interval_cases n₁ <;> interval_cases n₂ <;> first | omega | decide
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at key
  rcases key with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact to_oc _ _ _ 16777215 (by decide) w0_0_0_12.none p
  · exact to_oc _ _ _ 16777214 (by decide) w0_0_1_11.none p
  · exact to_oc _ _ _ 16777210 (by decide) w0_0_2_10.none p
  · exact to_oc _ _ _ 16777194 (by decide) w0_0_3_9.none p
  · exact to_oc _ _ _ 16777130 (by decide) w0_0_4_8.none p
  · exact to_oc _ _ _ 16776874 (by decide) w0_0_5_7.none p
  · exact to_oc _ _ _ 16775850 (by decide) w0_0_6_6.none p
  · exact to_oc _ _ _ 16777209 (by decide) w0_1_1_10.none p
  · exact to_oc _ _ _ 16777193 (by decide) w0_1_2_9.none p
  · exact to_oc _ _ _ 16777129 (by decide) w0_1_3_8.none p
  · exact to_oc _ _ _ 16776873 (by decide) w0_1_4_7.none p
  · exact to_oc _ _ _ 16775849 (by decide) w0_1_5_6.none p
  · exact to_oc _ _ _ 16777125 (by decide) w0_2_2_8.none p
  · exact to_oc _ _ _ 16776869 (by decide) w0_2_3_7.none p
  · exact to_oc _ _ _ 16775845 (by decide) w0_2_4_6.none p
  · exact to_oc _ _ _ 16771749 (by decide) w0_2_5_5.none p
  · exact to_oc _ _ _ 16775829 (by decide) w0_3_3_6.none p
  · exact to_oc _ _ _ 16771733 (by decide) w0_3_4_5.none p
  · exact to_oc _ _ _ 16755285 (by decide) w0_4_4_4.none p
  · exact to_oc _ _ _ 16777188 (by decide) w1_1_1_9.none p
  · exact to_oc _ _ _ 16777124 (by decide) w1_1_2_8.none p
  · exact to_oc _ _ _ 16776868 (by decide) w1_1_3_7.none p
  · exact to_oc _ _ _ 16775844 (by decide) w1_1_4_6.none p
  · exact to_oc _ _ _ 16771748 (by decide) w1_1_5_5.none p
  · exact to_oc _ _ _ 16776852 (by decide) w1_2_2_7.none p
  · exact to_oc _ _ _ 16775828 (by decide) w1_2_3_6.none p
  · exact to_oc _ _ _ 16771732 (by decide) w1_2_4_5.none p
  · exact to_oc _ _ _ 16771668 (by decide) w1_3_3_5.none p
  · exact to_oc _ _ _ 16755284 (by decide) w1_3_4_4.none p
  · exact to_oc _ _ _ 16775760 (by decide) w2_2_2_6.none p
  · exact to_oc _ _ _ 16771664 (by decide) w2_2_3_5.none p
  · exact to_oc _ _ _ 16755280 (by decide) w2_2_4_4.none p
  · exact hM.1 p
  · exact hM.2 p

end TwelveEquality
