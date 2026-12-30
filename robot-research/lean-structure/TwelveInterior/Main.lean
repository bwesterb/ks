import TwelveInterior.SearchSmall
import TwelveInterior.Search1334
import TwelveInterior.Search2225
import TwelveInterior.Search2234
import TwelveInterior.Search2333
import TwelveInterior.Consequences

/-!
# Main theorems (math-model 047)

`E`: Euclidean 3-space.  `Interior ℝ e v`: no coordinate `⟨e i, v⟩` is zero.
-/

open scoped InnerProductSpace
open TriangleRules FrameForest

namespace TwelveInterior

/-- **The finite search** (sections 4 and 5) succeeds: 27 cases, each checked by the kernel. -/
theorem search : Search := by
  intro n₀ n₁ n₂ n₃ h1 h2 h3 h4 p
  have b0 : n₀ ≤ 2 := by omega
  have b1 : n₁ ≤ 5 := by omega
  have b2 : n₂ ≤ 5 := by omega
  have key : (n₀, n₁, n₂) ∈ [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (0, 1, 1), (0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 2, 2), (0, 2, 3), (0, 2, 4), (0, 3, 3), (0, 3, 4), (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 2, 2), (1, 2, 3), (1, 2, 4), (1, 3, 3), (2, 2, 2), (2, 2, 3), (2, 3, 3)] := by
    interval_cases n₀ <;> interval_cases n₁ <;> interval_cases n₂ <;> first | omega | decide
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at key
  rcases key with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact to_oc _ _ _ 4194303 (by decide) w0_0_0_11.none p
  · exact to_oc _ _ _ 4194302 (by decide) w0_0_1_10.none p
  · exact to_oc _ _ _ 4194298 (by decide) w0_0_2_9.none p
  · exact to_oc _ _ _ 4194282 (by decide) w0_0_3_8.none p
  · exact to_oc _ _ _ 4194218 (by decide) w0_0_4_7.none p
  · exact to_oc _ _ _ 4193962 (by decide) w0_0_5_6.none p
  · exact to_oc _ _ _ 4194297 (by decide) w0_1_1_9.none p
  · exact to_oc _ _ _ 4194281 (by decide) w0_1_2_8.none p
  · exact to_oc _ _ _ 4194217 (by decide) w0_1_3_7.none p
  · exact to_oc _ _ _ 4193961 (by decide) w0_1_4_6.none p
  · exact to_oc _ _ _ 4192937 (by decide) w0_1_5_5.none p
  · exact to_oc _ _ _ 4194213 (by decide) w0_2_2_7.none p
  · exact to_oc _ _ _ 4193957 (by decide) w0_2_3_6.none p
  · exact to_oc _ _ _ 4192933 (by decide) w0_2_4_5.none p
  · exact to_oc _ _ _ 4192917 (by decide) w0_3_3_5.none p
  · exact to_oc _ _ _ 4188821 (by decide) w0_3_4_4.none p
  · exact to_oc _ _ _ 4194276 (by decide) w1_1_1_8.none p
  · exact to_oc _ _ _ 4194212 (by decide) w1_1_2_7.none p
  · exact to_oc _ _ _ 4193956 (by decide) w1_1_3_6.none p
  · exact to_oc _ _ _ 4192932 (by decide) w1_1_4_5.none p
  · exact to_oc _ _ _ 4193940 (by decide) w1_2_2_6.none p
  · exact to_oc _ _ _ 4192916 (by decide) w1_2_3_5.none p
  · exact to_oc _ _ _ 4188820 (by decide) w1_2_4_4.none p
  · exact to_oc _ _ _ 4188756 (by decide) w1_3_3_4.none p
  · exact to_oc _ _ _ 4192848 (by decide) w2_2_2_5.none p
  · exact to_oc _ _ _ 4188752 (by decide) w2_2_3_4.none p
  · exact to_oc _ _ _ 4172112 (by decide) w2_3_3_3.none p

/-- **At least twelve rays off the three coordinate planes** (math-model 047), general form.  `T`: any list
of bases among the vectors `x v`, with no colouring (one 1 in every base of the list, no two 1s at a right
angle).  `e`: any orthonormal frame; its axes need not belong to the system.  If every `x v` with three nonzero
coordinates is a multiple of a member of `R`, then `R` has at least twelve members. -/
theorem main_general {V : Type*} {x : V → E} {T : Finset (Finset V)} (hT : Realizes x T)
    (hK : VectorUncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e) (R : Finset E)
    (hR : ∀ v, Interior ℝ e (x v) → ∃ r ∈ R, ∃ c : ℝ, x v = c • r) : 12 ≤ R.card :=
  twelve_of_search search hT hK he R hR

variable {V : Type} [Fintype V] {x : V → E}

open Classical in
/-- **The theorem for a Kochen-Specker system**: in every orthonormal frame at least twelve rays have three
nonzero coordinates. -/
theorem main_twelve (hK : IsKS x) {e : Fin 3 → E} (he : Orthonormal ℝ e) :
    12 ≤ ({v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0} : Finset V).card := twelve_system search hK he

open Classical in
/-- **Inequality (1)**: the three rays of a base have together at most `n - 9` right angles. -/
theorem main_degree_base (hK : IsKS x) {b : Fin 3 → V} (hb : IsFrame (orthGraph x) b) :
    (orthGraph x).degree (b 0) + (orthGraph x).degree (b 1) + (orthGraph x).degree (b 2) + 9 ≤
      Fintype.card V := degree_base search hK hb

open Classical in
/-- **Inequality (2)**: `p ⟂ q` without a common neighbour, `h` further rays in the plane of `p` and `q`:
`deg p + deg q + h ≤ n - 12`. -/
theorem main_degree_pair (hK : IsKS x) {p q : V} (hpq : (orthGraph x).Adj p q)
    (hn : ¬∃ w, (orthGraph x).Adj p w ∧ (orthGraph x).Adj q w) :
    (orthGraph x).degree p + (orthGraph x).degree q +
      ({v | v ≠ p ∧ v ≠ q ∧ ∃ r s : ℝ, x v = r • x p + s • x q} : Finset V).card + 12 ≤
      Fintype.card V := degree_pair search hK hpq hn

end TwelveInterior
