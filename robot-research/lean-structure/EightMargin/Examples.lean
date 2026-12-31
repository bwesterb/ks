import EightMargin.Main
import SevenApart.Examples
import NineRequired.Examples

/-!
# Controls for 027d
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart

namespace EightMargin

/-- **The hypothesis `ForcesPole` can be met**, by 22 bases.  (With nine bases, as in the third consequence, no example is known here.) -/
theorem forces_met : ∃ (x : Fin 64 → E) (F : Finset (Finset (Fin 64))), IsRays x ∧ (∀ t ∈ F, IsBase x t) ∧ ForcesPole x (x 0) F ∧ F.card = 22 := by
  obtain ⟨x, F, h1, h2, h3, h5⟩ := NineRequired.Examples.met
  refine ⟨x, F, h1, fun t ht => (h2 t ht).1, fun c c1 c2 => ?_, h5⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, h⟩ := h3 ({0} ∪ c) (by
    rintro b (hb | hb) b' (hb' | hb') hne h0
    · exact hne ((Set.mem_singleton_iff.1 hb).trans (Set.mem_singleton_iff.1 hb').symm)
    · rw [Set.mem_singleton_iff.1 hb] at h0; exact hcon b' hb' h0
    · rw [Set.mem_singleton_iff.1 hb', real_inner_comm] at h0; exact hcon b hb h0
    · exact c1 b hb b' hb' hne h0) (Or.inl rfl)
  obtain ⟨a, ha, hac⟩ := c2 t ht
  exact h a ha (Or.inr hac)

/-- **Eight cannot be replaced by 22**: not even the margin 0 is left. -/
theorem not_twentytwo : ¬Margin 22 0 := by
  intro h
  obtain ⟨x, F, h1, h2, h3, h5⟩ := forces_met
  obtain ⟨c, c1, c2, c3⟩ := h _ x (x 0) F h1 (h1.ne_zero 0) h2 h5.le
  obtain ⟨a, ha, h0⟩ := h3 c c1 c2
  have := c3 a ha
  unfold cosSq at this
  rw [h0] at this
  norm_num at this

/-- The margin is less than 1/4. -/
theorem not_quarter : ¬Margin 8 (1 / 4) := fun h => margin_two_sharp (h.mono (by norm_num) le_rfl)

/-- **The condition on the normal is needed**: two rays at a right angle, both perpendicular to the pole. -/
theorem normal_needed : ∃ (x : Fin 2 → E) (v : E) (t : Finset (Fin 2)), IsRays x ∧ v ≠ 0 ∧ t = {0, 1} ∧ ⟪x 0, x 1⟫_ℝ = 0 ∧
    ¬∃ c : Set (Fin 2), (∃ a ∈ t, a ∈ c) ∧ ∀ a ∈ c, 1 / 3200 < cosSq v (x a) := by
  let f : Fin 2 → ℤ := ![1, 0]
  let g : Fin 2 → ℤ := ![0, 1]
  refine ⟨fun i => vec (f i) (g i) 0, vec 0 0 1, {0, 1}, vec_rays (h := fun _ => 0) (by decide) (by decide), fun h => ?_, rfl, ?_, ?_⟩
  · have := vec_inner 0 0 1 0 0 1
    rw [h, inner_zero_left] at this; norm_num at this
  · dsimp only; rw [vec_inner]; norm_num [f, g]
  · rintro ⟨c, ⟨a, -, ha⟩, h⟩
    have := h a ha
    rw [vec_cosSq] at this
    norm_num at this

/-- **The sign search does not refuse everything**: with one full triple fewer each of the rows A, B, C, D, E has matrices that it accepts. -/
theorem search_finds : refute 3 3 (arr3 0 0 0) = false ∧ refute 3 4 (arr3 4 0 0) = false ∧ refute 4 2 (arr4 4 0 0 0 10 3) = false ∧
    refute 4 3 (arr4 4 0 0 0 3 6) = false ∧ refute 4 1 (arr4 0 0 1 3 1 2) = false := by decide +kernel

/-- **The tests of the tables refuse** values that are too good by 3 in 10^11. -/
theorem tables_refuse : knotsOK 48 table2 (89450912140 + 3) 88002670599 450381120 = false ∧ knotsOK 64 table4 89135922438 (88783333833 + 3) 451494004 = false ∧
    lineOK 48 table2 (86163196420 + 3) = false ∧ lineOK 64 table4 (86880975501 + 3) = false := by decide +kernel

end EightMargin
