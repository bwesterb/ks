import FrameRings.Main
import FrameRings.Circles
import FrameRings.Controls
import OneCut.Examples

/-! # Controls for the theorems in space -/

open scoped InnerProductSpace
open SimpleGraph TriangleRules BowTies

namespace FrameRings.Examples

/-- **The hypotheses can be met**: a real system with at most 31 rays that has rings, with a numbering of the axes, a
choice of shortest turns and incidence maps.  No search, no hypothesis. -/
theorem exists_system : ∃ (V : Type) (_ : Fintype V) (x : V → E), OneCut.RayCritical x ∧ Fintype.card V ≤ 31 ∧ HasRings x ∧
    ∃ L : Axes x, (∃ σ, IsShortest L σ) ∧ ∃ m, IsIncidence L.toSlots m := by
  obtain ⟨V, i, x, hx, hc, h⟩ := OneCut.Examples.exists_critical
  obtain ⟨L⟩ := exists_axes hx.ks.isRays
  exact ⟨V, i, x, hx, hc, hasRings_of_critical hx h, L, exists_shortest hx.ks.isRays L,
    fun v F => Equiv.swap (L.place F v) 0, fun F v _ => Equiv.swap_apply_left _ _⟩

/-! ### The bounds 180 and 135 degrees -/

/-- The three coordinate axes. -/
noncomputable def e (i : Fin 3) : E := EuclideanSpace.single i 1

theorem e_axes : IsAxes e :=
  ⟨fun i h => by simpa [e] using congrArg (fun z : E => z i) h, fun i j hij => by
    show ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0
    rw [EuclideanSpace.inner_single_left]; simp [hij]⟩

theorem e_angle (i j : Fin 3) : lineAngle (e i) (e j) = if i = j then 0 else Real.pi / 2 := by
  split_ifs with h
  · subst h; exact (SameLine.refl _).lineAngle (e_axes.ne_zero i)
  · exact lineAngle_orth (e_axes.orth i j h)

/-- Two quarter-turns: about axis 0, then about axis 1. -/
noncomputable def two (k : ℕ) (i : Fin 3) : E :=
  e (match k with | 0 => i | 1 => ![0, 2, 1] i | _ => ![1, 2, 0] i)

/-- **180 degrees is attained** by two quarter-turns that move all three axes; the frames of lines are all the same.  So
"at least 180" in `HalfTurn` is sharp, and "more than 180" needs different frames. -/
theorem half_sharp : (∀ k ≤ 2, IsAxes (two k)) ∧ (∀ k < 2, ∃ i, SameLine (two k i) (two (k + 1) i)) ∧
    (∃ π : Equiv.Perm (Fin 3), MovesAll π ∧ ∀ i, SameLine (two 2 i) (two 0 (π i))) ∧
    ∑ k ∈ Finset.range 2, turning (two k) (two (k + 1)) = Real.pi := by
  have ax : ∀ g : Fin 3 → Fin 3, Function.Injective g → IsAxes fun i => e (g i) := fun g hg =>
    ⟨fun i => e_axes.ne_zero _, fun i j hij => e_axes.orth _ _ fun h => hij (hg h)⟩
  refine ⟨fun k hk => ?_, fun k hk => ?_, ⟨finRotate 3, by unfold MovesAll; decide, fun i => ?_⟩, ?_⟩
  · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    exacts [ax id (by decide), ax ![0, 2, 1] (by decide), ax ![1, 2, 0] (by decide)]
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    exacts [⟨0, SameLine.refl _⟩, ⟨1, SameLine.refl _⟩]
  · have : ∀ i, two 2 i = two 0 (finRotate 3 i) := by intro i; fin_cases i <;> rfl
    rw [this]; exact SameLine.refl _
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [turning, two, e_angle, Fin.sum_univ_three]
    simp

/-- **135 degrees is attained if the step need not keep an axis**: so `easy_bound`, which does not use the pivots, is
sharp as it stands, and 180 degrees needs them. -/
theorem easy_sharp : ∃ f : ℕ → Fin 3 → E, (∀ k ≤ 1, IsAxes (f k)) ∧
    (∃ π : Equiv.Perm (Fin 3), MovesAll π ∧ ∀ i, SameLine (f 1 i) (f 0 (π i))) ∧
    ∑ k ∈ Finset.range 1, turning (f k) (f (k + 1)) = 3 * Real.pi / 4 := by
  refine ⟨fun k => if k = 0 then two 0 else two 2, fun k hk => ?_, ?_, ?_⟩
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    exacts [half_sharp.1 0 (by omega), half_sharp.1 2 le_rfl]
  · simpa using half_sharp.2.2.1
  · rw [Finset.sum_range_one]
    simp only [ite_true, one_ne_zero, zero_add, ite_false]
    simp only [turning, two, e_angle, Fin.sum_univ_three]
    simp
    ring

end FrameRings.Examples
