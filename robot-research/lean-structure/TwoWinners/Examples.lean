import TwoWinners.Main
import TakeOver.Examples

/-!
# Controls

* `hypotheses_met`: a system with 31 rays (Conway and Kochen) has all the properties asked for.
* `separate_needed`: without `Separate` the combinatorial theorem is false.
* `uncolourable_needed`: without "no colouring" it is false.
* `right_angle_needed`: without `a ⟂ b` the angular theorem is false.
* `sharp_theorem` (in `Main.lean`): the angular theorem is false for every smaller `A₀` and every larger `K`.
-/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace TwoWinners.Examples

open Polygon (Frame)
open PatternRule (dir)

/-- **The hypotheses can be met**; the conclusion for this system. -/
theorem hypotheses_met : ∃ (V : Type) (_ : Fintype V) (x : V → E), Fintype.card V = 31 ∧ IsKS x ∧
    33 ≤ numContacts x ((orthGraph x).cliqueFinset 3) :=
  ⟨Fin 31, inferInstance, Exchange.Examples.ck, by simp, Exchange.Examples.ck_isKS,
    (thirty_three_ks _ Exchange.Examples.ck_isKS).1⟩

/-- The three edges of a triangle. -/
def edges : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}

/-- **`Separate` is needed**: the edges of a triangle have no colouring, and no two of them are disjoint. -/
theorem separate_needed : (∀ t ∈ edges, t.Nonempty ∧ (⊤ : SimpleGraph (Fin 3)).IsClique t) ∧
    GraphUncolourable (⊤ : SimpleGraph (Fin 3)) edges ∧ ¬∃ A ∈ edges, ∃ B ∈ edges, Disjoint A B := by
  refine ⟨fun t ht => ⟨?_, fun _ _ _ _ h => h⟩, TakeOver.Examples.mates_needed.1, ?_⟩
  · revert t; decide
  · decide

/-- **"No colouring" is needed**: one base. -/
theorem uncolourable_needed : (∀ t ∈ ({Finset.univ} : Finset (Finset (Fin 3))), t.Nonempty ∧
      (⊤ : SimpleGraph (Fin 3)).IsClique t) ∧ Separate (⊤ : SimpleGraph (Fin 3)) {Finset.univ} ∧
    ¬∃ A ∈ ({Finset.univ} : Finset (Finset (Fin 3))), ∃ B ∈ ({Finset.univ} : Finset (Finset (Fin 3))),
      Disjoint A B := by
  refine ⟨fun t ht => ?_, fun t ht y hy => ?_, ?_⟩
  · rw [Finset.mem_singleton.1 ht]; exact ⟨⟨0, Finset.mem_univ _⟩, fun _ _ _ _ h => h⟩
  · rw [Finset.mem_singleton.1 ht] at hy; exact absurd (Finset.mem_univ y) hy
  · decide

/-- **The right angle is needed**: with twice the same base the share is `1/3`, more than `2 A₀`. -/
theorem right_angle_needed : ∃ a m n : E, Frame a m n ∧ 2 * A0 - KK * ((1 - 2 * ⟪a, m⟫_ℝ ^ 2) ^ 2 +
    (1 - 2 * ⟪a, m⟫_ℝ ^ 2) ^ 2) < dir.real (Win a m n ∩ Win a m n) := by
  by_contra hcon
  push Not at hcon
  have K0 : 0 < KK := lt_trans (by norm_num) KK_gt
  have A1 := A0_le
  have le : ∀ a m n : E, Frame a m n → dir.real (Win a m n) ≤ 4 / 100 := by
    intro a m n h
    have := hcon a m n h
    rw [inter_self] at this
    have : 0 ≤ KK * ((1 - 2 * ⟪a, m⟫_ℝ ^ 2) ^ 2 + (1 - 2 * ⟪a, m⟫_ℝ ^ 2) ^ 2) := by positivity
    linarith
  let a : E := EuclideanSpace.single 0 1
  let b : E := EuclideanSpace.single 1 1
  let c : E := EuclideanSpace.single 2 1
  have F : Frame a b c := by constructor <;> simp [a, b, c, EuclideanSpace.inner_single_left]
  have G : Frame b a c := by constructor <;> simp [a, b, c, EuclideanSpace.inner_single_left]
  have H : Frame c a b := by constructor <;> simp [a, b, c, EuclideanSpace.inner_single_left]
  have ne : ∀ v : E, ‖v‖ = 1 → v ≠ 0 := fun v h => by rintro rfl; simp at h
  have tie : ∀ v w : E, ‖v‖ = 1 → ‖w‖ = 1 → ⟪v, w⟫_ℝ = 0 → dir.real {p | ⟪p, v⟫_ℝ ^ 2 = ⟪p, w⟫_ℝ ^ 2} = 0 := by
    intro v w nv nw o
    have := TakeOver.dir_ac (TakeOver.ties_null (ne v nv) (ne w nw) o)
    simp only [TakeOver.share, nv, nw, one_pow, div_one] at this
    unfold Measure.real; rw [this]; rfl
  have cover : (univ : Set E) ⊆ ((Win a b c ∪ Win b a c) ∪ Win c a b) ∪
      (({p | ⟪p, a⟫_ℝ ^ 2 = ⟪p, b⟫_ℝ ^ 2} ∪ {p | ⟪p, a⟫_ℝ ^ 2 = ⟪p, c⟫_ℝ ^ 2}) ∪ {p | ⟪p, b⟫_ℝ ^ 2 = ⟪p, c⟫_ℝ ^ 2}) := by
    intro p _
    simp only [mem_union, Win, mem_ofPred_eq]
    rcases lt_trichotomy (⟪p, a⟫_ℝ ^ 2) (⟪p, b⟫_ℝ ^ 2) with h1 | h1 | h1 <;>
      rcases lt_trichotomy (⟪p, a⟫_ℝ ^ 2) (⟪p, c⟫_ℝ ^ 2) with h2 | h2 | h2 <;>
        rcases lt_trichotomy (⟪p, b⟫_ℝ ^ 2) (⟪p, c⟫_ℝ ^ 2) with h3 | h3 | h3 <;> first | tauto | (exfalso; linarith)
  have T := measureReal_mono (μ := dir) cover
  have t1 := measureReal_union_le (μ := dir) ((Win a b c ∪ Win b a c) ∪ Win c a b)
    (({p | ⟪p, a⟫_ℝ ^ 2 = ⟪p, b⟫_ℝ ^ 2} ∪ {p | ⟪p, a⟫_ℝ ^ 2 = ⟪p, c⟫_ℝ ^ 2}) ∪ {p | ⟪p, b⟫_ℝ ^ 2 = ⟪p, c⟫_ℝ ^ 2})
  have t2 := measureReal_union_le (μ := dir) (Win a b c ∪ Win b a c) (Win c a b)
  have t3 := measureReal_union_le (μ := dir) (Win a b c) (Win b a c)
  have t4 := measureReal_union_le (μ := dir) ({p | ⟪p, a⟫_ℝ ^ 2 = ⟪p, b⟫_ℝ ^ 2} ∪ {p | ⟪p, a⟫_ℝ ^ 2 = ⟪p, c⟫_ℝ ^ 2})
    {p | ⟪p, b⟫_ℝ ^ 2 = ⟪p, c⟫_ℝ ^ 2}
  have t5 := measureReal_union_le (μ := dir) {p | ⟪p, a⟫_ℝ ^ 2 = ⟪p, b⟫_ℝ ^ 2} {p | ⟪p, a⟫_ℝ ^ 2 = ⟪p, c⟫_ℝ ^ 2}
  rw [tie _ _ F.na F.nb F.ab, tie _ _ F.na F.nc F.ac] at t5
  rw [tie _ _ F.nb F.nc F.bc] at t4
  have l1 := le _ _ _ F; have l2 := le _ _ _ G; have l3 := le _ _ _ H
  have one : dir.real (univ : Set E) = 1 := probReal_univ
  linarith

end TwoWinners.Examples
