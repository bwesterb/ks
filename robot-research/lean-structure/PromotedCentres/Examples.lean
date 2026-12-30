import PromotedCentres.General

/-!
# Controls

No system `Sys G x` is known (whether there is one is the question), so the hypothesis of the main theorem cannot be
shown to be satisfiable here.
-/

open MeasureTheory
open Classical TriangleRules
open scoped InnerProductSpace

namespace PromotedCentres.Examples

open TakeOver (Position share)
open SharedWinner (Shared Extra)

/-- The first `n` coordinate axes. -/
noncomputable def ax (n : ℕ) (h : n ≤ 3) (i : Fin n) : E := EuclideanSpace.single (Fin.castLE h i) 1

lemma ax_position (n : ℕ) (h : n ≤ 3) : Position (⊤ : SimpleGraph (Fin n)) (ax n h) := by
  refine ⟨fun v e => ?_, fun v w e => ?_⟩
  · have := congrArg norm e
    simp [ax] at this
  · have e : v ≠ w := e
    show ⟪EuclideanSpace.single _ (1:ℝ), EuclideanSpace.single _ (1:ℝ)⟫_ℝ = 0
    rw [EuclideanSpace.inner_single_left]; simp [e]

/-- **The hypotheses of the winner rule can be met**: two orthogonal rays, each a base by itself. -/
theorem rule_applies : Position (⊤ : SimpleGraph (Fin 2)) (ax 2 (by norm_num)) ∧
    GraphUncolourable (⊤ : SimpleGraph (Fin 2)) {{0}, {1}} ∧
    1 ≤ ∑ v, PatternRule.dir.real (Charged (⊤ : SimpleGraph (Fin 2)) {{0}, {1}} (ax 2 (by norm_num)) (fun _ => 1) (fun _ _ => 1) v) := by
  have h : GraphUncolourable (⊤ : SimpleGraph (Fin 2)) {{0}, {1}} := fun c hc => by
    by_contra hn
    push Not at hn
    have a := hn {0} (by simp); have b := hn {1} (by simp)
    simp only [Finset.mem_singleton, exists_eq_left] at a b
    exact hc 0 a 1 b (by show (0 : Fin 2) ≠ 1; decide)
  refine ⟨ax_position 2 _, h, winnerSum _ _ _ _ _ (fun _ => _root_.one_pos) (fun _ _ => _root_.one_pos) (ax_position 2 _) h fun t ht => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;> simp

/-- **It needs "no colouring"**: three orthogonal rays, one base; the sum is 0. -/
theorem rule_needs_uncolourable : ∑ v, PatternRule.dir.real
    (Charged (⊤ : SimpleGraph (Fin 3)) {Finset.univ} (ax 3 le_rfl) (fun _ => 1) (fun _ _ => 1) v) = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  have : Charged (⊤ : SimpleGraph (Fin 3)) {Finset.univ} (ax 3 le_rfl) (fun _ => 1) (fun _ _ => 1) v = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨-, u, hu, -⟩ := hp
    have h : 2 ≤ (SharedWinner.basesAt {(Finset.univ : Finset (Fin 3))} v).card := (hu.2 Finset.univ (by simp) (by simp) (by simp)).1
    have : (SharedWinner.basesAt {(Finset.univ : Finset (Fin 3))} v).card ≤ 1 := by
      refine (Finset.card_le_card (t := {Finset.univ}) fun t ht => ?_).trans (by simp)
      simp only [SharedWinner.basesAt, Finset.mem_filter] at ht
      exact ht.1
    omega
  rw [this, measureReal_empty]

/-- **Two shared rays in one base must be charged for their own right angle**: with the bases `01`, `0`, `1` there is no
colouring and no extra pair, so with extra pairs only the sum would be 0. -/
theorem rule_needs_rivals : GraphUncolourable (⊤ : SimpleGraph (Fin 2)) {{0, 1}, {0}, {1}} ∧
    ∀ v u, ¬Extra (⊤ : SimpleGraph (Fin 2)) {{0, 1}, {0}, {1}} v u := by
  refine ⟨fun c hc => ?_, fun v u h => h.2 ⟨{0, 1}, by simp, ?_, ?_⟩⟩
  · by_contra hn
    push Not at hn
    have a := hn {0} (by simp); have b := hn {1} (by simp)
    simp only [Finset.mem_singleton, exists_eq_left] at a b
    exact hc 0 a 1 b (by show (0 : Fin 2) ≠ 1; decide)
  · fin_cases v <;> simp
  · fin_cases u <;> simp

/-- The inequality of `at_33` between the sums over the wings (`MW` extra degree, `QW` centres, `WW` wings) and over the loose
rays (`ML`, `QL`), with the slope `β` of the savings and `e` for the savings themselves (1 or 0). -/
def row (β e MW ML QW QL WW : ℤ) : Prop :=
  10 ^ 8 ≤ 4 * 4498750 + 27994320 + 262400 * (ML - 18) + 907180 * QL + 2624180 * 16 +
      235620 * (MW - 32) + 843820 * QW - e * (40400 * QW + β * (WW - 24))

/-- **The count stops at 35**: numbers for 35 extra pairs (`12 + 36 + 22 = 70`) that satisfy both inequalities. -/
theorem thirtyFive_not_excluded : row 14700 1 36 22 4 8 24 ∧ row 30300 1 36 22 4 8 24 ∧ (12 + 36 + 22 = 2 * 35) := by
  unfold row; norm_num

/-- **The savings are needed** at 34 (`12 + 37 + 19 = 68`). -/
theorem savings_needed : row 0 0 37 19 1 11 34 ∧ (12 + 37 + 19 = 2 * 34) := by unfold row; norm_num

/-- A place of 34 with the margin 2440, unit `10⁻⁸`; the smallest one by a search outside Lean. -/
theorem margin : 10 ^ 8 - (4 * 4498750 + 27994320 + 262400 * (22 - 18) + 907180 * 8 + 2624180 * 16 +
      235620 * (34 - 32) + 843820 * 4 - (40400 * 4 + 14700 * (22 - 24)) : ℤ) = 2440 := by norm_num


/-- Without the relations between the two ends the squares can all vanish: the table is about the projections. -/
theorem relations_needed : qW (438 / 1000) = 0 ∧ qC (413 / 1000) = 0 := by unfold qC qW; norm_num

end PromotedCentres.Examples
