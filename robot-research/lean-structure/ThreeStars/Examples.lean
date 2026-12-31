import ThreeStars.General
import TurnsHarmonic.Examples
import EssentialBases.Examples

/-!
# Controls

No family with at most thirty rays is known, so `Twelve x` has no known instance.  Shown here: with 33 rays and sixteen bases three
rays in three or more bases exist; the centre costs are not empty statements; the final margin.
-/

open Classical TriangleRules
open SixResidual

namespace ThreeStars.Examples

open EndPrices

/-- **The bounds on the numbers of rays and bases are needed**: the 33 rays of Peres are uncolourable and ray-critical, and three of
them are in three or more bases. -/
theorem peres : IsKS Peres.ray ∧ EssentialBases.RayCritical Peres.ray (allBases Peres.ray) ∧
    3 ≤ (Finset.univ.filter fun v => 3 ≤ numBases (orthGraph Peres.ray) v).card := by
  refine ⟨Peres.isKS, EssentialBases.Examples.peres_critical Peres.allBases_eq.subset, ?_⟩
  have h : ∀ v, numBases (orthGraph Peres.ray) v = (Peres.T16.filter fun t => v ∈ t).card := fun v => by
    have e : bases (orthGraph Peres.ray) = Peres.T16 := TwoThreefold.bases_eq.trans Peres.allBases_eq
    unfold numBases
    congr 1
    ext t
    rw [mem_basesAt, e, Finset.mem_filter]
  have k : ∀ v ∈ ({24, 5, 0} : Finset (Fin 33)), 3 ≤ (Peres.T16.filter fun t => v ∈ t).card := by
    intro v hv
    have := (by decide +kernel : ∀ v ∈ ({24, 5, 0} : Finset (Fin 33)), 3 ≤ (Peres.T16.filter fun t => v ∈ t).card) v hv
    convert this
  calc 3 = ({24, 5, 0} : Finset (Fin 33)).card := by decide
    _ ≤ _ := Finset.card_le_card fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h]; exact k v hv⟩

/-- **The centre costs are real conditions**: with the cap 50000 the bound for two extra neighbours is false. -/
theorem cost_real : ¬CentreBound 2 50000 := by
  intro H
  obtain ⟨M, hM, h⟩ := H _ _ _ TurnsHarmonic.frame_std (fun _ => 0) (fun _ => 0)
  have r : ∀ p ∈ M, MarkedComparisons.rew ((fun _ : Fin 2 => (0 : ℝ)) p.1) ((fun _ : Fin 2 => (0 : ℝ)) p.2) = 0 := fun p _ => by
    simp [MarkedComparisons.rew, MarkedComparisons.gg]
  unfold centreCost at h
  rw [Finset.sum_eq_zero r] at h
  have p := MeasureTheory.measureReal_nonneg (μ := PatternRule.dir)
    (s := WeightedWinners.WLoss (EuclideanSpace.single 0 1 : TriangleRules.E) (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 2 1) (fun _ : Fin 3 => 0) (fun _ : Fin 2 => 0) fun _ => 1 / (21 / 20))
  norm_num [TurnsHarmonic.F2, TurnsHarmonic.js, TurnsHarmonic.jc, MarkedComparisons.pen, MarkedComparisons.pn] at h
  linarith

/-- **The margin**: at `M = 6`, `A = 0`, `E = 33` the right side of (3) is `10⁷ - 3910`; with 1304 more for each centre there would be
no contradiction. -/
theorem margin : (15850 : ℝ) * (57 - 33 - 2 * 6) + 94500 + 3 * 530000 + (27 * 289060 + 44920 * (2 * 33 - 6 - 54) + 7875 * 6) =
      10 ^ 7 - 3910 ∧ (10 : ℝ) ^ 7 < 10 ^ 7 - 3910 + 3 * 1304 := by
  constructor <;> norm_num

end ThreeStars.Examples
