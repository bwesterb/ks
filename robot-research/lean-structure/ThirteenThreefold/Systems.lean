import ThirteenThreefold.Main
import TenDetermine.Controls
import NineTransfer.Examples
import TwoThreefold.Examples

/-!
# Controls: the systems of Conway and Kochen and of Peres

* `ck_four`, `peres_four`: the ray-critical systems of Conway and Kochen (31 rays, 17 bases) and of Peres (33 rays, 16 bases) have a ray in four bases: the theorem is false without
  its two numbers.  A system that breaks only one of the two is not known here.
* `rules_need_order`: Peres breaks the rule `r + k ≤ T - 6`, which rests on "at most thirty rays".
* `geometry_met`: the geometric rules hold together with "no colouring" for Conway and Kochen, in every orthonormal frame.
-/

set_option maxRecDepth 100000
set_option linter.deprecated false

open TriangleRules (GraphUncolourable orthGraph)
open TwoThreefold hiding sides triples
open TriangleRules hiding sg sg_sq sg_ne
open BowTies (IsRays)

namespace ThirteenThreefold

open TriangleRules (IsKS)

open SixResidual (Peres.ray Peres.T16)

/-- The control for `ck_four`. -/
lemma ck_bases : bases (orthGraph (QuadrantSwitches.Examples.sys CommonMate.Examples.LC : Fin 31 → TriangleRules.E)) = QuadrantSwitches.Examples.sets CommonMate.Examples.TC :=
  CommonMate.Examples.bases_eq _ _ CommonMate.Examples.okC.1 CommonMate.Examples.okC.2.1

/-- **Conway and Kochen**: 31 rays, 17 bases, ray-critical, and a ray in four bases. -/
theorem ck_four : ∃ (x : Fin 31 → TriangleRules.E) (X : Fin 31), IsKS x ∧ (∀ v, Needed (orthGraph x) v) ∧ (bases (orthGraph x)).card = 17 ∧ mul (orthGraph x) X = 4 := by
  refine ⟨Exchange.Examples.ck, 15, Exchange.Examples.ck_isKS, TenDetermine.Controls.ck_critical.2, ?_⟩
  change (bases (orthGraph (QuadrantSwitches.Examples.sys CommonMate.Examples.LC : Fin 31 → TriangleRules.E))).card = 17 ∧ _
  rw [ck_bases]
  refine ⟨by decide +kernel, (PolePair.mul_eq _ _).trans ?_⟩
  change ((bases (orthGraph (QuadrantSwitches.Examples.sys CommonMate.Examples.LC : Fin 31 → TriangleRules.E))).filter fun t => (15 : Fin 31) ∈ t).card = 4
  rw [ck_bases]
  decide +kernel

lemma peres_bases : bases (orthGraph Peres.ray) = Peres.T16 := TwoThreefold.bases_eq.trans SixResidual.Peres.allBases_eq

/-- **Peres**: 33 rays, 16 bases, ray-critical, and a ray in four bases. -/
theorem peres_four : ∃ (x : Fin 33 → TriangleRules.E) (X : Fin 33), IsKS x ∧ (∀ v, Needed (orthGraph x) v) ∧ (bases (orthGraph x)).card = 16 ∧ mul (orthGraph x) X = 4 := by
  refine ⟨Peres.ray, 0, SixResidual.Peres.isKS, TenDetermine.Controls.peres_critical.2, ?_⟩
  rw [PolePair.mul_eq, peres_bases]
  decide +kernel

/-- **"At most thirty rays" is needed for the rule `r + k ≤ T - 6`**: the rays of Peres. -/
theorem rules_need_order : ∃ (x : Fin 33 → TriangleRules.E) (v : Fin 33), IsKS x ∧ (bases (orthGraph x)).card < load (orthGraph x) v + mul (orthGraph x) v + 6 := by
  obtain ⟨x, v, h, e⟩ := TwoThreefold.Examples.order_needed
  exact ⟨x, v, h, by omega⟩

open Classical in
/-- **The geometric rules and "no colouring" do not exclude each other.** -/
theorem geometry_met (e : Fin 3 → TriangleRules.E) (he : Orthonormal ℝ e) :
    TwoHighStars.Geo (orthGraph Exchange.Examples.ck) (placeOf Exchange.Examples.ck e) (logOf Exchange.Examples.ck e) ∧
      GraphUncolourable (orthGraph Exchange.Examples.ck) (bases (orthGraph Exchange.Examples.ck)) :=
  ⟨TwoHighStars.geo Exchange.Examples.ck_isKS he, unc Exchange.Examples.ck_isKS⟩

end ThirteenThreefold
