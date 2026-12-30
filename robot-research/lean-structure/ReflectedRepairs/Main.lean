import ReflectedRepairs.Count
import ReflectedRepairs.Centre
import ReflectedRepairs.Estimates

/-!
# Main theorems (math-model 046)

`replacement_theorem`: section 1, without numbers.  `reflection_estimates`: (6); `two_centre_bounds`: section 5.
`local_theorem`, `main_theorem`, `critical_theorem`: (2), (1), (3), without further hypotheses.
-/

namespace ReflectedRepairs

open TriangleRules FlatBudget
open NoFourfold (Shared)

theorem replacement_theorem : ReplacementTheorem := replacement
theorem two_centre_bounds : CentreBounds := centre_bounds
theorem reflection_estimates : ReflectionBounds := reflection_bounds
theorem local_theorem : LocalTheorem := local_of centre_bounds reflection_bounds
theorem main_theorem : MainTheorem := main_of centre_bounds reflection_bounds
theorem critical_theorem : CriticalTheorem := critical_of centre_bounds reflection_bounds

/-- **Inequality (1) as in the text**: different rays on different lines (`IsEmbedding`), every ray in at most two bases. -/
theorem main_embedding {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)} (h : IsEmbedding G x)
    (hT : ∀ t ∈ T, G.IsNClique 3 t) (flat : Flat T) (unc : GraphUncolourable G T) :
    10 ^ 7 + 71000 * pOne G T + 129284 * surplus G T + 13 * cen T 0 0 + 7 * cen T 1 0 + 10992 * cen T 1 1 +
      39710 * EndpointCaps.imbalance T ≤ 311048 * numExtra G T + 231628 * numPairs T + 158840 * numShared T :=
  main_theorem x G T (pos_of h) hT (linear_of_embedding h hT) flat unc

end ReflectedRepairs
