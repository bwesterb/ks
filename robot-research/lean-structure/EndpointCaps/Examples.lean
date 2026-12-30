import EndpointCaps.Main
import EndPrices.Examples
import FlatBudget.Examples

/-!
# Controls

* `facts_met`: what the counting in part A uses (`Facts`) can be met, with 35 extra pairs (line 7).  Whether a
  *system* with 11 bases on 29 rays exists is not known, so `Eleven` itself has no example.
* `pair_needed`: without the two rules that come from "no colouring" there is a graph with 39 extra pairs on
  line 7, where `six_graph` gives 38.
* `unequal_met`, `unequal_uncolourable_needed`: 029b, the hypotheses can be met, and "no colouring" is needed.
-/

namespace EndpointCaps.Examples

open Classical TriangleRules
open EndPrices EndPrices.Examples
open ThreeLoose (numExtra)

theorem four_centres {rows : List ℕ} (h : Good rows) : (Sh (graph rows h)).card = 4 := by
  have e : Sh (graph rows h) = Finset.univ.filter fun v => centre v = true := by
    unfold Sh; exact Finset.filter_congr fun v _ => shared_eq h v
  rw [e]; exact (by decide +kernel : (Finset.univ.filter fun v => centre v = true).card = 4)

theorem small {rows : List ℕ} (h : Good rows) {i : ℕ} (hi : 2 ≤ i) : numWith (graph rows h) i = 0 := by
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht e => ?_)
  have := dd_one h t ht
  unfold dd at this; omega

theorem facts_met : ∃ G : SimpleGraph (Fin 29), Facts G ∧ numWith G 2 = 0 ∧ numWith G 3 = 0 ∧ numExtra G = 35 := by
  refine ⟨graph rows35 good35, ⟨noSquare _, flat _, ?_, ?_, card_bases _, four_centres _⟩, small _ le_rfl,
    small _ (by norm_num), ?_⟩
  · intro v u hvu
    rw [partner_eq] at hvu
    rw [EndPrices.Examples.kk_eq, EndPrices.Examples.kk_eq, card_bases]
    revert v u
    decide +kernel
  · intro v
    rw [EndPrices.Examples.kk_eq, card_bases]
    simp only [shared_eq]
    revert v
    decide +kernel
  · have h1 := numExtra_eq good35
    have h2 : ∑ v, mB rows35 v = 70 := by decide +kernel
    omega

theorem pair_needed : ∃ G : SimpleGraph (Fin 29), NoSquare G ∧ EndPrices.Flat G ∧ (bases G).card = 11 ∧
    (Sh G).card = 4 ∧ numWith G 2 = 0 ∧ numWith G 3 = 0 ∧ numExtra G = 39 := by
  refine ⟨graph rows39 good39, noSquare _, flat _, card_bases _, four_centres _, small _ le_rfl,
    small _ (by norm_num), ?_⟩
  have h1 := numExtra_eq good39
  have h2 : ∑ v, mB rows39 v = 78 := by decide +kernel
  omega

theorem unequal_met : ∃ (V : Type) (_ : Fintype V) (x : V → E) (G : SimpleGraph V) (T : Finset (Finset V)),
    TakeOver.Position G x ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧ FlatBudget.Linear T ∧ FlatBudget.Flat T ∧
      GraphUncolourable G T := by
  obtain ⟨V, i, x, G, T, h1, h2, h3, h4, h5, -⟩ := FlatBudget.Examples.budget_met
  exact ⟨V, i, x, G, T, h1, h2, h3, h4, h5⟩

theorem unequal_uncolourable_needed : ∃ (x : Fin 3 → E) (G : SimpleGraph (Fin 3)) (T : Finset (Finset (Fin 3))),
    TakeOver.Position G x ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧ FlatBudget.Linear T ∧ FlatBudget.Flat T ∧
      ¬10 ^ 7 + 39710 * imbalance T ≤ 311048 * FlatBudget.numExtra G T + 231628 * FlatBudget.numPairs T
        + 158840 * FlatBudget.numShared T := by
  obtain ⟨x, G, T, h1, h2, h3, h4, h5⟩ := FlatBudget.Examples.budget_uncolourable_needed
  exact ⟨x, G, T, h1, h2, h3, h4, fun h => h5 (by omega)⟩

end EndpointCaps.Examples
