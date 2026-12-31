import HighReflections.Main
import HighMultiplicity.Examples

/-!
# Controls

* `critical_met`: all hypotheses of `improved_critical` and `first_table` can be met except the numbers of rays and bases: the 31 rays of Conway and Kochen with
  their 17 bases, with a ray in three bases.  (Systems with 29 or 30 rays are not known.)
* `uncolourable_needed_joint`: both inequalities are false for one base, which has a colouring.
* `table_check`: some values of the bound.
-/

open scoped InnerProductSpace

namespace HighReflections.Examples

open Classical TriangleRules HighMultiplicity
open NoFourfold (Covered Shared through)
open FlatBudget (Linear numExtra sharedIn)
open ReflectedRepairs (ex priv pOne surplus RayCritical)
open HighMultiplicity.Examples
open Exchange.Examples PatternRule
open TakeOver.Examples (axes_position)

theorem critical_met : ∃ (x : Fin 31 → E) (G : SimpleGraph (Fin 31)) (T : Finset (Finset (Fin 31))), IsEmbedding G x ∧
    (∀ t ∈ T, G.IsNClique 3 t) ∧ GraphUncolourable G T ∧ RayCritical G T ∧ Active G T ∧ 1 ≤ excess T ∧ 1 ≤ numHigh T := by
  refine ⟨ck, orthGraph ck, bs, ck_isKS.embedding, bs_clique, bs_uncolourable, bs_critical, active bs_clique bs_uncolourable bs_critical, bs_high, ?_⟩
  obtain ⟨v, -, h⟩ := has_high bs_high
  exact Finset.card_pos.2 ⟨v, by simpa using h⟩

/-- 29 rays in 13 bases with a ray in five: `E ≥ 3 + 18 + 2 = 23`, the example of the text. -/
theorem table_check : 3 + floorF 29 13 + gain 29 13 3 5 = 23 ∧ 8 + floorF 30 14 + gain 30 14 8 3 = 26 ∧ 2 + floorF 30 12 + gain 30 12 2 4 = 28 := by
  decide

/-- **Without "no colouring" the inequalities (1) and (2) with the reflection savings are false**: one base alone. -/
theorem uncolourable_needed_joint : ∃ (x : Fin 3 → E) (G : SimpleGraph (Fin 3)) (T : Finset (Finset (Fin 3))),
    IsEmbedding G x ∧ (∀ t ∈ T, G.IsNClique 3 t) ∧
    ¬(2 * 10 ^ 7 + 2 * 129284 * (surplus G T : ℤ) + 2 * 71000 * pOne G T ≤ 2 * 155524 * ∑ v ∈ priv T, (ex G T v : ℤ) +
      ∑ v with Shared T v, C2 true (excess T) (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v)) ∧
    ¬(50 * 10 ^ 7 + 127000 * (surplus G T : ℤ) + 34 * 71000 * pOne G T ≤ 50 * 145450 * ∑ v ∈ priv T, (ex G T v : ℤ) +
      ∑ v with Shared T v, (17 * C2 true (excess T) (mult T v) (occ T 2 v) (occ T 3 v) (ex G T v) + 8 * cand2 (mult T v) (zz T v) (ex G T v)) +
      50 * 46429 * (ordRings T).card) := by
  have dis : ∀ v, ¬Shared ({Finset.univ} : Finset (Finset (Fin 3))) v := by
    rintro v ⟨s, hs, t, ht, hst, -⟩
    exact hst ((Finset.mem_singleton.1 hs).trans (Finset.mem_singleton.1 ht).symm)
  have emb : IsEmbedding (⊤ : SimpleGraph (Fin 3)) ax := by
    refine ⟨axes_position.ne_zero, fun i j hij c h => ?_, axes_position.orth⟩
    have o := axes_position.orth i j hij
    rw [h, real_inner_smul_right, mul_eq_zero, inner_self_eq_zero] at o
    rcases o with o | o
    · exact axes_position.ne_zero j (by rw [h, o, zero_smul])
    · exact axes_position.ne_zero i o
  refine ⟨ax, ⊤, {Finset.univ}, emb, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton.1 ht]
    exact ⟨fun _ _ _ _ h => h, by simp⟩
  · have e : ∀ v, ex (⊤ : SimpleGraph (Fin 3)) {Finset.univ} v = 0 := fun v => by
      unfold ex
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u _ h => ?_)
      simp [FlatBudget.extraGraph, NoFourfold.Extra] at h
    have o : (ordRings ({Finset.univ} : Finset (Finset (Fin 3)))).card = 0 := by
      refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun R hR => ?_)
      obtain ⟨-, k, B, v, h, -⟩ := Finset.mem_filter.1 (mem_ord.1 hR).1
      have : Fact (1 < k) := ⟨h.one_lt⟩
      exact zero_ne_one (h.bases_inj ((Finset.mem_singleton.1 (h.mem 0)).trans (Finset.mem_singleton.1 (h.mem 1)).symm))
    simp only [e, dis, o]
    have : (0:ℤ) ≤ surplus (⊤ : SimpleGraph (Fin 3)) {Finset.univ} := Nat.cast_nonneg _
    have : (0:ℤ) ≤ pOne (⊤ : SimpleGraph (Fin 3)) {Finset.univ} := Nat.cast_nonneg _
    constructor <;> simp <;> linarith

end HighReflections.Examples
