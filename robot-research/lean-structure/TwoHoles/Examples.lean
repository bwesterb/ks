import TwoHoles.Main
import OddHoles.Examples
import HighMultiplicity.Examples

/-! # Controls -/

open Classical TriangleRules OddHoles

set_option linter.deprecated false

namespace TwoHoles.Examples

open Exchange.Examples (ck ck_isKS ck_orth tris dot z)
open HighMultiplicity.Examples (bs bs_clique bs_critical mem_bs)

/-- The bases of the 31 rays of Conway and Kochen are the 17 triples of the list. -/
lemma ck_bases : bases (orthGraph ck) = bs := by
  ext t
  constructor
  · intro ht
    obtain ⟨a, b, d, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_bases.1 ht)
    obtain ⟨q, hq, e⟩ := OddHoles.Examples.ck_tris a b h1.1 (ck_orth.1 h1.2) d h2.1 h3.1 (ck_orth.1 h2.2) (ck_orth.1 h3.2)
    exact mem_bs.2 ⟨q, hq, by ext u; simpa using (e u).symm⟩
  · exact fun ht => mem_bases.2 (bs_clique t ht)

/-- **All hypotheses of `eleven_bases`, `twelve_bases` and `pentagon_of_twelve` except the numbers of rays and bases can be met together**: the 31 rays of
Conway and Kochen (17 bases). -/
theorem met : IsKS ck ∧ ReflectedRepairs.RayCritical (orthGraph ck) (bases (orthGraph ck)) ∧ (∀ v, ∃ t ∈ bases (orthGraph ck), v ∈ t) ∧
    29 ≤ Fintype.card (Fin 31) ∧ ∃ c, Ring (orthGraph ck) c := by
  refine ⟨ck_isKS, ck_bases ▸ bs_critical, fun v => ?_, by simp, ?_⟩
  · have : ∀ v : Fin 31, ∃ q ∈ tris, v = q.1 ∨ v = q.2.1 ∨ v = q.2.2 := by decide +kernel
    obtain ⟨q, hq, h⟩ := this v
    exact ⟨_, ck_bases ▸ mem_bs.2 ⟨q, hq, rfl⟩, by simpa using h⟩
  · have : ∃ c : Fin 5 → Fin 31, Function.Injective c ∧ ∀ i, dot (z (c i)) (z (c (i + 1))) = 0 := ⟨![0, 3, 13, 28, 24], by decide +kernel⟩
    obtain ⟨c, h1, h2⟩ := this
    exact ⟨c, h1, fun i => ⟨h1.ne (by revert i; decide), ck_orth.2 (h2 i)⟩⟩

/-- If every base contains `v`, none is far from it. -/
lemma far_zero {V : Type} [Fintype V] {G : SimpleGraph V} {v : V} (h : ∀ t ∈ bases G, v ∈ t) : far G v = 0 := by
  unfold far
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun t ht hu => (hu v (h t ht)).1 rfl

/-- **"No colouring" is needed in (1) and (4) of 052e**: one base alone has no four-cycle, no pentagon, every vertex in a base, but `U = J = 0`. -/
theorem uncolourable_needed : NoFourCycle (⊤ : SimpleGraph (Fin 3)) ∧ (∀ c, ¬Ring (⊤ : SimpleGraph (Fin 3)) c) ∧ (∀ v, 1 ≤ r (⊤ : SimpleGraph (Fin 3)) v) ∧
    ∀ v, far (⊤ : SimpleGraph (Fin 3)) v + spoil (⊤ : SimpleGraph (Fin 3)) v = 0 := by
  have hb : (Finset.univ : Finset (Fin 3)) ∈ bases (⊤ : SimpleGraph (Fin 3)) := mem_bases.2 ⟨fun a _ b _ h => h, rfl⟩
  have hsec : ∀ v u : Fin 3, u ∉ second (⊤ : SimpleGraph (Fin 3)) v := fun v u h => (mem_second.1 h).2.1 (mem_second.1 h).1.symm
  refine ⟨?_, fun c h => ?_, fun v => covered_iff.1 ⟨_, hb, Finset.mem_univ v⟩, fun v => ?_⟩
  · intro a b hab c d h1 h2 h3 h4
    simp only [SimpleGraph.top_adj] at *
    omega
  · have := Fintype.card_le_of_injective c h.inj; simp at this
  · have h1 : far (⊤ : SimpleGraph (Fin 3)) v = 0 := far_zero fun t ht => by
      rw [(Finset.card_eq_iff_eq_univ t).1 (mem_bases.1 ht).card_eq]; simp
    have h2 : spoil (⊤ : SimpleGraph (Fin 3)) v = 0 := if_neg fun ⟨u, hu, _⟩ => hsec v u hu
    omega

end TwoHoles.Examples
