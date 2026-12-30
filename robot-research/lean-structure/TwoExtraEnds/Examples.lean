import TwoExtraEnds.Main
import Cutting.Examples

/-!
# Controls

No uncolourable list on at most 30 rays is known, so the hypotheses of `TwoEnds` cannot be met by an example.
* `ck_ends`: the 31 rays of Conway and Kochen meet all hypotheses except the bound (31 for 30), and the conclusion holds for them,
  shown directly without the theorem.
* `needs_uncolourable`: two bases with a common ray: all other hypotheses hold, and there is no extra end at all.
* `ring_met`: a ring of five meets the hypotheses of `AvoidEdge`; `ring_unsafe`: not every vertex will do.
* `degree_needed`: `AvoidEdge` is false for degree four (five vertices, all joined).
* `critical_needed`: `AvoidEdge` is false for a ring of four.
-/

open TriangleRules Exchange Cutting Exchange.Examples SharedDegree
open scoped InnerProductSpace

namespace TwoExtraEnds.Examples

theorem ck_ends : IsRays ck ∧ (∀ t ∈ bases ck, IsBase ck t) ∧ (Partial.raysOf (bases ck)).card ≤ 31 ∧
    SevenCaps.Uncolourable ck (bases ck) ∧ ∃ v w v' w', (v, w) ≠ (v', w') ∧ IsEnd ck (bases ck) v w ∧ IsEnd ck (bases ck) v' w' := by
  have m1 : ({0, 3, 15} : Finset (Fin 31)) ∈ bases ck := mem_bases.2 (Cutting.Examples.ck_base (by decide +kernel))
  have m2 : ({1, 7, 15} : Finset (Fin 31)) ∈ bases ck := mem_bases.2 (Cutting.Examples.ck_base (by decide +kernel))
  have m3 : ({2, 4, 15} : Finset (Fin 31)) ∈ bases ck := mem_bases.2 (Cutting.Examples.ck_base (by decide +kernel))
  refine ⟨⟨ck_isKS.ne_zero, ck_isKS.not_parallel⟩, fun t ht => mem_bases.1 ht, (Finset.card_le_univ _).trans (by simp), fun c hc => ?_,
    15, 2, 15, 4, by decide, ?_, ?_⟩
  · obtain ⟨u, v, w, n1, n2, n3, o1, o2, o3, u1, u2, u3⟩ := ck_isKS.uncolourable c hc
    refine ⟨{u, v, w}, mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨n1, o1⟩, ⟨n2, o2⟩, ⟨n3, o3⟩⟩), fun a ha => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  · exact ⟨_, m1, _, m2, by decide, by decide, by decide, ⟨_, m3, by decide⟩, ck_orth.2 (by decide +kernel), by decide, by decide⟩
  · exact ⟨_, m1, _, m2, by decide, by decide, by decide, ⟨_, m3, by decide⟩, ck_orth.2 (by decide +kernel), by decide, by decide⟩

theorem needs_uncolourable : ∃ T : Finset (Finset (Fin 31)), IsRays ck ∧ (∀ t ∈ T, IsBase ck t) ∧ (Partial.raysOf T).card ≤ 30 ∧
    Flat T ∧ (∃ v, 2 ≤ (OneException.marked T v).card) ∧ ∀ v w, ¬IsEnd ck T v w := by
  refine ⟨{{1, 7, 15}, {2, 4, 15}}, ⟨ck_isKS.ne_zero, ck_isKS.not_parallel⟩, ?_, ?_,
    fun v => (Finset.card_le_card fun A hA => (OneException.mem_marked.1 hA).1).trans Finset.card_le_two, ⟨15, ?_⟩, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact Cutting.Examples.ck_base (by decide +kernel)
  · refine (Finset.card_le_card (t := {1, 7, 15, 2, 4}) fun v hv0 => ?_).trans (by decide)
    obtain ⟨t, ht, hv⟩ := OneException.mem_rays.1 hv0
    clear hv0
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> revert hv <;> revert v <;> decide
  · refine Finset.one_lt_card.2 ⟨{1, 7, 15}, ?_, {2, 4, 15}, ?_, by decide⟩ <;>
      exact OneException.mem_marked.2 ⟨by decide, by decide⟩
  · rintro v w ⟨A, hA, B, hB, hne, hvA, hvB, ⟨C, hC, hw⟩, -, hwA, hwB⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB hC
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;>
      first | exact hne rfl | exact hwA hw | exact hwB hw

/-! ### The lemma of section 2 -/

/-- The ring of five. -/
def ring : SimpleGraph (Fin 5) where
  Adj a b := b = a + 1 ∨ a = b + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel ring.Adj := fun a b => inferInstanceAs (Decidable (b = a + 1 ∨ a = b + 1))

theorem deg_eq {W : Type} [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (F : Finset W) (a : W) :
    deg H F a = (F.filter fun b => H.Adj a b).card := by unfold deg; congr

theorem ring_met : FactorCritical ring Finset.univ ∧ 1 < (Finset.univ : Finset (Fin 5)).card ∧ ∀ a ∈ Finset.univ, deg ring Finset.univ a ≤ 3 := by
  refine ⟨fun a _ => ⟨fun b => if b = a + 1 then a + 2 else if b = a + 2 then a + 1 else if b = a + 3 then a + 4 else a + 3, ?_⟩,
    by decide, fun a _ => ?_⟩
  · revert a; decide +kernel
  · rw [deg_eq]; revert a; decide +kernel

/-- Without the vertex 2 every perfect matching of the ring uses the edge between 0 and 1. -/
theorem ring_unsafe : ¬Matchable (ring.deleteEdges {s(0, 1)}) (Finset.univ.erase 2) := fun ⟨m, hm⟩ => by
  have key : ∀ b : Fin 5, b ≠ 2 → ring.Adj 1 b → b = 0 := by decide
  obtain ⟨h1, h2, -⟩ := hm 1 (by decide)
  rw [SimpleGraph.deleteEdges_adj] at h2
  have := key _ (Finset.mem_erase.1 h1).1 h2.1
  rw [this] at h2
  exact h2.2 (by rw [Sym2.eq_swap]; rfl)

theorem degree_needed : FactorCritical (⊤ : SimpleGraph (Fin 5)) Finset.univ ∧ ¬∃ a, deg (⊤ : SimpleGraph (Fin 5)) Finset.univ a = 2 := by
  refine ⟨fun a ha => Matchable.mono le_top (ring_met.1 a ha), fun ⟨a, ha⟩ => ?_⟩
  rw [deg_eq] at ha
  revert a; decide +kernel

/-- The ring of four. -/
def ring4 : SimpleGraph (Fin 4) where
  Adj a b := b = a + 1 ∨ a = b + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel ring4.Adj := fun a b => inferInstanceAs (Decidable (b = a + 1 ∨ a = b + 1))

theorem critical_needed : (∀ a, deg ring4 Finset.univ a = 2) ∧ ∀ a, ¬Matchable ring4 (Finset.univ.erase a) := by
  refine ⟨fun a => ?_, fun a h => ?_⟩
  · rw [deg_eq]; revert a; decide +kernel
  · have := even_of_matchable h
    rw [Finset.card_erase_of_mem (Finset.mem_univ a)] at this
    revert this; decide

end TwoExtraEnds.Examples
